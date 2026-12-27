import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 1080980469271363612) (lf 14966579351) (lf 14966579351)) (node (lf 102816351084699) (lf 1103512761596231716) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 909834881834975252) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 13490135177) (lf 810731504870522904) (lf 13490135177) (lf 13490135177)) (node (lf 56628540203047) (lf 1026937275353432116) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 7674476113383164837896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 6493992588950267789338) (lf 15504007367) (lf 15504007367))) (node (node (lf 2214731785) (lf 116560715931706) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 1053958874459881544) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455614601) (lf 7674728314962298044424) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503521126143398363182) (lf 909828290805055524) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 48930482233353) (lf 7379472332187444281368) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282388627) (lf 1103490769752735756) (lf 12282388627) (lf 12282388627)) (node (lf 14966989007) (lf 792710506137124876) (lf 14966989007) (lf 14966989007)) (node (lf 17181868268) (lf 999910180299456586) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (node (lf 106113677893785) (lf 954863188103839788) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691405495) (lf 1103503965905731626) (lf 106115691405495) (lf 106115691405495)) (node (lf 6376087631) (lf 8781343815899115896854) (lf 6376087631) (lf 6376087631))) (node (node (lf 81000833945388945089052676) (lf 810733704162213916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1368201) (lf 8412634131997808754742) (lf 1368201) (lf 1368201)) (node (lf 125908377182403) (lf 6124994647185017716744) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892553) (lf 765696604954247194) (lf 1892553) (lf 1892553))) (node (node (lf 7674638256168252833928) (lf 116561654906891) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 8855491109851092566092) (lf 11879702699) (lf 11879702699)) (node (lf 113813212455107) (lf 765688905285664780) (lf 113813212455107) (lf 113813212455107)) (node (lf 8855513644349823500462) (lf 855785095410728998) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85231410240267290920763402) (lf 9150395792063801491480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 30239992635415) (lf 134703730999316) (lf 30239992635415) (lf 30239992635415)) (node (lf 62127843418129) (lf 720658405899026452) (lf 62127843418129) (lf 62127843418129)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 981901278542774316) (lf 12013838499) (lf 12013838499)) (node (lf 1581121) (lf 134706147819630) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 6494019608349008805910) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980775231620) (lf 1053936877918584843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831861283) (lf 954868686601584698) (lf 58827831861283) (lf 58827831861283)) (node (lf 1630279) (lf 7674539163777948139528) (lf 1630279) (lf 1630279)) (node (lf 131407546245291) (lf 909811793030365210) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 29139004465171) (lf 125358553751652) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 9150621008329054142554) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388921869) (lf 7305586270103599759372) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419117745) (lf 7674638261661448142890) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1286173) (lf 9150503878454858579992) (lf 1286173) (lf 1286173)) (node (lf 855785096552530070) (lf 1103478676064174106) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1728595) (lf 882790193923571732) (lf 1728595) (lf 1728595)) (lf 3244301))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 9150422829054728552500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231053472) (lf 1103496271471706186) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1876069) (lf 7453367393773962166294) (lf 1876069) (lf 1876069))) (node (node (lf 1695889) (lf 1116991671687872519) (lf 1695889) (lf 1695889)) (node (lf 8633913991695749628042) (lf 1053958873923010624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8486430125394151096454) (lf 6494019600652427411464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177933) (lf 101165807894560) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893331) (lf 1080989262411497483) (lf 10268893331) (lf 10268893331)) (node (lf 16174817457) (lf 1103489669972656136) (lf 16174817457) (lf 16174817457)) (node (lf 1062963875027697804) (lf 828750301761896460) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2040053) (lf 8191264192615101841456) (lf 2040053) (lf 2040053))) (node (node (lf 4228128799) (lf 8486276978811053899804) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 1103492970118201376) (lf 16711622837) (lf 16711622837)) (node (lf 14967005383) (lf 101166210138132) (lf 14967005383) (lf 14967005383)) (lf 3211543)))) (node (node (node (node (lf 548869) (lf 3260711) (lf 548869) (lf 548869)) (node (lf 4362346527) (lf 9150620974244193681436) (lf 4362346527) (lf 4362346527)) (node (lf 102816283967642) (lf 1103486373450989606) (lf 102816283967642) (lf 102816283967642)) (node (lf 51683154018330) (lf 108857557303316) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 221195) (lf 900803497418096664) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1117009267901005876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505183301) (lf 693629111150739464) (lf 55530505183301) (lf 55530505183301)) (node (lf 15503777959) (lf 6272640667264605274138) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436088337) (lf 1116994971498381370) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 9150566955237920948296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13490495625) (lf 891787498916200456) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090831) (lf 882795692824231972) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715631349897) (lf 8486276976612030644248) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 1103503963892465676) (lf 1482805) (lf 1482805)) (node (lf 16040714443) (lf 936849886958714892) (lf 16040714443) (lf 16040714443)) (node (lf 17181819102) (lf 130854232637528) (lf 17181819102) (lf 17181819102)))) (node (node (node (lf 1335431) (lf 3211583) (lf 1335431) (lf 1335431)) (node (lf 725166411895472272) (lf 954868685662060588) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 106115691372719) (lf 1103490772168654896) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070879) (lf 7453205264187376533526) (lf 14967070879) (lf 14967070879))) (node (node (lf 95117487743109) (lf 116558702665756) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416491657) (lf 1026937275487649846) (lf 12416491657) (lf 12416491657)) (node (lf 117111478853765) (lf 7453160220494521352200) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876169) (lf 7674638252865355120666) (lf 1876169) (lf 1876169))) (node (node (lf 3422724115) (lf 1053952273296474184) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 1035947775290556506) (lf 11745452199) (lf 11745452199)) (node (lf 129206375243971) (lf 882782497342128140) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584202800) (lf 936849888703545382) (lf 7584202800) (lf 7584202800))) (node (node (lf 102815008792731) (lf 9150422813661565763608) (lf 102815008792731) (lf 102815008792731)) (node (lf 279253416822489110) (lf 134706147213332) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 114912858317001) (lf 792716001010696212) (lf 114912858317001) (lf 114912858317001)) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 1117009267364134956) (lf 15235080355) (lf 15235080355)) (node (lf 35738289045536) (lf 1103496270666399806) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181492323) (lf 7674611229068567592982) (lf 7181492323) (lf 7181492323))) (node (node (lf 647185) (lf 819754097556504628) (lf 647185) (lf 647185)) (node (lf 90068884532267569981440010) (lf 9150503897146556252218) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630151012419) (lf 828750301493461000) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407411962027) (lf 1071941381092212762) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10182728842672787832836) (lf 128657088667754) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106114751783085) (lf 9150666049822886068324) (lf 106114751783085) (lf 106114751783085)) (node (lf 43985633099788) (lf 5903651734897633214476) (lf 43985633099788) (lf 43985633099788)) (node (lf 974899) (lf 7453340383171314171946) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 1053958871238656024) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288719541) (lf 1103492969715548186) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698586323) (lf 1071941381091704852) (lf 14698586323) (lf 14698586323)) (lf 3162383))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 9150449850652492824628) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 1103503968455868496) (lf 5033730115) (lf 5033730115)) (node (lf 6778552356) (lf 891795195497594902) (lf 6778552356) (lf 6778552356))) (node (node (lf 1302663) (lf 900819990360948790) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 9150611986836148224064) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 7453277314084833198088) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 7674737335355692335136) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282224791) (lf 1053968763756265483) (lf 12282224791) (lf 12282224791)) (node (lf 1466419) (lf 134699301928968) (lf 1466419) (lf 1466419)) (node (lf 5436465227) (lf 6272640659568023879692) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 1071953475720118320) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596059) (lf 9150395794262824747036) (lf 6375596059) (lf 6375596059)) (node (lf 16711622809) (lf 1103512761327796256) (lf 16711622809) (lf 16711622809)) (node (lf 14899888326) (lf 936842186350477332) (lf 14899888326) (lf 14899888326)) (lf 3162395)))) (node (node (node (node (lf 286731) (lf 3195179) (lf 286731) (lf 286731)) (node (lf 35736342700049) (lf 6862999537914772619308) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356211759) (lf 1103496269055787046) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 1071967769371164692) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1269899) (lf 981868290979348504) (lf 1269899) (lf 1269899)) (node (lf 15503646887) (lf 9150422830154240180278) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 101164196724744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071983720075411622) (lf 7453232287984164061210) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879456909) (lf 116561118584896) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 9150666034429723279432) (lf 4228259887) (lf 4228259887)) (node (lf 58829174317131) (lf 8781559980984648679432) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194287) (lf 8191264186018032074788) (lf 16175194287) (lf 16175194287))) (node (node (lf 828750302635278472) (lf 7084360455804573614104) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557064724) (lf 134701180551188) (lf 3557064724) (lf 3557064724)) (node (lf 1712209) (lf 7453367388276404027404) (lf 1712209) (lf 1712209)) (node (lf 15973728446) (lf 7674755366246876266558) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 864779649611399312) (lf 7527172396562072010796) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 105015911309487) (lf 1103512762401538096) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376071249) (lf 7453223278585886048278) (lf 6376071249) (lf 6376071249))) (node (node (lf 95118293049477) (lf 1116978478823964700) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515697) (lf 1117009268035223606) (lf 1515697) (lf 1515697)) (node (lf 125907840311429) (lf 5903651732698609958920) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117024664420122824) (lf 891813891624452122) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10403111059) (lf 1035940071326973963) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1053967671358210148) (lf 16040452263) (lf 16040452263)) (node (lf 129207314768067) (lf 76971719688204) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194321) (lf 7453340380972290916390) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073885339) (lf 9150449835259330035736) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107957911) (lf 1103492969447112726) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178579089) (lf 936831191234035732) (lf 132505178579089) (lf 132505178579089)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 7379517383576880857140) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 1103492972534120516) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 7453277321781414592534) (lf 15369789635) (lf 15369789635))) (node (node (lf 385055) (lf 116560313245748) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 9150666026733141884986) (lf 129204227498147) (lf 129204227498147)) (node (lf 12027736546106405347334) (lf 7453223270889304653832) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071986469458493610) (lf 747685504979615776) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650343447) (lf 136353670062200) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 1103464381204840456) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724082829) (lf 6493947545257412608012) (lf 114912724082829) (lf 114912724082829)) (node (lf 64877763379250) (lf 909828291610361904) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 87971467575436) (lf 8855464059666025971736) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115288719513) (lf 1103472079396962336) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728707) (lf 101165807435796) (lf 1728707) (lf 1728707)) (lf 3293455))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 8486403092794760036404) (lf 15369347237) (lf 15369347237)) (node (lf 13624713411) (lf 630578715964833800) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 936831191771381782) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695903) (lf 116560446799883) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 954875284610973768) (lf 24741830492172) (lf 24741830492172)) (node (lf 48933703852101) (lf 891813890416492552) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929871) (lf 8191264183819008819232) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13745439023113) (lf 1117021359509012586) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959873587) (lf 1103466580496564236) (lf 3959873587) (lf 3959873587)) (node (lf 5302214727) (lf 747674509863337996) (lf 5302214727) (lf 5302214727)) (node (lf 8121139288) (lf 909834889216999492) (lf 8121139288) (lf 8121139288))) (node (node (lf 10805829787) (lf 9150449837458353291292) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 134702523777060) (lf 34638576050203) (lf 34638576050203)) (node (lf 122059885166742) (lf 936845484885409812) (lf 122059885166742) (lf 122059885166742)) (lf 3293467)))) (node (node (node (node (lf 548899) (lf 3326251) (lf 548899) (lf 548899)) (node (lf 88521357631641) (lf 8633886968994110799916) (lf 88521357631641) (lf 88521357631641)) (node (lf 96111964126363120197550110) (lf 1103478677137915946) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489179290) (lf 6272586621870053474326) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 24740957921293) (lf 1053925885017407512) (lf 24740957921293) (lf 24740957921293)) (node (lf 1368229) (lf 7527172402059630149686) (lf 1368229) (lf 1368229)) (node (lf 117111478853827) (lf 1071931485487005704) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712081639) (lf 6494019610548032061466) (lf 16712081639) (lf 16712081639))) (node (node (lf 14026940553) (lf 1053947875249963072) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 1117009269511618636) (lf 7449468971) (lf 7449468971)) (node (lf 99739700883462732043010058) (lf 693631310173995020) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 8781415882289246978086) (lf 16040943823) (lf 16040943823))) (node (node (lf 32437539397651) (lf 8043591147639215128600) (lf 32437539397651) (lf 32437539397651)) (node (lf 134152566751396) (lf 16443179028) (lf 134152566751396) (lf 134152566751396)) (node (lf 7583965263) (lf 7674755338759085572108) (lf 7583965263) (lf 7583965263)) (node (lf 17249018097) (lf 936856480538820676) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422855203) (lf 8633977040986658373676) (lf 3422855203) (lf 3422855203)) (node (lf 12819325087) (lf 134703731900490) (lf 12819325087) (lf 12819325087)) (node (lf 6308954192) (lf 828753600967917590) (lf 6308954192) (lf 6308954192))) (node (node (lf 6346382602072256233604) (lf 918828891312324652) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 9150611981338590085174) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 6493947543058389352456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 60480320978986) (lf 7453340374375221149722) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14161240211) (lf 1117004865827602439) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 1117019165653139558) (lf 35737416605713) (lf 35737416605713)) (node (lf 8634058123378647646346) (lf 6124994649384040972300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177937) (lf 909818390100131878) (lf 16175177937) (lf 16175177937))) (node (node (lf 8043492070650799079562) (lf 8633977029991542095896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841239) (lf 1103512760656707606) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855378520966094717072) (lf 765696601867108372) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3342673) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 9150404814656219037748) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 1103512763743715396) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 909828289865531414) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187979) (lf 1026919677798285323) (lf 1187979) (lf 1187979)) (node (lf 6862972516324592599178) (lf 9150503900445091135552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893181639) (lf 6494001586253917896712) (lf 13893181639) (lf 13893181639)) (node (lf 15906726117) (lf 7453277327278972731424) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256632912558071889926) (lf 1053962168901124186) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106114751766673) (lf 1103473177297993736) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323533) (lf 7674539165976971395084) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 882802289893998640) (lf 1859795) (lf 1859795))) (node (node (lf 10738704524) (lf 9150638986443679940632) (lf 10738704524) (lf 10738704524)) (node (lf 12953526453) (lf 134702523744288) (lf 12953526453) (lf 12953526453)) (node (lf 134154714497220) (lf 765702099425329172) (lf 134154714497220) (lf 134154714497220)) (lf 3227925))) (node (node (node (lf 9740205143287027277830) (lf 14228217863) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125905692565637) (lf 8486421107193269551156) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161600707) (lf 6272523563778688778248) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 828750302701420570) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 1035927978913873974) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125901) (lf 9150503904843137646664) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 1071957875511640072) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076833871) (lf 7453232293481722200100) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 48929945346057) (lf 954848893110288408) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170915) (lf 1103475376589717516) (lf 12148170915) (lf 12148170915)) (node (lf 7449731143) (lf 7674611223571009454092) (lf 7449731143) (lf 7449731143)) (node (lf 140754200461496) (lf 936857586492899398) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10671579287) (lf 9150503880653881835548) (lf 10671579287) (lf 10671579287)) (node (lf 32438948806682) (lf 1103492970386636836) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426767385) (lf 111063023042580) (lf 66526426767385) (lf 66526426767385)) (lf 3277089))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 1117009266290393116) (lf 14966841503) (lf 14966841503)) (node (lf 104466155454634) (lf 1103475378334548006) (lf 104466155454634) (lf 104466155454634)) (node (lf 50033349713947) (lf 936856480001851412) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 7379382255801213173892) (lf 810731505138958360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10846928735012479320070) (lf 1035944474608189492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 8190984947447971807240) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 7453223280784909303834) (lf 15504007335) (lf 15504007335))) (node (node (lf 3288473609) (lf 1026922976333217803) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 1080980472224153672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13490512009) (lf 882780299661443080) (lf 13490512009) (lf 13490512009)) (node (lf 13503516619794991923246) (lf 101166076330020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954929289) (lf 7527046284777389129752) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824099) (lf 1103492968776024076) (lf 12550824099) (lf 12550824099)) (node (lf 16040730831) (lf 882806691430170636) (lf 16040730831) (lf 16040730831)) (node (lf 17248936127) (lf 1071967774337515594) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 8486322023603420708908) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405487) (lf 1103512761998884906) (lf 106115691405487) (lf 106115691405487)) (node (lf 1576312102422429726) (lf 6272613643467817746454) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 81000834017446539126980612) (lf 819740903416971292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 8486421108292781178934) (lf 12416589989) (lf 12416589989)) (node (lf 117111747322053) (lf 6272568599774962565128) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175112393) (lf 8781415875692177211418) (lf 16175112393) (lf 16175112393))) (node (node (lf 1204243) (lf 116561655455816) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 9150639015030982262860) (lf 11879702695) (lf 11879702695)) (node (lf 120410416455883) (lf 792710503452540940) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 882806693175001126) (lf 1974385) (lf 1974385))) (node (node (lf 85232590831888008332066826) (lf 954863186761662488) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 134704133701652) (lf 34638307581975) (lf 34638307581975)) (node (lf 7583965257) (lf 738672804676943892) (lf 7583965257) (lf 7583965257)) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 1026937274816561196) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 1103489673596534846) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 828755799991205910) (lf 6913040483) (lf 6913040483))) (node (node (lf 139275) (lf 1080958476085461003) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 9150449853951027707962) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43435608825923) (lf 8781343808202534502408) (lf 43435608825923) (lf 43435608825923)) (node (lf 130307900334283) (lf 8191264180520473935898) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 29139004497941) (lf 125358553784420) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 8855473108646722584676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 42336231399437) (lf 7453160222693544607756) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 792726998811541546) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143888236565) (lf 981901277200597016) (lf 18143888236565) (lf 18143888236565)) (node (lf 828762948696850582) (lf 134702523695130) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6107586627) (lf 909811792090447892) (lf 6107586627) (lf 6107586627)) (lf 3260685))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (node (lf 10773348927599370608644) (lf 954868686198931508) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1153027619828400288) (lf 134703731114058) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6778798148) (lf 7674728322658879438870) (lf 6778798148) (lf 6778798148))) (node (node (lf 1302667) (lf 1116991672963498036) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 1080980471687282752) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7453250292487068925960) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 7453340377673756033056) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671562903) (lf 1080989264223535204) (lf 10671562903) (lf 10671562903)) (node (lf 16174686353) (lf 1103490769484300296) (lf 16174686353) (lf 16174686353)) (node (lf 1062962225558880396) (lf 7010483400919983849484) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007269) (lf 8781560002974881234992) (lf 2007269) (lf 2007269))) (node (node (lf 6375612447) (lf 9150359765465805717532) (lf 6375612447) (lf 6375612447)) (node (lf 12953526425) (lf 1103496268653133856) (lf 12953526425) (lf 12953526425)) (node (lf 14967005335) (lf 909818389160312852) (lf 14967005335) (lf 14967005335)) (lf 3227927)))) (node (node (node (node (lf 155655) (lf 3309863) (lf 155655) (lf 155655)) (node (lf 35736342732825) (lf 9150638988642703196188) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 1103489671985922086) (lf 1564735) (lf 1564735)) (node (lf 50033282596890) (lf 936859778536783892) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 352267) (lf 900803497686532120) (lf 352267) (lf 352267)) (node (lf 12282290339) (lf 8855473082258443518004) (lf 12282290339) (lf 12282290339)) (node (lf 42336097181701) (lf 720650709317615624) (lf 42336097181701) (lf 42336097181701)) (node (lf 131407143526599) (lf 6494001596149522546714) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 900825487650652224) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 8855464086054305038408) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 7674755336560062316552) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090799) (lf 7453376408669798318116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87971199107208) (lf 8633850929201975492632) (lf 87971199107208) (lf 87971199107208)) (node (lf 3557179428) (lf 1103512759985618956) (lf 3557179428) (lf 3557179428)) (node (lf 14966972615) (lf 101164465717260) (lf 14966972615) (lf 14966972615)) (node (lf 17181819070) (lf 7453367415764194721854) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1597575) (lf 3244351) (lf 1597575) (lf 1597575)) (node (lf 864779649745649816) (lf 8633941012189639344172) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575607) (lf 1103492971191943216) (lf 12953575607) (lf 12953575607)) (node (lf 14967070927) (lf 720658409657204758) (lf 14967070927) (lf 14967070927))) (node (node (lf 95118293082253) (lf 1026906486276390940) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515685) (lf 1035944474742407222) (lf 1515685) (lf 1515685)) (node (lf 125907571875973) (lf 7674521149379438624776) (lf 125907571875973) (lf 125907571875973)) (node (lf 2040049) (lf 792718202718519322) (lf 2040049) (lf 2040049))) (node (node (lf 5570207763) (lf 1117002667811340360) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 1080983771564343386) (lf 12819226795) (lf 12819226795)) (node (lf 129207314784459) (lf 891789696731086860) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129789599792) (lf 101166210547750) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 120407194837147) (lf 954868684319883288) (lf 120407194837147) (lf 120407194837147)) (node (lf 531458844581576742) (lf 1103469879702585366) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 132505178595533) (lf 101165136265236) (lf 132505178595533) (lf 132505178595533)) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 9150611975841031946284) (lf 12013887651) (lf 12013887651)) (node (lf 4362469408) (lf 134702925807678) (lf 4362469408) (lf 4362469408)) (node (lf 6913024067) (lf 765694405930991638) (lf 6913024067) (lf 6913024067))) (node (node (lf 253963) (lf 918833285130780683) (lf 253963) (lf 253963)) (node (lf 102816082665643) (lf 1117009268303659066) (lf 102816082665643) (lf 102816082665643)) (node (lf 12027628456416746422278) (lf 7453205256490795139080) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411765419) (lf 7453223284083444187168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182836929063844724740) (lf 136353669906439) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132503030849709) (lf 9150639029324633423974) (lf 132503030849709) (lf 132503030849709)) (node (lf 43985633050636) (lf 6051225687487578062860) (lf 43985633050636) (lf 43985633050636)) (node (lf 811091) (lf 882798991359115306) (lf 811091) (lf 811091))) (node (node (lf 17594132414484) (lf 1080980469002928152) (lf 17594132414484) (lf 17594132414484)) (node (lf 12416639157) (lf 1103496268250480666) (lf 12416639157) (lf 12416639157)) (node (lf 14295916739) (lf 738678302235164692) (lf 14295916739) (lf 14295916739)) (lf 3211535))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 7527172400960118521908) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570601027) (lf 1103512764549021776) (lf 5570601027) (lf 5570601027)) (node (lf 15906676933) (lf 7674755344256643710998) (lf 15906676933) (lf 15906676933))) (node (node (lf 1433735) (lf 918834388870463542) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 9150620994035402981440) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852103) (lf 7674638242969750470664) (lf 48933703852103) (lf 48933703852103)) (node (lf 8855504637150434525356) (lf 891800693055733792) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6715326495144419672198) (lf 1080990361923141643) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 1103503963624030216) (lf 3691421747) (lf 3691421747)) (node (lf 5436465223) (lf 828753600296828940) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 909831590682116158) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112407) (lf 954863187030097948) (lf 4228112407) (lf 4228112407)) (node (lf 9150449853405433594008) (lf 1103473179177041956) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14899888278) (lf 93464394285076) (lf 14899888278) (lf 14899888278)) (lf 3195163)))) (node (node (node (node (lf 548875) (lf 3244331) (lf 548875) (lf 548875)) (node (lf 4362346521) (lf 7527082324569524437036) (lf 4362346521) (lf 4362346521)) (node (lf 35738356211743) (lf 134701315194918) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410684874907) (lf 1071971067906097172) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1400971) (lf 1026904286984699928) (lf 1400971) (lf 1400971)) (node (lf 8486322024707295297670) (lf 954868686333149238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 909801896485748744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175128805) (lf 7674593216869081333786) (lf 16175128805) (lf 16175128805))) (node (node (lf 14026940557) (lf 981890281211904064) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 1026937276964044876) (lf 7449485359) (lf 7449485359)) (node (lf 58829979623499) (lf 936823495189987336) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943847) (lf 936838888352776228) (lf 16040943847) (lf 16040943847))) (node (node (lf 101165808427144) (lf 7379508360984463310872) (lf 101165808427144) (lf 101165808427144)) (node (lf 101716973740197) (lf 134701314785300) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 7453376395475658784780) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105593) (lf 909831584239665214) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 954873083708637228) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 134702926594110) (lf 105015911309471) (lf 105015911309471)) (node (lf 6376071201) (lf 7674584207470803320854) (lf 6376071201) (lf 6376071201))) (node (node (lf 112710479093893) (lf 819749699241558060) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450121) (lf 8412697182392592056374) (lf 1450121) (lf 1450121)) (node (lf 125908377182341) (lf 6051225685288554807304) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 909828290133966874) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 1053954470104891403) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 1080989269122482276) (lf 16040583343) (lf 16040583343)) (node (lf 8043708269824413548682) (lf 999876089398591500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194289) (lf 7453367402570055188518) (lf 16175194289) (lf 16175194289))) (node (node (lf 102815008776339) (lf 7527172385566955733016) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091751) (lf 1103496267982045206) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178546321) (lf 82469277843476) (lf 132505178546321) (lf 132505178546321)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 954863188640710708) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197744801) (lf 1103496271069052996) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 7674638250666331865110) (lf 15369789603) (lf 15369789603))) (node (node (lf 647199) (lf 116560312565771) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 7527172407557188288576) (lf 129205167038635) (lf 129205167038635)) (node (lf 12027736546106338197510) (lf 7674584199774221926408) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1062978719843958954) (lf 6494019613846566944800) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 30238650327059) (lf 1026940571136852058) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953460909) (lf 1103466580228128776) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 828747003226963980) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 101166881636400) (lf 2007267) (lf 2007267))) (node (node (lf 10738704538) (lf 9150611964845915668504) (lf 10738704538) (lf 10738704538)) (node (lf 12416639129) (lf 1103473178908606496) (lf 12416639129) (lf 12416639129)) (node (lf 1728659) (lf 855771894291628052) (lf 1728659) (lf 1728659)) (lf 3326223))) (node (node (node (lf 79791760533807327459983364) (lf 83571943604235) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148056197) (lf 8855337974269622157364) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 5534653800828964536328) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 6051252716781923729434) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 116560447496246) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 8412634141893413404744) (lf 26391299260428) (lf 26391299260428)) (node (lf 44535120437257) (lf 909828288926007304) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929839) (lf 8781559994178788212768) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 48929945346069) (lf 1117021359777448042) (lf 48929945346069) (lf 48929945346069)) (node (lf 3691405347) (lf 1103469879031496716) (lf 3691405347) (lf 3691405347)) (node (lf 6375989323) (lf 6494019602851450667020) (lf 6375989323) (lf 6375989323)) (node (lf 991350) (lf 936856486981271620) (lf 991350) (lf 991350))) (node (node (lf 10805829783) (lf 954873082634895388) (lf 10805829783) (lf 10805829783)) (node (lf 32439015923739) (lf 1103486373316771876) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 96762929217556) (lf 8120901705) (lf 8120901705)) (lf 3178785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 8855247897879028072492) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732417495893935505438) (lf 134702523826218) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410617757850) (lf 6493947550754970746902) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 42333143965709) (lf 1080947482513244184) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416589991) (lf 954873084379725878) (lf 12416589991) (lf 12416589991)) (node (lf 125907571876035) (lf 5682272789415183171592) (lf 125907571876035) (lf 125907571876035)) (node (lf 1974503) (lf 828755800259641370) (lf 1974503) (lf 1974503))) (node (node (lf 11879587985) (lf 1116998270033264704) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 9150566957436944203852) (lf 4228243495) (lf 4228243495)) (node (lf 99740291179273090748661770) (lf 720652908340871180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 828759099599880230) (lf 16040943791) (lf 16040943791))) (node (node (lf 50031738724379) (lf 8412526029114077249560) (lf 50031738724379) (lf 50031738724379)) (node (lf 134152768102564) (lf 134702925594644) (lf 134152768102564) (lf 134152768102564)) (node (lf 5436448841) (lf 909804096448970764) (lf 5436448841) (lf 5436448841)) (node (lf 17249018049) (lf 936857580050448454) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 8855337969871575646252) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 134704134553680) (lf 12819292335) (lf 12819292335)) (node (lf 6308954144) (lf 7453232285785140805654) (lf 6308954144) (lf 6308954144))) (node (node (lf 7526974222789667537028) (lf 116559776407596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58826892337187) (lf 9150620988537844842550) (lf 58826892337187) (lf 58826892337187)) (node (lf 8412670170696942895236) (lf 828747002958528520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 60480320782378) (lf 7453376403172240179226) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 945853788618670227) (lf 1117004866834595916) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 62126769446957) (lf 1117021364676395114) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634058124478159274122) (lf 6272568601973985820684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057660081) (lf 936839987864404006) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8043618172539944263818) (lf 9150485864056349065240) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 100617327796375) (lf 1103469879971020826) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080978823360118928) (lf 792718200033984532) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404677) (lf 954865387663999028) (lf 55528357404677) (lf 55528357404677)) (node (lf 869299194036617376) (lf 1103492972668338246) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442819) (lf 936849887629803542) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187975) (lf 1035926879402246196) (lf 1187975) (lf 1187975)) (node (lf 8633859947400709554314) (lf 981901279884951616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503794375) (lf 828753600028393480) (lf 15503794375) (lf 15503794375)) (node (lf 15906726093) (lf 792721501253402656) (lf 15906726093) (lf 15906726093))) (node (node (lf 10256632915856673923078) (lf 1117012563684425818) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132504104607917) (lf 1103478674856214536) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886822541) (lf 693631314334793740) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 7453376415266868084784) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 9150666008041444212760) (lf 1302559) (lf 1302559)) (node (lf 106115288703129) (lf 1103486373048336416) (lf 106115288703129) (lf 106115288703129)) (node (lf 16376307922) (lf 792723697592205332) (lf 16376307922) (lf 16376307922)) (lf 3277077))) (node (node (node (lf 10268778629) (lf 136348770959367) (lf 10268778629) (lf 10268778629)) (node (lf 125906229436549) (lf 8855355988668131672116) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235342531) (lf 6493884492663606050824) (lf 15235342531) (lf 15235342531)) (node (lf 531485236082262086) (lf 7010483408616565243930) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 2214731789) (lf 1053942377691824182) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 981901280421822536) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 7453340364479616499720) (lf 13490512069) (lf 13490512069)) (node (lf 61030076833839) (lf 828755800930730020) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18143619751945) (lf 8855139800492854706200) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 1103478675124649996) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 8781415867995595816972) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 108863999901766) (lf 2105589) (lf 2105589))) (node (node (lf 12819095707) (lf 1026937273742819356) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276715) (lf 1103496268921569316) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248486395928) (lf 114361557975060) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3178789))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 8486529180390187106332) (lf 1318945) (lf 1318945)) (node (lf 104466155454618) (lf 1103478676869480486) (lf 104466155454618) (lf 104466155454618)) (node (lf 51683154083914) (lf 107758045659156) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 1138699) (lf 819738704393715736) (lf 1138699) (lf 1138699)) (node (lf 10847144907794593103878) (lf 1053958873117704244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336097181763) (lf 8781280757807751200776) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040911047) (lf 738675007189975066) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 1035930175722176523) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 1117009269243183176) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027399365) (lf 7453376393276635529224) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090855) (lf 7453340379872779288612) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715631349911) (lf 954857689203441688) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550824083) (lf 1103496267310956556) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 891813890684928012) (lf 13893198023) (lf 13893198023)) (node (lf 17248805055) (lf 114361558040656) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 1597573) (lf 3326257) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 9150404810258172526636) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691405471) (lf 134702523875376) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070927) (lf 6493974572352735019030) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000834017453136398098442) (lf 864776899690758172) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879620745) (lf 9150503894947532996662) (lf 11879620745) (lf 11879620745)) (node (lf 125907840344261) (lf 6493929528659879837704) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974501) (lf 7231916395095520575514) (lf 1974501) (lf 1974501))) (node (node (lf 1543675923) (lf 1026930675532202056) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 9150666036628746534988) (lf 12819243183) (lf 12819243183)) (node (lf 129206509478091) (lf 101164465160204) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856716849) (lf 891813892429758502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897477251082) (lf 8486322012608304431128) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 65425170161703) (lf 16442392596) (lf 65425170161703) (lf 65425170161703)) (node (lf 5436416017) (lf 747680004065902612) (lf 5436416017) (lf 5436416017)) (lf 3227907))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 1035944474071318572) (lf 11476983971) (lf 11476983971)) (node (lf 4362584112) (lf 1103490773108179006) (lf 4362584112) (lf 4362584112)) (node (lf 7181475939) (lf 7231889371298733047830) (lf 7181475939) (lf 7181475939))) (node (node (lf 253969) (lf 1116987274648551468) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 954873084648161338) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56629748359235) (lf 6051252706886319079432) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307900137643) (lf 8781559990880253329434) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 29138736029701) (lf 126458065379430) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124835161333678096) (lf 9150621013826612281444) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535388872717) (lf 7674521151578461880332) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 909828291207708714) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 1026937273474383896) (lf 18143888236557) (lf 18143888236557)) (node (lf 855785096552431766) (lf 1103489671180615706) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6107586579) (lf 936833390257324052) (lf 6107586579) (lf 6107586579)) (lf 3293453))) (node (node (node (lf 581639) (lf 3211631) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 8412580087702768582708) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 1103503968053215306) (lf 1597507) (lf 1597507)) (node (lf 6778798116) (lf 882787996242837526) (lf 6778798116) (lf 6778798116))) (node (node (lf 1433739) (lf 837769595577647158) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 1117009268706312256) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 7674611221371986198536) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 882793493800976416) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282175639) (lf 1117018060974129252) (lf 12282175639) (lf 12282175639)) (node (lf 132504104607889) (lf 1103492968507588616) (lf 132504104607889) (lf 132504104607889)) (node (lf 1062963875027648652) (lf 7453205258689818394636) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007253) (lf 936845485422542896) (lf 2007253) (lf 2007253))) (node (node (lf 2080595991) (lf 954862087518453788) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 134700912541728) (lf 16711688377) (lf 16711688377)) (node (lf 14161600663) (lf 792726996127137812) (lf 14161600663) (lf 14161600663)) (lf 3277079)))) (node (node (node (node (lf 548871) (lf 3326247) (lf 548871) (lf 548871)) (node (lf 2214830105) (lf 9150666010240467468316) (lf 2214830105) (lf 2214830105)) (node (lf 35738356244535) (lf 1103490771497566246) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 111056580591636) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 614411) (lf 116558434197528) (lf 614411) (lf 614411)) (node (lf 12282355879) (lf 9150639001836842729524) (lf 12282355879) (lf 12282355879)) (node (lf 55530505150469) (lf 765686706262409224) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143526567) (lf 828753601236353050) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 918839882200645643) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 9150611991234194735176) (lf 3288719403) (lf 3288719403)) (node (lf 936859236700815496) (lf 909801897425715208) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194343) (lf 891802892078989348) (lf 16175194343) (lf 16175194343))) (node (node (lf 101165808427158) (lf 8855211858086892765208) (lf 101165808427158) (lf 101165808427158)) (node (lf 3557179412) (lf 134700240912404) (lf 3557179412) (lf 3557179412)) (node (lf 16040714439) (lf 1071957875780075532) (lf 16040714439) (lf 16040714439)) (node (lf 17181687998) (lf 7453376422963449479230) (lf 17181687998) (lf 17181687998)))) (node (node (node (lf 1204363) (lf 3277119) (lf 1204363) (lf 1204363)) (node (lf 864779649745649808) (lf 8855301941074556616748) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575599) (lf 1103496269726875696) (lf 12953575599) (lf 12953575599)) (node (lf 1827023) (lf 6272631657866327261206) (lf 1827023) (lf 1827023))) (node (node (lf 112710479126669) (lf 1035913683047514123) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351817) (lf 1053958873251921974) (lf 1351817) (lf 1351817)) (node (lf 125908377247941) (lf 675614716802023432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974473) (lf 8781442897289941483546) (lf 1974473) (lf 1974473))) (node (node (lf 1812127763) (lf 1026932871938015243) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 1117012568583372890) (lf 16040452267) (lf 16040452267)) (node (lf 129206509461699) (lf 909804095509004300) (lf 129206509461699) (lf 129206509461699)) (node (lf 7583957040) (lf 999900283486847014) (lf 7583957040) (lf 7583957040))) (node (node (lf 102814874558611) (lf 8412580072309605793816) (lf 102814874558611) (lf 102814874558611)) (node (lf 531458844581576726) (lf 1103472078725873686) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 132505178595529) (lf 882787994900283412) (lf 132505178595529) (lf 132505178595529)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 8855473077860397006892) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389105) (lf 1103512763341062206) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 7231916392896497319958) (lf 15504023779) (lf 15504023779))) (node (node (lf 385035) (lf 918833289358835764) (lf 385035) (lf 385035)) (node (lf 129204361732267) (lf 9150611983537613340730) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217785703672605851654) (lf 7674566185375712411656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458690250) (lf 828753601639006240) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10182836931262867980292) (lf 136353670029432) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 1103458883646619656) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 6125012663782550487052) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 909820589123387434) (lf 811059) (lf 811059))) (node (node (lf 17594132414476) (lf 1117009266021957656) (lf 17594132414476) (lf 17594132414476)) (node (lf 101717107974297) (lf 134700509888538) (lf 101717107974297) (lf 101717107974297)) (node (lf 14295916691) (lf 765699900402040852) (lf 14295916691) (lf 14295916691)) (lf 3244303))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 954873084245508148) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 134705073340504) (lf 5033746499) (lf 5033746499)) (node (lf 15906676901) (lf 909809594007109654) (lf 15906676901) (lf 15906676901))) (node (node (lf 1695879) (lf 116560446799879) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 9150639008433912496192) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535120453641) (lf 8781442887394336833544) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7674755349754201849888) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 1117019160485757030) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 1103512759717183496) (lf 3959857203) (lf 3959857203)) (node (lf 6376005711) (lf 7453232280287582666764) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 104465953390654) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596055) (lf 9150422815860589019164) (lf 6375596055) (lf 6375596055)) (node (lf 1531963) (lf 1103475378200330276) (lf 1531963) (lf 1531963)) (node (lf 14094483606) (lf 1071950177184858132) (lf 14094483606) (lf 14094483606)) (lf 3244315)))) (node (node (node (node (lf 286739) (lf 3260715) (lf 286739) (lf 286739)) (node (lf 4362346513) (lf 8043591158634331406380) (lf 4362346513) (lf 4362346513)) (node (lf 34638576148527) (lf 1103503965637296166) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060489244874) (lf 6051225692985136201750) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1663115) (lf 1026904287253135384) (lf 1663115) (lf 1663115)) (node (lf 11879637157) (lf 8855301946572114755638) (lf 11879637157) (lf 11879637157)) (node (lf 11953940561512800755716) (lf 936823494652624904) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15504023753) (lf 747682206444732442) (lf 15504023753) (lf 15504023753))) (node (node (lf 10805715081) (lf 1026926274868150283) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 1035944476218802252) (lf 3154468903) (lf 3154468903)) (node (lf 58829979639883) (lf 8781587002582412951560) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994831) (lf 828755801064947750) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 7527082313574408159256) (lf 1269787) (lf 1269787)) (node (lf 1098979476296319140) (lf 134701583253524) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5436465229) (lf 891789697939456012) (lf 5436465229) (lf 5436465229)) (node (lf 2105585) (lf 7674737355146901635140) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 8043681230626878980140) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 134703329247300) (lf 12819325111) (lf 12819325111)) (node (lf 6376005665) (lf 738672808166719510) (lf 6376005665) (lf 6376005665))) (node (node (lf 112711552835717) (lf 900814488306286599) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515657) (lf 8486529194683838267446) (lf 1515657) (lf 1515657)) (node (lf 8412670172896167502018) (lf 6125012661583527231496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 936849887898239002) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 1053954472319729740) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1117018066141511780) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 1071933684510261260) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 141303419363537) (lf 882796792335859750) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 120409073868947) (lf 954873082366459928) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 134700241453078) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080978823360118984) (lf 738675003700232212) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3227913))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404707) (lf 8486322028001467220020) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115288670369) (lf 134703328460868) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 792716003695263766) (lf 15772475619) (lf 15772475619))) (node (node (lf 647215) (lf 116560313278516) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 954873085050814528) (lf 102816082649251) (lf 102816082649251)) (node (lf 113812943986883) (lf 738665111585325064) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071985919098699946) (lf 7453250305681208459296) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84022336846697872777953286) (lf 1035947767908483083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 1103469878763061256) (lf 11879686289) (lf 11879686289)) (node (lf 130305886871693) (lf 7010456379322219577356) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 7453340386469849055280) (lf 2007251) (lf 2007251))) (node (node (lf 87971467575436) (lf 8855473066865280729112) (lf 87971467575436) (lf 87971467575436)) (node (lf 16711622839) (lf 1103475377931894816) (lf 16711622839) (lf 16711622839)) (node (lf 14698569923) (lf 909815090625380372) (lf 14698569923) (lf 14698569923)) (lf 3178773))) (node (node (node (lf 9740205138888510980100) (lf 85771235328007) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 9150485879449511854132) (lf 15369412773) (lf 15369412773)) (node (lf 15235326147) (lf 5682227753418909384712) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 6272613645666841002010) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7600842271574581133446) (lf 981884783653765174) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 8486421118188385828936) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 936849886690279432) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856897103) (lf 936836689329520672) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 18143619768329) (lf 1117024658043895920) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 1103472078054785036) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 828755799320117260) (lf 7449731147) (lf 7449731147)) (node (lf 8121139288) (lf 107764488273988) (lf 8121139288) (lf 8121139288))) (node (node (lf 12819112095) (lf 9150485866255372320796) (lf 12819112095) (lf 12819112095)) (node (lf 34088820293674) (lf 1103489671851704356) (lf 34088820293674) (lf 34088820293674)) (node (lf 5973286937) (lf 1071953475719790612) (lf 5973286937) (lf 5973286937)) (lf 3211553)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 9150395803058917769260) (lf 106113677910169) (lf 106113677910169)) (node (lf 11732417495893667069982) (lf 1103486373719425066) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 7453178242589612261398) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 42334217805837) (lf 1116976279532273688) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450151) (lf 8486403093894271664182) (lf 1450151) (lf 1450151)) (node (lf 117111747289283) (lf 5903633718300100444168) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711999689) (lf 7453250302382673575962) (lf 16711999689) (lf 16711999689))) (node (node (lf 14027071633) (lf 116561654906887) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 8486529206778466173004) (lf 7449468967) (lf 7449468967)) (node (lf 99740291233317385855918090) (lf 738667307118788620) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911055) (lf 7453277330577507614758) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738740763) (lf 8486313005409049673752) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 134703328296980) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 8781559983183671934988) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952513) (lf 8781587038866296668234) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 8855355984270085161004) (lf 11208532131) (lf 11208532131)) (node (lf 12819292319) (lf 16443179096) (lf 12819292319) (lf 12819292319)) (node (lf 6308888608) (lf 7674593214670058078230) (lf 6308888608) (lf 6308888608))) (node (node (lf 7527046280383705464964) (lf 1026915279751708683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 8855491097756464660534) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412670172895966150788) (lf 7231817306008113594376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830449360938) (lf 891797394520850458) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 15944596496403) (lf 1117004867103031372) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695672337) (lf 1117024663211278448) (lf 62125695672337) (lf 62125695672337)) (node (lf 1679437) (lf 6493929530858903093260) (lf 1679437) (lf 1679437)) (node (lf 17248952529) (lf 828759099868315690) (lf 17248952529) (lf 17248952529))) (node (node (lf 8043618171440365453450) (lf 954875281389748248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015642742935) (lf 1103472078994309146) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080978823360086160) (lf 101165404733460) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3178765))) (node (node (node (lf 882795696314450053) (lf 3277151) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 10773132750418740527108) (lf 8486340042399976734772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231119024) (lf 1103496271203270726) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772442787) (lf 101165136805910) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302673) (lf 1053941275965161483) (lf 1302673) (lf 1302673)) (node (lf 8633913991695816810634) (lf 1026937276158738496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15503777987) (lf 7453232278088559411208) (lf 15503777987) (lf 15503777987)) (node (lf 15906726061) (lf 8781442900588476366880) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256632915856606773254) (lf 1035953265466703883) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030833297) (lf 134702523547656) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062963875027697860) (lf 8781343810401557757964) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1728691) (lf 7674755358550294872112) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 6641602571436743295004) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 1103489671583268896) (lf 136902151184565) (lf 136902151184565)) (node (lf 134154714497220) (lf 909817289648668692) (lf 134154714497220) (lf 134154714497220)) (lf 3326229))) (node (node (node (lf 10268844169) (lf 702645114081869848) (lf 10268844169) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 9150503893848021368884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 7231754255613330292744) (lf 14161633475) (lf 14161633475)) (node (lf 531485236082262054) (lf 7453205266386399789082) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 3288473613) (lf 1116992772475125814) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 1026937276695609416) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 7305793433487435923464) (lf 110514274869385) (lf 110514274869385)) (node (lf 110620845065368920025317422) (lf 7453250307880231714852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48930482233365) (lf 9150287705672744402968) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550856883) (lf 134702523580428) (lf 12550856883) (lf 12550856883)) (node (lf 14027448523) (lf 7453277316283856453644) (lf 14027448523) (lf 14027448523)) (node (lf 2105581) (lf 936859785516154954) (lf 2105581) (lf 2105581))) (node (node (lf 14966579355) (lf 1035944472997576732) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276699) (lf 134701180977188) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 12348751892) (lf 1794139) (lf 1794139)) (lf 3195173))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 9150611967044938924060) (lf 35736342749213) (lf 35736342749213)) (node (lf 104466155389082) (lf 134702523793446) (lf 104466155389082) (lf 104466155389082)) (node (lf 51683154083866) (lf 909835981346619412) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 106507) (lf 837753102903230488) (lf 106507) (lf 106507)) (node (lf 10847144912193109417990) (lf 1080980470881976372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55530505150531) (lf 675614712372822024) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 8781388854094412939290) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288604689) (lf 1053944576715079738) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 8486484168583169130568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455598217) (lf 7674737322161552801800) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194347) (lf 7453367401470543560740) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715094462601) (lf 8412490000317058220056) (lf 101715094462601) (lf 101715094462601)) (node (lf 6863008549520194945170) (lf 134699570364428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972619) (lf 909828289194442764) (lf 14966972619) (lf 14966972619)) (node (lf 16040845503) (lf 999913478834339920) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1204359) (lf 3162431) (lf 1204359) (lf 1204359)) (node (lf 7084274890716363292816) (lf 9150422824656682041388) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575611) (lf 1103489672657010736) (lf 12953575611) (lf 12953575611)) (node (lf 1827035) (lf 828750302432985110) (lf 1827035) (lf 1827035))) (node (node (lf 81000834017453136196747268) (lf 116558702632988) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450149) (lf 981901279213862966) (lf 1450149) (lf 1450149)) (node (lf 125908377215173) (lf 828744803935240200) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040037) (lf 7453277323980437848090) (lf 2040037) (lf 2040037))) (node (node (lf 1812111379) (lf 1035937874518523976) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 1026940576035799130) (lf 16040468655) (lf 16040468655)) (node (lf 120410282221763) (lf 855760899175251980) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584202832) (lf 909828290939273254) (lf 7584202832) (lf 7584202832))) (node (node (lf 85232590957989897410068490) (lf 9150404799263056248856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 65424633159703) (lf 134705073340436) (lf 65424633159703) (lf 65424633159703)) (node (lf 101553901283135817486237712) (lf 765694402843820052) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 1080980470345105452) (lf 12013854883) (lf 12013854883)) (node (lf 4362584096) (lf 1103492972131467326) (lf 4362584096) (lf 4362584096)) (node (lf 6778806339) (lf 7453250300183650320406) (lf 6778806339) (lf 6778806339))) (node (node (lf 385041) (lf 1116987274916986924) (lf 385041) (lf 385041)) (node (lf 90068884532267570048622602) (lf 9150485882748046737466) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 56630151028807) (lf 6493974564656153624584) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 8781587012478017601562) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 83417800140907063963435012) (lf 126458065109003) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 9150639028225121796196) (lf 11879702701) (lf 11879702701)) (node (lf 43985633099844) (lf 8781325796003048243212) (lf 43985633099844) (lf 43985633099844)) (node (lf 974931) (lf 101166478983210) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 1035944472729141272) (lf 15944730714125) (lf 15944730714125)) (node (lf 855784546461073558) (lf 1103490770692259866) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1745107) (lf 84668301131796) (lf 1745107) (lf 1745107)) (lf 3326221))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 8633941016587685855284) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 134704133767248) (lf 4765294659) (lf 4765294659)) (node (lf 55531914428452) (lf 7453376400973216923670) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695883) (lf 900819990092513334) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 8855464081656258527296) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964805) (lf 8781415865796572561416) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 7453376406470775062560) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159251) (lf 1117018061242564708) (lf 12282159251) (lf 12282159251)) (node (lf 8855301943827497320592) (lf 1103496267042521096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1695823) (lf 7453223273088327909388) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 8781587024572645507120) (lf 2007221) (lf 2007221))) (node (node (lf 4228112411) (lf 8486313007608072929308) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184537) (lf 1103503965234642976) (lf 136902151184537) (lf 136902151184537)) (node (lf 14966907031) (lf 909820588183601172) (lf 14966907031) (lf 14966907031)) (lf 3293463)))) (node (node (node (node (lf 155659) (lf 3162411) (lf 155659) (lf 155659)) (node (lf 4362346525) (lf 6715425585324827770924) (lf 4362346525) (lf 4362346525)) (node (lf 35738356244511) (lf 1103492970520854566) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066907) (lf 999910174259494932) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1155211) (lf 116558434230296) (lf 1155211) (lf 1155211)) (node (lf 15503581351) (lf 9150666023434607001652) (lf 15503581351) (lf 15503581351)) (node (lf 11953832472922519257092) (lf 792708304429285384) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 7231871359099246788634) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 116561118552128) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 8634112164368642523208) (lf 3288719399) (lf 3288719399)) (node (lf 1663051) (lf 8191264170624869285896) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 7674755351953225105444) (lf 16175194319) (lf 16175194319))) (node (node (lf 101165338640520) (lf 9150359763266782461976) (lf 101165338640520) (lf 101165338640520)) (node (lf 29140413874196) (lf 134700912082964) (lf 29140413874196) (lf 29140413874196)) (node (lf 16040845519) (lf 7453340366678639755276) (lf 16040845519) (lf 16040845519)) (node (lf 140753462083774) (lf 891817185730150462) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1335435) (lf 3309887) (lf 1335435) (lf 1335435)) (node (lf 864779649745617040) (lf 9150449846254446313516) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575583) (lf 134701986283568) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 6493992586751244533782) (lf 1826975) (lf 1826975))) (node (node (lf 112711552868493) (lf 1053928084040663068) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589961) (lf 1080980471016194102) (lf 12416589961) (lf 12416589961)) (node (lf 117111747289221) (lf 8781325793804024987656) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040009) (lf 855785094605422618) (lf 2040009) (lf 2040009))) (node (node (lf 5570256915) (lf 1026932874555457612) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 1035953272848695396) (lf 12819226791) (lf 12819226791)) (node (lf 129207314800843) (lf 936825693675880460) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 1071957877524906022) (lf 16175194349) (lf 16175194349))) (node (node (lf 120407060603027) (lf 8855301930079440338968) (lf 120407060603027) (lf 120407060603027)) (node (lf 531458844581478422) (lf 134702523662358) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 114912724066449) (lf 909809593067159572) (lf 114912724066449) (lf 114912724066449)) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 9150666019036560490540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389089) (lf 1103490773510832196) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 7305703369191469744150) (lf 15772459235) (lf 15772459235))) (node (node (lf 385031) (lf 116560312565767) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 9150620990736868098106) (lf 102815948431523) (lf 102815948431523)) (node (lf 12027736542807803314182) (lf 720650713075810312) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071986469458690218) (lf 7453232291282698944544) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1237015) (lf 136353669906443) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 134699301371912) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323595) (lf 6272586616372495335436) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 936842186887659562) (lf 679987) (lf 679987))) (node (node (lf 88521223397517) (lf 8634058094784834912280) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 1103512760925143066) (lf 12953526455) (lf 12953526455)) (node (lf 1794259) (lf 792721498568917012) (lf 1794259) (lf 1794259)) (lf 3260687))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 8043681235024925491252) (lf 11611185285) (lf 11611185285)) (node (lf 13356277955) (lf 134706147213400) (lf 13356277955) (lf 13356277955)) (node (lf 15369543845) (lf 8191264178321450680342) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433759) (lf 116560447463478) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 9150666030031676768320) (lf 26391299309580) (lf 26391299309580)) (node (lf 48933166964745) (lf 882806691161735176) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 909815091565248544) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143619768341) (lf 1080992560946429963) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 134699569807372) (lf 3557187603) (lf 3557187603)) (node (lf 7449747535) (lf 7674593209172499939340) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 891820490707484740) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 8855301932278463594524) (lf 6375858207) (lf 6375858207)) (node (lf 34638576115739) (lf 1103478676735262756) (lf 34638576115739) (lf 34638576115739)) (node (lf 14899789974) (lf 909823886718533652) (lf 14899789974) (lf 14899789974)) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 87045020344130017658339344) (lf 8412526040109193527340) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638576148511) (lf 1103512761730449446) (lf 34638576148511) (lf 34638576148511)) (node (lf 122060489244826) (lf 6125012669280108625942) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1155085) (lf 1035911486239457304) (lf 1155085) (lf 1155085)) (node (lf 12416508069) (lf 9150449851752004452406) (lf 12416508069) (lf 12416508069)) (node (lf 112713432342723) (lf 74772696432648) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892581) (lf 8781397861293667696666) (lf 1892581) (lf 1892581))) (node (node (lf 11879456905) (lf 1035933474257109003) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 1080980472492589132) (lf 4228243499) (lf 4228243499)) (node (lf 58829979607107) (lf 675616911396077580) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411994799) (lf 7453250308979743342630) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673631771) (lf 954862087250018328) (lf 32437673631771) (lf 32437673631771)) (node (lf 134152768102578) (lf 134701985955860) (lf 134152768102578) (lf 134152768102578)) (node (lf 62127843434569) (lf 8781541968785162420236) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105537) (lf 891820484265033796) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 8412616112101741101100) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 134703463465030) (lf 12819325103) (lf 12819325103)) (node (lf 5973352481) (lf 6494001593950499291158) (lf 5973352481) (lf 5973352481))) (node (node (lf 112711552966797) (lf 918828887084204043) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099600830600) (lf 8855464076158700388406) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7822338331541218279556) (lf 6272586614173472079880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320979018) (lf 101165405241370) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 12013756563) (lf 1080976068271767563) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 1080990368634110054) (lf 62126769446959) (lf 62126769446959)) (node (lf 8634058124478226456714) (lf 5682272791614206427148) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507191877809) (lf 891803991590617126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6862900449933387776138) (lf 8412616101106624823320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101717107859607) (lf 1103503964563554326) (lf 101717107859607) (lf 101717107859607)) (node (lf 941365585509941392) (lf 747682203089190932) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260681))) (node (node (node (lf 11074117765) (lf 3244369) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 8855256909476329340980) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197695665) (lf 1103503967650562116) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 8781442895090918227990) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 981883684142137396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 8412616123096857378880) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512067) (lf 8781388844198808289288) (lf 13490512067) (lf 13490512067)) (node (lf 16175177963) (lf 765699903489130528) (lf 16175177963) (lf 16175177963))) (node (node (lf 10256524826167014998022) (lf 1035947770391609434) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686381) (lf 1103472077786349576) (lf 16174686381) (lf 16174686381)) (node (lf 114912724033677) (lf 7453178237092054122508) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 7453367408067613327408) (lf 2007219) (lf 2007219))) (node (node (lf 10537353356) (lf 9150620972045170425880) (lf 10537353356) (lf 10537353356)) (node (lf 136901614297241) (lf 1103478676466827296) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698569875) (lf 87966836064276) (lf 14698569875) (lf 14698569875)) (lf 3195157))) (node (node (node (lf 9740205143286557491204) (lf 109960223064075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229502117) (lf 954875283268796468) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 6124949611188743929864) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 6493974574551758274586) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187857) (lf 1026920779659116598) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 8855355999663247949896) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852041) (lf 101164197281800) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856897071) (lf 828753601907441700) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48930482233367) (lf 1117024658312331376) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550840499) (lf 1103473177566429196) (lf 12550840499) (lf 12550840499)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (node (lf 991320) (lf 909835988728627270) (lf 991320) (lf 991320))) (node (node (lf 14966595743) (lf 954875281658183708) (lf 14966595743) (lf 14966595743)) (node (lf 34088820293658) (lf 1103490771363348516) (lf 34088820293658) (lf 34088820293658)) (node (lf 8120901657) (lf 107764488110100) (lf 8120901657) (lf 8120901657)) (lf 3244321)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 88521223381137) (lf 7379517379178834346028) (lf 88521223381137) (lf 88521223381137)) (node (lf 11732412989545260630046) (lf 134701583630378) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 7674539171474529533974) (lf 1826911) (lf 1826911))) (node (node (lf 80999653353768227677749252) (lf 1116976279800709144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515687) (lf 954875283403014198) (lf 1515687) (lf 1515687)) (node (lf 125907840311491) (lf 6051207670890045292552) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040039) (lf 7674611231267590848538) (lf 2040039) (lf 2040039))) (node (node (lf 14027202705) (lf 116561655423048) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 9150611993433217990732) (lf 7449600047) (lf 7449600047)) (node (lf 99740291233317385788735498) (lf 747674506507747340) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 7674638259462424887334) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738707987) (lf 8855247886883911794712) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 134703462531092) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965261) (lf 8781587004781436207116) (lf 7583965261) (lf 7583965261)) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 9150503889449974857772) (lf 11476967587) (lf 11476967587)) (node (lf 7084410014100092207262) (lf 134705074077790) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 5906235424) (lf 747680007421476886) (lf 5906235424) (lf 5906235424))) (node (node (lf 7527046286980976582794) (lf 1035922481624170540) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831894059) (lf 9150666024534118629430) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412670172896167501956) (lf 7453178234893030866952) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407546245323) (lf 7674755346455666966554) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 29138736029715) (lf 119860995645530) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446929) (lf 9150612001129799385178) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388921925) (lf 7231799293808627335180) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174948529) (lf 7453277332776530870314) (lf 16174948529) (lf 16174948529))) (node (node (lf 8043618172539877081226) (lf 8486421091800106762264) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855785096552530086) (lf 1103473178505953306) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1080978823225868432) (lf 855768595756695572) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3195149))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 10773348927599370608674) (lf 8855274923874838855732) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231119008) (lf 134703462678598) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8634112179769926238370) (lf 7453340372176197894166) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433745) (lf 1080962874132037643) (lf 1433745) (lf 1433745)) (node (lf 8633913990596238000266) (lf 1035944475413495872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 747672310840082440) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 909828290536620064) (lf 16175177957) (lf 16175177957))) (node (node (lf 100615582834835) (lf 1053967664244621323) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953460881) (lf 1103486371437723656) (lf 12953460881) (lf 12953460881)) (node (lf 936861435992506508) (lf 6272613637970259607564) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 134155586912434) (lf 909823887658270768) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 2214846487) (lf 954857689471877148) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 1103490771094913056) (lf 12416622745) (lf 12416622745)) (node (lf 16376307908) (lf 1071946878649925652) (lf 16376307908) (lf 16376307908)) (lf 3162391))) (node (node (node (lf 13490069641) (lf 774702707851493400) (lf 13490069641) (lf 13490069641)) (node (lf 1368103) (lf 981901279079645236) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 7453115184498247565320) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 6272631660065350516762) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435957261) (lf 918836583665713163) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 1035944475950366792) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 7453367386077380771848) (lf 14027399367) (lf 14027399367)) (node (lf 13503521126143666798638) (lf 7453277329477995986980) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 48929945329673) (lf 6641602569237720039448) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388643) (lf 1103486371706159116) (lf 12282388643) (lf 12282388643)) (node (lf 14027448519) (lf 7674638245168773726220) (lf 14027448519) (lf 14027448519)) (node (lf 2007277) (lf 111063023157322) (lf 2007277) (lf 2007277))) (node (node (lf 12819095703) (lf 1053958871507091484) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 1103503965503078436) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 909831583300042772) (lf 52232909905947) (lf 52232909905947)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p34580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20be42f882ea26f3c9c89ac3a31cb121464188850a2671ef4898c86f0fd144be04380fd05d6011c04f512d812207f488a512b80d607cc1db816aa25307cc07a512782c617b2892c4db0bd9426e84d82c89f73024c7dc4fc380aa3f0a891c6030ea144862c58690a23f41bc88ec063050941ae033906aa237042c2b680d68f9f1f3c06b511980c60e8c82c5117823e15fc07a5115823e444e2c080f4a0ef41dc0515111846a0a0a3edc8670fb5443e39285a6a21b110c10b510b81164232884c17100e1441e41e87b0a20b410c41f51038382089a880c46d21ad416682c80d6a1ff0c5481150fd907e212e438884aa1f7024c19080f48a6f025429b50f980be035c3e4886f0f6201d4003902686bb0d7407a4841823608a23e6c0d70f921f34437886d0f6221040398009099543d606b87c90f9a21bc43687b1108243d4265453b812a14ea87bc06b064603d2878c1e7011243c287ac00900e943ce1d19032a1e304b4877c3a3211943b6164801503414386870853aa1d700f405150e9874a1d4233ac6750ea1439e8488812a1c715a402f846d21c5439602f90e389da1332429c8530b4d438601580f4a1bf16c407a47d38fa6035a86ec81310da1f8c86c50db81ae1f2443787b100e9436602f817502ad435e35a851ea1ab1f2406b5027a04e0a12405c80b10be1f9c0ae50cf80be433a81ad0351025434e848881e8fbf1ec443787df02ad4346080807980be01e2867c04100e143360ba8101061e40ca865c05f209d419e2218344a067017c833885f10160a0c00a80072065419e02f87b90fce419a82cd059050d20b6433882ca193416c3f6503b8036035c81d87a2a18f217c40b50c383ce022486150c590da20da423c831108d430e20c81a1105e217c3f85077a0ee035a860c7cb01ad42fe1f8903d81ae40f40d05093a126085a85ec05f01f2027c03990bba1221f0285cc12d02a90b0e04582c2a16f219c40a50b5858a42ce04f90b1902e217c3e250af811e044417d9082a15b2a144e4814313fd407606b901d00e51f463e880d6a1570db41c650a985560c227f4c80f1fd20d0283fc23b20fe408a14ac295077d3e9e2fb8fa6a14f0db41fb50a58b0603d2851c10d1409428603481ff076a05aa84fc189089e0454113509d86da0e2a84dc0d72076204284cc86f101d425e10180f4a12b21b440350938fee424643687b4a113018c844508f82ea085a846c06101ae1f343d3c7a70fc60572845c81120c20d0a844c03f00e11efe43887bea03f407c1a150878f92203c06b819d05914216089908380ae02e2840c08b00c608ec836907f858a201483ec8711021416682c8806a0f7018c836507983ba071406b80a120ef1f2443787bca0ab03f41758342940b023c02880b893c327844f3825914091eb602881d68f43200c40587a10f5a1ec44229054a0eb1f3406b5055a0aa01d2839c0d7099a1f34838c86d108141be405885f108941b611d8284a0d7142c041506988da134a833c071000a0552832c09f0682418e3df906190e2207282fc09520bb15f407a5057a0ae035a82dc86d0fc5416643687cca0af1f3c7f0815490471eb4411505580121332829c86f0fbd40e60309038a0a30184020810102ea413e038904d81ae407680e87b0a097219c3f7504989f212e2817d02f1005411e0f28154a08b21bc401504390e21faa41ec86f1079410606b87cd0f4e2104265503f81ae40f63f5903b90e21f2a0ddc091037540e6096903781ae1f3481ac7a70fc6055a3f2c7e510ce2022819c15500e240c63ef902f90de1ec2816c8710fad409604990249fb702547ed502b8f5a202a814c6450d6d409e40580d70f5a1f42812c32b05b906fe04881bea04708ec14141bf826206fa810c341203f035c40d901d90de1f2280dc091037d40663ca870d0f15405e2f987708bb31d9425185d88ef31d943bc4249848e09243af50158b4618e2809c07d032140460b283c2a01f02b42b2500d8ed21dc2805c19b039540263b38375072d401e3b285c70bb540161078446a0071e6c3b083e50ef140062d887429fff1014203838305b5197e32f875e86a30d941a880f48cbf00cc01a865e9ffb093419682da9ff70cac16c4211867e08442254ff986520b6a7fbc5c5091e006c419886f0f3d16fe36d852b0ab916d62da80e10b7d3fd60108035096d3fce2028409012608fc19582da9fe3179c2f0813a9f9311dc7e44fef812a161423b853a9fdb1d9c1ec83949fd7200c7f4c86f1035209e43788269fcf1e5c3c04fe581c203c4114400180120014000856b09d6132c0ab8fe390863f8643387e49fbf1384340875e9fbb039c076803884870904121875e9fb7161c29d4fd9822a07cc0c182269faf163c07a4fd58eb217aa7e9c11503e6060c114423181b603a4116422b846203741154fd18ec21de27e7c5810b793f36077822c9f97046c1b34fc9812a16142994fc1812a11c47e04fc78afe01b427c846f09c13efe2bf8fbe9f8b019c2bf850109c13f0e03381190a0e020a7e0c54d0afa14ca7dfc5010b793ef63b587758bee1dd27ddc5130c093ee619682dc9f6f091416c4fb58a261aea7d9c6e90f013ec63ae83d305220f0a7d7c5130c153eb609c81b89f571dac3ba4fa98b96173401c4fa78eea1d241c54fa586761cb27d1c371081a0fd27d0c24506520a4a7cfc33b05d9) (ReplayFast.packedGroup 6 0x452e044812703860682874c06903e606140b5812322851f263f784c30f923a7478b8ce303ce43a476a84432296379a8a8c65b0071453e0c08f4ca29b155c2dc514b820605ec0e19093211143a687481851e8943a60f98f1721d2281289fc17f1e9943a60f9806902d6379c0e081231e9a05fc01f90858206422475dc7b3105321c43eb8148850b018c00d8283050a192c87447c98fde130c75d913f105232fc73e8dc308860784081823b00c6022c188808f02f642243d887b510de21b43e4880f0fee207c06b82c5042e419c17182e50b32070474190851d7d20a6034882922370c44045823b07e20b2440888710f96204c43688070f6a1e940f38063024e1fd40e18ccb020600fc06b906d003601d42b3867308ca131427184e11dcd20a6188808b04760fc4164881110e220a40f3911b1ba944fe1888cdd1d223b3c08181e707e2110c6f187eb82f6070c3f582169d77022c18887ef098644fc11d8ebb02da06148a4886d10260b241f88eb2a2931ed46798df9228f040c8444ebb847607cc188806902d600d40919143197e370c081803f1d76451c7594ebb8476018c04581ef1d86179c75d8ec109de01d43d8886f1006203c81184170591451e65f803f020608ec045831100d2451416282e505563a0a8a2c23b00c6022c409881110da21c43d287b5100e1f2c00d807520da035c26284e30ce6159c2708ebaa287043c3fa81c1045144fe3f784c319ba3a4489f9141830a3c9a89fc1f300d205ac89f8de29e7300fc081805f03e6022c2208f39044d44fe01f812307e2079c081805f0116281479cc1c103421fb443687b500e205fc79c4a05821e08a23f7c7ef140944f603481f3030605aa89cc089024606840e38dee940b0ad47a847ef89861fbc5028f32a1db1ba41814f33856a3d12502c311011608ec7998a0521da355c73e82e722070b144088871103a42ca876c23b0622440c6c38edf01fa0b9c0e290ec9df33be40e281c31a59440e11d910305ce0b941548d66a2070c4404583f105922044438881d2166359407e8ef921db022c1f882c9102e217c3e287f5000a027a859c31121653be66b281c71ba9281677c823b01160c441f882c9140a1fd409382b51bf13e063108f80940b04340e08a0505c60ad44088871103a0c4476f90b3820e110c1a05061858a204440b887110be20743e28341013e11048814f3380d2060c0f9816b024608ec1888fd303821fd477cc2b51d651fd604581e707e244fc0d047ef86223c5c74881e707e21fbc7678443020e0fc41888ef91e4d1fae04587f90fea219c43888150fd643b277cc08b05523be411b82e51fd20b2241bd06110211fbe045806903e6060c0b58033005a008409181331bc61fbc6b680fd05ce01140e3880ba1660b1a3f7c069030604540418fd309c604540458c0f038206843f687ef10da219c41b881505920b1c00c8007046e0b8c77c80bd055214f41cb827d0cc212942488f328987130c4058f8ca1733c141548f6a9f1b0ad47b5480b90163a9c78e8f3f1ca202240f383f1025a018c18d823b07463e32405c3110fc642e474e8e4703ce0e8c4058f44a2231ba42ae480b825a018c40580630552444477e50b9862242e470e83a30476022c0319023100e21b440982c505ca437674182a91d6542e611d808b06220fc4164881310da201c031831120460ad489b503583ce018c1d190b89f17018481a47e3856a3c9a261c4c31e623d5475c8cfb1cbe1f8c0bc8f928fc737fc3efc12d03ca1e9e08180630fbe4222261c4c30f4e3c7478b8cdd1d2238ec04583f103ce04b473791371f1606843f18ecf21ba022c18882c9046e44261558ef88fc7070402f8311021e420c409886d0fc644e2841c08b011e0b24163823705c6420c77c4f8b82060fc404583110fda1fbc43688670f6a2054164800700be44246f14e6f825a079c02f83f10622399e0ae87e7105e107a3d3c4c300c60c6c3d383a31c3a39446548e470112079c1f8823b0592204c408881710da21c442f87b5100e1f2c41487f1050a19cc7338e6f1f1638a488dc44308353e2e08181e7021e07dc7c5844120fe089c0b690891b5d41fe04481c10342049c6d74f8b8636106a733c10301ae446c2bb8e6b1cce3f1c730804300ea13d473647a786363e2c65f8ea71c3a040c0f5903302e2370a261c4c30f4e41fc78e8f1719ba3a4471d8d6d0622022c1f881e7025a0b9c163881310da1f8c02f913982ae05e479c507f874644e470e47a7898641fc261808903ce3e2c78e8f1719ba38ec6b6831107e2017c09682e70f4e0b1a7c5c1e70112018c18d8f8b1e7e39441f8823b025a3e3616487a78f4e204a7c5c31b00c602247c583f104760b24409886d100e408a7c5c31b03ce44f47234597a0b620aa261cf311eaa3ae47a48cfb1cbe363c031830f011208ec08181e5025a00f417382c52102204c40888170ce621b4438885f0f4a1ed43e5881d0f8a006c03a80d70686028c24284c30b2e3e2c7c68fc71f2141fe7488ea71aae3a74031831b010e0b9c83f513fa16e0b2289ecce3020640cc0bc8f4ca2771b7418250b7a16e1fba89cc1e70112018c18d83a31ca232a47238d4302060fc411d803d05ce0b244098811102e21b4438885f0f6a1f2c40e87c500e201d406b83430682027c051820b09c6159c39185970a7a38a4735811d0b71)) (q (ReplayFast.packedGroup 6 0x439c03a509381fa0b9c102808b046e11d622387d688e711d4239875ea113015c17f855b017938ee71d8f26a10f1c942b785a6a0ef1e4c7e84e3b8fc6337408180d71bc6420c0c290771c75420e2279081821e41e60fa822ea0ef00fc09381e502e241b603890698f62414c0ab4f33873a3cca7c6c1c71f19419e187905981fa011c17590589eab04742db47eba0b60572142c8091fc2057206bc7eb01ae0e741428f549e6305d44e742859e621fac06b9067050a338a77ec2ab1df90a161ce82851bce0c3c141902b0f7244fc8a38de6a0cf1fac79880d7073a419c67d8eb920561ee46ff87ef228d419e1ce823b061e3ae4402902b20fa1ee416483f1197e370c8a38ec182fe3b027c6c1270fe93cc63f580d7073a3cc47aacf551d4e3cfc18b83f104763cce1648813212a0a0a798cf311e653ce683784cc9e631fac18780d7073a08ec75c880520fa0b2416282e51f1a0fc486e47eb9d223cc478b8f1d07e20c5c0f387eb22a939be096815c8fd73a447988f17062e0fc478e80d7073a1f8c66e81031cde3b3c22187eb1bc539be7488e6f1c7645046f18e9107e2079c7378e3b03e63ce40878317044e420c2208815105a106279cce91024e043c7378e3b03ce0c5c1f881c11e72430a733c1ef1ccd1fae0ee87eaa0cb07a481c47d7861a1f5a82cc08720c941460439076a04f018c813504780c64162811c0fb20f13fde2e18ff69fbf01b47ef47a180ca1e827fec1df20a11fd618b87f49ff70c448334ff9811a435a7f4c08d22013f3e2bd86229f7f0c6c8784fb78ae641a27d6c08721793e8603691169f27077c86c487183be4332437c56b21c921b604390ea90d70c54840407580be01d2038c05f00e101de02f807680e7017c03941a181120682141c0630505028e04380a2814f021c05342c581160b120d1c0890345069e04481a6899f019426744cd80ca133204fc087013d146e046851a8997019426544d380ca134a268c06509a1069604481a48513018c144428780c60a1a0aec06102b9055e030815682b301840ac415b80c2056a0aac06102a9146604685188a3b023428e40a1810e0282052c087014921a62cf85468593022c164451f811a147a163c08b058d219e0c2912a8f4b21b43d247ff90da1ffa3ecc86d0fb1218e43790d48f3f21bc3cf486190de218a424c86f109120c6418886a90bf20c443048599062216241dc8311075217642f88689003217c400485b90ce217241ac86710b51fe643387f88f4721c43d147fd90e220d23d7c8710ff9006e3d7801a8f571eac00d47a98f52006a3d2c7a500351e8e3d1801a8f3f1e7c00d44c98202017c2644f4987e2079c18b84189d73018c87f49cf825a0184823481d83ba452a40bc1f5213d20460498ffc901f024c7fc480b81263fea403c1191f7d200e08e8fce8a67025429940c1811e030205ec08f01790e663b383988a6b025429a4539812a14e2149c06b05250b8604982e085b3024c16c42db81260b6a16ec09305b91fc60498fb685bf024c16f45db8eca176a270c06d09c105ae034816a8107019c04140bb811e02ea05cc08f017102fe04780be8ce31d8c33845df8eca177a2eec7650bb90e5e3b3839687371d9c1cd43958ece0e523f4c0911f5906e604881b8836f02440db41bd812206f23e5c06b1f41130e19990a481af130c06b8f311eaa1f2c7718eb91e923e3467d87c91bfd1f5e7f482c48f93041c0ee823b01120c3c031812702f6070c01f90890f6221bc3cf87e91006006c3e4914a8f973d2411d8eb901123d541878dff0f96363c07e82e7008a071c85a47cb8f9606147b547cb9bfe3ae47c68cfb007e3d54081812703e63d2411d8089061e018c623806902d600cc0108135026628140e0861b0f96034c7c9875f02fe42243d887b310de21c440790870fae0b144e7814705c60b94327838904fa3c123e5c7cb0fdf05fc7c947cb807e040c093823b01120c3c03190890f6221bc3cf87e91006006c0d087c9834641b4811864b0b860fcc3dac76d0ea10fbe372878081af130c3f787c901ae3a9c78e8f3f1afa02240f3831b07e208ec164881710be1fc489c8f5122a604f603481f3030a05aa06bc31101ae04f47488d571d3a39f404382e70476440a09ec1e7027a018c1f78ce31aee3b54081803d088607148a784c9a12601c21f7c089062201a41f8823b22360b244088871103a375469682e7216504f604483111e2e33747678d6d07e2040c0e2803d05ce202a06bc0d71d3a35dc78b8ce31bce04f4142c2351dfa0aac7a2413da27e071c081806303ce022401f8127062242243d8886f0f3e1fa4401801b0342068c2e183ef0509035e0f9831100d2022c06b8dc31d2232fc6ab803f00c608ec08182e7058a204c408881710da21c442f87b5100e20743e2914720460d0404f816d027a104c0b580352289035e04581f3062201a40f383f122aa08ec164881310da035c0b5816d030a452206bc31101160fc411d82c9102221c43e5881310da201c3da87a500c6079c01a81230fea455c08180d720da159c3399159038e00fc00d80750992138c2708d92a2b319cc2b38d2d007a006c03a84c909c6138470351579926071c63f5155811635b46f182e7024e071c16390b703411f2626187c91d4e3c7479f808903ce0fc418d823b0592205c42f87f11ea243a48a9ced91bde) (ReplayFast.packedGroup 6 0xc3420590f09bbb1cd40878ddd0fbd38368b187b09bc711bc25b47df88ea39f239ace0d1ec60ad406b840b1bc645047068de31ec61cd43ef4e0789ee01e239ac16d0e69378e0b68f6304760c3415a8475197e39f48aa81851d06370c70e8e0700ae00fc8a3812505c61ec43d980b9213240b40e08de29c1b3d8c15a80d708163e0c7069141997e370c11d830d21e305ec8a387b1208a426414182c921ab0dc41fb4e0d9f0637767b187df0e6a05ec0c08e0c8e6b0aac8aa8735038637727c1c0d708ea44ac73e4f638fc63a427b0c56d1ec6080c7b04f638ace15bc07a83331ec5214e43188529f0311d43f180d721e2041c0ee823b00c60c34045886b058a446c40a907d209643046fc86f50386049c7c181a30f0e3e023efc4750fbe1f8a864c7850f0118863108ecf82ae43240d14d0583ba204c40a907d20b6412c86081a30c42343c3c38d110af2055c68285e7195134361ce83b521fe32a23efc7df056a324c0be8d0c9b330524502c7db0f511f7e15a8c930386049c76782ab19a111d63f1823b0116035c2058475020628148a08a0508ea1f8c06b87df01be04746cc823b061a459c6c382e721aa4264162516783ea08ec186844f22c643546cdcd2d02fe366a86ac7b10f7a040c173803d10da027c88d8075038e16747054d99820608ec1868d9921a94596038803d1b0d36660fa8103061a113c8b187b100e201e401e8d9909ee366a8b1c23b208a426414182c9073a452e1f6843ea1ab361c173803d21a91f7e50284750fc6458c0b6914b02da061470382e71a5a1f7c6a14e0784760c3443582c50ce6204c8488e06a2c71f8c11d847501ae07d48308a0522c6361a830c103061a022c173803d20c1458e0fa844f03ae089a8a5c23b061a361c6fc82e7228e439c1624a05940a11d48a58dd502fe3bba8a5ca0508ea452c76f5161a0d201e28a5d15505563b2a85bc1a1216e0b22502c4750fc6035c502914b22bf37e40bf8f7ea2b345648aec17102fe39b28add09100e945666d781791c19420e2c68e3b88de1382502ca051c76420c02b9155021e4562843c10309ee421a8acc23b061a37e40939147007e1ec43d99099205a0b1416482e3017207043eb4e3ba106015c087810304760c340c29159100a40ac83e87b9058a451c03c8e3b05c6383427b80bd0aae382a8acd155021e08ec186907b0ce6381c3d887b3213240b416282c905c602e40e09159024e00fc3eb5159a0a644e46d74e078206451c03c8e3b1c1a13dc2778e0b1f8e381a841d1551e0245540c28ddd0fbe38c2502c1f52106281271dc103228e01c40218e00940b455411d830d140a37e40e08e3aa2ab040c18682e521ad44ae0fa912aa1031d9c3b083ea8e6b08ec186873505ca377471dc127228e00fc3d887b3213240b46f1c2c90faf42740a34735820608ec18690d7058a37744099091228d11d63f180d70e6a11d407e8c7f056a361a23ac23b0116102c3eb847518fd1cd6840873501ae378c71d8cf32297043c0fa816d2257113c1175117887e0ccc3c44e3b821e05b40288083021644aa6f1c0d70e6a102c6f18e3b19a20aac6794e3b888e38ea6f1c7e3055a043c0b6805101060ad428185091bc60b947804de38476018c186808b058a204c6fc8f011eee3dc4093804b222d1cd606b8de301fa1cd46b2914b18fd454e23384cca29703f46c381f501ee113c0c4822e8e6b378c840810b01ee1f8c06b873516ca342c8a5805722a60b8c19c80bd0ab2155c3c084530bbe2b843c186d0a2a7035c3f18735018a03dc11d830d058a204c82d8cf303ea113c649812722a608ba8a5c23b19260c3466882e5058a204c82d80c5024e33cc8a59153830a055c654514b889e07d407b822ea28b0fb4079843e8e6b014408580f701ae451417182e506720cf405e8735055243c239acbf91e1e15642ab87810bbe114c5718ae10e6a1b428a2d1450fc545262ac80bca28b08ec18682c51026416c0629145030606246fc8e59024e055a8a2c051021603dc041912b856a142c7be4de38fc6035c6f1912aa283359423ac2e708e944ae11d830d0fae31fc17382c5218e1f14895513983ca04b40ab512b98fe455c8958c928faf102c3eb82a91b0e0b9c11d808b08e91f5e205823b088e022c71d87d705ce359a895c045013d378e6f19081a102332a88dc30d21160b1288bc4670f493b3e11d830d05ca3b3c1625081856a3b7a6f1c7e301ae378c8408cf2a20311bc27d84baa103324c0938b65021e018c186808b0816113c88082e305ca334402b80bd2102061465481e5222e342c2ac85570f02177c3c186d1088e2b8288bd037221315b42b78d0f0f0e3442881c6db0f014406227812704760c34162881320b642040c28ca903ca055a767c8130fb23b3a6f1d1011bc543c617290f0a2030b9415a90f0a1ff3ae43f289ce9bc7035c6f187e2a1e30ab47804ecf809605226f1c23b01161f5c6b6c40b088d33761f68441087d1f8e6b68ecf0fc6378c66e50eba12201c2866c1dd038600fc2644de3a19a378a872c1130aae02f286ec46f097543660ba812d00e21ec48298f92a1af08dc02090d5858a439c03850cd820e070c0bd8127007e3aec03850c38c42181285ec047046e42d604f90b105893e2e7c582c4a127416c0ab4e3b81160b9411b87d69adb035c71d8f27081635b48499108a13f))) (q (q (ReplayFast.packedGroup 6 0x1b6c3694ec5862a08ec86783f38f62411484c8eb920f60b243b683f30759397e18a823b0116018c093803f038601c43d891310f3e068c2e190bc9bbb0c5411d808b00c60fc485a82c90382204c83e90af2122425486090cf00e201e483d85670086138c26386731e0e38ec7854d11824e343e0e381489a1b3e346fc41a5862a08ec6868e5f07e242d416481c11026424486780711c6200f40d24d0d862a459c81983a31ed604b476a859585463c120d2d0af1a8504be7c080d7025e16540d24d058e321e22665c57b0ada3b1439b8ebe8b2b0c5411d859501ba045c088811b023e31fc6658d0b038a07746828ca919e63be464983ed024e42da682c1dd064a0c5411d808b00c604b485b83ed1a0a10fc1ce89cf1fc244243e74d05889a33ca668c44d087d165618a823b056616546548cf303fe113477c8c9307da0b2440a904b103a3774665459599e60c546828c7f0b2a332c0e28ce3054633422cad1570b293416226812d03ca0c9418a823b0116018c7ec8ccb1f1642dc1f68d05058a0b8c1b38d0d087e080c68790650af615b468887371a153e2e2268fd9025a079418a823b22d60b8c7c54fd98b2a070478ec1f504593be60ff8325089a0ed421f4e298dae33ee38386d08e8307740f28e288b2b07d42288325062a08ec0f2812d216e0fb421f839d21fd04be7c083150476022c03180d7025e045c088811b023e32fc67d8ccb18fe45b468583f1038a42dc164906d000a41f43de90c10b2a0282097c0d7025e069665f82af1d6504be7c083150476022c03180d70e823c748b68ef91fb233ec1f887f5059204bc40a907d2096430486181a49fb30c5467182a5055e3c0277cc0971df13c7611d8fd91e3a33ec7c68c929e3b0c5467190b9062a08ec1f887f50592048c4099095226e3c7489e4fd9812e07040e3915722e20c5411d83f10592204c84a91371fb211546fc5137855e44dc75c47418e823e0411d916919f61fd40938c92a2d3035c15787411f023dac11d87f5024e37e23a0c0d70e820acc8b45171855e3daa8b7c35321451d063a081c11f020c5411d808b00c645bc67d8c7f07e2079c04782c9102641f482d90c1206a159c654912980d244a28b7cf81062a08ec045806301ae019c8b78d8f07e2079c164881320fa416c86090350ace350c0f9818301ea101c443516f862a08ec85182e3058a204c82d83531fb20abc7b590351cb1459e0f381e51cbd1d060e080d70e8245a477c81c122cd45b60f381dd1dc545ae0e090a322d3332c0e18c928e83035c07787410459459e1a390a28e830d2422a8d87214633ca39dc7410e761e028a7c0f9007a01c28a2c31920e945062fe81a6a27f1e5c3c550cd840610fa85ec05f2186218a85ad06d0f6201c400280070fe941b61f88317226242647c18015059141a622883250222015c17d80bd06ce41863708fd78f2a1e027c1c3f103ce06827c0cf271ebb0ac406b4f5b884a03d27abc325040644527a8c2031af93cfe2e385d888eb119c26540d781ae11d47a844c383fe01a42614f1d873a3ae223ac0d708ea3d1277fc47309753bf601e81c5099139f61dc875e9afb0ccc7eb47c98c9e1b4a3d3c7d90f811cd628385b688eb035c75984750f4e035c39a87c919e530ae0c08f7e8f931f246fc47359f02035e39a80d718563c72674d1310345338e17490bc98573cfc7538d7d056a33a46f78c2b02fe3d7a615c1c7024e00f407c823b062a01c43d887b3213240b416282c905d21f5a06bc73501ae1e9c1878c2b19c63a746ab823b1b86379e08381c9008a39f2671cce31dfa35dc8a7803d038a041c20580710f621ecc898902d1bce049c7c14efd861e08ec77f803d1df93bfe3e48d2c99c73bfc15a8ce29e2f15140504eff9dfe0ad463f804519253bfe11d830f1dfa0ad463f4efd820e071473ec2e7216930ae3d3830f0e6a035c6158e9d1aae39f411d82e701fa07d41628813218e42443e28efd197e00f4038807510da446c0b6859d20c2047475f4efd8552205c74181c1217930ae39a84751aee0ad46718c2b227e379a615c2b519c600f407e80710f661efc6f381c7013e0bac77e47e3a0a644e23d3ce910fc63c5a39ac0d7056a1cd478e8ea71e7e33a46158ed91dfe1e9c7ae8eff0202077404483150476102c7ab80710f62411484c8eb920f60b241b8876d075a04b48364f5782260c5411d80630076010c7ab8557017a0b8c162886b102641f4339909121823f1c03c84c71eb53bfe0bd8dee8f4f04040ee808f1dfe39440ff8def007e04040ee8089062a433403884410f621e9c06f91629dff04b4836804105563bfa615cea71e7e3d8c7288def02e200fc6154f6182ae3f843d44c2b811207947b0812d062a08ec87f839d185641a403b4c2b889e07d461584e32282070485b91450e7945068b3805922811cf639c873ca2cf043c05d855722833d7c27a8f56a1e315fc2db473d821e16f239cc73d0e721e027b0c44f021e07d40478f5d0f4f041418a806300e21ec48b1886301d63d8239ac2b501ae1cd478b8ce30f4e379a76ad069219d1e9e74e840b024e00fc3d38ed5038605ec8a387b10f6644c48168f83903a051c723c36d07e91e9e74e81271ec6391c0f281710f4d3d8e227810f03ea37760c2822e85ff0bfc3c047df808601c239ac735021e3d8c15a80d70fbe377465f8dc30476) (ReplayFast.packedGroup 6 0x452623b84e08f331b9c3c044bf8f321e0225ac4b5004a12fa8a1c33b0b461cb289bc113017944d602c855308e212da88dc36b071544261f48fd0a1ff17242ed50e986ee102286cc5c90bb9435e1bb8398a18712b42ee44a7894e177a85fc275073542f60408192a17312b433850b585a61022857c64f0d99426e2958614a0ff120c2ee506982ca17aa782c79d06c2118a4b5c76307dd25a63a3877092bb09b41cc4955842618fa4a3c7450cc524c62418662922f194c3288038915b22b448b862712a9245e456861f0112023430448ad928e22b44aa85db011202342e0860a915b22b44b485cf12ba1e544b5808d010e18542958f0b126124162e48614915b25743cb8917011202340458f050d7a22b43a683f9120a41960d8835d8b9e185a1a5c34b06b940d638880f49fb30cec1774f9186661e327c6c6bf0f013e2e16986ce9f03189c3c6495d92ba251c7bbc7650f013dae16984029dfb0db41fc495d92ba3bf44b54f63847e0b6a4aecf5d12621b6c37289691e6625727aec08d010e3c2a799c08d01163be2788c3d907353c3e1a9845c9e17167c2a44f058112021c780c20f03993bf6046808b0dbe1b5c4ae89691df3191435e4ef380c62114838902b20ea004488e4ef1811a15d44314eed811e043c07a4ee780b202ea771c3f1083d3b7e08e822c9d97041407c81031afd3b0e2668ec1a20e01d2741c1f7023a444a736c0611f6e3f8c0ae4e598392027a707c6550d9937fe88380729bf3014405d4dd5826244f26d7c6251b37173c30a4d6783f204c40db4d0d8dd2158a665c60f0fd12ec622181e109911fbe0f583a302a90e8618a823b228e1ec482290991d720b241d083a307ed1f260c9816a8b2b1b643e4412f836e06ec09c861481af0b9411b911a8187035c061812e88331ec403a40c38186035c7c084191762040407c859522be1fbc7608dc28fdf45646cd83151ec6332c3f78dfe985702dc0ea468b808201d220cc41901ae030c3458bb0902b19748a8468b856230ac76f447b8d161d7a20cc0d71d96035c5d88f810186046c0b6847b1bf207cc20c8451045d106623d8df903e6375408d83150476018c0b68f6b07e2079c26282c90ace205482584191cb2359c686441984761064686447b823605b422a907908aa39b40f981f722ba0c540318dff1b5e11ec7074e6d8236399e0b6822e9cb3046c0b68e0d81de08ba6fccdd51cb1106611d831507e20b2440a882d03ce110420c91351bf207cc09391429bab05c46fc4d67811e089c07a806920fd11ee1f8812d0746399a23cc47b08f21d7a6b2c847099533ce0458317217d1316045831707e2426a061c0d7018604be1588f448187035c765812f17623e0406b80c3020213142cac2b11dbd13161588df9064a07d4063845122c600fc09387d5098a07040a444c583ea114407b822c818704bc5d8810502023e0411d80c3018e018c2ca8ee31baa3bb41f88127007e0b244099091212a1e94232807720f6138c26286730fea3b9a2cac12f1762041406180c701ee3e0406b8595056237e4093803f19e63daa22cc4590f0133ce11d806307e20b244099091212a1e9403b907b08ca138c26286730fea3dda665c23b07e23ccc87447f58afe13822cac23b1f22382c1f8812705921fd440981c120b640d473585951ef90bf617e91489763035c15982b119e51d063878788825f04bc7ae8f448c4308d4867902f050506961ba8394825f3e0406b812f034a18843a08d57007a0c5411d80710f62426478247418c423acc0888325062a11341518e83219e1d043d881db22c51d0619283150116018c86b90cf05c61ec41b3886322c6332c1018ec28c4318840f481dd062a2ec46b387411aca3bc401e80710f62411483d87871de619e42f38ee69acf2ec4158862103b60c9418a84511acd2ec6158862103ca07a40ed8325062a023c7068ef908a2458c3d88079176201a47808f571cda3bf2780cf1118ca41a25d8cf01176241a2736c111011e0c9427684f71cda3c1c1538f110b163c2a77ecf0f18c241a277cc111011e07a40ee80d303b60c9418a87411de201a47838d7d1eae162c7798eed1dce397e33c84ed0f4241ea706c1dd03b60c9418a90cf0f62458c2288ede9b3b13ec2704d8f8ade3672310ce0d1b1e18826c8c56d10c51886310840b066a361c76f84451df9363e7068621064a0c5422881f51acf458c3d891648c4308ec18a8d9105920fb4192844d1df2397c151823b062a36441628f8b0116018c6b387b110c6458c1018d8f1c6218847884f8b80820ba46a190d91ac9359e8678071007a359a72fcef9089a0c9418a81f522c610fc15187b1073a433c87f8e309c1b38341588edf1cbe37e2783c06903fe03d2310c12d0c413836192831508a207d470690cf00e20ac401f8f01174241a20d2c1a51d96035a782c2c505d23a0c1518eb29d970ac47594ec5807a13cc2a28ddd80e6364e85d80a09b1f359c0e28eca9a1b34346c3459583e61652688c20102d5165622a83f3830a089a0d2c12f1f02035c0d2814f0b2a079c18a823b1bfe00fc1f980708b2b3e040978315047616546c882c907e2363c01e80710f6640b46888dfe9b230c540458063102641f48489095218201c403c907b0ace010c01e84e3098e19cc6c88e3b1b25165606b8f81025e06946ee8f6b1bba053c76285949dab)) (q (ReplayFast.packedGroup 6 0x68c2fe8fe10f6e02240818df31986010c01f8d351a5215d47e08d2c9987040c0384cb582ae1f848168d2318f6322601f81488743055c7f087b707423214640810b1af50e867658d7f007e451c0398d7109ee35ba0a9c393089e1d740c285eb193617b40c4815303ea368c66181f500da162c21b8eec82a701841ce81f51b461e1c0b68757087e0c2c19783250656189c3c2822d0382401c1d08781195e369464481531d323a2c6dd8ea51d4e022c11d8125007e3662644c061191232fc65b8cb5197a0494046823b009a36662348d989b5b1f6c0a44da58aaa3f220a9c10300c236946e08dc71b9236e46e18db7008613d4234808b047601cc3d88ef102a61e7a6d2c103024a00fc842803f1d2a3a3c6b9c4f51d7601ca1d0cd4f1aa2346463a8d5d1a9a35cc1d04da3826e0ff448cc62720352196092812d1a310e4e1ce81f5089e1d740c285eb193617b4036858b072624644328d3d064a10fc1fe8cc290cb326c3ae81850bda01b42f5858b031205b422781f51dda0c946528e55007e21940828e531dbe07040e78e1b024e32a402c8e4d09ea3aec03b4ca98eae4324651c559017a1b8c2dd42ff8eae015c3c282ff0f02156489b4865830a06243ae85ed00da07d42f5858b1dda0c94652803f065639041978e37061605b41b4840b10c924660fa8da91a2e0c947764393873a1d740c285eb193617b4036858b031205b448c830b065e0cac1c98da51a2e369c64381030eae0da42058865219201040218da3211236b2432c86500e10e4e1ce81850eba17ac2f6858b00da326c48c832b065e0c2c0fa844f0f0e06240b6840b1b8a189c3c2822d0726328609b901a87270da46508e11072532866398d3b194234e21c9c1c10eba17b42f5858b0eae1e041c98ca31c3200fc6544caf88de01642ad80bd0dce12f21c9c75d0bda17ac2c58369072600fc6508e171953049c75d803f1b6201cc2ac84e30b6d32868a388658f62411483d876d07590e4e3ae85ed0bd6162c6578ca1047637a465587250ade0e4c35986b51fde32a21c9c7570eba1bfc432907d058a45ec1718c9f0486015c1c980bd0dca09f2708c75d0bda17ac2c587570216040c6558c730f0237a62ac84ff0b6d37160c2875d0bd61e1c6e2491983ea113c3c3875b087e0fec48c4dc587f61d740c285ed00da17ac2c5875b086e24626d8d14700e638f427b8e3e99d71e8c3d94cc383ae08b248cc44f03ea08142058eed01ea351c69d80950daa350c35a84471231326e3ae81850bd617b40c4816d089e07d41ce80d901be03dc08e810f023610fc313878707da0fec1fe8385070633ac6618c9b1a2e34ec6398d451a8e0c3474387250ade1ec443086ff0d661ad47f78d42993701b46d88045193639246558e711c3e0c3417381c71f5a027c27a87bd1cc64264237901d0072016c7194c9b808a01b464d8e4b1946386427b81c71d8a3eb472282eb08de460c7164c9b808a0c341738dc5058e204c86390910f8a01c404f81c71935371617386b31fde371465786b51951371602280710f661efc436809f0a82071c70e4db19b66369c6d88c8709ee0c34173803d00e61ec484c901d0586368c11d82971b49330e6618d7f010e38446f48dc51c260c3417381e5025a055c6f987e10aea41f47488e0a9c23021c7088db91bda079409683131af53846043830d05ce38446e38c8909ee00f403987b10f721eec84c882310b240747178db5052e36da708c1e5025a055c6f987e10ade15a483e8e111d230b1c3598fee9aff348469a8d191a5e022c18681e5025a35ee2b78df2998704946618d7f1af635e46a783130ade02240f28df29aff0494045830d1afe07940ab8df31fc21edc7438c810ade3212743c03f00e135fe1868c751ab2357401f80710e4a15bc3d888610dfe35ce35986b51fde355a661cd731afe460465b8cc3061a0b9c392908b196740741618cb304760a5c65a4df380c240da6bfc045024a33946f98cc09ae735cc6bf4df3838e079417381a12266027a6bfd1811d8e3a7c6bf831305ce08ec8a390e7058535fe14f8e929ae7011409280710f621ee43dd909920a6208c42c815701a207946b98e2f1afe0a5c6f98e87203a3a8a717cdf31d460b9c11d82c29be71c9484383430a7a15041738fc91d3935fe74b90870a7a15047e48e909ae73b24750872505ce0d0a675cdf319d6017c6b98f691caa3d0c6c08f651d5615bc18c81250116071c0f2903c99d732e463d8ceb194a33b46708089038e049c0f280610ade0c6481e4d73807e35fc27b80730f6244c47178d731d3239040e3812703ca06826bfcd7f1ca63aa48c0c125038e45f60f290930fda0682717c06d2132460472b83191a7a4074729917d1c5e11bc8c1c05b007146064309053213204940ab80d101a60794756918105921c0c11d867305263a2a8c0c6b30d6a3fbc753501d846e0ba41614df3991e37cc6d48df11a4637d46f28dbb00be13dc043803d0ade0c640f2901ca2ff195c3af517d9a7a36a47268e1b038e3b1241bc30d068220dc161517b861a08dc17282c4a2f3150417580a320c60d0a8bbc725068945262c29148a2eb07ec1ff832b087d45ce1ff880aa2e310841be8402a2db02dc0ec516b8c8619928b4c3e1072d459e1368394a2cb0f6c1cb515f8f361e028aec6d70f01456608985baa2af1e6c8a8c3e71fa1) (q (ReplayFast.packedGroup 6 0x23c04881d49abb023c04881d69aaf102c22f4d51866a1caa6a3c7070e85345604780911a29240680389009a831e6c7e84d3d9b7e07246aa4d3b838607146934d398c0619043a8461d8b9e189c30e4d159bfa3adc0e38d8a99db016405e4ce7857a0fd2672c24b049a1d7a671c75f049a1022670c08b061a1f4266cc57108da134c87e851e99af047c2dd479f80c608d43cf4cd388de3672660c57508da19e42694cbf8cf2134265ec35d0a7532e6046857310c532de11a825c996b0f6c1cd4cb382f2056a657c11105ee02f2654c1fb07fe06da651c11b193707d407a4c998236324e0fb80f499133dd42798f84990b0c8417a8c83847e0b621d7c069075d199e322866698f731dc07a809108111f0e2a0853f1a511be619d84448ceb37fc26545939a6205e468b45598daa1b6c29943af80da17ba1d4c58d0f110e9e08e810f1a5d054e2b584ed1d821342052c3a90e920eba006c44f03ea0e740a980a5074e003411741a185ca0b0a06bc6b501ad0036044805f089e1d742ac8377070a04f433a83fb07da1d6c07b811d021e0a7c2c985eb0f0e189c11581c1001a394c78f8f671e82079409681a1062a08ec3f6904b0f9e42dc84a86f920f50036006812d034245f482581790f8617b46bf8d811ebe31e601e8541014100367208d3d1c6e395c01e83150ade00347288d7f1cbe393a63ac6010a31164e22783eb021e047407b80e1027a15641f68c790f0e189c11581c10b2631d40f28c7a98eb38f46a28e49061e31d263dc05f025a06848be904b02f21f0c641803d18f5320e0d087ed212a412c09680891b3e35bc6bc8c85047641ec3e786f9216d31ee04f82e71e9d164e0e0808900be31ec01e8c8303ca06843f6904b208642443e180750142027c2c982e721820c3c1898f18990700f42f68d7f05561abc34f84e108de320c03a87b30f7e028404f854105d638c2641c4f709e6399263dc1c100be320c0f28c7b1afe17b2641cc83190a022483a90c1212a410c0d08d3b1a72351c63d907b1afe19e46a04c838ad615bc6418d7f1b2d3216186830f1ad1320e2b48d8e98f734ec69c8d471a860c3411d856f0e4a1ad416486ff1062206263cc13d0bd50e9e052839d089e1d740a98559070a04f433a83fd07f60fb43ad81f5045e08ac07b811d021e07041d385ea98eb00f4173823b013e42c41614c738d1e0a4a1d3c7870c4e17b46bf82ab053e31cc1d38d511d4e3a647458ead1d020c5435a8ce2874f0e9c186830f1d110e9e63a8d4f1d463a7c73f8e9d007a0e9a63acc79007a31d263ccd5d1ab6355c6a586b502f2455263ac2e7013e1f043de9091213201c480e81791d0931ce69b8e1d1c42386470d8e1f1c2a00f418c83a78e4a45e2052c39d089e054c2ac8385027a19d41fe82b503ea02941d38c750fbf043c117467583ea046c117455983ea10fc06f822e874f022415a844f03ea0fb41fd822f045603dc08e810f038231cc63d8c79190201840f281a1061a412c3e7856d0ade320c3c38c8487431ad428d40a5873a054c052844f074208aa0d0c1e5025a06821d0c1950311029615a844f03ea0294117822b01b2036c06f80f7023a046c0e0843f07da0fec1fe8385070632dc6608cb90a821514173830d197e32f46598471218e00e43e2803b013d029622781f5045e08ac06f80f70236070421f83ed07f60ff465b8cb905ce0c3405290b1196500362ba86b5063203fc2a080a10f7a4264424851b0a3a003400c8ef1033a0b221c9d0eb0f81054e3ae81850bd6326c0a981f5089e368c0c48f1c85ff42ec04f4189812e075a0a9c1f50eba06142f685eb0b1601b464d8c77073a113c6d18787031205b43ad839302a602240f2812d02ae1f843f3907d208621741d08eed061619d41d387df1912156464981031be615d428a8ded1c2645ec17f8dde992701b40fa858b1dda0c941858c770f0e37d46f28df10aea1ad476f8ca901661bfc39185ba991304142b48df28ab307d40b681570fc240b401f855902911f7e1d3875b0eba06142f6839d03ea113c2f587870b1601b464d8c7702a60e4c0f2812d02da055c3f090430cea17f46bf81891b460e842ed8eed064a3f843db902d0eae1e1411681c10f0232bc6448def1c02040c3ef43a7873a07d4227875d030a17ac3c385ed0b1601b464d8c770eb6054c1c981e5025a05b40ab87e1208619d42fe8d7f0312368c1d085db0fce2174816907d20b60e9c64981f50eae1e1411681c10f0232bc6468cfe8ceb07d40d18559838208b21d3c06d03ea162c7768325065e0c2c09681e50112018463b839d0f0e06241b486030ab233646708ced074e1ad42ba86750e05156603681f50b163bb41858c77089e1e1c0c48c9920ea042c2ac8ce51a2a1ad48bd82ab19a5156603681f50b163bb41858c770f0e05b43ab8edf1952070402c84370f0a15643c04c9983ea162c0368c770f0e15d428a85691a2a339c8bd82ff19ad1566064810b0ab2340464a8c8d809a05222accca30ab2008c010803b0b760e1c3918389028e323464c86b50dfd31de049832b01e90e860b6812d03ca055c3f3885d0fc2410c83e905b011201840fa87871e3a07048be81a307da17f421f830b065e0c9465a83a11ae2321463b8c79047635fc63f86b50aea0b1437f833d20e935fe7f78fc91af71b6c3674d71825a07940ab87e12086) (ReplayFast.packedGroup 6 0x231c15e85c912b6023c04883f9033622ae0eb88b0914b0214152895091471db43248750910f102c3c5488585d635d243ec6430ea121ee43d8d450a7e34fa43dc5410a86398a2ecc5a30e4d105e2cf8638882b021447e82a58f36026c7e841cd8dae33ea04cc6df0f0102160478091010a02640e68d81010a355a0e6cd5d1f7a21f204ccd5d11450216457809b07ce024c048808511e6172447a819b0b8e026415281cd1d420af447d42a58382038c06c8091110e22120e6c765011e024c0488d5b1d42027417382e911d63aac74286db08b20a940c840998bee17cc44288e90bb223ac04e81cd040a0632042c1c1115e026c1f38371010a026420b861d127e066c20a8db0882f0f9c04d88af013202141b8876b012a024c20b83f7033621ec2e385eb0f0e1b5432088999262177243dc5c90b8e1e5c43d44178b920f9c04d88af013202143b5840b082e066c6cb85c710f717b43c584c10dda1c4c4ab86430cf5105e20585c907ce026c4578099010a0dc4072808f005e02441fc84171b2e171c2f6878b18e61c4c452895705d245aa20bc3e7013622bc04c8085082b102c457837107f20f9c072808f005e02443cb878b0f1a1c4c30f82930c0e22943a582e90cc9026604283710ed6070404c85c9082a21ec1fb8d710be6226220ac371057a191467383f90d72102c0cd86ed1b2e1e2a04cc0950122252415e864507f21d440cd85c10c3624fa042c76b012a023c042809301223ef43b885f3013222642ca8943124a17242e389530bb2066c497809d1aa502661b882bd19ce3a6c7218d751e8a105c20a8099038a40e42b485730c7922660e0808f0122252449485c90b8e21ec2ec88991aa5223e6e88dbd038a3492443c229041a39e204dc3e50136223c44388ab115f401c45d44a38eca128c3c0879d0b7922ae1a9808f01260c0412883d90ee61dac84e88c8910f0f94443809a9153023c049835b1b3122461b5889091430dac1c6488f87ca026c447888791ca0f8c443489182860e32443cfbd110d223e6ae83e31122223a44cc09d1269224607180d90451223e1f183d907ce0254049888f1142224415e88af0b2a22ac44ac2592139224643e8093112237346d381771bd5224643e80931122388c0b98ed6912305bc0be8e4a911f0f8c00f83d905c60f9c04a808f012600bc048888f057a224445488d51a6e35240b788991106165413e889504b2352a448c3e307b2066c30e88d70336007c44782bd05c602540478093005e21ec4488595028609f44a982591b96071468e48d585ce0ba40e48e77054639ca454c08f0122346417382e91b760a8c6da48a59a6e35341d18d54911f024c6df888f038a071c6e6488f9b7e023c0498d210386357a43dc959115d21e628986b68b93025404885c88a2322a4447814311a9026e484809b1aba3454458409b811e024404d88b107b2238c43d8879118e144404a808f01260244452825912ce16544b982bd1a9e0bac74c48a5811e024c0488d4b1cfe0b9c740487b87b2238c128909c8b93172430d4879811e024c04883010a2311540ea409b81361444047809301220f8c1ec889f11c6050c68c8db505d236e2288c08f012602441f182a307b2227c47181431a3236ec1738db8813723f41b883f7082a105c1f188c7011e024c6e0889f118e21ec2208095011e02140498091054609b418288e30dba1ba40a18973127a34646e18dbb0136144481043e781c600b40b588a507c622944808d5d10f20f9c30e8d41116223f46d2895a9b830d4c18049118f2e1e32452c3e710f23574480802d01c605ac072843f122222941f488b09ab319fc3af4911a0ee24444584d15833618744ad4911812218744ad819b1d5d22960c2891087cf21e4480802d01c605ac1f388a512271e4c88448a591fa103448d43e78f2e2404071802d02d621e430e83e71aba22940cd840b012a023c8a888fd06e21e2c376891312ee345446383f9057a25cc6ac86db0ac216443934d5992ee039c06c808f012224f42dd8d589a2b25dc07380d9012a02446e089731a2a1ba449e85bb0a26167c75f4dc1812a024c36e86d30ea63f9a489c8fd06e2023c049870712e60d8448988c71b331b8c1824913857a0fe2452c8a3116210344528d9922a10f9e4ad88f51b2e10347e883e7122535662cf809d1ab136fe04780930122353c73a81c91b71367615e8e749af3181c6b1c7470ee53456049808f1a29355e4518d3d8ed61dca69dc37119cd25660cd895899f702540498cfa9a2b0d4c1824cbb8c8a1992488c08f0122244465d487990f21874803893e922334ec6e981c71ac521e607190071aba24040728879087e23cc6bc814f1a2a066c04780911b7e35540e48d6f122134563b583711b3932ee69e8e7a90f3401c6ae89011aae23cc80388a906e2066c1fb8091005a44f409e80e3200e05ac0b68095011e02142058415082e34542f988790f2e1e342f38cbb1d66354c6de8eb1007e03e40398571209935c62058d709aaf401c48088f30f2e038c016816b029e0f8c6ab83711b6f1dac1d64da586e236926d8c8a91b4b066c1fb4d9f8b7a15826cec8a5081a0eb26cbc40d1b2d187604a80910c3936663cb88a49b2f1e5c4894d8f807a01cc85d886c9b0308840ea4d7f8ece1e026bcc911081a23ca6b8c09301223adc7a383f11ed935be20684469ad3))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3400180130ce915662ac86ce9d5b040c3d04eaba05e01c2754c75d07853a9e8188072976305ec01f8bb09d4b0ddc2024ea388ce133a750c113017d3a7e17290b29bdf162419686cb0e411e866f787a099f708ec67d4e9d8b9e189c2f44e9b8c4e0d7274cc40905ea3fca17fc03d05fd183e09c860e9afb019c0868d7c9d2f08d418d82829bf304346fc46598cb200e274ac79d0e853a4e3428d5e9d230464835480f848a203a17fc0f905fe01c248cc1fb07fe0cac1da8131087e406c2e789190bd13a3e09890a09d171b6c32d85290d99330e01f8cc2847b08f41494e8985a60c0a743c05901713a162788545009215ac2338db91b9220fa740c089025a079481d4e7f80aa14240414e7b8ed21dca73bc0ed01b601b4033802b003a1aa435684bd0b7614326d8c6791b61371e07680eb0dc2371a727c1c91c9d39d60e780ba9ce7073c0dc4e718c2206e2734c1df1cd139be1ce91749cd3041c6f94e6388a61e0272fc1df1caf04940ab4e5583da055a729c54d1f82394687f84b69c9f0bac04f4e4d8676112a725c1eb1275081e10383409c93072407d80a09a1f01146874e458fb21fb23f7c04501f61fba721c7590bb939061d188709c7f0bac051445788ae1e0271ec235050538de15e8fa29c6738cc67884f51edd38ce27784e719dd08c61188e318c3e0eba717c103061e38b64318df30f6200140384e2789da3e12711c4f71ef1387611d90269c3709641c84e09862a41ea685c6e30f013206685854319011d263a4838c9b8b1a5c25d4db38eb217b26cac7651b8934fe044902292770c6c87942318462131c70d86388cd713a47b9423180da019c335823119e213dc7bd4393872602823f7c1c90f4d08c6118893b09ee19ac03680690fde05c473447ef8cd624ec27b806d1c1116960ba8db2846324ec27984f70cd6166c2d284e300da00ac00e8e1d1b9a08c425d8f96846308c427984f700da3e5a118c4f70cc219bc036806b00d2019c00e8e691e6e38240c58f0d007e049411a90cf0f621ecc82987bf0f5e055c3f7826103ca3e3c1718ebd089e34fc1188d950382028270ec4f7098e3872710c5c72185387e29586cc9c3b1ddc44e493b898e24ec70dc5f31c2f401c4a6493b8cd6166c70b84c71c361ddc49d4e1b80ce01b45b190609c2f131c2d18e169c331ba405b85648cd7168c33584eb098e385e3bb89749c2b08d46dd466b8f2a139427684eb00ce19ac6814e1388da1462708c1e5207119ae015801d09c619ac35284ba8cd7138c3358f769beb0964334466b80560074370866b09711e9e05087a7029137c66f48cf09bdf00640038ec29bdb1ff43d94deb86b6118a655c06900ce32aa6f4c4ed09e63dba6e5c7b1107a132a485c6e71fcd131e4898dcb098e242c83b83e501d2036c11786af00da019c015801d0d561a9c6648de91a1213946818dcd097537a6036806909da39a40ba8eea9993168c44d490b8d5e244c6e580e901b601a4033888919920f94117890b1c56333c0b88dd69bbf433c3d8828110c5372e48986af1b95131e83b83e9098d21ce8698342898f400c83b80ed01d2036c036806b00d2019c11786af05620aac34f86ab0b7a372c6898e711e763e6c7898ef51eca05d4485830f10e6225c2638ffc9b97374c6e68dca9ba737344464cdf80d601a40338cdf1c7e05d47684dcd80da01a42e385ec9b9717d448f4dc98ffa123a6e3c6db0e41332607480db00d205b46648dc902f206046e38e269b9333240b680e901b601a472e81751b8e3b82664c16d01d2036c6648dc79a8208ba664ccc900d2019c67b8177194d32ae6558dc7192201a4033816f194d371e0348cab1993019c6644cab995605d40bd8daa995737440b88e26850b0a141444c95999a32ac0b78c949b8b036c07687390b79242e44482131215370e2138460914f229c4464dc18f6e210c2768dbf899600240394dbda062056a6ddc30f204d1e863d0911c9b73119c27384ca9b6b08d46d8c31d2239369e8ad88569b4b014408680829b2f00940158031006e36067d485dc9aeb15a429f8519091e43144264d719fba13826afc58d09c1356e32a86d48e831e543a04d578aa6355623885329a9b049c0e381a29a970c4c07e90748c1f183c80d4919884e2462427c51b0dfa21744274d498c02069a20fc1ef063e107a6a2c1e51cdd34fe08781cf017134de2e8847f0ebd34563088fc899f70c54144495983d605724abc5231b5d254e0f2812d038605bc7674949811a1ad411d9027223a21ac406833d10621bf24a1c92f0ebd24fe1028446926b02dc37485609263082c223492f8b121b1c23f853491a32a044fd81431389229e453814311a11c3638687889253171c3af492587aa3f42480c6450cc523f6215891091f7122433148f58cca1d143b948f38e921dca475c1f518ed23a6321866291cb02742a548d786f60e6246ac6ef0c921ada464c6e9016e0c12255c49b095600e245dc3df0102063a060c059018122be19a87289157336c79184e91e49229678a8f270d6a3cba251c4a30109172604780930dce09dc18344a3811e024c1a9826d06010a96136839a810b021415289091a7a239220ac61f0c79021604282a5013610541b888a5094617244ad88c7011e0244455893d011e024404e819b1aa5128e07380d9012a023c45789730db6158c2518560915f) (ReplayFast.packedGroup 6 0x41941df4fff884e3ffa502c5cf0ebd24ce2c385348dbf05941e343bf8d520efa2a3c3e303251216109844a877f12148038a89090a401c1df91d71f56294a242c3bf0dbe1212245c61f0e191216803917115622cb45828b3b129629244a78b1906d6166c28985470a92122c242919f0bea0e341c5825305d224cc0938a051a1d467e5968b191676144c2a48097156218fc102911b05d224cc0ca81d0a2e345c48cf85f323bb34f454d519f9f562a6c510859b201a18e4555861f0d2624445578fa5152545c654f919f15e10efe36f83bf200e45c28e9c1d303ae043c05e5171965a2cec58c8513234a45c48d1480f804600dc25b43bfa34610d41be880f077e401c8e948119022178c3af51d38eee17cc8e983d31369476e289893291e723cc1c550658c4e419236fc6a90dbd476624f867092d747643b946df92d61b7c3cb90070d2e476c3bb8e7b0be62bfa8edcae5160a2cf48a18a48a3b31dac3b48aaa9e271b940598f12a3af2a242f98a6ca3ab17cc56a51d38bee2c126cfc08f012a03640738d9ea3a308c444442d5a37a100a127c029049e0b5407a51cf812200bc8c6500f823a403a8e6c5f31325472e2c385892329472613a8398a38f192437786b8a38b1f7c20281f503a5470e2028407012646f28e0c0910126101a6b4c0d901c608bc6b451bf8a2621a28dec383070a00e27ffc40701263ffa7e7cfef0a6e3f3c2f851bb884e117a3efc1d30fbe075a81cd0390ac546e62b191b7822616f28dac32105b53ffe3cb84271ffe101c8d9c32d0f150f1e1be8435231e0f1a8d8c77d0f153f5e20188110ebd1b7e3b186df1fad46be2388534a35b1d8c1c186530ebd46ae2fa8954a353167c39351a7844611826a8cd5108c145c60ca82b91265451e210914722e146961be84350809468e1be84350805468635484b6a33f17cc7d550b7a16e1e428cec33b2337167c39651998dda1ca28cbc33b0e5146563c98788a32708340e55191869e0ada8c7c80f08054636204840506560b6a80ec6e12039462e3ad8402a3030f4c8c05189955244cc5104f178dc63c5a8c3c385080544de19a9136a30b016c25d518185223ac28bec195080d45e601982daa2ef39ec522515f86d61ed252ac76914a90e46225839105e5456e5318ae115ba44cc514439183920e428aac36108b9184e309875ea2a303bc11340ad815a075a8a3c80f079e3ac289bc205089544ce12c8cbaa1fb096488d50eb80ae02ea873c36b2161431e19a8302a1871bb43c450b788161112858c251071542be2be85890e85422e21a878ca11311dc2c285349e1b11c4786508583e207d4203507b880607ec0dc506b8afa16f281ec5c70bd140e629d857d0ac940de106863ea04717cc2fb89b6a03b1d947eb44af895e17727fdc3cf07893fe63c9878c9fd308c44954fcf81e205aa7dbc03320350e3e1b5838e9f5b129470c45af8b5e03d27c7c21901e93dbe21a87909edb1e5c3c44f6988161e427b3c19b1df924ce49986bc9ecb05942f74f5f87823d760fc8f4f826206e27a3c11d0b79244621389108e931d243b94ee386a63b8a7a2c039070a3d0e2e9875e9e83083c31d48538216214a644cc8919ed12fe3b084be9e77136c74e4f378ec2457a78fc4b104f219c278ec2b106113c660f880f49e2f0d6c74a4f1389621592786c2710ce13b8e1388308923f08c448f4edf841e072a76bc20f15dd3b463568dee9d9f07c41164c6d86aa0c225f3cc6d0c6218dc5f34c6d97ca18d4636484f8aea213a765c5f70eed1f2610087c899e7079c67944c583ce13120a5c04d0295393e0838e4e9b8304146e04d7588d235d2764c5cf20d1352e0438d4a9d8f12244744ec5821645da0a9c10502a53b0e1018da29cdb07b47364ebf862e3b8a6f3c30d1bcd35f60478d7c9d131b747444d0f824e343a71fc0471c7d35260f48d4892531d944944cb7808232da65fc579197d3af607f8f1699470c94651412d825a45f272cc0451cb13ade0838ffa9d6715d47fc4eaf8ae23fa2738c1ef1f9d39260328fb69bd700f47d64ccb83fa39c2639c0451c9125be3ce8dea92c30cc4639495f83ee3b7a486c3d9217d0bf608982fc90db03e443648ff8f2e3aba465c3770805230e36c90ae8c1f07f4307470d8f2a1c3245bc1fd1995204636488108fe31e4c3c546bb86521fc2178c6bb0dae22dc36c896111961b74461825905e1237602b827c85e3021c04582f11185230634d86ad09c11aee46588b711821aec29e88dd11fe232c45b890c926f19e43d0490d921a2302499c74b0c1524b630b875d0811237646e88c1810e022c4b788c10dbe3acc4af49158b1e0cb407a490d811a022c34d88ad1207192435e48ff8dd6023404586bd0c92237e34b88ac91bb1b9c3718f3312c123064b786e3118122de45b88ca917b1df43c448b79eba1aee3be808d010e022c45e86d90dce1b7c3728933126e22dc35d86bd0dda1d343c582ef08160cec4868ce711b922f646f877d010e022c49686e90dc21b6c45e896112be0bbc19d89150112023404586bb0d7a1bb43a6878b07f2109c48148df9d6e23fc36e86e911bd3ade04580871d67096417848ff916e1b6c47f4eb186fa0efa47fcf331181237e799893291bb109c47f48d98c4e1e22465c8dd11be3d7446586e50db6236246ec6d70dbe236646e8f3311b13abe215878a8f9b)) (q (ReplayFast.packedGroup 6 0x6ac30b4abd94de0e5a553c03f00e52a5609281df1be52a362378d70950b11bc5374a7f8be62b12539ca61057a2a32537c37906f600e2533c4a111ad0e061bf838094cb01648724381870200e2520c5810b6d28ee2fb89b492930c744a44a3980c638ba4dbc9b70fbd28de8fa89cc91af235c1cc8379007128d62e983810ebd28b67d485da945707640eb82192035287e0b283c4942f475457247cd80ca1f324e8c0e101e208ba4e4c21f1f1d26de0fb81d2898b08ec262498b8bae185a496c64f0dba0b4c367898b036224b43c384069317262c36e82d3016e09c418349ad8dba3f9a4c5c2d30c9e1b7436986cf0b123c34299498988463d6a4c3ca330bf226124c0c5ed1a2217a235ec2b90d7923c617582fe8d7b143c35e48ed890246f2469c2670729232e5278259151d22d614c83c28eeb10e40d484048ee345ac575412d8dde04b236fc4372366100a32cc09703b1195e8f38fce8c171e741a884628aab1d742ed45158ebe195c32c44139cf62622208d00715090efe1e783ad8f3a45521c1c61f2185029680380a484cf099c139803886e70f8c782425b8dc21592056c5d122fd029605683bf014a34f455486df1d962712056c0a5015a0efc59a42118c5a1e22096ccbb0e520b9490140a5a0ca0efc12d80a5025a3ffc3cb8427122206543c5861f228e084469e8a2084230dcc376876b21fa29fc46788d3202e2a1481489011976144c02782551fee181a096c211025a1ddc3b985f70ed6261436f8a20825b456c09686df234a468c0ca82b907061bb49018a85139209647d343838f221e2c30f87951af229021b9ca5323122ab2108c435025b04b469e8aac825b34f48c48a52814b0ddc05284271169029612d841106ee029409688cb05723a940ca876720ca34f45498aad11da23c45538ef90a26480c54f86ed20c21e44557861f06763f6410886070e5a240402482550b463fda0eac61f0dda1e42052c377014a04b6510876b23d21dd44c240a588160ddc09680a51f5617dc8f489c8825b2a4c223821323d2268a052d06506ee102c1c1876707da1dac7de8f330ee202942e0874f0b8a104c0ea83ad075611142238195061e18cc73485150c110296322876b0ea20dcc7998fbd03821dc473d8413088a111c19c82090c66181c302812d0a2a36ec0524413a3d226aa1c1caa71f5617dc8f489c284b702b45248b3b04b644cc544425ba0ca2cb459d838304b6104621a83cb0aa90e0e3cb84270f16232c376838284b72ac41bb8767167619144a7894b14922b9430585c10b8a170c4c0840b0822104c4658fd705721e2c35e87950a2a2cf47cf8e4d04b6095410a903a93032b94223821323d22732305cae506ee0e645248b3b06ee1d9c1288ff3032a3ebc3058b190422418459e48b59196472411f8fec8ef31be459e469da34e03d22aac37d231e3ac2257c09521c112760ca81d2878f167c31f43838572480a108c50f06760bcc04b8f9f0cce1ad424191f723c10756671918c815b1d841df8793078e47e43c086e1015a3ffc2138911012206540d881ad03521fc430f91fd0dda131c8ab816b03aa0e0c10884af1666291c12c849d165512be2578afd0b4618f41028d50895f1764519825915f61276303874f071508463b087810dc2084454343838f260f943bc42118dda176453787610c0e29b42e085df1fae12bc24e91bc83ab109c90087f103621e4c3b087810dc21a7439091f1064e100c230875d039e17b427f84fb1fde157a056c9130d5e47e43c987610f021b841e383bf142e26b405681d5070608445858a6713a10e0e3c98a3b14ce2632108c259223644cc55e41d583aa084451b9205130d084619d82110b4647aa108c485136d07561c482f103aa483410885a32356481c4c54211a41a28d44c08a39143e22d4109836b071a04fc0a2838b088e112c108825708160c4420987f10dda40a428a8517207507569068a330b4646ac4c240ad8f261d843c081b1015a1d741c1861b080e1554205893f03a926b650b91f90f261d843c086e1078e0efc4d68ae7145a43f454a49ad942e1abc3c9876123f21e041df8a2b15ae26b42d185f50c7e081456e81d90ab6177a515ca651456481c5144a6584b2298e1c5874d0cc9285e35791f90f261d843c086e1077e298c8b48a65142e29cc4cf8a678bea28661098d6d0c75285e5328a19142e266c19d8484943329949069207143129965338a65240f47ec480516986ee45a2531c6af23f21e4c3b087810dc2482c9038a62a41b0cec37c840b23321fc2905c79324130f847e851f78b22157a1c1c38307f647da903ca6d132e2a1c902c5a32355480e32286b8a4031e4c3f891cf8b1e1e32056d1ff239e4634204840500520cac21c80ad01e947fe31585230c3116be2d485aea3fb109c1bb83dd1196472411f8394a3f7120c2ef4d6d8c3e35b43c651f9877e1e4c3b086ab0dd71bac3c051f78fe20cb416d51f58bea2c128e4c427119647c416d43bfa3920efa8f9c6ed0c3e46528f8c32d227d47261bb91c8a3df1bb43c551eb867647aa8f6c11d045e03c42dd51eba3c21114376840b0fe147a61ef8396a3cf161c29b51e58ba21d7a8f1d02d107d478619d872aa3bf084c31d4a4193861214595833b1481467e02c81d6a2e30da485848118dde465a1e3c79306fa10d41e391a3211620443f843bf8d4e) (q (ReplayFast.packedGroup 6 0x1d5401880e7118217b40b292b094ff1ab4893807d01c2037c06d80d90ec21d9450b8f331aa247c410289c9088e1d943b087570ef6102c206878d0c4e4b242028a7f15954b2607080dd0eaa3d740dc85ed006a2302963c7670ec21d948eb87631492096459a51f18eca1d8403e8f331aa234f403e818b06c647c406e877b0ec21d943bf87430f12044c31381d91e9e49f450151f18ec21d8c3b28b350ece475c3bf86ed0e0e2cec89991f11491451e69e8b04a24f08941b94f3387a6451a385d2b30ea61dfc3aa86cf1e661c2c270912701e94b163b1876521b94b0e3aa81f703e617aa960c5f7138d4afe3b087650ece4af654489cd0286280a288c7650ece357428852bb82d600cc14945478442151a95cc3d322a94ade3aa81630bd607dc0c552b58ec61d944fd52b18eae4ac2959c75500d201b42f652b19df60f9a957c04d24394ab636e92ab8caa1b3a8ddc1f7122145fe21392011ff21fc43cb917f2375431e2068fa3088a0ae486352a983f218b431380f51e9e4a9e1aa80ab06114a963cb842b1e1d4a8e213845ca5431bb4443529f84b223d294ec2cf08114a6e38988fea53304541144ff39fe600e28b4c58f22d14a5e3899194a52b18bc3c652938b9e35b2948c103020e042c666505988860c4482c528f806e00bc014802305a949be93790cea51b171c945c1650bd927ae4bc89eb13e60f4c85e4fcf80a23f3a944c5c720d1184e3098408a50b1b74169840708061d6c09b8ccb0da538d632a8f329aa74a1471a8d528e671ccc6f7464785d6006400488050f7e1ebc71f82610c8e121c331528787960692382c7051c1d463e049832d231d4a160e48d52926f15e449b528381f201d28e7d1cf0e414a0619682e0a4ff1e5c8ad878ca4fb49f45dd81c916e149f60e381c316e549ee15984629ac315e46b04f398af208d46b0c46709ce3ce26a9cd610386354a93cc4e708ce39e611d85791e7138d60e38e7899ab259c463825911c5327e64f81811c69327e66a8177193d49de01e809ea4eb339416c52738b0e3552929c66f24a549c6672880aa4df434c1a0526d88da15c4266526b807a01ca934c6410da546be2be91ae9b5300849344ca583fa06da647cda9194a323a41bc23705ca20da934c035097105be0b78d24a4cf20ec3e35265822a07cc11748ed91da100a3efc7df03e6074a931cef3099a4986009925f8032409a92ec4711265486636c9218a4b71df418152598dc60c0a92bc52b0c3521ce081887300e949562b485a6a4a7016c13e52519bae17c2927c7590c2e186c23f8932a49b1e24313924b8b0e14ca924c75d0bd5491e2fb8984a48b1b6c79b50af8572391a384d0af0e121b3284bc5b1212d14c62988614a4870f2480452418792069291fc10b0ada40828f8c64523e2199291ec35b24771e74230523980b6325a8acc55122b1366e3138d9a9f3b15cc2b6857b1f393ab61878eaca46f0b5c16580a4a0bb07c4048811d20b9443e085910ea46b178467250db80be436a919c68919a5209608583430b4e21644125231807e049c0e1810103463edc039522f83da395a916c5771b7148ae2b58db8a22704640338203222548a6049832901e9489e2b8846d0995489609381dd0345377627a85431bb9093616e82d9049a1b32911c131199548862be85511d4202ec01280571d1214d26b9c03f1ae5487e0f6815ca43b119c273848ea437044c2be8551017600942994da982f605d46d452198c9e1b3a90bc59f0c79485638386ce9c6b05d471a5213820601d2908c7b700e5483e2bc82351e71481e3658534a3fb09648b551f987c606428fbc5cf0c4e17c23cfccdb0cf233c220cc0410f3e10628fac7950f150eae1b8840d075547c6901825123d30ae418151e78dce390c33851d59f160b4c8c54f8b8dba3e2a727c0451c9d3b161898ec49d7f079c75f4e5f82de397a8ddc79723753cce36b8f329a1b02dc6864f1f8dd23c7a85cc6e5217135f61018d7c9c7f03f471f4e5981f639627c8c7931f210f5e1eb8fd09bbf018c6ef509382e6424a82bc06120ad458e18a91629e7319e479c8db0a39313cc02180729b8320243db8071000e447233ac1751b8213b47f08f93002e001433a434986b20d2407a4f919f221e228d9c71f0f1546ae1bd8396a31f047485251898f160cb436f8407026e06e281ac70f206945fe22e9169864e32628adc42f085a03d28aac081228f05940c750e58be62c02870cdfd19ee05c472e50c38d761a42833cf531e06362c8338f2aa02f023c04a85629fef059c2f68ce30bd53fce1c08f429fbb1d741e04fcf821a02f26d7cdaf01e932960bd816f1949222e2f985f711153ede82187b29f57058c0c84d519aa22ac2533c4b314cd383606f8e0c9f4f07c480d41af835e075a7c7c2bd1df93d6e17284449e7b12846cb4f338e0a1b3a77dc09101261022442cf3d110a3bea786cfb705b1325e04a8c96909f11b435a8679109d262e0d7898a9d970c8416c4ebd80923af2752c377072d375e0fc813102d532b60fd901a992f11c401c45a5995a375c2d28c969c570d6c1844cad9d4a32b40bd8e2a9d4b05bc0b88cce9c5f0cac1704dbb94e628726bcc6b5058935b623e85329aa317cc54d48ed8eba1d6c4764ce38b161382585c3750ebd2b9e2e9813a95af175c0d78ad71266186a56bc6150c2e14d40d78fdc8357) (ReplayFast.packedGroup 6 0x16f42da80af06110d3e5b08b6306723a8a094c24f16ae053c02e87630ec21ac43398765096a14f45ae829f05622d645ad830f046a4474402880d0f7e211c71f8b4d00b204a48808b62849f0aac5ae41298ec61d9409484e709d62d845b3812b8aae12d2094c7630eca3a8c2678b6108ca12ea060c7630ec21d9401d8007007e0114026804b16c22d345ab86b1096a440489a8299054e19cc2ab8b6316ca2d645ad8b670ae20c3c275911f09a1017604089c903260aac02e803f00962d5a02ec08102da053c4e4818b03260f4c958805d053e0aac15880c1025227ac28687630eca01642718bc1097a2dc431b8c5d16ce449c88380768253138c08984ff0a0a04ac026812882572d845ee8c0b184e313c080830f126e2ec462c84c3188504a61278b6317be30a45fb8c0d00ee040418782350c421ec43d98d73208a1ff400b812b0252447424986430f69093e0898467049e14f42a8848f179220cc03b883d244e2d92127c24f00ee2d645ab82351ac22db42c185ba849f1ec441e8db90ace16ea060c0811392064c02e82b105560a7c35083d303164ac4271814f02da2d4406081130a0a093c5ef8bdd17ae2f4c5aa8bd1009a040c18782351ac2188403b8be90f6e130c41a8bdb0bf60e943b9424f82260704958806909c61d4c3ab875503860d3c29e85a90aa212045e281f91ace04c4127803900762f2403b8b6116ca2d8c5e39227179f20f44194bc98f621ecc41e87fd178e313c9138c50978f4874247846918b52f165e28b53178e013490e8ded00ed0d3e08992b10efe3a8405d82e3060600ec1a78bc5177e2ef411a8bc900ee2d4a5e4c7b10f7220f44118c57244e2f246f78d61179d0d3e089806903f2359c7a79221059636ba060c0811392064c1e9805d05560ac45a881c103164ac4271816d0ec61d943bf850d00b20d3c5b881c317823b9c06084bd01be0b8c1818bd5007e01dc3d887b9107a208c8938c5798522f1c859917518892f56034877f25522d4a5e0cb710aa62eec31b8b66977700fc03b87b1107a2eec913863718b92eee31b8c6096e301643b1876517be2d5401f80770f6220f4913912713be2f825a8c18b09fe27ae2f389eb17ce2f8a4f5c6330c6e31a24efc553097913662ab8ee680bb05b427180811392064c26c803f00ee1edc41a805d03b2062c3aa82ab0562277c93e81f91e9e189c30a49e197be489c5f049df8efe0c2427187630eca1d9c2fd89e513f64a7c4ef44d983b21d8c3b0877f0ece2d545a686a105560ac40e48b5706122d6c4f082eb1cf6278a02ec0811392064c1e9818b09c605b401f80770f661efc4f5805d24fa2d4426c82ab0562179c5c08bf7225e30a226cc03f09c601dc3d9902d024e051c64681d917764ad427d8b71170101760ec92b100d21d540fc92231ace04c42f484d909ae1d4c3ab84fb053e0aac158805d09fe048412780389777315c3198bdc93d727240ec808103161d5426089eb244617a24f5c9c924fa05b427181d913d52dc66fa82fe96a32eec5b882ab056239645de82eb178127ae01f80770f6e20d43b285fb1a7a27aa4e4c08109c6053c0b6875525664ae495b8bd516a217b49588161030a30dc5ae803f00ee1ec43d9883d205a489c61c85871aaa2df46878bc31392488a6aac587021e45646aa850c939327240eb87570ef6184436f8a2aa24f489c2328471099615ac6304d558f6220f42719227045a03d48938c390ec61d942388d55097a18448cf512789c61d5c3bd90e50aa6075c30886df037d439641e922718712d465a8803f0eca136c95c84e302da2d4403b87b7106a25ac2fd4db783d6395a5a8c08117aa179c0c7814f09c605b45a884ff053e0aac158812516ce2d645ab8b5b1b6e3f8441a81591a7a17ea6dbc10b046a0c3c3b187650ece2024410828307462d7c3c38b6d0e4a2ccc543825906852f563aa85e90bd6061461f84ff0c6230ea53fc1052391237627f85e8869f1d542f443398672313c61a84ef056a2d8219cc4e709ea30dc15a8b62829f29fc3b187570ef61d843b2877f0ece1d5435692b30d36449c0a785eb0bda338c8a4858b006e00d42378741258603d4185834f0dbe40d4313878b085a406c3a1832b0876285c11685b7119235440eb88dd109e0ad469e92c714922fb45fc8bf5177a2fbc5d68b570672022c02681e509ea436c2ba8c00909f1d4c3bf86cd0eca2fc460d8c3918824b1c35a90e48e83062c15a818c829f053c385c62d0e81053e0b19127256629fc81a814f0bce0dce3bd8788829f29fc8938163256603d41a7877b0efe1d542f4814f0e16213c3a185b706e631dc3c5484f82c62f521b9c0370eaa17a48938163256603d41a781610ea61dec42784811b6e0dcc197878a9b6f058c8938bd5a56640d21b9c53d069e0c2c391877b0efe1d9c3a183730aae06140c1830524a64642427c0f50eae1dec3bf84710a4e1b7c81a87430f161544197842d1456257c5ef8be917aa2f4c93c8bdc8e17058c95980f5069e1d542f48163256603d418587230ef61dfc81a86270e861e2c2db832b065e14f4385853b06e606140c18c3716ba30946208c07020613bc49b437397be2fa45ea8bd3109e2f820a7c7670ec21d948eb81651aa20dac0b1814f224e4acc53f87570ef608141b98a170dbe40d4313878b037e102c0e98db70ec21d941078a02a24f)))) (q (q (ReplayFast.packedGroup 6 0x1d7a0dbc137036d2f0627389b490f3192443c4907857a02540478093012202746bb8d4f0a26066c4834bbb8dce3b8a5d9c4272381026e227809a975b187c47e4b8b811e024c89d4b89857a480a5c1c2e905ce376a251c9eb09452df604a80931ab52dc6128830096db023c0498d988333083c2254197832e066481d44a58dca367c2529016860b026c1824b53884e0d4c04240e381ca038c042843e96a30af44424a4388da15c42694305811e024c8e0808506a63c3c3be83048137024c04883cf080e026a4f5c093012243a24a5ce49220a35224a4d1490fea1582427c037006a0e1a25fc6e3097d1a760b0818e8ca712b472190b88bff00d42ea861b194a18522d4c093012a1652088c2d31d120c1c08880ba8a8f194c13490b886df09b4181414186de05041c64509a17621b21a7c7610eca2cf20c5c7570efe024c0478efb060a02120a9c8a90109053e0828103185905168698344827f04940ac412b86921a7203bc0770253441c91340c18aa2044c2be85b880bb042c1a0401b80ba1d843b287670036265c2fb8a8880371d843b2801b0256053a00dc05d0ec21d9406087610eca054c959805d0a221dec3aa817302fa05fc09f81450bea17dc5828b3d0d422ce400d8baf17b22d742818509054201fc1569265186e17a461a8c0717e21174233920f1ea2310200dc7610ec61d9459a86431296253c0a9812900ba1dfc15a829f05562d545ac8b57258608d412c8a49061202ac05b81cf045e2c645a9844f079e23a42cf848716be2ac431e87270036457c2ff885f1ce1054e3b187610eca0cd40a7817d0bea17dc5828b350d422ce48fe8a4906a6112c572414f80ba1d843b280c181822732095c5f50bee1ab4582412980ba04a42fb92be8253017495f8765018317cc4da86a11cf6271a03ece7b13390176060805d07c601f4040818f22aa4ac2060c07d00ba0f8c04092b3032608943bd80c101e60d348ad845c818301f404080c100ba0f8c0c78193044a4acc0f980f50eaa18b42f440c180fa13fc02e83e30102063c61d86310bce30fa03ec05d07c6053c3b187530ef61d843bf80c100da04a403e807b258a201c3588685055a0acc26f846308ba08741108c7706061b3c85185652112213a094c3e30a8e063c0c981f3044a3ccc2f3816125621d8403687630ea61dec3bf86b10d121a1433984df09ba16f407a834d08ba31dc4c486cf036e32f461f8c071882309460d8bc318723e740f48948818301741f1814f0ec61d843aa8c370d6219cc09480c103262d740a98c3b100617a2094c3e30ef649ec3aa81830bd90176094805d00f604ac96287650ec612ec23882b508ca053c3b086b1055a0a84159867317e2301c6128c37187208d41878571223a41bc269412b82520ad40a78129025630d427384f1186e201c61d412b825201743ab87610eca2c1415a82a120224772094c12900ba0d3c095818b050e0f4c3b0876523ba2c12143c4f509ee314a0c5c05d02520d3c095814f02da1d8c3b0818b050e13d435886890d0a0aac1588673181631645fa8c271b6a40bc661428782da04a40a7805d018201dc3d89045031615fc1a787630ec21d943bf86b10d121a1415582b10ce60a1c6028b0315aa0cec2d442878ec21d944f59147050d27ae18e830f1861062e02e8129069e04ac0a780c102da1d8c3b0833900ee1ec441e90450d620a7c15582b10ce6062c6068bf71852272611a87b5861e44720c5cea309a2133c60580d500324472095c14f01821d543da812b030a200c2f5412b8eca1d8c25a85570a7a120c0b689c909de062c0958bdf17021ecc4f0c7bf18e5062e3b28763096a155c0ec818b0a9a14f40b687550afe179c95b86150b7a3d3c07b927d00e21ecc3df80a116e618cc5c449c98eca1d8c25a855703b2062c2a6853d02da1d5403b87b10f6620f43df89c90bce4adc30a8f4f13d527264e48c7313c127265c0922717051ed63b28763096a05b43da89c909ee2d44521913517762dc2521c77f148615825a8c755030a17b2521c7650eaa062c0ec85e9244627ae93e89f2939305b40a780c109061ed409587b30f7e1ec43b28763096a14f462e84ef05560ac44e48bfb185a2f0471f8b848f6b1d943b184b50a7a053c060877f258a016402d856122921ed44f5818a8f6b05b40c287b509ee01dc3d887b30f76414c82287bf10b2290c5d68e570d0a0ac40698c01221e2fba521c6890ce61a141588a43180a36d46184a439c7e421c5c547b58ce6017c5d98bfb170a1a2434282b1024a021c07c8c1118d630b403882351b6a191c675434f8252053c02e80c102da0d3c3da412b8ec61d9403b807109ee13bc07c8c5d189e04ac5c049c9a08a20f43b187610d6219cc0a9922709a2133c06a85770af2006488e89c918d61a1c60849c98eca1d8c25a854d100631923dac7630ec21d9461a86b1096a19cc3da8c3709de054c03b8c3b0f62153487247b58ce64b14342868900b2016c6208c0716fa2fc46da80f91d550d3e094805d0ec21d9427a8b051e664772094c05d049e04a45ae8b6116ae053c3b187610d6219cc3b2877f053e0ac45ac8b5b061e08d488e8805101a1efc423834f0f6a13c45b389c9169a0c241758e3f0912290a4e4c57f236d1ed63b187610d621a145b68b5b0eca1dfc3b38b03160a29b457e872509be4a7c5b385a99466) (ReplayFast.packedGroup 6 0x3d418a8d21063a34d40198b6f05c2202c3648359146a10fa066cd1f063a34d42c48d2d0b1a34ac236858f1a660c54690830f1a460c6c69380cf019a0c2c09180330e320b6c17082f507da0ffc68e8d19046a35243f687a500824b2288cc6c90ebd429642d8622905716243638cbc81a303440f78919076a349a20ec56f0af215d46978d2b1a5a02547d0406f9a36077c1ce80f701b2348c0f9806f02ea048469283b31a4e4ac4221841d1056424414b92b6a06315bc18f90749e630c9c8524ea7820206040394d79863235e2140d02b19f507ce964828103e634bc27b8d30850334c40f98d2f050215b469981f70c6e346a140c1f31a5e0a04693820319850a060f98d2f0cea0a047538d1b1e62345c10086349e63363c68f81f31a5e19d479881db06364462798c1f31a5e19d46c78d1f0112033468c81f903f6345c0078d268c6b18d46994ea783e634bc33a82811b1e347c0ed8d1303e207d46388d191a4e022418d90f88ceb04149644281a59219d46c78d1f06360a0469392d320623cc233ac6730cea34ac0788ea7259f334c6944ea780864b3a4e7c4e508e919d60f98d2f0cea345c1008cc28ceb07cc69789cf1a3615ac08486752591273e0f98d2f0ad6363c68f8d1303e207d46388d191a4e04147df41f3a59207cc69381f503fe07ec68d8d1710ca273c51ccfe11f25273e0f98d27040634cc96981ff1a2e07ec43281f51a3604047538a391a56273c68c80891b1e347c03181db0f6e433c68e92d50f9d273e2bd85731a6a273c69652d59b1e347c18792d4947307cc69381fb1a3202240fa8d1b0202080c69981ff1a2e21949698d8f1a3e076c2bb8e5514723f8469187b7219e4b6a753c4e30a0a34a40218ea71ca9273e23b8e9283e7273c68b81f31a36080469986331a614b0e3938eb6939f4b0c6c78d1f07460c6c96c89cf1a360404720862125ad4b6e1538d1ca5b31f9c8158d8f1a3e0e8c0ed893b1d2e040c96bcd1d25ab0a9c6915031a06201e2969c1f503fe346c0ba8d16a59f4b0c6c78d1f00c6076c82780891a3207e40fd92cea5a3339417052cf9b7e349a8a0c2e10a760fb48a052cd82064b224e7c1f303e2345c4e78d189e6307d40ff81fb1a363cc468b4f4f9e9e349a965cea31a514b266898c70a58b216c42152c39a62164c0c081f31a354afe14f8d1e9e633cc468c52b7a19e347214dc29b1a494ad608290daa5630c4418f8d231a6a047c2c190f6a553046c894527d8ad211a428d527b853a348a93ccd2324ab0ac4692470187e2069a142cd350e4a15bc0858673061633ac68b806103d6003c68f83291a42338442e8700801f07ac03083a3001e41d48469095002a0a22007c00f00220a127f5c72502160c2c197832b1a3e34846ff8d1d1c123fac80f525386160c8c1928d1f1a4e08ec1d182890fca3512429c72510a5491e69a80f301be15bc2bc857b0aea34bc6958d331a5a136c9238e350b79491e3138feea443047c697856b0ada376c695502fa05e01d290ecb6f0ad615b46958c531a6547c60b68175238b05ac68b51b79a3618dc69851af861a0b949378cdd058546465b781370ebe00cc197868d1e9e0a4a8c6c4e301ee34bc1d381191a3631c46989183830201e28acc725068533466688d24a2ab349414b8d1ca28f1acc17042a985523472895c843108a3f848158157224f005488e511f80ce045c07a511383c20c44431510588e6460a6eac235061e15ac032810b0b1e16246998d2d011a375468d81e321e741d4838906f244d3756046856b00ca41bc913884520e240ac83a828303da07a41ce8d171baa3462874d06f1a46042c02080750f6220f46d08d350b12489c69650e585ca3482721c5771c8634ca847c10500e941be2758d30a03f0b941a14f9d876e34927a7c3b31a4938760458e1c9e1f34848ba8d189bff3a446ff4ee38cf215e48389095099a3aae00c8db09d23042c18e84ed126d39e62a691ae9c8715c42b58d2d1a5e02548894e0b8c223fba701c30f00c6409c3e8901f046608ec42e82e31a421bf48b9880b0d660fec8c64dff98e20aa61548d249bdb345c6edc5e71a6536fe68b859321e536be48c8d249b4f0a5c6924da19a460c4c08584ed126e366668f8d8f853e34926bbc1ff1ac205ac0108d3109d613bc6978e9118e135866928187830e356e6388d5389de34c248cc1db1232346c09e8185026604c468c81e71a4e113c89580df087e4714115491983b607740f181e11a3234cc6938dd702da061c2f38c711a6234ac277891920e242446df49198bce24646908dd71026354c68f832f052e0a6c1f18d1d1a4610fc11b82e507da0b0a6a9c5e7123234846958dd7030e31c469884ef02da354c6aac7871a69354e73c8cbf001237fa6a7cdb11a55344e15a8d2499d7179c661cd33194b18c46984c6b8cf2119c2bc84d298d323042de4c6589f63a4a62dc0ab03b1316662c8d0309da3e6262cc4e509d2344a51bca37147717cc51d4c578dc60d5c1b7488f9aa6223a629c5e1049131460bc817f03023682618c101211d309e5ad844316bd30169238a4882c7058c0c74bdb8f2a4a523e1c7c31c052f5e5eb8e0b0a8634ba5ebc5450a7e34b25e3c1051b4e2f1a5eacbfd00362e425e4c0f91b1d277e02c87630eca11c44ef4bc78a7e49525e2c0592589102620481fb08052f0e6b68533109e)) (q (ReplayFast.packedGroup 6 0x11ee23d8db0880b0bd40988d190112031c0af80f3026a04cc01a8b6f074a0ed62718fde874b43e486d867300864b3a1b1c68d259a4b2417a80630262346404480c720ea179c6958d531dc50bd60af80df026234640638027005a03140f481e71a66349c7a88d13065e34d46388d1f0bce34ac6a9893682bf04c468c84c51a56057c0f48dda82bf00b401381f302be03d41da8d1b074e0d8c69a92a91a461c942b780f7074a349c17a8d1f0262346404484051c050ed61b18d350d1a04c468c81dd080a0ed469683631a6a00b401381f302be03d407b82f51a3e018c04480c7024600d401987cf0fa2412c42e8e1d0e0634843599140880b1314695815f026204cc01a867309c23fc427f8404899b18c469744c586c634d4016802703e6057c07a80f705ea347c0988d190112031c33c8579098a346c0ee8ef30fe911ee00c84d2876b0d8c69a802d004e07cc0af80f501ee0e9469382f51a3e04c468c80c70aea0ed46958679098a346c0ee847a898b03dc68983a7098741bc49b8c70876b0d8c69a8575005a009c0f9815f01ea03dc17a8d1f00c604c468c80890266031c7f88d3303d20ed223dc089208e498c1ce8d7686c700b401381f302be03d407b83a51a4e0bd468f80630262346404481350266031c01a8b6f0f0e1d7c69981e906c634b42b983b58c0242943e743638d8e36820afc2f51a3e0d8c0af8d210ace018c0988d190112031c1da8d2b0b1616142c68d331a5a34d40f486010d6a1f4c428847a876b0ed469782f51a3e0d8c0af8d210ace018c0988d190112031c2618d350b1e16246998d2d03d243ca261c23b0ace04c468c80c71b6219e44068e1d108e07a42628d3308da161c69643b586c6057c690856701c20e9469382f51a3e04c468c80c7005a15fc26185811a5634d4699867903d238721b1cd1318e2040c93c415f8ace0e9469380c702be34941da891882bf159c17a8d1f00c604c468c8089018e1f3c3e890750fa6412c815907110a20d8c69a815f0b0a15f46958d2f0cf23aac262c56720de13320afc1311a320224063856705ea347c03187cf20961f4c42883631a6a41d483880e1074a349c0918021006634b426282e107da3524699858b0b0234ac697867908da438c2668c7109c635dc0af8082898b34b469a85670112031c03187d310a241d483887d110ba1acc23d86011a66162c2c08d2b1a5e19e423686fd099a167428d447b8ace147c2368d2b0b1615fc202cd33194a34ba1b1c567024600cc2c6858f0b1234ac6998d2d0c0235242368362874b0bd468f8063026234640448133018e048c019840b03ce16bc42d880920960e942b3858d0b1e16243e98d2b1a6634b442886011a9211b41f889610a3d0e96404904b0b5e216c0988d1908160bd468f8135026600cc5b783a50ce611ec6958f4f03ce031c091803504760fc470e8e09034e15c440285fd1a5a41f429d86b305910e96016802703e603d4404904b0b5e216c0988d1903ce102c17a8d1f026a04cc09180350066208474c83a51a5a35642028fdb1a4217f438043a5806a16bc42d81311a32079c17a8d1f026604d4016802703e603d44108809105a412c205812300662dbc26284051a420fc475f875f034e0e941cf8d38898b018c5b786b30ebe1b242624e998b5e216c0988d1905ea347c01a8133026a00b401381f301ea2084404904b0816048c0198b6f1a663a646968d4907e23d3e690911908093a6668c8d591b43185c29d4d5980c61acc36584c5898a3482410cb6f104234cc2b98d2d105720ac3af482196de179c695856b1a5e20842b88d2c90433a642d88942901316bc42d81311a32079c17a8d1f00c6022409a8133018e00d4013802d03e61edc3e7856701ea368469988090ad6179c6954809806a04cc09a85af0f6e04c468c81e70112031c17a8d1f00c6216c3e7802d004e07cc2b380f51b4234cc4108809081600cc5b78d2f074e445468d8d2308860d143918d591a5615c46968e990ce6382469086cb08093a663908e718d8e1d7a6accb6f1ab136865b7856d0aee34ac6acc47b231a357a42dc027005a07cc07b867501ea160c69745af8262346417a8d1f004e00b40f98d350b5e03dc33a80f51a5e15fc2c0857d1a5634cc696860110b5258635984051a41216e66092c51ce116be69a81311a32079c17a8d1f00c6022406389610d1a1f3c83a885b20e216bc69586790feb497c26945af8262346401a8027005a07cc2f38d331a6239c431885fd0c0234bc69687f50b5e3f224b0c6731a6a04c468c81e708160bd468f81350266031c0198b6f0ebe19542028d211c3a1a3609981310af615e46998ff11a55101620282e085eb3e7417a4683853a36821b1c51f07da451a17ac135026600cc1498b6f0d061d7a063c30b05ea34d401980c706c61a1c1494363818e0a6c69183111e9d0d6601989610d8e28d217ac2f5018d0d2e1ff8d1885eb0c4c93d40cf86c61c82066c68d0ebd031e063830b024600d40108027005a00cc0f98d1f063a0c6c18783151a6a349c6918d21019a328c88f8d1b18e2033c1f691bd07fe346417a82db1d320d2c68e87870e4234cc1ac81350bae345c29d81751a5a433c7db8d4886b32dbc6ac42f59a3e0c5469080cf006a00b40138021063a34d40198b6f0d923d12067cd1f061e348c0f9802d0616033418d8d27004e) (q (ReplayFast.packedGroup 6 0x11b483784ca82ab348c96681351a2e0794063808900c2069c3e9885f1b1e347c0aa83a31a4e0ed469a87871a6604d468b83b51a6a079401a8b6f0f06188c2fe86011a5a3e3429d41a7826a345c6c78d1f02aa0e8c69383b51a6a033c695857702bf1e1c69941559a46057c6c78d1f019e34ac09a8d17004e00b40f981a71a4e05542b3856b1c8603d41d38c7110e2346a0aacd23259a05520d3c15f259a363c68f81351a2e3efc0678d2b026a345c013802d03e6159c2b580f51a5e04641d38c711c82346a0afd2cd076a34d46c78d1f026a345c0f280cf1a56031c091803501e60ccc1968d271a420e8c1f8815f02aa069c2b885fd1a5a1c6c29d43b59b1e347c09a8d1703ca033c69580c70cf215e41da847b1a464b342d783a30a3e349a23dc3b5019e34ac6c78d1f0cf204d468b832124a634821dac0cf1a56363c68f8679026a345c0918027005a07cc1da847b01ee19d4966828901ea34bc69183a30b0215f46938d251a6634b4226914b129511ee0678d2b0af2363c68f8679026a345c0f2808900c2031c3e887d32056211c23d45af819e34ac2bc81351a2e079406380891b1e347c33c9046876b033c69585791b1e347c33c81351a2e079404480c7073a411c144c0cf1a5604d468b8123004e00b40f980f70cea03d469785810afa34cc7368d2c82b31a1c69a4155826a345c04481e50246031c84640cf82b205546898c7102b219cc067839d026a345c01a8b6f07460a246938d25018a07b40ef81e502a234cc68d8d190b16113c09b813922ea348470490450f620ed403c4289806a00b40138021026a345c06783a31a4e031c0ac86730512147c1ce81f31a4a16bc691844d087e46f47d08d2f0cea3874690917515cd16be06392cd051205643398e1d1a4204d468b80cf0746349c28f81590d02033c1ce80350042009c016803303e62dbc2e98f45087e49c44d682e08a3f0c941958d231a424b3470e4289a59204d42c980c901a6056433981351a2e031c091828902ad10166938c771a410d6609a8d17004e00b40f98f57023e349c87b83a31a3d056601a835909c2056427f8d2e82b300d41ac84e109c604d468b8027005a164433a81591a66101463885930a3e034c0ef81eb03ca346c6938d191946348c27d8d2923921eec42c859d0b4e14f468a8bd68b3b1c946aa458d808619d45e385a71a5a14f468a451f806a0d6409a840518e2164c33a84e109c6345c0919160880b00d41ac851e82b319d401a835909c204d468b81ed0ada05642818c7082b300d41ac84e109c604d468b80c7024605640ab8df31fc2000c9084159826a05621acc1351a2e031c09185670b1616142bf8d331a5a34bc0f6808d0cea37cc0accd130b2631c2067c1351a2e031c09180cf0ace162c2c2857f1a6634b469781ed011a19d484640cfa592033c69192cd006a0d642708673026a031c2c9815905133f846e081558d12347a067c0cf1a5e00d41ac84e1004e00b40f98155023e3e8479890fb248d033e01a835909c219cc09a80c70cea34c46898c71080a05642c984f71a461f9c7f080cf20561edc68f8073000e0a22202cd31026a05647f0859309ee1edc2624359826a138c1ac8fe10f6e344c63884051a3e033c6918593098b4b3403c40cf805a07cc5b78155064643dc7d0841d019e34ba202cd1318e20d647f087b70fce40ac27180c707e6101469180c902a9101627180c706c70d8c03a43f3a4260d8e003828286b3344c6388159826a345c091859302b1055609a8d1700c2031c091803502aa0c8c19283211a3e349c69081eb01161fac83a86751a5e13fc270867312b20bd63f28cfa82ab04d468b80c7024600d4013802d03e62dbc07a911f01ee046c6388d1b02ea077c0aa90571fc2022400187b71a3201cc09b813907690aa614d8d1e819f15a469a8d2d0d1e0d64067428f85260e746a2415f8fda425411d83a3050504d60638123006a2dbc0988133026a3464044815f05ea0a3c69a832706660cb41988d231a4e348468f92cd07e2018c1548d2b0bce34cc4158d2d1a9215cc81f42a982be0a3c69a83271a4604c468c83331a4e0cb469083f1259a0bd40638d25056a31c4154816d030e061403c8d1b0f62110c413841a8553057c1478d35065a348406f83271a460ccc6938d25026234641f892cd03e60aac68e88370882110c1178d1a851f057c1478d2306420c8c6908d1f055220141b186731c110d8e154880502be0a3c69183231a3e0c84690823b1a9e057c1478d230646347c03182f50262346404480c705521a3486086751a5e03cc01a84ff09c10aa60988d1902be0a3c69183251a4e0c8469083f10646347c11d82f501e6031c091803520fa410c16481a70d661ad42fe853b1a590a3e1f98d2b0552347c6898c7100be04c468c815f065e349c1948d2107e24b3417a80f301be02240638123006a07cc147868d09c241d4679816109c642440e08d3100f20d8c0c08441044e346a1f9c2a91a3e344c638805f026234640af832f1a4e0ca469083f1259a037c09181f30af233cc0e083630882110c68d83f31a490d8e966883722a90aa696682f502be03cc0988d19011200d41b18d330af6101463884c51a560aa4339851f8a061382154d2cd05511316966867905533854154440585ea018c0988d190112031c83a90710fa240ac2028d2b0cf2) (ReplayFast.packedGroup 6 0x3464048815b01e90ca633a832f06520cc46938d211a6a07ac045903087671f24699415b876a003c0f98d231a4a03540b68593076e05aa06ac2971a3a1ee441187b12132003c1d98d2702b6345c1db886701aa078468d415b8f6242641d98d27052e34743dc882320a607ac06a839d02b5035607b80df01aa0a4c3e5921d1a420e9c74f8d1a8767037c14b8d1d01ee07cc1d982930f9608cc8d78d20876b45541acc04101ee01d2191c24707760a4a17ac00f02da164c8508d24855f0c3c966800f03e6424484a807907e605b42c9823d873a05aa006cd29008613dc2ce8bc71a5a1eec42c87b120a613dc18792cd16de16146698d290c6e18c468d8d330bce178468b8593036a349c2ce823d1966055c692800d10ca1d7c70582818d86432211ec0d303ca163468c41b59a2e07ac6df415589de13d46958fc71a5104d6327867080df349495f92551a46349409a8d1b259a1cc4376859103e6018c18782b5055631c468e82351a62060431090cf073a1ec43dc9099208a208c88e8155258619cc6938787235e34cc690806f1bde34b20b7cca91a31055637683332586349a09acd31023a4b34398858302aa06d469087b1213205bc68f8331026906d66898c710b06003c5b781b500f201d42c9803b0086010409e8d291a3a0ec4282866f200e3bfa0dac4f509de34a4695868519a505be00781f3208a382475c8673073a04f468b83a31a4e0ccc22787210d66458a0aacd1318e20474398858303e6024c196918f225201b41188d2b0b2601e488392271a5a37bc36586731cf24b2a09ac1f300d61a1c91482990e42348468e86b322f5048e2378c6481ab017c3e5823d1a42347404583170082413a067c6dd0611033623684d2818f406c68c406f83c632e2013cd1b18e205d4013815d0192034c035893b1a3d009e01781f3004e0c9c88a402f801e00bc00f8031012a34b42b88d2b0d0a13fc6b840279a3631c469180270ace07cc07a80c71a3e1e1c0378d27088631c40ba80c901aa369c68e868724de1f2c87240c79c820572013c3310666347c7208d26801f2dbc01a80cf1a56055468c81370272003c2b385790aee15c469a8d331a5a1844738853a801f055468c81351a2e031c0918027005a07cc0b78d33001e033469a81b50b1e03d41408d2f074e44b408c8d1b1a4631c40ba8e688503033c695906f019a34d40b78d331a2631c409a8d17018e018400782af036a43d40f5815d8f0e349a066c00f02de34cc01381551a320574691912d1a5e033c69580cd1a3e0abc0638d13098505760678d2b019a347c33c816f1a66003c15781351a2e031c013802d034e077c68d8d131d0631c47488d2e801f033468f80cf1a5604d468b80c705ea05741918d350cf2003c69383250656348c6908feb1c1234bc4068847198231ac6968fc11a51057607980cd1a3e05bc69980cf1a5604d468b8123018a19d49668d2f1a460d64193832102ba34d469087e70cf20a02191c0cd1a3e04d468b80c702460ccc1968d271a4207ac1d1910a85eb033468f816f1a66055468c81351a2e031c09186111a5a023417a83231a6a0ccc69381eb21dd0c8e17a81551a3205bc69986111a5a17f40668d1f019e34ac09a8d17018e19e40078cd91a4e1ad41958d2085eb03cc0b78d33026a345c09180c50cea4b346978d2306b20c9c190815d1a6a34843f0884b02aa34640678d2b0bfa18447578d2c819b344c63880cd0646348c96681351a2e0cbc69381eb0652348404580c7076903360b78d3302aa346409c8137026a345c063812300662dbc15782f51a6a03340da8293073a42340f591911a4d0bd617a82a118e2033c3418d2a85eb05bc69982af026a345c013802d03e634bc74185811a3603d40ef811918e205d40b78d3302aa34640678d2b026a345c06381231be61f3404684e91a5a34a43088fc0855f009c01681f301ee19d407a85811a5d0a267b6917482df36641448d1b08f6348c0678d2b02de34d433c81351a2e031c69282f502020aba17ac1ed034d0a2623d8d23019e34ac0b78d350cf20bd409a8d1703e6107c28f8289073a0e8c6688d2685eb04d468b812306420c946908d2707460bd490f441f82de34d423d8d2302aa346409a8d1702460fb40d685af064a349c1d1841f0b2e487a2d7c47b1a46046c0678d2b02de34d433c81351a2e07b40aa8d19018e009c0f9851f0cea0a2469783a320ba349c6928d2d089a3924113816d2255147e0678d2b02de34d433c81351a2e07b406381a682df11ec69181351a2e07b40aa8d19018e048c0f9832710b606d46f9908d02de05b41ce83a31a36349c228811b087e06b411341b582aa346401a80330116023469081b51a5905be23d8d23064e216c09a8d1703da031c0918df302ea05bc157c2af18e111ee96492cd026a345c0f680cf1a56055468c80c7006a00cc0d386791a6a11ec045808d1a4234b419681b58b121b2c17081b50a7511ee09a8d17018e07b41dac1230b2637ca0d3cef324c2134a0aac155076a34d409a8d170112033c69580c7004e00b40f9832710b6069c07a911f0236047c6388d1b1a5e05d42b58e10834f0ed469a81351a2e079404480cf1a56018406385670b12160c3e98d2d1a5e211c23d4155876a34d409a8d1703ca02240678d2b00c2031c69192cd034e1f4c42381550b12160c6968d2f08f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34468f802f208a01bc1ce8eb91a42003400180d502aa046c68d80f71a2631c402f86210506347400882a310c63ac40ee834a82ab0034910800281ab034468f802f208a01bc1ce8eb91a420034001811b1a36047c69780f71a2631c46428d1d0c423a5c18e8d271a6a1e1c31a40d19f3a01be00182a9001a000c08f8d2f050a00bc41e800d0006046c68d811f1a5e03dc6898c71001e13b42b58cbf244e134469a8d2d0ce61ccc69083150f9a078c48c83b2805f1ec400680030236346c08f8d2f01ee344c6388d3109ee460a001c0031a56179c6998d31099a000c69585e71a6634c4006811d0c66346a001cd23005e347c18780030f6220f4822806f01a211ec88e8019099d034600187b1107a01bc691802f1a3e0c3c689800d208a003c69781210ad6132c00c8283073a04f4692406f9a26356a001cd1318e2003407b800f03e6000c0b5816d1ac201e2001cd1318e2348c0178d1f001a03dc06d80d9001e2dbc1ce80031a66178c69884ef06b201d403c8d1d008608f412191051a51000e1878d1318e200342bb800303c6346c1d3906f076e0fcc0048d651019000e00680f71a2631c402f81a708f634bc2768002805f003c0f9802f1f3a05aa001d0f500060eda017c00d01be2dbc0b2802f1a5617941248689052500be0b6800d01ee344c638802f0f62433c8aa402f82da348c00680f71a2631c441e8d25030e0a5c68e90cf01aa19cc268857902b1003693c92cd02be34ac0178155001a162c0688d32801b01bc697815f1a5601b46898c7124f2363c68f92cd03e608ec6938c771a4200343398e09208a1ec469882f51c0d003611d8d2702aa01bc697815f1a56344c63892791b1e347c966829b1a2e07b46998d310b2613dc03c8cd300190a6e0378d2f02be0a166758d2a847705540af84c51a5505560378d2f005e057c695806d24f2363c68f830f1a2631c4966800f03e608ec69081551a52010c27980c721b61ec40468011208a34b41418585073a31dc69383a31a4a345c09e91b682ab08ec690809300de34bc017815f1a5601b493c8d8f1a3e0c3c6898c71259a017c0f9846f02aa41d40468d2d0b0a31dc07a8d27065a0a140af8d2b011a34b42c28cd282ab08ec690809300de34bc0af8d2b00da49e40f981550536138463b80f51a4e0cb4142429b82be34ac0378d2f0b16330a11dc06f1a5e00bc0af8d2b24f2363c68f830f1a2631c4966805f0116387467090750ce6217484880c71a5211bc0aa91491abe34b469a86b50e4a1bfa0aacd1318e249e46c78d1f09c60aba063c04309e6423a037c06f02be34ac2bf806d1a2631c493c8d8f1a3e4b340f981550a3e31dc69080c70ce63f1c694804304762134848909500e2054475c423b8986057c695857f018e19cc2708465098234b469a81f300da055428f8c771a421ad4017851b0a7a43c2063c4c11a5a34d40af8d2b0afe07cc03684c302aa147c63b8d210d6a363c68f823b005e49e4187800f1c122014406907d109620c416486fd07da1c8c2dc853d0a3a17f40ce80c682ab1304696808d02be34ac2bf802f00da49e46c78d1f061e4b340f981551c3a0a6c2024155a4f2363c68f830f259a1304696808d1a2631c4017815f1a5615fc1d2867302aa34c214dc02f24f2363c68f830f1a2631c4966805f001e07cc8139047000e0e741d1904f0536345a28fcd27098b07ac0f78dec8987057c27f8d2a8983057c69584c102be34ac26d815f1a5611dc2bf8c68847b003c0f9816d02d60ec4692402f82be34ac11e8d2f005e130c69a85751a5a130627f9148847b130469992791b1e347c18792cd1a2631c411e81b51a4e057c695806d0ade15a469a8d2d012a3d42261c1f302be34ac036802f1a6a15d4696905f0ace49e46c78d1f061e4b346898c71047a06d46938c77248d00be2608d3324f2363c68f830f259a344c638823d036a349c0af8d2b00da00bc7a844c1a4f2363c68f830f259a344c638823d036a349c0af8d2b00da07cc2b6857b0ae634bc69a8d2d0666417a11ec15f1a56179c699856d0af608f46974151873a003c0f9816d02a2471223dc6790479057e6898c711aa6057c69792791b1e347c1878d1318e24b3449b823d80de34d20afc4c124f2363c68f830f1a2631c496681f31d2208f4276856b1a6a1e84339815f1a42024c19680f500d2345c23d84c3011a21dc7688d2c88f707ac28f8d2682bf363c68f8d1318e249e47488d35098208f423d8d270666131428f8d171e0e024468c81e902bd147e0f6815e898b363c68f808b0ad6344c63884ed24f20c3c96684c380be43d223dcd8f1a3e08ec045856b1a2631c42769279061e4b3402f90f50ad6344c63884ed24f2363c68f830f08f60a0c40690450f62484c0048d6488f707ac68b92791b1e347c18792cd073a36ba068c0d11a490d0e1718342883f0c3480f40d181a207b468b43bb8a9a16e21dbc4ed211d0ed68f88d1a86c708d4020908f04c220043dc4329808240ba14dc16d02d50a3e2b584e522a508f66958d1f047a34741478d351d224b2211ec30f00ca19d42b38dff1a6a16242c78d2d1a660234236906f2082003c0f981ed1a2e344c6389227108a211c81587bb00f20d8c0b6823c851f0cd46ea90e918e1056e14d8d3109ee162c035805f03e62dbc69185e718a6345c2c984c50f6242448298329051e) (ReplayFast.packedGroup 6 0x2c2a25cc10f1dcd0d0e6a68e451a1d0a3e0878e74818334443c8401385ce49da004c2351b62203442386790af2004c6c5800909c61342009c2351b6241143d88047076e33dc03182b31ea5002611a8db1101a211c33c828f1eea425440f831d04a209fc0098f7f0aa600247a982b702161c941a18fce802708d46d8880d108e19e40099095103e201418e857900ca11b4871882b19ee3d4c6d2810b1d8a208481382091dc1004e11a8db1101a211c33c8087011a004c4568d8b1efe483c34b869b09c603047c2828f1eea01642388553097120860c18dfd1cba012c09287a2801319e46da90450f6220ac00483b7104120ae33c8db5101a211c4378821856633da1ddc57d077520263088fda90030cb43658f6282b3056462c84ef09d6139c680415982b2200427a84f11a0d20067ca84f719f905660ac8f968feb37c47bc47eb88de41223a2c7730e8a22623f2c5f30eed1f4e3138e9d211224123e7cfb301490e0e2d18727070618e23e6c3cf0d031e5c34040998ec602623d0c42b08b91cde25485dc8e670a3414887208e0746941be84351ebd181e0cd86068e030a447fd46fd89b640f2364c7630f31191e25a8e048757103437c83ab10d63e8a0acc1591f35056e3ce815a82831b94293849f0ac5018e11a806305d6011c04388050c8e1efc3d787a3225e050412e46c781ea18ac38c86190c2a04bc3ac89111ede1e448ba86d48d8718a40d5468f8e26383c36a86dd0d751a36099838688f3213c23c468787aa41da1ebc79307ad1a0e3cd8682865f0adc149c32f05251a0e1ee8fd0847710ac11d468188be1e3233ac42708be244231ac72d0c6e112a28fc2250a3d04d636c8134850b44fc367840b0509188e3cb92a28c43189c76445af8b2214342cec48311d1105637687250829165e31385cf2135164e2c98a330d5e29243509176882b10543c845938bea17cc524891313091636024848f24ce02822bbc0d50eb2495a2b3c351247514ee5818489162d147e1af84628a3b05ec91844cfa2b62f6c81a445f8f2e117c22e91690f1513360368a84802315d400844c59a02150467f44c390f63982260c32f219911ee06f9150889b27f44e38143150510a608780be883b04544754405a22e1e32064c83f0f66132c064807287e713fc87843cd824e35ca1d3c4e9074d0ed62b98c7487670edc2b58dca874f3b0491343a583ea08b406f843e87470a2c80843a1857a471a1acc22520250d2e1e9828d0852287a18ac3e122cd0bd63718f76855f1c1c8fa42a98da60c1c2c48d5685471b6c70f429b806e0b6416f832d1d150a5e1ff860e852b1b741698306850b0ae41fa428386ea0f34808424984da4a1a11ec6e9061108ee1ba924107920a5422e41f39402050c54341b58afa154429b41a7812a161c6494187941a050c54741758efa11720b7ce5b1bf605c467a415fa1c2057c6d5817f194d057e0bc8173192105762ac853a82b70d6c22e415998b213cc68441558dce19c20a8c79d1afd042636e82d30da503562958ed481a7082c19d8ed91dba1ad476940d18ada07bc43140cb8666326a037c1c920b100be193873706cd009e0848d90802311a41d0400f946e37f2006c551017d001636d8e0e800736646928003061e0ac469140038006003407b8d1318e2003c00283a70ada15bc0658d331a6a347c0da815c800b003c68980d3001a04840138d2d1a3600bc69580031a2e31c40088d1f000a1ec4829904509fe452433991271f25009e0018d171a2615d42b98026800b346c0088d1f0006345c6898c7102ea034c006812101a2003c0178d2b01ee01c403780051a523f1c3398a391b8100468aa80031a2e344c638817501a6348c068800d01ee037c0f990cf0f621ee484c882301aa348474f80111a4d0356068800f005e34ac34487ca81a7003c06980031a2e003407b80df1a2631c40f9811f023610746978d1b1a6a15b406581751a66347c3c3893b1a4d0346007839d01a2347c06980031a2e003407b8d1318e2164c81940d1873a034c0018d17001a03dc6898c711b4e347406583a71a3605d46de90ce819700bc6958d1318e215b42b78d331a6a1a3c0ad402f8006345c0068d130ad615e42bb8d2f074e009e69a80271a65003e0078d98802308dc8d7400f805e000c68b800d01ee037c6898c71001e07cc06a8d1d046a05543d887b7213241143fc8283073a349400880d11a4646bc69080cb0882113c68d81df18623ff40e0808902dd032e6898c7103e6035468e8235001a03dc06f802f02aa1ec48228283073a004484c80d11a4646bc690911d0006345c06591751bbe079468c40118006345c06a8d1d046a05543d8904505063494017800d01ee344c638805f02ea054468d8863089e00420aac0d51a3a344c63880410006003407b859300e103561558d248023022c04480111a42346473782828197000c68b800d01ee344c638808b0112032c6908d191cde40ca068c02f0006345c00680f71a2631c408d8d1b03be40cc692839d089a034404580891e1d03460018d17001a046c68d81df01ee344c638805f1c5901be6898c710086003407b8d1318e2003c0f980c700e20e9c1da402f9b32000c68b8d2703d6003407b8d1318e224ec6898c710b26000e0068d1318e2000c08d8d1b005e0604698402f80de034468f80d5005e0c6c21a8d26805f)) (q (ReplayFast.packedGroup 6 0xb3c7d3402b8caa1b7486186d48053131463e401d81d200741f280e91a8200760338dcd00d600ac00e802900d31aa425e402980d201b4959806701d20ebc01481d90ab6115a034c06900da019c24180e900520d4c0768cab10fe22041188df5112508c6354806a81b70f64118406da56601ac35480e9005211440338dcd00d600ac00e84bd08b21a846e3913e80cf00a4158806680d300a415380da80cf03b4035802901d20d8419a806d00d2019c286815f0b221cb444d4231854e0e6a035cfe901d203b403583cf046247447de88e680d700a4074836101da0cd4035889b11123324396406b846200a4074806b08a232aa035cfe900d201ac1e28d3d11cd0ebe01482a701d23c446e683af01da22321d7cdcd005203a4076806900ce229c0af83af08aa225a46dc467091d1696233920e875f03a4034806702be11542d240ed81d20f8c65940db81d201b40348cd11fd900a601480ed01b60ebc6ca86ad1e7e16ea1d7c029129a16441d78e310c710ebe074806900ce17dc1d7888d0c3e47e4459c2050c79167613b8308805300a448f80e900da01ac033850d09060f6415b82511b9a1aa433489408053167448f80290d42236a014c59d123e24ac01480e910de1a8447c402981d200a41e788b30d524a7c47b402980d6019c00e8029056e1aa413e492b9a7a167648f806d00ce24ac28689650d4216744b6492b8d52247a493c6e11eed243e110879708c503ae075839891df457405248c58dc2054244ec5550731225e6288a8f12e116be82287b12425131e2b584ca895f0aac86b40eb8eba1772074c231098e12bc49380e901d512be26386af0d4225b44778897121e0ebc30f8dcd2582477a075c69f0d4224aa074ccc3098e0ac447780ed01d603a406d806d00d21dbc44e85ed0b9e330425786a10b5e474244ecdcd128916be07488ef01b608bc2638231121e084c2d785f71c2d16be036806719be333c7758eef1db615c475644c79cf623bc661891f098e227435682b112ea16bc67588c48b5f39ec263891f0d5a330c15582b119e625944ba8cfb0b5e373466c497180d2019c6288c9d02e6322a2d7c0db003a02ec2d780cf12e133ee79f894c8b5f01b403386ef0b5e1c9a679ce7b0d521a9c7f44ceb921e01a4033833b191e3932670c40d1eb63e8a477ccc307a6330c11888ef19c20fa449548ef91de33ac25385df0906330c1f486a11a7a25b4474896499d723bc66183e91a7a2532670cd3d11dd336673b823d816e08f2669c0c500e523be6e688ee9987330c6598dd291f339ec47c48db9cf6236a668c75d0bd9330e65580e901b6399a48fcdcd123d1b8e3718d7e921f37344874cc180da01ac32a87130d2119d621391c10ce932fe8ad86808a3f0f8c28f4cb380ce01a40c74ca78aaa4592652c6cd0da60cb493a49598656256264dc40b0d010a8e151872699271d8c8d68f44992339f42f84b7196e217b2267c4cf22b647d2643cdf92222428a642c0911e312a162c29292922b3db421f460d8c1a161c6b6487b8bda36cc3ae8817a3ca3fca2ebc0650af241ca249c04d092517562eb85d500711eb655f8aef081a2b42261c87b0986350c2a28e6a86cf022c0468f4c8237046c22883668d8f04242c48f8a8cbb1b7432e82d10d9d15de169913a8a5f162490343fd812624520dbc1fb07fa06da20ec10300be0c4c2bc904e877b037407885bc854714fc35b4281950a3f52116c3bd0525038e2e785ea8197032c071811503ea10b411640e3902e04540fa8067045a1144311828101ea2e2c21580e28503019c073852f0d8d032e08a8067032a0a8c2bb841d190a025406582810c2e1d643d64281832a0a8c6428c870ea60a02429c56f10a52e0e5c18002990f065403381150546321420e8095019615dc3d6c7ad0d9d321630c861b0eb21e1c36a441d81ce14bc30c861b1ea21d6436a42a3822a019c049841d0a5e186430d8f510eb20a8c36687ad8dba1eb48e94c7583fe05aa638c78b22d21e32635c08b061a41d2004cf891e063e147bd80091e55117e3cb8dc2879323f421583c908bd17361e590088b971d742e585cd04ce0e622aece870ab931a605b86e920713196138815498b3187c7dd4c5381fa37ca618c3d51ba12f6e5ed8996935f066c4d74bdb8bea29b25e3c1fd03752dc623783a909c12dbe04b8b70878305941e983c096a738fc8319054962f1c4c7074b0b83ea4a52573c7130d612b5e10283d303192a3e0bb8c86950b338c6d94a399f9235b42f649fd80b619bc880426584ca09bc01c41cb8336050c0e549dba0162cb20c3c18713b526be20690d486bb173c313835c86370adc3e58300862f0c6c18b8f1492f726bc107897a939f3b5c506435d86ba26b66b385ea92c31c1c46c49598eae1d7496843a98c5a0ea24a5c7130ab106f609b81bc8d1f195434747cfa2061f3a28ec1dd0a390d661f18358860b2d4c18245ff8a4e17fa49dc1f7045d24de2b7910e8e131b5c38448218066208248cc5711c25241629f927c883b019c20e48998ad6273a43bc6e91afd00be08f802e90e30f7c152486f879e4a92435c0f924d5219e1ad925890cb00f4941485f8306499242ec173245d216e0e19224908b1b5c90a48378dc638aa382c6d70e0906fe0fc81be89b3044c26c4831886e4622416c125212520ae0308e809043008456b44d18ece) (q (ReplayFast.packedGroup 6 0x6ac2e786271b361c348a485e883572b14015824b0c1e2bf40d581cd14660ef444a8a6c877b0074922879312460f7411d864083572c0c57e860f049600ac2fe81ab077a2c044808cbb009e1a7c57f86ef11aa35d439343bd8a561b6c58b8aff11d2120c2df865d077a18ac09791fe8c831a0421686408cbb1b6c29591b90b7d19063c985cf0c4e255c8ab88d91d361c8434292508b2f0cec0cc41ab8f261d842e786270b2e255c46c81ab1f223fe439086850cfe3242307cb030056189c12591950dda46a45784607803a02dc8b68e191a1a41740eb448b8dda3da2125c02b160a34f43bb8a370c4235420e6c6e91e6d067631388fc805700ac355819c80570074015819d0dc2122c0e68ac512462bf4519870b099e16c41b28e950dda1c1c5c48b00839b122c0ce802b0c1e07343038afb158a2bf458289f312d2092a303c01d11521e5451b870b0a3e133a125c24b175a181a0e6c6e1039a3f9a125c6070c3e40343868a9d04962c3a245c02b033a1b843ca8afd160a122c519929f1afe29b2245c02b033a2b1456a860f13e6122c57d819b0f2a1b8476f801b0f01122e582900d1e82122c57f41cd803a073438386e10f2a1d4c1ab82af0f122114384874304060cac86f460f8f2a0d5c11e88c9047e183c31ac2e125020cac3c5460f803a1e547d9835716da23243a986e10e0e0abc38482cd0e86425c3c44609832a0ae477e43c98dc21e546bf419d879241dc1e483e507921e4c3b0802b16062bf43048a6d1f6628cc12c916b03391826015879310ee28cc9068ad48b831e4c3b08fb287930f2457e8b050b8229b48ee886f253e28ca2e0cb051246030c8ee45a1803a10ac3e6449d893a429a246d2a119cd115651b87768497191412543f78f2e3eca1e4c02b16062b5457e8b051a7a2a6c1e48b01197609441fb8a3322664a1c53643f7960a2c0465d82511a7a2a6c37487771cf62bfc1488a370c6a0f4c8088335143e256418143c995fa2c1469e8a9b0db60f2451991970dda0fdc128928704b229b21fbcf9f0cca0ae432086ce8793007436d8b051a7a2a6c491824914da1ddc73d874915fe006c32a8b170e2628d4294865d007228dc03d8f3287571ba405b8306867f251c3b942c19a7a35443bb419f8656093436292708057067c355802a857f38a422a8844833f067c578424b86e21dac3a841fb9cf62bfa0cfcafb0056067c5808b050a2639ec57f870d0c3e358c302419f958a00ac5828e7b15fe1c3438290191c6a187c287840b057218143a783f4833b1a7c57f41218b3e3df2015c02b15e1030e00e83c8805700ac57d8ac512422c04581891d15fa144c0618ad51df240a415e86ed14663db430f8609033627cc00e879712463db489f862f0c5a16d41a4915b044602ac23182b50241030e28989011df240a4243848d05820afc37686f1018606747d786090e9e187c7b483f6833b06740cf903a8187168419f872c80572bc40fd802b04962b141d58ad515fa2bfc0ca809107ca00748b582510186326c1fb43ab95fa00ac0fd824b15fe2c0c57d8ac50f2606544468a330d7e465c3a786ed0f16102c1fb424b8ec24a5c32a860f03fa32843af41fb958a00ac35881fb049619cc3598b03160a2b5454d876b075507ee389865505221a447e486cd10fe220436e81fb08763c32125c7130caa1e5c7b6878b0406183c6568ca1006a1d7c925877f0d99030e1b4836d072a29b2015c0c30eaa1fc43c986c504964a5c3898b1710fe220401586dd246a202a125c0c30fe2170443e8793049521f63f880c30f26170457d8b0315fa2bfc4468a330d7e400c56a46bf91d247ac29f86be8fe3030c3ac86b10e261fc458b868f0efa1a442f083c48fe31d646b68fc90c1a03cc07886910f220a4448a46c59ada183468242f383fe1012125caf315ea190c9048a6b22be249454c40c38186092c1798af08d7f465c8f9860485e700748e5853308fe1e4c3b080951606223451987810d7e1fc48ca840b0c3e0bcc56a88ff22b62f0c1ee835f08c6180e2cf88b285e71be4581424b81863f24358824b0e26195434882910d8a19cc3598ac516062c1454d83710ed60eac1428ad48497007432a8fc90e261a44148809501d21b3c92585870efa00d43c584c122b6147c4c040c3849622044448793111a030c57b8a3115ea0bcc8018ad285e72bcc8cb916b0dda094412c86d5112629aa061c793111a2bec44086b315fa2b145818a3305e62b5400e8aff124645ac128825907ca29b41ca83c906d20de43408a9b08160a4c3b683f70186180c43e42f391022bfc19d91eb11d21514179919704a209643768a6d0daa224e1f0875b072922363b083ae9113092c35888818caa1c4c36a424b849622043b087930fe21b043c0488184961ac443fc71323622c5a125c32b04961dfc36e927484970cac43f82d9049a092c38991190ec21ac243fc87f0ec21e4c3c0487f90fe1d4c57386cc90ff102c15c87810f061b34707875b12ba21fc7238ac490ff29d48eb900d14e12056169918b02111d363ca89608a6300742ea85310071156e3af84c5803a205225ec01d11a5115e21b871b0f15115632d924a878b1c4c3c443af8dba1e020d5c79303561012118c6270bd503b63c6878908161bb41fa874d0d7103a632a8713117a1b3a036cfa703b101ae4da8aff1536460456240678066) (ReplayFast.packedGroup 6 0x1a6c4608037052605125ebd1ab02d5195e32b80350a71145632a8f430a2a00e23e1cbd70f8638024c3c987149116ce56284dd0f0e16ca57ccb110b3e2be2640cc811921322e6458cda993727ac0424c999e5605e471c4c6d9c6631b264bc79b0d3e0cba649c5a3167932467bd8e2719ed322e79284ed1e510f761ee879b08c505160af8144990b0e541bc832e828b0d843918441028931de77b8d6b05d23c521a2c103068a434c03847f581be03bc114432f865e1172335c7f518ee19ac67a4c81990233d42758cf0990313bc7114c7f846a018c3da4c6d98da3dd263eca031606273263dc2bd14910c762cd8b24828b3e2467b8f531e56362c18e8103028a453a63bcde909ca33ba638c11d0b7531b667b84e91ef509de13b839a9607168c81b4ab78be62c0a559c8d312530e0449447d39a7a1f4c8038aac880b419420247d38fa622ce69e876f11651f4e3e98e210fa61ddc2f98f3f00551f4e3e98aa19a7a401c3bb876f1aa21dcc3b486951555152e241854a8fa734f43b787d311671dcc3bb87691aa21a8455547d39a7a1ddc2f985470fa647ec4808aa1156e46fc55945478d5a00aa256c653095a151c13c88b29787024c0478306975b09dc3748399175a1d6c8ec4bad84ee17241cc87cd0eb63c7a5b6c37916192c3e3ad837b06f219c424f84b100712c3694089590f1503ae79e80eb09661f3249ac4cd099d0fe6105864c832f065c1fc488d9c32223449a4b0b862248fa560c059099907ce0f989ca945328a45718adf07422b024f7c7951a1524ae26784d7108923be317892a8b97172c2ee426b84ea09aa326c21313dd06ce07c8b0a805b00b40d942818c9a0a023f8c6e111dd004e07c801284d71fc46ae826a82370c9408d493b823a24ea410c035104125661fd8958832f02240cb42a985521b3a429c31310a5229e8e088a6906303bc4184b0b809237721d9c4ed07650e9e02183a6879b05fc1e64b01820e444a013c1e3004d044636e811095ff040c9374afb82fe35ca519ca3314910b568e082d48d7b0eac35e8d0c946717cc51947f19aba1fc257bc6e9015e31b24b4c5cf0c4e25a474d4ac58eb62b1442242e186120b841834af5875608f4170c34705c12bce24489bc95cf18b413d4ad38d4200aa562c4dd0d212af6139839a956b13742674a9d8d422a6e3f2802a8d7f10e421b86be912b0f7c44a49a39a7a268a54cd13f12c318b444d495d884e258213dc79712b909ae07585dd04f609aa547c1d713a2247a538c2731969268e2fb89a294df187c31c476b8b02160c48a460b8ed61da455a41b3806a008416a874f059606cc07a45ad8e160ff406e82230c1510162d68627080929ae5858faa94ab1dac52a4a678bee27120dbc1b7072d28c61cb84a9895212644224a2d873609cc44a4a2b806a1eae2e889808b7f0f7c85e44cf8eba0dec4c0435b86b6133a135c26b0b7d1c4641187aa83f707f40fd443b88761c448fa49898bee272a2cec6e70b3916ae3b1864f14690a063288280884316c42d580f4877f10841df45b38b8e17c22d6c5cf0d85093612686d0886716b42d980f4886310c421980f492eb080c07a497191fa163c47f471f8b1e04aa38ec71f0e3a03d228ac5d10a2925b644482d48b9735742e549699bae17aa38bc2b104791c5638a871701e9259667282de833f1e5438386d7033e0aba477c36520010bd65208788857f0bd43b288ee833f067c15f4961a39e1e2a4aec51f122d255e21583d10d011d162e38744929b408c586494781be3f324a2c7130f21250607080f1044d0d260d48348925718b407a492586a6117a491cc9f198923de3cb845111ed248649089230a8214fc6c149239ee215146c340298052320429f854518fd24866c48f7d0a863dca036c06d03ad23b605b8a2a8057401c01547df864e1e4222ac7210f2101ae6eb87de805700ac0358427238211541f288ec899f109c8e08797234e0ff638584ce87b7109c8e083db0d0107ee45b81b9070a3f5a035c06b0d5601ac582869b03f5007600e83fc923f0074642487b803a21ea48bc01d197d175600e85d48ceb007433a4817803a205a47cc01d1925172e00e85ca91ef00746384265803a0992476c01d22fd1a0600e8680834f00740d34515803a14522b3c01d0acd133e00e84ce91d7007482f48e7803a441246bc01d247104ae00e812a91a7007448b48bd803a49fa459c01d1b0122a600e918e85ab007416a48a7803a23b21a4c01d0691226e00e915a912f007482e4895803a2af2449c01d22d1223600e8c96911300744c4487d803a28b2422c01d14dd1fc600e8a668f9b007446b4381803a0e02305c01d0c15099e00e82668ea700748de474f803a470a255c01d09551c3600e88ea8e13007487d4705803a3262362c01d18ed1afe00e8c7a8cff0074651465d803a3bb2320c01d1d0518ae00e8f508c1f00747ab4351803a0d4207ac01d01e900e600e80388b7f00747d443158f2a1b8a035c02b16062b542df806b0f2644244f98ad5041e26d4115831514da050c4488dd107aa2a6a2dfcb030056115448987610f261f3c578859f136a084c2624455805601ae582845502da0fb469e8a9b1cf610d4035445588aa2c1218ac3770416393418a8a32898b18f48f98726877b196c8f2424ba236094411e913722d907362628f8a8357083c1e3402b8056)))) (q (q (ReplayFast.packedGroup 6 0x26a42fc89b084d72cf4115890f04d631442518725192909ae1fa8ae484630dec3ad875d0d6226042e4859d15820552069c2ab21ae033c1e583df07c20b0404280d307320dec135896900d603ac3ae82b50562039448785eb0c3e14841188b3d180a0cec30542318c76105c1098aee81cb1d7409e8fa7136e17aa069c2ab21ae0f2c1ef83e10582021406980e481d726a44c789a7136238dc4ec40e584622cf2069c2ab21ae0d7404283df0456033c3b383cb05560e643ae90d712ca0b041f082b10cae034c07584a881a7039407388b1113e246c463897312ee1c8406942318ab22922067c2b1055608c41e5839907ce1a0c1668b8b019e02ac36e875b01621f3429680f507be021448a43e7855608c41f382b11d120d721f3c2ab04620e643ad82b1019e1b741e583df07c20b0426a83e7099e3f2436686ed09450fd61fa91df12690fd61fa84c289ab1c1c3ca874324361b321f3c23107c20f9c155839905621d745c584a989521ac21f3c2ab04620e641bd875b0eba1b741e583df0d52243426a42d987ce14a2118c2d905560f2c1ef83990eba0dec36086c302d608c2360c2ab21ae0d7416cc2ab21ae0b62294c6f90ed6111a24ccd5d0a5109ae13584990d61156657286f907cf268c109893485b30f843b383cb05820aac1ef83990eba1d6c1bd83e7004a15642f590a101821e343be82d88ab315649258ca50efa1b021f3c2c107960f841ef8767116a1b3c15583990d621d6c3ae87f50ab217ac1f3892a8ab322d431689610dda156436a847714551fd61e583df012624aa360c6c10fe92276155889c895312a42ee46cf89aa1b64354864f0e5e193c15586a90db213542d483cb07be0e64075837906f61b3a4d1c4471c9a289c2068a2492c3401c251cb3d09461c9a16cc02500461c6c38c82d90a661b4a4a6c5d30bc62516850878c926b26a420689a68ed71dac4c742898e264ab458b86550e260a7c3488fc9150a189c4a282890c2d24c61a38a8f03b12456317875d00d617aa296c52d0e321b32487cc8f1b9e331c0b88e24921b1cbc4c043b780820eda367c90d0d9e1b3416c898101e64a4a486cff5101e1c6c38c82d90b2a4a4c4c0474d97063762160c2c10e9a4022405cf3f0d61182e5148ae08527182c3b94037810a1c4c32a8b7d01d228b4348803708ee0a4c405887e8537357414d40c388ce030a160c90f0ede1a8448682c081d3195438986bb01d21b3c26091b0921f25ac486c74d07b123163b98d3d0ed217dc4d247f5a4e21e2a3a6d0070fe9172e2f98ad2893335742e584990952099c1cc419f8f2a1c1c3a6819e916b1e54383819f833e1e223fac3cb07be1fd2422c7670f2a45723fac9a30eed17e686389a6847725342fc823a8f872b2c8638ab08f572bb40968a2e8f372cec5248acb156238dc572476b8416278a261c9ed135224c456140298f8600a40b884c28e5f452484186cc8dc7401c25a46838dba0dba333cae90676292a2e8cc93085e3e6215ecacd057a292a2d6d06b0ac5155651b8c7c8a431484564452986f601b41d491d3017a037480d452195b22a9451f8e371645098e59d8c7b1595097e1368af4800f097c003826289ab09d409a429b945a196c14d83dc899b2bf42f98b3489472cf42cf8b18885f10bc59a4497965a066c5014481885e45ac3338b4a885f122458c43db8b462be21ecc555072d0ea61bb8845053614a2126c4e11abe4524079824c8477408c4e940858f2e08ec0424151997645ac5a54085810a13340a882210b7d054626683db075229c42518895010a1aa43cb851f010216b41ec815104da02e424084970d02245c216842f0ed614842af4481810a02043cb851f0d5229c444a815104da1d9c37541518f2e02141ec87671fda12043ae875b06a6245c26a81510dd516ce01a84d70f5516b625183d90b5a1332108c719042116b6340842f085a19d4573827b0e322452266c3d9099a0e5a0a9c1530eed14a63ad83dd108913367888273010a128c4954481a50e02141ec86a119090f762948ed487531ab404242938cb61b5213bd16b13a5054e73d92c082a3125c290848081b713fc267408587b2021204cc30106121b749684085810a0ab41cd4085a4860f6404280db04ee026206dc79d0dc50266251808510e202141ec8a2d04da0d4c01b80350ba20a4a042c90d07b2021404c8c9b0b5902661ec839701b602141ec890f06f61d7406d8c9b010a0f6451680990f360f7422e821b04462f5c1d4815102a50ea63cd875b0eba245c8e583a909010a4e64b82b713021a24358415392c217c204cc98109ba1ac2042c3d91a82490c04288c5013102161498099010a054c1ec84dd14590ece34482b682a7128c1ec83970eba054a042c9eb010a1ba46cf4099a4861a0c04c415386f6260457385e8813302640a98293921a1ac20a9c4a302a602642da83d907360e5c4868273096a00ac42284dd0cd5054e04c83d9121a1ac41cd827309460a641cb8ca70d0221141bd8c750b65026635583610131054655e84cc81330f6404c815124820dd40b288b482a31e741ec846301320894752815307f9051652085ee8187010c1d940998f3a0f6422e846303ea08a406c80c30f3a0f6422e846303ea08a406c8099157a24d41cb40998f3a0f6422e846303ea1fd45eb8fe51eaa19742ef8a370132054401581590e5e) (ReplayFast.packedGroup 6 0x1ccc50f426d8b8e12847fb84b309422aca135c5c725124a3467184a10bb9097e1e8825f056d099e0b2818f25160154546425f87a2116c0c18ffa84932a843278249026a12842d484b31251092632781350db22a843b786a90d2e0f3c3978777146e059494585ef1fba18343c388c2844f10ac340421d8ec6242a105c7971eed06de1028658834b109c15741698c4e24420b3c21d044a02ca0a8c2d3055103ae29580d505a200e42ea861b026e1d7a074c509229d039608880590529018e11a80631b61036e28786ed1185034e16882a8816716a404940ada292357c36840a98b0616043c740938e361c6407a40858dae1c1c74a406b99ca18d201dc797085a46ca01bc037095e3a9201bc03b0d3e00dc042861d00d5021601d803706ea1d9c04283cb052202b414180931ad228b2049c03707960dd401d8291078606fc0b4828304920b04042806b0126025406c88b1118e242448d889f12b62204113820b033636744b9406b80760dd43b383cb05220f0c0568167097900de042803b0152189c30e85cf00d60f7c16082a501b643fc30a839b145a00dc29382510d4209ac067866881530214160806b07be0a94803879b07be0a9401d80850caa1c4c0748b7d0d22137c26e894b01520de41bd8ac51d96099c03d83b281531d9c1ca8f4304cd01ae035803b010a02a46b48a2d156a0e5a054d007058201ac152808500761a6c069406b80761a6c160889d015209b434b839906f203ac035825f01c901ae01d80b300d503ae01d869b113a1a5c1608b3d0d4206da054c2ab010a0b0401d869b113a034c6b4879b01b60e6401d869b058202a4072c6a10461036e34b803a81830164170406b8dba0a2201dd20b00d600ec1558ea480d7435c01dc03b00d602cc2e682c101b602140d2826b01820f7c0a8839a8183069404280db00760f2416080eb0182084c07240db807601ac1e482c1010a3574059829b07960f7c0d280db04a202a41cc40db81b60b0a0d2c03b00d6357413a86e5161e0e62059c08504da21c457b80b7126208f2054c6db0ece1d743ad837b07523294059852b00d901ae01d80a90f2a21dc03590090152021442281a505821e6a0d2c0a9203a00ea054c06b054a01ac054827305060a640d24273815200ec160808500d642fc1cd825104e609dc2ff861d112909de13b82c38ee22ba213bc2c304ee45ac5034277858645ac5668ab9135e2cfa054c06b201202a20dbc555005502a61ec81b7010a00ec16082750ca6034a035c06b062a0214035803b0dd209b41e582c101521f0c57240a9815206de405803a815301ac5d6803a80d70aac01d876720c201ac1ef83cb07b101ae035808507be0f2c01d82c11e7e00ac80e80a913e226c457785f5160502a605480e505b20fe2035c03b0ca60f7c1e582c1010a1a94069403b80d600ec0db837722ce27ac5168767077a02920dbc03b054a06dc3b382770d4e1aac3c986ea857b036404142778b9a021416081b706ce094413a900704ee151c240826a836f00ec152803b00d60e5c1cd837906f609cc0db8d5d0c4e14c206dc0db01c908c625a802b0b6a28dc2e841b7872e0e6c139849880d700ec752806a819f10bc582406b80760a9401d80850ece01ac3ca870b033e033c31385cf0f1a06dc30c9089197a11fc2f884d105e5033e160876700d6067c35582310d4a0af401d80cf034a094435684810055033e04282c100d61aac3b3819f0d4a0af40678546846300ec804806b05821d9c0cf86ab04621a9401d83230056021406782bc86cf00ec1cd415184a20542191c5c714621772035c06b00764022035c08505820d9c1b786af007642fc1f0835d00d62b941618643010202142df88bb128e3f2c3328251072a0c8c15b43e186ce0dbc35783d9810a0b04069c0d315c90dbe01d90bf20ee1ac21b3c03b07b10b0e5678a09168226bc55d427784ee45ac59c4277968e2d245a28277238d0af658f8b47159a281c59f82770336476a135c26b15d109de15e8b4684d72ae45a38acd1c6e292a12ec6d30d9a1c6c641423192e622c448488c7127a241c4ad407f80fe14320dec5d30cbd036e10980da81cb111c4d187ac81b709dc4eb40d385b22cf2035c06b15d1033e29088fb1d8e19145a540c195de2ba43d58aea8077033c15590d700761e540608c5716da0e62060c3cb00761a943ca82ab21ae033c1ef808501a6036c060840506b903061e582ab21ae1e5416083e107be0ad435286ad005610bc060870b096a1c8c14f82b10a6e0e6451b84cf1c0a340c79a8f091eb23d2c1b38e651182012c02f82350206107c09284650e21036e3b3894d01b60dec32f40d387960f7c01d879505560e641bd80d301b734444a240d38b8e1ab42ee85c70f2a2dc2060cfb9204a1e2a035cb3f140e2b344d78ab880770aac86b83cb07be02141cc875d06f600ec03585eb0c4e18bc072901b03a500ee15590d706ba02141f082ab0582435c1ef83cb007626c4054c97d126a401201dc3cb0556034c1cc837b07be021416083e1056a435c067889d056208c41bc80db01820dbc3be83f51a22187c180808f037a08ac1b482e307120f9c495803b015223bc135890f18a20c2c9488923046e09743fd87ff2132207c16183410426111c1f88cb087eb251492443e794322b92060c36905722c3494089590efa03043c8861f04d6)) (q (ReplayFast.packedGroup 6 0x127c807822f01de181a1fcd00716710e66322839887eb102c3c6878b0c3e1bb431e84430e550fbe3be92a687cf24fc8b643e1a50a24421efc8d104764af21eec61124950f6e2c0897486a30d443a6408b811645121ecc2b319f219e414e8cda879716a42d043c9924224f21e1c37d1df616821e0c5670767088c07a41518ede054215ec7630f2e0fba0a8d00723ad039612888f281ab1b9c327892d05a604d40a880d501c908360a1820d2015007e00f82bc84d309e413480388483090434642438ebe090c09b88d687530194046857120e90e8e1878e3c87371df42b242dd841a1932060c05b01810a0e05282dc84fb08fc01b827c84db1e5c213826d05050e664808cbb0906094435e4397a16a1d6c08443958d6a1caa1c3c5c7094212cc47c43818bc6090a1bfc0df01ba10fa1bdc6a700550de64e88f4686ef0d4c138823c8603163c8904141806a02dc0a088ec84cb099418043758c921ae21b8c49f09620e021b7c33508910d9e2fa89aa86bb16b42da435180062e0c1758de4869b278c0a1898e869328dc0678646867b0c14474431d87b60c74588431b86fa10d47b543158ede475c8928a8285b30dfc1d142d18e2a35ea161cbcf11b50aa6167928e853710f4210429585660ab411e4031803e00c425d901681531e5438380a9055e1e2410184208513401c459427f8f2e109c3ba86df12221c7c3c5424586a6091213bc79715321e22136c26d0aed09ce2858da484bf17dc4cb42558536317a123c5f7137909161f18272832f3a3c0e940b586a62e2c0cb40af8db60b4c14a80b5015e0aa4047875305aa102435f80930a4a1b4211dc7451165066e01a81b8832f1e5c12a408580f602140409007162505d63ca80a882b7102c8574081806e401c04087d3010a01ec3b78a810e922cc446887770ee613343a38769165e188426d8b2718b23d92040c07b010a02040ad876f02ea065c107900508160abc59983c7257213320bac07b010a05d20cbc07b010a27ea0bacd3d1551056e03d808505b10206803807b0102021456e40a98dae351a042c745006e02a404289f714ee1d240a189bd0eee17cc95c8af081530cfc244874500f600ac0428e7b0d421ddc95c92c0810b021469e833f23f62a7a042cd3d00f60cfc244802b090639ec35085df1555020603d8a9d00f6020405480850eee0bd403d886f11fe1bb41f1867512e223f421582890ed2056c19a835f069a1ca44b188ee82b71bb41f1825f08b605d413f828d0d761ccc112867d034e49a2054c07b01021dbc04288ff0dda1ddc11d86ad1cf60a22042c07b052602063bb808100f6172a040c76f0eee0204042807b0f2e21bc18d88c4810b0d4c3cb8867106e056c05483e30d5a28ec04287650b8e01aa040c77700f60d2416885f3005602040cd839d032e091c12c8244848f23f445c8246832f23fc37683e3085609dc12c91a9032e293213bd1a90cca19a432184830bbe2cda0cdc081253e34f451082771445020616883e3069200dc040842b11fa23fc376819b119a091e1a5816506b223ba0cdd1a91516065e3b486430cfa09fc50f4081806e0b4403d87770be600ac04083e306921e5c0cb8a1314f2233453d8a77025a1d9434e8a6b0b8e104433a87370422156c1618387048e0ada0cbc3e30cea00dc3cb8197141e27745088a1b06ba167c50a872703361bb444390d4832f00dc18a81971506279c545859f23f623920cbc03711d2120c2ef819684ab084413d4197a2d609544748487009e2a1c4f28a53119e46a48cd83710dea1bdc172833d032d0c5652e827714b50b461a48777006e0b4447f86ed0bee0d4418a89bf23fa260a18ad1a906290d464cf91a913290b4616885f7253e104a1a4c77700f60bd2197c5f300550bd62f9854685a300dc16840858f2e1c1c042811305e90c6e1a983e30d620204197802306a60f8c15b831b0f9602ec181877d0a3d09de8fd88e8848b199432192b91545056e41b8df910ce0d840ad8277056e1a6c122822d031d0c8e3508a82862b27548fe898c860b2bcc4da42f38e4a209216cc8d10e922a02168ca550ee50b0e1af834d060a03d2133c66104cd0b063b29102857f1e743f842a98cb60f7213dc3e304f50a961f18ae6853713a462a42918c5a3db2144cb4323522c72141d2850f1902a63cb8427059648f48dd865d0e1e02a478b411185a604440728021004a4364141875b20f642d2141c1090d8e14ca13bc96f02b63f94087870c84db0b4c40a840723aa16241a4426b8f3a0afa133c489005509264278d3682a70d44444845c80f71a5c354807b1542054c1248d5d04da479a124c1530ede2a843b18777146e05941408155146a203c79983d305423aa41334153a00e1a94124876f15421ddc5198ab7142e28dc0b280d38676112c102874080f701ec55087770d5209ac445826d0bbd01ee13b8aa10ede1ddc03d81530d5218840b286e70502055440783d31e661c0c144407b8dce1d8c2d481350c9e16ac14180d309561cbc51b81651e6601ec43d42899bf20b82141c5ab0c9e16a43b186270b9e28141bf84ab0e5e17a213bc15304ee092435182830ee61da459b8b15233a2912141c7730ed22b7a13bc24915421a943b781650eee2adc50b8a3315ae393213ac37d078109ce110846284931aa43b78aa104921ddc21588ff12e21a948038a3707a2) (q (ReplayFast.packedGroup 6 0x9478d82eb1c7e3a4c3e28f2f10460c4c8ac40539ad61514024805302ba03dc06380951e4e11a424740c7866a336c02f854501fe021c0868ecd02da047c06387b30f7642443df88591d7a21b42d381c105c61c8c420811b03b63c84818872881ef014c66d8d6b107603da0aec05319b63c6c6b583150a8a1f04426885710da38fc49b82e305ce3bdc7978f15047e200419682db1e4e1acc93e40539ad605dc01280531dee15140ae82b31e3638fc3e087c720e2216449b8f2f1d26226479241779ad605b401e808302bb140c7958e851e49047e2b7856d1e5e224c796411986f220ca08bc5450b1904366f0817d1e5503de3dd88648187017c0f1856d18d6424486840a382fe3caa01ec0a31e520d740518f29007a3c8c061840519b629fc3d8883d20a6226479285e71c7204647908db71bc1030e06181151d9a03dc79285e71e5605dc71c40f7807a3c8c08681171ad5030e01e8f2301463ca466d80f701863c9207bc5e7193100f60518f29007a15bc2b5811f1e5d00f6795838119b6105c01e81c519b603dc0ae8e39077204cc3e4415d81ee3b3416e81191fc21edc8684119838a44e47618e8c81ef071416e80e101ba037c32e8d6b10d61ec441e905301ee38e489c8da31d1903de0e2875b05ba028c79480e1077204cc2f38d111e4a089410f84c7244e0e943c384651e4e0fec74e815c807b07143ad875d05ba028c79480e101be03646038f2106ee35ac08c8ecd022a1c1466d8f1b06223cac01e81e703d63a3471c85e71e4a105c43587b1107a131c91384651e4e0f74121853d064100f666d803d010e0b7407b90da876f0edc794437781463ca408783e6838b028c7948f2b038a35ac08781b284fb1e1c79741c5880a336c795837701463ca413e8f230826326474281c4882709f4791841301b203841bb80df02323b343828f1b080a336c79582dd01463ca44358bc90f621eec17182eb05ce212442c8ef71e2a421c7b18f2f0d661b2c4828f2684fb104c06c80e106ee037c08c8ecd0e0a3c6c2028cdb05ba10d413e8bc888270364070837701be046476687051e36101466d82dd01463ca429e85410a8a3c9c791925d0d66104c797856f06261c9421a886b0f62218437f4435880a107e66d8f2b082f05fc6f044138a7a0ddc0518f290a823c9c3068c071285046608c8f2a8813179c71c440581463ca408a83e79d9a0ede31b8f2a870304547668119814618dc794411781463ca42a281171e360b741c08f2f126e21543df8118870301940518f290ad6151410381151d9a045c78d808716021ef408c43219e363bdc19090bb1c7d0de641e889886ef028c794835d9e5a0d1e3188f2a84fb0b8c17582e71dee3c5402d866f04f90c8666d83b71ded0c56848886485bb028c7948f2b09ee336c08a81b38c6e3b3208cce3f055a3bda051c113023235ac66d81b30146453a14ec27d1e290a5627a84ef1e46047e0918f248147028c797811d1d9a047c0f181e11e5a081e3c38f20838b179c792411f8f6e1fe43d987bf0f6244c40d9811919b6047476681131ad6047c78d80f701be37840e48e4f1cb2085c0098ef705c6110c78a8c83047e3c841f69173103a3a320d9c11919b6047414a8ecc81473cac1038f23023e3c6c189811919b6017c0898d6b007a021c08e8ecd01ee13d475387b101463cb42bd81e310c5028e07b811f0232044c6b5811d1d9a081c7918cdb007a13d4753829d0f6e1fe43d987bf2122060402f8f1b01c2037c60380a31d1a07140ee81b30026028404f82171a963c9c78a853d05c6110c2bc860d19063c8479283fb08ee13fc7ef40a38f661efc3d882071e46047c78d83130232336c02f81131ad600f4043811d1d9a03dc16e8b0110c63c840ef8e390262028c2a18f270c22488c0df81c100260b861ff8f148147028c05082e7038232a478a42dd822635ac08e8ecd0f661efc2bc85751e4a3c9c68a853d05b90a763d987bf1e363bdc7278de0840f047c78d83130232336c02f81131ad600f4043811d1d9a03dc603829d1e4a15e479584ef1d4e1ec43d987b91602218c3df88231e42078c0ee81df1e5a3a3471c82e11dee44bc175820685c304c408c811d01b21f241dc838111cd0b766398de0853b11bc08f8f1b0626046466d81131ad600f4043811d1d9a3cac0c0829d0bce38e416e85751e4e15347e083dd0bfa3a344a98de085bb077c07b90ca853b04747668f2b0c663cb214ac17b1bc108be10789788433088404141af8c12075a0a0c165062904ee20683e681df250423d891f225204ea075c2dd12f502ce0b880e880db4af473d844c80cf02cc3904009a2da00244968067028203ba033c0b703ae07c400485a90c9e3c7c3b1892d01d601b465081390ebd002637380090432087c0d78f1304e202dc0eb8561075608f4384852300ce0b840d6888c835f1a9c1178295035d08be1388716835f002435284a5068e087c05b86e7035e08bc11e829d0d520d741b89010845f1f4c00486a5094a0d1c10c816d016e14f417181af075608f41908fa1053a1a5c1fc88a9045e33e40748d8c845f1e7c074822e835f02dc3378269035e31a21a3c49f0ca23192117cd850cf235aa004c6a506ee12944e885c101de12b41178fad146e3eb470c80b70dce19bc11e834705620a7434b872112920022117c3770d520de2077c3770dce) (ReplayFast.packedGroup 6 0x73c3198ecc810f154404a861103fa0f740da8035004a196c80d80bd01263e2a019cde100a6025c0198ecd03920a7400b8f2d0afa021c746861101c638e409287ef0a7a28e2071c1d92445021e0198ecd053a3cb46f081c9002e3cac161820100921f6416e40498fee0c82019cf2b012a3784029803319b603e40248f2509de21ac0438e8d038e0f340be801705b63c8a043c03319b6014c79580491e4a13bc43587b7106a1ec441e850f06863cb430880871f823c8c7518e7b0bf5021e287803306863cb4308804903ee005c0e087e9244617b2024c50f00660d0c79681f7007a069c2c38cdb1e56025423b80491d1a18447058087002e07043f481b90376488c010813705ae063c4b680ee810f382c0fb80950bce024c0c78a991275012623b80f91bc2071c1e683bb06ee3c8a019cde100a600f4603804908ee021c2808fc502e6038c17f8e3900663a341398d0e80673fbc32a809503e2225c01982d105ae3e9a043c049062a3c8c2c280971bc200f479480170a8a07040e38e8d1fa6247c71c80871e5a345470586110736115c5e3408781fe15b40434033a29202540198021027204dc2f585151c150c5627e8055086901260248f23062a0e02024cf251e560e941f38e391bc208142738393009218f21f3cf2b00a600f40c1808300aa3c8c2ef8bc0874b142c1c0439390ba3f8c91643819e56378479480170382071c7468fd3077222dc2f642ff83063cac01e91490106179402a869f0bba28da14ec6331e55038e01e81730a9a16148a485cf053a038c17f85bc8687336c07c80c685ff3cb47958f23200e1a643498a37099a41a411d8b0509ea18cc66d81831d990a762fe8de100a6179c3088e391d1a07941a141f9807a13fc2a881738b0a16da094ccdb022f0acc78d40c79e563c9c06380cb8c623ca2063cf2b1bc2336c01f8053007a15f406385b709c601cc3d8883d0a0a00f47958f23245a0fcc79240c78afa378401f8053007a301c29e85510a9a153c6b58f2309ea01cc0b987b1038207240e3882720a63b34746885d123e3b3c71c830b0882398c6b38f2107da07bc20d4071825201ca02dc05b09c63bdc1758f1b002e378402280530e7e0acc2da8cdb0a7a03e41c9405b9dee0bac78d80171bc2011402985050e7e0acc2da8cdb0a7a05ca00bc0cb1e3601c466d8117002e016c029866f018e37ac17182e70539032e1538017802e01c66f080cb024a38e408b8f29007a39fc0c183e6802f005c66d805305fd005e1c08cdb1bc2032c0928e39024e3a340fc8017022e3ca407f8045012e014c01e8c770e1201c43d887b3107a1efc63c8f27074a16142638f248197045c7948de1008a014c7958413082e032c66d8ebb10d510d68a481c5a00e071220fc4711ca23f22065cf29022e3cac2098de1008a014c20f853d02921f5489883b908e237841ee927312663a342fe885b1a9a3b340f380cb1e41107e79480ff1bc2011402987a6882f13ac1bb8f2488273ca407f8de1008a014c79385410f4d045e7948f23022e13c479541179e523c8c0298de11d7a1f043ec80ff191a005c08b44058bce06321fdc69b22910eee04a8de1008a014c43581730a7a3f241ee85fd02fa3a321dcc6311e590e96271803d06ee322c39f83ba8703336c77b805311e23c6a034d007070201642a9847100d10e06803913486f313ac795437789c611c48a4803d06ee0de479483bb0d261b8a1bcc59109c6031c8038055096d0dde271914908e21534063900700aa3712043c0871bc2014c01e812503da37cc72b830b0fc2247c3df8c731d9905f66f081c7024e1ec43d991310f7e068c6f081c7007a07a40f38f2d1e42161c386867f02f90d7671c8de1024a072402280531cbe20a43f043339cbe38e216ecde10386049c0298f2b05ba323466d83151e450c866f0812703ba1fb40d185fd007a23ac1908f2f1e563f047918de1024e014c1618c8d0c661f54796883d0bce3c942bc8db88643014c19383331e36095c790431588e201542838e5285bb378431b8f290586040431983cd1e5a3c8c2f38fc11e4a17f4277851c858707746f081271c720b0c66d8101105a0f343f68f2303460b6e2fe8fc0858708140c68e391bc2049c0298fc31e463234139c7e30fa9095e083910c848748b48f18c8c847f18040d142278a7a150425b80591ad5087e0218ea683eb13d479541e389de3caa0e2c69721b905f678a80131e3505de27c857f0b723f1c34987ea818f031c794417390d603e46c9415d8b1e03d20abc83d20a6132c00b8156829b22944dc4049913201242a282c2823f29fc29f84691b921eca086cef700a6336c39f8f1b05d603a207bc4ef08da15c46e5886a80a7107c6f0816d021a3b3479581731c723f4c42f80531aba075c1138dd681471ce42da40539bc2014c794816d1e5605fc1398cda80a7028c07b8f2500ca014c0868ecd02da00f4114822b03b607c40fb81f508823a347968f210112107c851916f05c62c2c78d40a39bc2028c0b680531b4a138c0868ecd1bc2073c74681270112070407b8f250237019401e8e7f055a3c8c77b8467009a226441f87fd205a1e8c2498257029903de029816d083e140c6d240a38146336a029c0531e4605b401e8e7f083d031e66d84f71e55014e6b580ff02da00f42a2805309c613942798f2519b60ab404182b31dee))))) (q (q (q (ReplayFast.packedGroup 6 0x336c02f84ef20ea3c94416840880b7138c00a8d6b1bc2072407d800b1e460044790831f03c23cb410280191e4e023401e8055010606342f38f2500ca43043df82ad00b6396200ac00b1e463cac7968205007a0054271808b19b6012479485810aae16da045c059007a13dc2778f291e4a155c0bb401580223c8418f81e11e560064793808d1bc2005466d805f007e0404044d04d1d4d00560058f231e563cb401e86371e5216042ab873480170044790831f03c23cac00c8f27011a378402984830026336c00a80610016019471c8f25010e35ac03480890a7e3ca42ef85011239022600c8f2708d237840268053091e20cc41c88490fb614640a485fd0382070c7ae8e8c810f150c3f7401580323c9c0468f2b00223c840f0831f0026336c6f0801509ce3c940348d6b01f6150c4f090c080d3138c79682051b4a179c3a0401580323c9c0468f2b00223c840f0831f0026336c00a8057820e045a00ac0191e4e02340f0831f0026336c2348de1009a014c83a90c11de21f64862907d0fe6123c29e85431ad601446fc8fcf03820b8c12b8c8d1e3600546578d791e29004e02f84f50202413410f40119e563cb410280191e4e378401e8203076e16043628f1500263c8c02684690022336c0c9805f09ea040410f87b10f66424442487fd091e150c6b5808f0c563cbc0458eb303ba077c2fe8e8d1c7206fc09884311a2100466f080131e463cb400c8f2700a600f40088f2f1afa18ac6b580910a861fbc0938e8c802337840098f23009a3cb4101803d076e16043628f15040a006479383190022183c048808f1d1a07444478d6b10ea150c69f401180323c9c78a86b51e4600f478d850b055a3bdc8bd881910a2004429e85b680273cb41db801319b6141c101803d0b021b1478a82ad05663bdc78d827d020e08dc00c8f271bc200f435a80d71bce1c8c8a68d6a80273cb4101803d076e16043628f151e560064793808d1bc2014c080801309de0a547928f2f0bce0c6454a8e38802704046f0803f1e5a080c01e83b70b021b1478a8f2b1d4e1ecc3df80571ad6072404f801318ee0a9c78d40578f6640b43d890991bc200fc101803d0b021b1478a80191e4e014c0478a6509b218ac1ed860f05c6070479788a506163c6c6bc82c722f600543eb40499e56138c2758da5080a3c9201aceb71602206a019cde10392005a00cc0331ad6015c028803500323c8c2a984fd083d006604381c1006a11dc2c280191d1a012479681e91bc2049c0198d6b1e56014c64687d52262068c2fe80690a65021e0198d6b00ae01440248f2d1e5600f405d80698aa2032a01ac0331ad6015c0288f2b1bc200f47928069017614f42a885531e5200d4791406980923cb47958f251bc200647468127006635ac02981c1048601a4791405780923cb40198d6b0a1e00f46038cdb018e038c0818f291e3615f42a8873b0b7501266f080191d1a049c0198d6b1e56014c01e80870a7a15442a98f291e46012405b805719b629fc08287b315f61ff40e192af1d9a3c940fb80bd0451015e04380331ad6154c79185511e5214f47958de100ae00d47924057810e00cc6b58049016e3cac2a98f230aa23ca427885df00323a3423b80570a0627ca02bcf231e563ca4278853d0112378401e81c31d9a07dc11481831c7201840f2850305663a4c78d88531e5d01260198d6b010e154c2ef8f23007a378400c8e8d024e14f42a88f2900ae02e40e080491d9a014c7958c8d0fb61edc53f8cdb009a13c43ee883b091e11ac9578f250faa44c430f850f0c0a140c0d182ff03ca38e202bcde11e560134278805300a2015c66d8ef714fe1ecc3fe902d255e12540a58f2504b2261405ec5e7031d021e2c38de100323a3409380331ad63cac029803d010e3c8c07780bf017a3f3c0e0802519b632341e685330faa03142fe8ce881df37840438f23009a161c00c8e8d024e02240198d6b1e56014c01e82e301de009402880570a6624cc66d8ef70bfa1acc02f84f50a3a3b340d3830b059a3c5411b82c5102642443d28a7f08ce3ca40fc8f2481df021c791860d0b0e378400c8e8d024e00cc6b58f2b00a600f460380bb038232343ea913100923b3407785371042493c2fe81a3018a07940f38afb1c723c8466d8e7d227901266f08f2b00323a340938053191a1f6431b8f290092080416140ef8d660704746803d180e074c1d781a7059a3c5483687851e41021e01980691ad500d608c92ae803300cc6b58f2b012a00f40438f2901de3cb42c3861103fa03d46ab830b1e4613c400c81c1199606ec0108035026e02ec05c88091ed614f4171862b064a3cbc78d856f05e500660438f291e5600cc6b580ef1e5a161c3088d571e4613c46f0804d03fa00f404a80f500a604e471c8125191a1f543ee9099107a20ec9158f251f92382c29e848f003205cc07c8bc682e71acc18583ed05ae0b2478a4139806635ac79580871e5203bc796922301f3073c0d940ef810e0d1c79440e399b604140634087806635ac287803d180e15f42a880871e5a038c0e08df901763a8466d80c7004a040c08085351e363b3436e84591d9d038e07790ff007a00cc6b580871e5a15442be850f01c637e475090eb19b6031c042810314063c6c25f8cd681c700f40198d6b010e3cb40718f2a81df00f40198d6b010e3cb4795921b01c7) (ReplayFast.packedGroup 6 0x401c4fe85bd0022043200ac55721e10046000801509fa002c766803d00aa020c0c18e391bc2049400c8f2700223ca42b4808d00a6048c15682b31e5e3bdc78d831302161c946f980d703da07ac78a8f2d1e42162c38640158002140c6f08f23009a0064793846900223ca429f8f2b09e2123c41c87db00163b3402985df136a2bc40c1855f1c7204940178c8c8023000428080111f8e01540e2401180320004280857f00163b3401e8c0721e2201c370873d0ac500060058ecd1e4a000400880150a160f9a00acf2519b6078c6f0803f00323c9c792805300ed0046008800b1d9a000479284e307ce322a008cf290022041408581288023002c766800100a6378400c8f271e4a489c42387bb154e336c0c180110382005c6b581cf1d1a049c794808d023500460008f2500163b3400c8f271bc2014c0088f291fa6336c645803f020a01c2008c00b1d9a000400c8f271e4a11b46f08053007a3f4c66d803f1e5603dc2778d6b244e032426c88430ffa3c8c41a92af0a7a17ec8758080800300440008de11c72049400c8f271e4a11b42b8806500163b340468049244e00cc3f0884b0f7e246428d85fd0d66014479686011d1a00540e081cf1ad6011405080fd014e1e8c78d82e304660aec8da8f14802b002c76681f103da378409280191e4e15c4046805303763cac1c984eb1e463ca415984d9002a3c6c6298d6a80a33c9400c8f2708da15c471c80010092134c01987e11096146c32489190bfa1f9c41787bf2086489c0058ecd007a07dc028801d1e2a016402b87871e42016c74681b9230e2f1a02dc4410dda3d243b6867c80b3070402d80591d19016e0e0800b1d9a378404881cf112635ac78d804501fa028202cc00b1d9a07dc01e801d1e2a37840928f83040d014679280191e4e11b42b88e390002012426980330fc2212c28d864912321f9c4179227002237840928065011a3cbc45286fb0cee0ab477b804b0f4608e402891231d19015e005805b1d99014603280191e4e02346f0812508da012c3d1823300163b340fb85711096146c35989190bfa138c01e80511e4207ac02b805900b7257c1bc8f2880b33784025902d0f7e002c76680530382073c0a38d6b04a6029a02bc44108360fb47d381bb00420862028c3ff1c5d00ce00c8f271e4a38e4000846d0ae200446f0812500ca002c766808d00a6301c09f8e55227236dc1ce8f2d1d1a3c841568ef7009600cc28d884d0f4a08cc11b8f15052e45d419583ff22e61144229809905f21e02019c03d012218ac0058ecd0032301c35980328093378409280191e4e11b42b8800b1d9a014c01e8c07107e210c4258fe10a3604fc72a91391b6e1acc1ce8f2d1d1a3c84048862b0067229414b917507fe114c03540119c723c9400c8f271bc2014c66d803f002200cc913401199b6078c79240019bc238e400c8f271e4a15c4029853d00023c8c2a18d6b0022336c455804d08ea00ce42188471fc21eec6698e568023378409280191e4e15c40058ecd00a601446fc828f03823a3479581e509ce32340ab87d4800338e40008f290a7a3c9401e80111ad600cc66d8507028900ce00c8f2700a603dc79540119c720004794853d00323c9c792857100163b346f08053180e13640e78e8d03ca00cc78d801119b600fc0818f2b09de01cc0ab87b08067016417e84590e7616d48f68507031d000629e8de1024a00647938f2508da01940058ecd011a014c01e85410a7e35ac7918059097233b414781c11d1a0794019810b1e360bdc17d8f2b1e2a3bdc00082371ec100ce0f28de1024a3c940058ecd00323c9c01987e120b6410c1d481a30616180479681f70cba163c797831306323c6c17b8f14806707946f080531cad00be0e08c86802b024401e830b01ea160c797831f06320b84790400b9e5618cc00540118a0e028a005c20500323c9c6f08f2d1e56002c2b885751e4a3cbc00a801119b600fc75387b120a6179c1994011840a3cb400c8f27001615c479285691e5214040088f230bce378410280191e4e014c71c818d024a36940438d6a802b3cac01e84e3052a336c74985e7004a06340414011880a3f0a005cf2b1e5a08140058f2f002a0a5466d80111e5200cc0248d6a8023002c7978f2b002a0a5466d805700223c840f08f2d040a0064793808d007a00bc7918fc3031a08042f3801d1e4a3c5418b80650fa2208c15682b31dee3a7c78d402f80163cbc7958015052a336c79684e71e4a01a46b585e706b900560058f2f00223c840f08f2b1e5a0064793808d1bc200f40178cdb007e040475380890f661edc18883170f7e1fe478d801d002a07f46b586371d1a0bdc79481c3079a2994791402f80223c8402b805b005e0c4408b405b9e5a01947928061081100be796800b1e5e163c0088f2103c20064793808d1bc200f486087d110c61efc41187f3002a35ac0478051005e07040e180b91d1a0b8c0fe80f5064e42cc78d402f83c20064793808d10c61fcc0298257022d00560f08de100a607240198e5904ae085c1718f1b088200ba005c0111e4207847958f2d040a0064793808d1bc2014c376831f00163c8c00a8d6b008a03ec0e4803300b6022466d8fc3031a179c792806508da175c77883d90fe6095c78d408980be022202dcde1002a35ac07d80111e420c7c0f08f2b1e5a0064793808d00b6)) (q (ReplayFast.packedGroup 6 0xdd4172806280af0b8c4a8805707fa037c1b2810d034a02a405f8b19033e1a6c582876307f23b1c59a410d80ae0b8c59d8021159600dc544836d12a20ff406e80df0e161e5c6738f8f08163e041e0849680af0b8c59e810d00ae00863cb89111ffe109c0b480a5106218bc0dc91790041015e59d8797006e2a24565836d00ae0e8406b8b34821b00dc59e8a89021a2b2c0648259166a00dc544836d0c9e1b643548285160a1bb42ec410d806e2cf45448911084e0f0c30f913f15621bb487e810d166a168c3548b0480c71a948b58b34806b018c01a401380c6004a09fc0630839009e031802681a3018c068413d80c64ad209cc06321b504de03184188267018c3d4413180c64302094c06310c504960318ffc823f018c81040f981f230f208dc921016d0406536848914ed03fe35581010236401c3c980ff2212270a07fd20501fd046e803900315b5046635285468203401c59540ff81fe1aa408040ff81fe04648038b26823300ac73d87450d422ca208bc59f021b18f4102872b066a117a085c37d04fd03be21380ef07c103fe07f8105a00e2cb2080c0ff161200ac73d8697160d03fe357837a81f703ec17482eb183103ee5f682e717dd03e600d8b9881ef1dec2309080813b0ec4099813c807b070410280b70852292404e803c81c72e945a78179171900860dd81b90042038a062c0c50c75036e1b690b10b3e04d4241886901b61c9a077c4270f2e09b4169878d23aa02ac20381fd0125039e8cc921881af1a5c1fc4085a00e2732041ca7d13d2027450e40778c6e3e92031c07700c61dcc3b488ad15a61f94031407780c61dcc3b488de80c7018c803894e80e742d41698385080e10e402840638f261d843c0803705e1009639381d50c71007e94f833f0906177c01b876f0ee61ddc3b4832323ad00664ed8a02801f2e8c5cb87251751000635686ab02da000401286a5075a109478283bf0f3a00647f29299001e249c00f8da902d6057a00fc6ad1b2e230406b40198d5a1aac00f80250d4a0d843ce8441038209ac3e78019096a28dc644802a804b0eb421284231e0a0d843ce8441023a08a40e08bb304d610cc3528153084212d42bf900300560064636400f87be003a000c6ab0001006635682ad054228dc6d2906680031ab43ce800102da007c8ae400181ce05b435580010d5a007c0af83ad0d361a9400c401f8eca28dc61e401983fe0062000cf05003e0a8400086ad02da369415686ab06c2045473f8083004a230403b825b00e61cc46c58f031ef63d4c0318f8880ef0ab4356816d1b4a20dc08a808300460b7c0128e7f003e1aac352802b05420d8429a8077010a03bc07b8a1d147e292c1a684891bed03de4428351028629ca077ca0b13c62d444f640779b4a20dc1b0844103823d542ef8076803f05b4356801f01c20ff2073c42b0759016e01b805a81c70b540cd840681b323a44b3403980721d4c94e40d7990200aa05bc0b713f1005e584801714ea2b1c10689f4819709c45e140c99512427456540c785520292062c6a1146d02fe06e80df01b20d9421981748147028c45e82770e3623ba05ec19d12d101de7e7892100ee419a05dc34d143902e60fb815c816f270453e8b1b03962b22053c22f1355028e07080e70e3209da04cc30d046e0682046c03707d5022e222909d066a09448578302802f0dec00b89bb00561ddc479825100f6388451b408981fe31e2006c1130019021e08e8a4081030f4c16c407d83f62f1a03bc247163101ce2ef8a3680e3138c4c3406b8286464a034c2b91f3d018602085af0745016e42783bc80b3069c347830080af12345c44055939e112c577405181260732026d0b900f5005e01b8011809a266c02889a10022005a026c04d0d4e2682026c04d04be1dda008c05113421a7c4ce86af13263b1c4ca8997002201444d087930581004602889a100221044377812d00aa25fa028c05100b2267a028c76f00ae01444ca89970eee3cfc8e640598d3601f202bc23b11061682028c9a100fa265c2cf89a10b8e014402b877d162e143c83f886880af26844c880511f4a25fc36e8f7680ab104465d82511202191435c82a30e520ae44ca833521d9014e5b78f0080a310443b987770e8e17cc12f89930dfa3cfc79d861f132a3eec4cc404d809a129c4c9404d89c605443bb40498ca219c2022c03714ad00f695e80028067401c543402f8596108c203401982d604cc0de40178d56267a00ac43b0f2a1b843a1829b0f15004634f899c801702dc0d783aa800b040c8bd8041213d00060028001001613ec791400b9bc2014c0088cdb00323c9c0008005007e138c08f84ff1e5100160088cdb000a3c8c0fa80051e46000400c8f27007a002c29e853f21e23ca2005c053000a177c6f08f23136a00440c7816102c6006479380151e5a15cc2348cdb007e002c766848f106620ec42487bb0a320ed443585fd1d1a39cc6b54015800a3c8c0088cdb0002014c2f385e1031e3cac2ee84f51369001600a8f291e560ee400a8f290022336c79584f7000a000423780191e4e014c2f385e1031e26cc2ed8226800b004466d80151e52041400c800102463cbc2378de1007e002c7668053007a14f479584f700e61eec42c89371e3618c479681f70bce162c671818f0e1200140a64015800200f4878803d000200546b5857f0a7a) (q (ReplayFast.packedGroup 6 0xbac074816d00e101ee5ab8bf709de2ff2037c00d0d0a01ba039cb9318fe000a037c77b0f15013e01e85bd0b6a2bdc0898013185e304c63f8b86802700ac2f992c6801b00343b187610eaa2374358400d80ce01cc02785910ec61d8435884e309fe01f402c806f001a004c08180750f661ee43df882300fe040c29e803d0ef6118471f808300f62f745ef8b730aa20e9c5f04083988631145bf8551074e311a03dc765088601da01ac25914d1004e3b0803d0ec61ac429e84ff09c6019c0278b6116aa2d7c5b18b57020e309c18881e100f601942338b4d0aa22d942b883a9006a04c408f9071218a212c9368491025a146a006c0670ec61d8435884ff00b2004c006407f97ee2fcc5e881e11d6e060409f872680df2ff45b48c4b18be2f94081831103c201d409c87b90af215c44118c6f18c63a7c6f78c1e8027006c5fe8b6918962f94188844300de2ec40bd8aff170e07041718ea0801b013c5c88b9d173e2e6c5c78b4f174a0c440f084430302004c57f84c90ae20b8c17581c1174200340014059807a30bc00d8b96809f01645b0804f16ad01f6102861f0b2218f203dc7650ec21d8c35884e3007a1dfc04b82eb1c7e0c243e0909110ca164c5b440738ec61d8428286b080cf0aac07c4059808601045fa40519c962e6a026c765002d00f615880f8807730ec2768c3680570dec015803b003e1f4a015c02b0076007c01d80370c9e00f4528804d002d00f669e803ba00e2c12017c3a101ad00b607e82eb068100a60168017166a1abc01589c50bea005c59a80290d562cca016c01712262cd2014c01700ce2cd2010c021002e400c59d4021804200a401b8077002e2cec4ff820f215a08ac6184029806e10445568021215a2282010c01712262cea00ec29f1879006616986dd003a0c1c2bb835504de00641cb809500e5006616986dd003a0c1c137857706aa024400c401d811e02ac0588073003306b40d48050802f007c4594001884e02a400082250442109c8e0879712221e2c41880b88003401c801807b084e00041028797006e00847c089110c3e005c95e821d06921ab406280be802f24440008797084e44fc8e088f701a600848dd900300f6088c1ad810b04fe04ac00e802d0eae00bc3cc81cf046216cc132400180021a7c0008019044a01ec00b808480331e5c389878b089e109c5be83c50caa00ec02c8916802f00043cb87130f16109c5be88f7078a00ec32081750c3e4a6c102807b006e005c1118029006e05b4102801911b202da00cc1750c0600f200bc71316fa028a000c00107ca01ec1f18085089e026c1e782050f2e00dc05182af227e3e043c681150446043c08e86ed0c3e005c0778019005201f44508aa480fb01ec08b803d957e224450640298066485c53e401980f600dc22787971f021e3489f808507f2061c95e80bb0eca171c03e8fd7080e1d6c04e8def003229f404180290b3e152a00cc14323fa27e450383870051005e01b8205200e4af400c8aca80031e5c1088017200600dc052807b010a000435883f918e201fc24180d92006029405e86750146088c803807b0f2e00dc50192bd17320ebc01e407f817a02d404a8fc900fe028a05ac675040a01ec01b80b50146088c087811a816b023c1e440a58f2e4424112801700f600dc05180b511c6259c66a8a6280b72b3412c8a60802f16a400b8167044a09da00bc6a90d4e0f2c352864f0db21d8c03d8797006e021406480df01ba0d7c08a8223021e047418e86231776016c12680e5026a19ac12e8017014a4932072c66f056e4aec0b740c98b52028a03dc0c9057a03243cb807b0ec619b43c040d38f1a163c3c540c9803e2a6c350823b052502fe3cb883112b902b63cb878b057e226a054c7971f0102963b180370492162429a892f0a5e1b643898a05015a09048fb40158e7e1cc400a407780ee029400f8ae4814b1a1c03bc0a515c602fc57280a915aa1e4c8848076817f34f454940a98d5e0a2457240a58d362b7c3558e7b15c90206205849c80ef0d9c033c79307050136072804c803f401c3bb801f00ce1a8451d4067803e1a5c0b2801f0eee019c197401f803e1dcc3b4877725824ae4197401f803e1ddc3b987690ec61b9c96086a902ca0a0403b827100f619c45e183710102205a03bc2791e3e01ea00fc0a50eee1dbc054801f146601dc60240a9814a02fc3bb8989156e01de0b280679f62449200fc77700ce007c05480771c9902a63b78a170d522b72052c067017e1ddc3b987690ede029496086a902ca2adc51980d3142d02963b987690151019e05f87730ed203241e8816510de00dc3cb842b11fe25c494a8fdd06961c041ac8957014a019c597929f117d03263bb876f147600dc354825f14ce4a7c4378c04817f1a9417a877681532cbc00f8a44814b1dcc3b487770282097a031c01d174d015e031805715ca00dc54482e3015202945658263213a096459a86a5167a3f640db8e4c8153015c5728037151202a420582af167a032455890fd017d0326054805708160abc59e8ae506761214042827508160abc59e805715ca00dc54480c904b202fe59a86a922862c12054c05715ca1de401b8a890d361a941fc91fd1669018e02b8ae51406083c0318b3b088e015c5728a0308160abc2cb8b3c80c7015c572820f0b2e111c59e840b089647d480c86ed07f2) (ReplayFast.packedGroup 6 0xf4c03e8059000a1d8c3b086a1002600b41fc802117a62f44030803b0cce00fe006805d000601f402c876d0e4a01bc01e814f02da01e43d8883d0c8623a444c867a80771c945f48bd1007a1dfc171830306c60ae46f786430d722f844828662804300b43b083f90e4a00f40a7816d00f21ec442487650efe0084572804f0676110c524803b060500b63b288b280431d9400b87250ec21d941fc802d15ca013c19d8a49007a1dfc181832b0572190c3b287550d720084169843f040607fc2f5403b8ef631341968def239e311c359890511d100b601e814f02da01e43d881c103a62ec401691750c6e312a016c725005a305c6048c030f0e030c60a402d807a1dfc181872500be0c3c013802d00760072016c02d183900ee3b2876105ca2922016cc230f0e3082009c05d007a0014037800d029e000c0b680790f661ebc3d8913101f20f8c1e9807d00b230445f1804d17f600f43b087650efe2b9419d8443149232dc624830322ea2f2c045881c800703e403e800d00de017402c80050ec21d94001802d0556004c6088be317f605ec0308085073a22ca009c03d029e00fc03a87b100be1d8c3b087650ece1c9401d8bd317a20c3c030839d01ee0f7c0cb801302e222cc042403b8ec21d940bd803a805b03e4155800301f201f4006806f00ba01640028b93174600f40a7805f061e003c5c78b910d1601843d8839d004e03dc3c38ba680272eac5dc80270f0e2eda001c00d00062e8c02c800d000a000c608830f01f200f4037814f00ba1d8c3b087650ece00fc03a87b10f720aac898882317f6007c030839d0eda02341ef8441089e07040168c49170a0e7c0e78bcb024e079c09b81a30c96170c3a8400380ba00ac350805900fa1c9407c803d001a01bc02e8005055601fc001800f003631ba001c03d029e01d43d987bf0f6244c40018b9317d600f43b087650efe144400981c1225e2ddc08781cf177e049c0318c0306060b940384063865a37bc05c8c0f182a07a411f40138ec21d943b3806c800700f40a780750f72208c3d8805f0ec21d943b3830f0026000c5ba8b9100da043c0479045226207040e78bbd024e018c5f6832d1bde02e45fc8bff03d232e2031c7611d723e0c1ce8bf3089e0232001c30f007a053c02f87610eca01841ce808d03161104227834105c60b9400182230436018c041896b010a05fc60f4083865a024c141406397362e54068806280071d8c3b087650efe1d9c1ef8003172a043c2148def0ab9004e18780750f72208c3d987bf0ec2004c030802d073a110404640138ec61d843b287671722004c0e088d111ea4af2009c097013e02240098def17f101fe01f8041172101f63b28017069d01ee00b8a8880e3005c524406f96d2019600d8b4e80bb0164002800d0ec61d84271805d16ce2d640328b6100de2d5c35882350ce61ed463f880d169a211c5e289df16c62d942b580cc80df01741274065801a01745b384f116d10176006805d00ca0a1c6334065801a01742718065055630ea032c7630ec20034358867300ca31740028c1100b22fec4e48c7f101a2e1442389df14863182032c7630eca12d40068005182201643bf846f178a46144a48b8517f619cc63f405d89c6016400287630eca13cc276805d1816303425a8bc513fa048c29e8b7717d6305c189872516a5017627684f300ba0aac61a876513fa30da02ec05909ee138c3b187610d622ff433984ed09ee13cc27189c9100a1efc62a87630eca12d429e8e3f18be2f145c3404f8ec61d843b28b348077005c042401f800a003401e8b67182230b45fd814f06522722002c00d000a0a7c61d4005853e0a6401e800d00ca053c01d87630ef61d8435884e3003e1f2c0378c2517e2306c027868b000a0c3462087b10f721acc198909910461c848e7809900ba03c466e406f807a0a6401d8065001a053c00f87cb17e230941728c1a803f007c3b1876100de1ac201ac7630ec21d9c01a406f8ec22fc401e8c2505160a343b18767069e01c4037833b006b00d45744071807a1dec3d0406f807a30943928c410ec2138c5f8868b0f72208c3b2806f00ba29245f88041007a30943bd877f06120c0c6f78c390ad204f40ed80711866034c221865d17b101c61168787175e07b461f406f807a30943b2833700ed00ee032800d0d1200ea027c0410ec21d9c392803306261d8c3b2887304b2005c5a4403b8d420a7c01d802a803b30045f9878717fd004e01e80fb16f62dd41728b78801b004c271800d00ce01bc5fe850509fe3154027801d1825013e62f87550b4a013c637406f802613fc033800d00261414037801b00e20a7c07c4071973e2e445ce8b931e722ea2037c755009f1e1c2f4401380ce1d8c3b0802b0d6219cc0378b6916ae004c5b084e7009e2d8a009cb5716d200f43b187650efe12d42ab8309002501be0338bd50ec61d8403386b10ce601bc027c6890afe013a037c02b007a1d8c3b2807b00e201f2032c29f16b9003600686a100de00343398067007a1d8c3b2802b00f601945b4807d985e317c2748c55096a155c5c38c3d18fe0a7c60940658056019c01e87630eca01c45ad8b5f16c60c4403284e716c212d42a685570a7a2d945a68571008e03f4175905103c207bc5aa880316d501c6015803d0ec61d843b2877f09ea13bc6278c29096a155c29e83091702)))) (q (q (ReplayFast.packedGroup 6 0x35740188039009a1a9449680630026144c46a8016802724b403186a50012026c377801280731b9c4968f7709661e14063887c806324b403180950a26002406f86a50062025c04780b1015600e405e8548807323bc91b8437114e135c16a4031812a24b400480df0d4a00e40184095801224b403186a50136004c377804c80731b9c1388f1c8063248435485b4803b02d4364801d018603043c291c1080e0b2c07a80ab03ad007605a80e90062007404a875908fa00e2077c8ef10f203b637686ef216e02a2009c0090d4a1b9c04d869704e2004c06240398dce00e4134919f0ce103a605a805e81cb228404140e3860a271206fc58701ad03767c386011d69015619a835706a60152015c4ef005503662d1802a81af17f429b40d38bfa14e200ec6170039030e312801c818318a400e40b583620072050c5cf0039008e01180c080d32354034409f841e485a034c6a10189011e803807a802b00cc00a8f3f00f5005601580152286024200ac02b006600543cb91d70705005600a86db04150056044806300d21bb400a879711fe1e2c043840b1a750056034803300c61bcc37882e30186022429e80b501220cec17682ef008e1be42cb8e4d081e085400a406985c6030c0318033011201a48cb809080d31e5c901801b00d20dd406280ed0d2a187c01591d7202901a679f85d9005500fe34b801a800f02dc10790050896102c19a800705720b4c03191c7018a1a5c00d84152405003e12c91970dda01a495540058d56003c01f86a5003600dc34d80c5000a027c8fe80a0800b1a9400d869b000a0312068cec70055000e00184e0819f166c015409d888a0272066c077200a0192064c01b001a2402026c6970189006e00d804c80b7006c02d40578036015a017c01b005d021600d808480ab006c02a40c580360fe2061c01b1b7502fe00d88ca817b006c18e40bb8036098a05cc01b257902de00d8ae4816b006c47040b380362542056c01b158502a600d8aee814b006c58c40a380362a92050c01b147d027e00d8a7c813b006c56c409b80362c9204cc01b1271024600d8a688113006c530408780362962041c01b156101fe00d8a4e80fb006c51740798036289a03ac01b15a101ce00d8a9080df006c565406d80362afa033c01b1439019600d8a0280c7006c8038b3a80c3189c00e40319316007200ac0150141008601086c7021235b408482d30061017e30c801c80bb185400e40599b5a04ca000c00112490146670909c809f3a6c00e404da00e2cd200bc0171679010e0ac850d0055010684e82510015000e0018478807f000c4f7403d80060fda01dc00310f500d600187ce8063000c309402d800611ca013c0031fcd0086001875e803f17d4015401d81fe041400dd007002d00563df813080270dd415c88af0605003e0019060800f100c2038369032a014c1c540059d8e0462001c003056a03e2001c0050d5a000a002c0070056004c2778005000600f43bd877f0eaa00542f6800f0e86048c143400f800e1d943b08755000a00ac00984ef002a17b400d8763099a1d9c8eb8a37003a021c1f981910226386c0078a32803b001c01580130eca1d5400284ef002a17b42c0801b09ea00f45ce8b970aae38ec4fe92330ce601cc5ea40158036179c5cf401380ca001a007c03d0efe42a2003cb69000a00f43b18765001e004c6178c55096a2f1423785e70a7a2e1c8c28bb5174a001c5fe4013807a30bc007800307f60014007802b09e6319c00185e7176a1cc4637831300861c8c0098441068a05c40714013800a003c01584f318ce000c009873118de318c2ba846909061dfc2b181030bce2ed41898043187a0aac14f8bfd1826049411a8be51056257c0e78bcc802700ac3b187610eca1ddc217400f80561d8c3b28013096a003a009cc5f0ec61d943bf8031005613b463380030e6231bc2d880050b021d5c3bd87610eca005c05680150f161afc260869b182619e41fc400f86720952002c003000a1cc41b9400785d602ca002c007000a2da2003c00518ce000c08c803d00061dec3bf8743000a1d54279800718a9003600b80ce800b00140018b670ef600f43bf87430eaa1ab40158287000f048c2f44005800a18c45b54005800613dc08c40038eaa03e40018007030a17ac07c8003000e06140b6807d007a0034037814f00b20014007801b18ce304c5da872518de392c3c38c4a801f00f40a78b93001e2e343c38050800f0174037803d001a053c001816d00f21ee441180f907c60f4c03e8059000a004c0038021003a1c9400f8341061e0c4460b8c090f0e2f9a00fc765002e00d200ec00500ba03e400183d307c600340098007004200f4033806f029e05b403c87b910460164608801f061e01841a0876d0ee600d2003c05d007a0014033801300060034037814f02da01e43d987af0f6201f402f8059067600740038c1100c2228465b400780b201f4006805d000601bc01e814f02da01e402f87b1066e001c2cc82090251001e3b0805d005600f400280670d42003400180f907a6016403e806f029e05b403c87b30f5e004c02f87b1003a0104003823b07f22f4c01f8060800f0cec003826104720e3200ec33717a22fec2218725004e0072010c7610ece0134534838f152d004e07c82ab001a0174015800300de00f40a7816d00f21ec442480f907c6) (ReplayFast.packedGroup 6 0xf40078023003e164c010823d0679000680380050046004400c8007002e003c01f8bdb042600540008003001a01146b78a5e801b000406c8025006200742de800c802b401c007802317b6004c016801b150e00d406c84b50b6a00547cc403fa00e009a012c02d14de1e3200ad0070029008680380208003005c07980f1004a000200cc2b5003100f6158801880770aac00c40398aee0b4c842865c8047008c00c4017802e0062015c0cf01b228f2006cccd00563bd2004c00d001100ce0068e0c806300341bf402f801a2742000d201000100b63c98000804f003403b4025801a10fa005c00b1401008e1f480008043002c4bc401d801a41e200dc00b13c9006683b8000802f0f54000400b801a00040058077041e1abc00080d90989002e01b801700021aac1ea83d70015005e0008005150e2abc3c9910903e62282005c00d03e6002a00ac1011501004e3538000801f1abc000400da0060002005c22b01d63742004c0770426029a003c69f0003401c00c8007007a0002003c005002e02dc003800b0012094400080af00310026006800b011a002403280072236020c18d839100e10036005808d000e0cd419d807106363a248738082801702340048065000e01bc84e825100021b6c0cc8335067601c4004800d23d23d9a003c08d00c6001c322801b0c920132003c00900c601dc03280cd041e165c205844b00e20cd420a80070d7201bc01082b907e2014a004c001004e01bc01b807b213a0024002804100160074007801525720174519863900261cac30f848b0889005612882591c9a006c10281d303b2065477e8f8f0572018c00a8594801f010400e807d04b2006c3548a1701b218fc102808100490026013800f00460014000802f015201b4004801b02760e24016400980da02a4000800900a201fa017c001001e008c03b8083027601c419d8fa321fa0ae405d80e70035003e0118005015a01d4039802f071200c403c800f00c6446c02d869710220312007c07900021b6c019800f007d00ce03c80c523fa006c35480d90e5900c61258000805f000419a833b00f2439c11e40238046009c01b8088804700dc0488087081a43540ca8fa30572008c0008c2b119208141b740238122021c0028033081a1be40334021a13a01ba00ac5530269003603080a1135a013a005c085006e015c038800b01720194855806f00d606548d280e480170004004801b000200dc013806f213a094400a800b00e1000600280930032401c059808d200e023c006879710de020c0008085112201948d486ed23de0a4413b842d0072316a000c00d0f2e00041f6851f04f60a94122827701e21624024812f00bd00760028016801b401c00640138c7e0814221849c801b029400e8013001a0084031851300d1008602b807100ee0004046909d04a2003400986dd0116431c2058083257202148cd91a90426105200ec0770026007403280cd0332083c20584152351007603080130b3e00740ca805f0a1e0624785401d8002023484e82510026429c77e840b07ea0ae43c886ed23c21cac038833524b5003601b807b001a018c064800107da004c00280bd001a018c052909d04a202cc03b801d006228dc37390c7010605941408671101e008c6f1803a803b01dc1e381ab040a019401780710dce074c0ec808b032a025c2218efd072a3c2a006c0a50026000406d80050002004c00688690d62143c43f815b1101004e00280928003006401080950002401c009801d2112026200ec0a100b1004e03180130a260292009c01d00361b2405280130dda1e0c35b8fb50e960ae48be8fae8027004c023861f0f22102c0664047800a005c03b809f00c90076002801c804302540138037008e008402a4099814201842f44095a00e01ba02ac037008e006c53182511d12044419a805523360292015c02b1dd1024e8038016811b00dc023405d81b201fa02cc06100b9012e00f8954802b001412c80148043193c010917101a90126376871d0126031443c80628073086c1d9403180ae28ca016c06d006602fc88d402780260066803805700e1004e013801900260e6400d4027a00e004c00c8005004e02d402740278036007605285132052005c3778869018a1a8413340198032018a009c6e7004e24b400e8013006209c4016837d2116468c7b78775057200e406283ef0e3900e6376837500c500b649680370d4a018c023801d04e2004c00481c1005a023434b816d018a192401c85170a26026c04c80a30dde0dac88d88a311421ae411b85c50096016201cc697018a002401c88d5013500e634b80c50dce240c15c887906060cd4076402d84e21a9400e801300621b9c004892d00c600e404e8309016200b40aa804911a6034c0d686a9012900b6352801d002600c4138892d00c61b9c01c809d06060024055802d08e2126c20080958b6a0252055c6a5003a00c4138892d00c61b9c01c809d01560c240588009234102ae373830901620c0c167887c813b03840798009066a1a5c06280ef011f401c052403984e21a9400e80130dce24b4031800901ae00e404e8309066a335c04786970816115204ec6e7003a004c1388039125a002406b86a5006202c405585bb01ea06a421c874f0092126c04ac0bd01ba3df2047c09d088a144c09080a8807348dc21b87df060500c637380ca8027)) (q (ReplayFast.packedGroup 2 0x401c0078013096a003400280090a76004400c803d002e008c33985b504263e640218ee5120203440158033005e2c8401c80028023401c00480050046272a004c00d007600f4002800f200e004c011802701b23e9431f82130012261411e84b50b6a038c7cc400d8002401c009802923fa401c00980290076) (q (ReplayFast.packedGroup 1 0x68038017000a00245578009007600f400280130002000c00690fd200e002c11e8a46801b401c5994003a00e002400280131666401c013800121fa) (ReplayFast.packedGroup 0 0x78037000e000401f800500060364011804b200e271a001d007166d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34580 : (runProg 6 (evenMask 217) (s34580,get4 s34580 0) p34580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h48 h54 h58 h61 h64 h74 h84 h94 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R Z5018 u42 42),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1490,Z6398,Z1490,Z1490⟩,⟨Z2310,(R Z7146 u74 74),Z2310,Z2310⟩⟩,⟨⟨(R u84 Z187 84),Z3986,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z935,(R Z5376 u42 42),Z935,Z935⟩,⟨Z1706,Z6726,Z1706,Z1706⟩,⟨(R u116 Z2642 116),Z7309,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4384 u42 42),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),(R Z5668 u42 42),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1851,Z6858,Z1851,Z1851⟩,⟨(R Z2850 u63 63),(R Z7525 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z564,Z4772,Z564,Z564⟩,⟨(R u121 Z1277 121),Z6074,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2012 71),(R Z6988 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7756 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z796,(R Z5212 u42 42),Z796,Z796⟩,⟨Z1580,Z6482,Z1580,Z1580⟩,⟨(R u48 Z2403 48),Z7187,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z269,Z4060,Z269,Z269⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5458,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1746,Z6751,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7339 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z386,(R Z4475 u42 42),Z386,Z386⟩,⟨(R u71 Z1158 71),Z5747,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1898,(R Z6889 u74 74),Z1898,Z1898⟩,⟨Z2874,(R Z7588 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z620,Z4797,Z620,Z620⟩,⟨Z1355,(R Z6146 u74 74),Z1355,Z1355⟩,⟨Z2046,(R Z7038 u74 74),Z2046,Z2046⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z5269 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1606,(R Z6566 u28 28),Z1606,Z1606⟩,⟨Z2507,Z7227,Z2507,Z2507⟩⟩,⟨⟨Z298,Z4239,Z298,Z298⟩,⟨Z1041,(R Z5511 u42 42),Z1041,Z1041⟩,⟨Z1765,Z6774,Z1765,Z1765⟩,⟨Z2749,(R Z7384 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z446,(R Z4566 u42 42),Z446,Z446⟩,⟨(R Z1203 u20 20),Z5830,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1928,Z6910,Z1928,Z1928⟩,⟨Z2924,Z7638,Z2924,Z2924⟩⟩,⟨⟨Z652,Z4857,Z652,Z652⟩,⟨(R Z1390 u123 123),Z6250,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2083,(R Z7060 u74 74),Z2083,Z2083⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),Z5338,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1656 u94 94),Z6654,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2560,Z7266,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z322 71),Z4305,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1075,(R Z5613 u42 42),Z1075,Z1075⟩,⟨Z1814,Z6818,Z1814,Z1814⟩,⟨(R u126 Z2812 126),(R (R Z7449 u28 28) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4683,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1226 84),Z5998,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1974 u110 110),(R Z6936 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7720,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4932,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),Z6326,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2226 107),(R (R Z7097 u28 28) u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z768 48),Z5049,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6414,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7154 u74 74) u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4002,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z5380 u42 42),Z943,Z943⟩,⟨Z1724,(R Z6732 u74 74),Z1724,Z1724⟩,⟨(R u116 Z2649 116),Z7320,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4416,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),Z5685,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u116 Z1860 116),(R Z6865 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2854,(R Z7542 u108 108),Z2854,Z2854⟩⟩,⟨⟨Z589,Z4779,Z589,Z589⟩,⟨Z1288,Z6090,Z1288,Z1288⟩,⟨(R u71 Z2019 71),(R Z6996 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z7765 u28 28) u108 108),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3608,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z806 u112 112),(R Z5237 u42 42),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1584,Z6506,Z1584,Z1584⟩,⟨(R u107 Z2440 107),Z7196,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z285,(R Z4084 u42 42),Z285,Z285⟩,⟨(R u84 Z1010 84),(R Z5467 u42 42),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1753,Z6758,Z1753,Z1753⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7348,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4500,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),(R Z5763 u42 42),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1903,(R Z6893 u74 74),Z1903,Z1903⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7592 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z628,Z4824,Z628,Z628⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z6166 u74 74),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2057,(R Z7042 u74 74),Z2057,Z2057⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z5275 u42 42),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6582,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z7233,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4256,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1049,Z5540,Z1049,Z1049⟩,⟨Z1777,(R Z6783 u28 28),Z1777,Z1777⟩,⟨Z2758,(R Z7394 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R Z462 u42 42),(R Z4576 u42 42),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1210,Z5860,Z1210,Z1210⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6917,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z7654,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z663,(R Z4864 u42 42),Z663,Z663⟩,⟨Z1421,Z6270,Z1421,Z1421⟩,⟨(R u121 Z2115 121),(R Z7067 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z5350,Z897,Z897⟩,⟨(R u1 Z1666 1),Z6678,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7274 u108 108),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z327 71),Z4324,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5641,Z1082,Z1082⟩,⟨Z1822,Z6833,Z1822,Z1822⟩,⟨(R u126 Z2818 126),Z7469,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4695,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1235,(R Z6014 u108 108),Z1235,Z1235⟩,⟨(R u7 Z1981 7),Z6959,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z7729 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4950,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1440 84),Z6346,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7113 u74 74),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z775,Z5194,Z775,Z775⟩,⟨Z1558,Z6430,Z1558,Z1558⟩,⟨Z2336,(R Z7162 u74 74),Z2336,Z2336⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4020,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),Z5429,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1735,(R (R Z6738 u28 28) u74 74),Z1735,Z1735⟩,⟨(R Z2665 u123 123),Z7326,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4432 u42 42),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z5705,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1874,Z6873,Z1874,Z1874⟩,⟨(R u127 Z2860 127),Z7554,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z597 u108 108),Z4786,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6114 u74 74),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2030,Z7010,Z2030,Z2030⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7782,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z810 u112 112),Z5247,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1590,Z6530,Z1590,Z1590⟩,⟨(R u48 Z2459 48),Z7209,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z290,Z4116,Z290,Z290⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5471 u42 42),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1757,Z6764,Z1757,Z1757⟩,⟨(R u116 Z2713 116),(R Z7355 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4535,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5775 u42 42),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1914,(R (R Z6897 u74 74) u108 108),Z1914,Z1914⟩,⟨(R u116 Z2910 116),Z7599,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z635,Z4836,Z635,Z635⟩,⟨Z1370,Z6210,Z1370,Z1370⟩,⟨Z2072,(R Z7048 u74 74),Z2072,Z2072⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z5315,Z864,Z864⟩,⟨Z1640,Z6606,Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z7242,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4274 u42 42),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,Z5584,Z1056,Z1056⟩,⟨(R Z1790 u43 43),Z6800,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2769 u125 125),(R Z7419 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z499,(R Z4584 u42 42),Z499,Z499⟩,⟨Z1217,Z5962,Z1217,Z1217⟩,⟨Z1954,Z6921,Z1954,Z1954⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7691 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4891,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1426,Z6294,Z1426,Z1426⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7072 u28 28) u74 74),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3388⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),Z5358,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1692 65),(R Z6713 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z7283 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z331 71),(R Z4331 u42 42),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5653 u42 42),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1829,(R Z6841 u28 28),Z1829,Z1829⟩,⟨Z2828,Z7476,Z2828,Z2828⟩⟩,⟨⟨Z548,Z4714,Z548,Z548⟩,⟨(R u57 Z1248 57),Z6038,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1990 7),(R Z6967 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7742 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z733 71),Z4989,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1461,(R Z6362 u28 28),Z1461,Z1461⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7123 u74 74),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3525,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z785,Z5204,Z785,Z785⟩,⟨Z1574,Z6450,Z1574,Z1574⟩,⟨(R (R Z2345 u110 110) u125 125),Z7176,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z261,Z4036,Z261,Z261⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5443,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1740,(R Z6747 u74 74),Z1740,Z1740⟩,⟨(R u116 Z2697 116),Z7332,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4456,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R Z5715 u42 42),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1893,(R Z6885 u74 74),Z1893,Z1893⟩,⟨(R u127 Z2865 127),Z7577,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z605,Z4791,Z605,Z605⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z6130 u28 28) u74 74),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u48 Z2038 48),Z7022,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 Z3301 126),(R Z7808 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z819 1),Z5254,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u127 Z1595 127),(R Z6546 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7217 u28 28),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z294,Z4212,Z294,Z294⟩,⟨Z1023,Z5497,Z1023,Z1023⟩,⟨Z1761,Z6768,Z1761,Z1761⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7364,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z431 65),Z4545,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,(R Z5781 u42 42),Z1196,Z1196⟩,⟨Z1922,Z6904,Z1922,Z1922⟩,⟨(R u116 Z2916 116),(R Z7619 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z647,Z4845,Z647,Z647⟩,⟨Z1379,Z6230,Z1379,Z1379⟩,⟨Z2079,(R Z7056 u74 74),Z2079,Z2079⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z5325,Z882,Z882⟩,⟨Z1652,Z6626,Z1652,Z1652⟩,⟨(R u121 Z2548 121),(R Z7251 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4291,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1070,Z5606,Z1070,Z1070⟩,⟨(R u107 Z1796 107),Z6807,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2803 126),Z7438,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4636,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1222,Z5978,Z1222,Z1222⟩,⟨Z1966,Z6927,Z1966,Z1966⟩,⟨(R u121 Z2961 121),(R Z7708 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4899,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u84 Z1431 84),(R Z6310 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7083 u74 74),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3415⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3934 u42 42),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z909,Z5368,Z909,Z909⟩,⟨(R u65 Z1700 65),Z6719,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7297 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z4350,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1112,Z5661,Z1112,Z1112⟩,⟨Z1845,(R Z6847 u28 28),Z1845,Z1845⟩,⟨Z2837,Z7495,Z2837,Z2837⟩⟩,⟨⟨Z555,(R Z4741 u42 42),Z555,Z555⟩,⟨(R u121 Z1270 121),Z6054,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1996 7),Z6977,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7749 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z742 71),Z5010,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6378,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2262,(R (R Z7131 u28 28) u74 74),Z2262,Z2262⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z5019 u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6402,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2313,(R Z7147 u74 74),Z2313,Z2313⟩⟩,⟨⟨Z189,Z3988,Z189,Z189⟩,⟨(R Z938 u20 20),(R Z5377 u42 42),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1712,Z6728,Z1712,Z1712⟩,⟨(R u116 Z2643 116),Z7314,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4399,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),(R Z5669 u42 42),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u116 Z1854 116),(R Z6859 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2851 u63 63),(R (R Z7527 u28 28) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z577,Z4773,Z577,Z577⟩,⟨(R u121 Z1279 121),Z6078,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2013 71),(R Z6993 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3246 127),(R Z7758 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,Z5217,Z798,Z798⟩,⟨Z1581,Z6490,Z1581,Z1581⟩,⟨(R (R Z2427 u43 43) u63 63),Z7190,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨Z270,Z4064,Z270,Z270⟩,⟨(R u84 Z1007 84),Z5459,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1749,Z6752,Z1749,Z1749⟩,⟨(R u116 Z2704 116),Z7342,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z387,(R Z4476 u42 42),Z387,Z387⟩,⟨(R u71 Z1161 71),Z5748,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1899,(R Z6890 u74 74),Z1899,Z1899⟩,⟨Z2878,(R Z7589 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z621,(R Z4803 u42 42),Z621,Z621⟩,⟨Z1358,(R Z6150 u74 74),Z1358,Z1358⟩,⟨(R u48 Z2047 48),(R Z7039 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z5271 u42 42),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z6570,Z1614,Z1614⟩,⟨(R u57 Z2509 57),(R Z7228 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4243,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,Z5519,Z1044,Z1044⟩,⟨Z1766,Z6778,Z1766,Z1766⟩,⟨Z2751,Z7385,Z2751,Z2751⟩⟩,⟨⟨Z452,(R Z4568 u42 42),Z452,Z452⟩,⟨(R Z1205 u20 20),Z5854,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1931,Z6911,Z1931,Z1931⟩,⟨Z2928,(R Z7639 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z653,(R Z4860 u42 42),Z653,Z653⟩,⟨(R Z1391 u123 123),(R Z6254 u28 28),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u57 Z2100 57),(R Z7062 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z890 u20 20),(R Z5342 u42 42),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1658 u94 94),(R Z6658 u108 108),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7267,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z324 71),Z4308,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,(R Z5614 u42 42),Z1076,Z1076⟩,⟨Z1818,Z6823,Z1818,Z1818⟩,⟨(R u126 Z2813 126),Z7455,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4684,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1227 84),Z6002,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1975 u110 110),Z6937,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7722,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4935,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1437 84),Z6330,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2228 107),(R Z7101 u74 74),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z770,Z5052,Z770,Z770⟩,⟨Z1553,Z6418,Z1553,Z1553⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7158 u74 74),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4004,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),Z5409,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1725,(R Z6733 u74 74),Z1725,Z1725⟩,⟨Z2651,Z7321,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),Z4422,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5695,Z1129,Z1129⟩,⟨(R u116 Z1863 116),Z6869,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2855,Z7546,Z2855,Z2855⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4780,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6098,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2021 71),(R (R Z6997 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7770,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z807 u112 112),Z5243,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u127 Z1586 127),Z6510,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2441 127),(R Z7198 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z287,Z4100,Z287,Z287⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5468 u42 42),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1754,Z6759,Z1754,Z1754⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7349 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4506,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),(R Z5765 u42 42),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1905,(R Z6894 u74 74),Z1905,Z1905⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7593 u28 28) u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z629,(R Z4828 u42 42),Z629,Z629⟩,⟨(R (R Z1363 u28 28) u155 155),Z6174,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2059,(R (R Z7043 u28 28) u74 74),Z2059,Z2059⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z5301,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6586 u108 108),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2521 57),(R Z7234 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4271,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1051,(R Z5549 u42 42),Z1051,Z1051⟩,⟨(R Z1787 u43 43),Z6787,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2761,Z7405,Z2761,Z2761⟩⟩,⟨⟨(R Z464 u42 42),(R Z4581 u42 42),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1212,Z5864,Z1212,Z1212⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6918,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7663 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4865 u42 42),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1422 84),Z6274,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2117 121),(R Z7068 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z5352,Z899,Z899⟩,⟨(R u1 Z1668 1),Z6686,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2598 116),Z7278,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4328,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z5645,Z1088,Z1088⟩,⟨Z1823,Z6834,Z1823,Z1823⟩,⟨Z2821,(R Z7470 u108 108),Z2821,Z2821⟩⟩,⟨⟨Z540,Z4699,Z540,Z540⟩,⟨(R u57 Z1239 57),Z6018,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1984 7),(R Z6961 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z7735 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4956 u42 42),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1443,Z6350,Z1443,Z1443⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z7114 u74 74) u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z777 48),Z5197,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1559,(R Z6434 u108 108),Z1559,Z1559⟩,⟨Z2339,(R Z7166 u74 74),Z2339,Z2339⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4026,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,(R Z5433 u42 42),Z969,Z969⟩,⟨(R Z1736 u42 42),(R Z6742 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 Z2693 116),Z7327,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4440,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z5711 u42 42),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1879,(R Z6874 u108 108),Z1879,Z1879⟩,⟨(R u127 Z2862 127),(R Z7557 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4787,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1316,(R Z6118 u74 74),Z1316,Z1316⟩,⟨Z2031,Z7016,Z2031,Z2031⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7783 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z5248 u42 42),Z811,Z811⟩,⟨Z1591,(R Z6534 u28 28),Z1591,Z1591⟩,⟨(R u48 Z2461 48),Z7210,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z291,Z4194,Z291,Z291⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5482,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1758,Z6765,Z1758,Z1758⟩,⟨Z2719,(R Z7356 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z427 65),Z4539,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5776 u42 42),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1919,(R Z6898 u74 74),Z1919,Z1919⟩,⟨(R u116 Z2911 116),Z7606,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z637,Z4838,Z637,Z637⟩,⟨Z1372,Z6214,Z1372,Z1372⟩,⟨Z2075,(R (R Z7049 u74 74) u108 108),Z2075,Z2075⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z5317 u42 42),Z869,Z869⟩,⟨Z1642,Z6610,Z1642,Z1642⟩,⟨(R u121 Z2542 121),Z7243,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u42 42),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1058,Z5587,Z1058,Z1058⟩,⟨(R Z1791 u43 43),Z6801,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2770 u125 125),Z7423,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z505,Z4628,Z505,Z505⟩,⟨(R u84 Z1219 84),Z5966,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1957,(R Z6922 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4892,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u84 Z1428 84),Z6298,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7073 u74 74),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3390⟩⟩,⟨⟨⟨Z163,Z3895,Z163,Z163⟩,⟨(R u84 Z904 84),Z5360,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1694 65),Z6714,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7293,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),(R Z4332 u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5657,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1831,(R Z6842 u28 28),Z1831,Z1831⟩,⟨Z2829,Z7478,Z2829,Z2829⟩⟩,⟨⟨Z550,Z4716,Z550,Z550⟩,⟨(R u57 Z1250 57),Z6042,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1992 7),Z6971,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7743 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4992 u42 42),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1464,Z6366,Z1464,Z1464⟩,⟨(R u48 Z2259 48),(R (R Z7124 u74 74) u108 108),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,Z5205,Z787,Z787⟩,⟨(R Z1577 u63 63),(R Z6454 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7177,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z262,Z4038,Z262,Z262⟩,⟨(R u84 Z1001 84),(R Z5444 u42 42),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1741,Z6748,Z1741,Z1741⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7333 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4464,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z5730,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1894,(R Z6886 u74 74),Z1894,Z1894⟩,⟨(R u127 Z2866 127),(R Z7578 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z609,Z4793,Z609,Z609⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z6134 u74 74),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u48 Z2041 48),(R Z7023 u108 108),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 Z3303 126),(R Z7823 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨(R u1 Z823 1),Z5255,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),(R Z6550 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z7221,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z295,(R Z4216 u42 42),Z295,Z295⟩,⟨Z1030,Z5501,Z1030,Z1030⟩,⟨Z1762,(R Z6769 u28 28),Z1762,Z1762⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7377,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z436 u74 74),Z4546,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1197,(R Z5784 u42 42),Z1197,Z1197⟩,⟨Z1923,Z6905,Z1923,Z1923⟩,⟨Z2920,(R Z7623 u108 108),Z2920,Z2920⟩⟩,⟨⟨Z649,Z4847,Z649,Z649⟩,⟨Z1381,Z6234,Z1381,Z1381⟩,⟨(R Z2080 u112 112),(R Z7057 u74 74),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R Z5330 u42 42),Z883,Z883⟩,⟨(R Z1653 u94 94),Z6630,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2550 121),(R Z7252 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4294,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1072,(R Z5609 u42 42),Z1072,Z1072⟩,⟨(R u107 Z1799 107),(R Z6808 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2806 126),(R Z7440 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4644,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1223,Z5986,Z1223,Z1223⟩,⟨Z1969,(R Z6928 u108 108),Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z7712,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z705,Z4901,Z705,Z705⟩,⟨Z1432,Z6314,Z1432,Z1432⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z7084 u74 74),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3417⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3966,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z910,Z5370,Z910,Z910⟩,⟨(R u65 Z1701 65),Z6720,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7298,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z336 7),Z4356,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R Z5664 u42 42),Z1114,Z1114⟩,⟨(R u116 Z1847 116),Z6850,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2838,(R Z7502 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z557,Z4748,Z557,Z557⟩,⟨(R u121 Z1271 121),Z6058,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),Z6981,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5015 u42 42),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1484,Z6382,Z1484,Z1484⟩,⟨(R (R Z2266 u42 42) u43 43),(R (R Z7132 u28 28) u74 74),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z5042,Z758,Z758⟩,⟨(R (R Z1496 u94 94) u125 125),Z6406,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7148 u74 74) u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z194,Z3992,Z194,Z194⟩,⟨(R Z940 u20 20),(R Z5378 u42 42),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1713,Z6730,Z1713,Z1713⟩,⟨(R u116 Z2645 116),(R Z7316 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4403,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),(R Z5670 u42 42),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u116 Z1856 116),Z6863,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2852,Z7533,Z2852,Z2852⟩⟩,⟨⟨Z578,(R Z4774 u42 42),Z578,Z578⟩,⟨(R u121 Z1280 121),Z6082,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2016 71),(R Z6994 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3247 127),(R (R Z7759 u28 28) u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3551,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z801,Z5220,Z801,Z801⟩,⟨Z1582,(R Z6494 u28 28),Z1582,Z1582⟩,⟨(R u107 Z2438 107),Z7191,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z271,Z4072,Z271,Z271⟩,⟨(R u84 Z1008 84),Z5462,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1750,Z6753,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7345,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4492,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5750,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1900,(R (R Z6891 u28 28) u74 74),Z1900,Z1900⟩,⟨Z2888,(R Z7590 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z623,Z4808,Z623,Z623⟩,⟨Z1359,(R (R Z6154 u74 74) u108 108),Z1359,Z1359⟩,⟨(R u48 Z2048 48),(R Z7040 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5272 u42 42),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6574,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),Z7230,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4246,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,(R Z5522 u42 42),Z1046,Z1046⟩,⟨Z1768,Z6779,Z1768,Z1768⟩,⟨Z2755,Z7387,Z2755,Z2755⟩⟩,⟨⟨Z454,(R Z4570 u42 42),Z454,Z454⟩,⟨(R Z1207 u20 20),Z5855,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1937,Z6912,Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7646 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,(R Z4862 u42 42),Z654,Z654⟩,⟨(R Z1392 u123 123),Z6262,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u57 Z2102 57),(R Z7063 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3820,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),Z5346,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1659,Z6662,Z1659,Z1659⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7268 u108 108),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z325 71),Z4316,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,(R Z5615 u42 42),Z1077,Z1077⟩,⟨Z1819,Z6824,Z1819,Z1819⟩,⟨(R u126 Z2815 126),(R Z7464 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4686,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1228,Z6006,Z1228,Z1228⟩,⟨(R Z1976 u110 110),Z6940,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7723 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4942 u42 42),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1438 84),(R Z6334 u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2230 107),(R Z7107 u74 74),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u48 Z771 48),Z5054,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1554,Z6422,Z1554,Z1554⟩,⟨Z2332,(R (R Z7159 u74 74) u108 108),Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4010 u42 42),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),Z5413,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1731,(R Z6736 u74 74),Z1731,Z1731⟩,⟨Z2652,(R Z7322 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),Z4427,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5696,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1866 u108 108),(R Z6870 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2856 127),(R Z7548 u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4781,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6102 u74 74),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2022 71),(R Z7000 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7776,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z808 u112 112),Z5244,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u127 Z1588 127),Z6514,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7203,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨Z288,Z4103,Z288,Z288⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5469 u42 42),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1755,(R Z6760 u108 108),Z1755,Z1755⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7352,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4531,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5766 u42 42),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1909,(R Z6895 u74 74),Z1909,Z1909⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7594 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z631,Z4832,Z631,Z631⟩,⟨(R (R Z1364 u28 28) u155 155),Z6178,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2062,(R Z7045 u74 74),Z2062,Z2062⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z5304,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1637,Z6598,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z7240,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4272,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1053,Z5575,Z1053,Z1053⟩,⟨Z1788,Z6788,Z1788,Z1788⟩,⟨(R Z2766 u125 125),(R Z7413 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4582 u42 42),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1213 84),Z5954,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1951,Z6919,Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z7674 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4866 u42 42),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1423,(R Z6278 u108 108),Z1423,Z1423⟩,⟨(R u121 Z2119 121),(R Z7070 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R Z5353 u42 42),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),(R Z6690 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2599 116),(R Z7279 u108 108),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4329 u42 42),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5648,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1825,Z6838,Z1825,Z1825⟩,⟨Z2825,Z7474,Z2825,Z2825⟩⟩,⟨⟨Z546,Z4702,Z546,Z546⟩,⟨(R u57 Z1242 57),Z6026,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1986 7),Z6965,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R (R Z7737 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4977,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1447,Z6354,Z1447,Z1447⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7117 u74 74),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 Z778 48),Z5200,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1564,Z6438,Z1564,Z1564⟩,⟨(R (R Z2342 u110 110) u125 125),Z7174,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4028,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),Z5440,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1738 u42 42),(R Z6743 u74 74),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u116 Z2695 116),(R Z7328 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4447,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5712 u42 42),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1885,Z6877,Z1885,Z1885⟩,⟨Z2863,(R Z7568 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z599,Z4788,Z599,Z599⟩,⟨(R Z1336 u94 94),(R Z6122 u74 74),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u48 Z2032 48),(R Z7018 u108 108),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7798,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5250,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1592 127),(R Z6538 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u48 Z2463 48),(R Z7211 u108 108),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z292,Z4205,Z292,Z292⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5494,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1759,Z6766,Z1759,Z1759⟩,⟨Z2735,(R Z7357 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z4540,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5777 u42 42),Z1182,Z1182⟩,⟨Z1920,(R Z6900 u74 74),Z1920,Z1920⟩,⟨Z2912,(R Z7608 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z644,(R Z4839 u42 42),Z644,Z644⟩,⟨Z1373,(R Z6218 u108 108),Z1373,Z1373⟩,⟨(R Z2077 u112 112),(R Z7054 u74 74),(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z871,Z5322,Z871,Z871⟩,⟨Z1649,(R Z6614 u108 108),Z1649,Z1649⟩,⟨(R u121 Z2544 121),(R Z7244 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4276 u42 42),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1060,(R Z5588 u42 42),Z1060,Z1060⟩,⟨Z1792,(R Z6802 u108 108),Z1792,Z1792⟩,⟨(R Z2771 u125 125),Z7428,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z514,Z4631,Z514,Z514⟩,⟨(R u84 Z1220 84),Z5970,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1960,Z6923,Z1960,Z1960⟩,⟨(R u121 Z2952 121),Z7699,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4895,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1429 84),Z6302,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2126 121),(R Z7076 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3898,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z905 84),Z5361,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1695 65),Z6715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,Z7295,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z333 71),Z4340,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,Z5658,Z1103,Z1103⟩,⟨Z1833,(R Z6843 u28 28),Z1833,Z1833⟩,⟨Z2831,(R Z7479 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z551,Z4722,Z551,Z551⟩,⟨(R u121 Z1265 121),Z6046,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),(R Z6972 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7744 u28 28) u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z739 71),Z5000,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6370,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2260 48),(R Z7127 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z790,Z5206,Z790,Z790⟩,⟨(R Z1578 u63 63),Z6458,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2347 u125 125),Z7182,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z267,Z4042,Z267,Z267⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5449,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1743,Z6749,Z1743,Z1743⟩,⟨(R u116 Z2700 116),Z7337,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4473 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5738,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1895,(R Z6887 u74 74),Z1895,Z1895⟩,⟨(R u127 Z2868 127),Z7582,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z615,Z4794,Z615,Z615⟩,⟨Z1341,(R Z6138 u74 74),Z1341,Z1341⟩,⟨Z2042,Z7026,Z2042,Z2042⟩,⟨(R u126 Z3305 126),Z7836,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z5265,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1598 127),(R (R Z6554 u28 28) u108 108),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7222,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z296,Z4231,Z296,Z296⟩,⟨Z1032,Z5503,Z1032,Z1032⟩,⟨Z1763,Z6771,Z1763,Z1763⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7379 u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z441,Z4548,Z441,Z441⟩,⟨Z1198,(R Z5786 u42 42),Z1198,Z1198⟩,⟨Z1924,Z6906,Z1924,Z1924⟩,⟨(R u116 Z2921 116),(R Z7633 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z650,(R Z4849 u42 42),Z650,Z650⟩,⟨Z1384,Z6238,Z1384,Z1384⟩,⟨(R Z2081 u112 112),(R (R Z7058 u28 28) u74 74),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3372⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3754,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z885 u20 20),Z5335,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1654 u94 94),Z6634,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2551 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4299,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1073,(R Z5611 u42 42),Z1073,Z1073⟩,⟨(R u107 Z1805 107),Z6812,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2807 126),Z7443,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4675,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1224,(R Z5990 u28 28),Z1224,Z1224⟩,⟨(R Z1971 u110 110),Z6931,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2963 121),Z7718,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4921,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,Z6318,Z1433,Z1433⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7089 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3420⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3976,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z915,Z5371,Z915,Z915⟩,⟨(R u65 Z1703 65),Z6723,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7301,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z337 7),Z4364,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,(R Z5666 u42 42),Z1118,Z1118⟩,⟨Z1848,Z6856,Z1848,Z1848⟩,⟨Z2848,Z7506,Z2848,Z2848⟩⟩,⟨⟨Z559,Z4749,Z559,Z559⟩,⟨(R u121 Z1274 121),(R Z6062 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2007 71),Z6986,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3201 126),(R Z7754 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5016 u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1485,(R Z6386 u108 108),Z1485,Z1485⟩,⟨Z2295,(R (R (R Z7133 u28 28) u74 74) u108 108),Z2295,Z2295⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,Z5045,Z761,Z761⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6410 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7152 u74 74),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3996,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R Z5379 u42 42),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1718,(R Z6731 u74 74),Z1718,Z1718⟩,⟨(R u116 Z2646 116),Z7319,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4408,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),Z5682,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1857,Z6864,Z1857,Z1857⟩,⟨(R u127 Z2853 127),Z7540,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z580,Z4778,Z580,Z580⟩,⟨Z1282,(R Z6086 u108 108),Z1282,Z1282⟩,⟨(R u71 Z2018 71),(R Z6995 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3257 127),(R Z7760 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,Z5233,Z805,Z805⟩,⟨(R u127 Z1583 127),Z6502,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7192 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨Z272,(R Z4082 u42 42),Z272,Z272⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5465 u42 42),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1752,(R Z6754 u28 28),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7347,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4494,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5762 u42 42),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1902,(R Z6892 u74 74),Z1902,Z1902⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7591 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z625,Z4811,Z625,Z625⟩,⟨Z1361,(R Z6158 u74 74),Z1361,Z1361⟩,⟨Z2053,(R Z7041 u74 74),Z2053,Z2053⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z5274 u42 42),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6578,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),Z7232,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4248,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1047,Z5530,Z1047,Z1047⟩,⟨Z1771,Z6782,Z1771,Z1771⟩,⟨Z2757,Z7391,Z2757,Z2757⟩⟩,⟨⟨Z461,(R Z4571 u42 42),Z461,Z461⟩,⟨(R u84 Z1209 84),Z5858,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6916,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),(R (R Z7648 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z657,(R Z4863 u42 42),Z657,Z657⟩,⟨(R Z1393 u123 123),Z6266,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7064 u74 74) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),Z5348,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1663 1),(R Z6674 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7272,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z326 71),Z4322,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,Z5640,Z1079,Z1079⟩,⟨Z1820,Z6828,Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z7468,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4688,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1232,Z6010,Z1232,Z1232⟩,⟨Z1977,Z6953,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7726,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4947,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1439,Z6338,Z1439,Z1439⟩,⟨(R u107 Z2233 107),(R Z7112 u74 74),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 Z774 48),Z5193,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1556,Z6426,Z1556,Z1556⟩,⟨Z2334,(R Z7160 u74 74),Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4012 u42 42),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),Z5415,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1734 u42 42),(R Z6737 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,Z7324,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),(R Z4430 u42 42),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5698,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1871,Z6871,Z1871,Z1871⟩,⟨(R u127 Z2859 127),Z7552,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4782,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6110 u74 74),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u71 Z2023 71),Z7003,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7778 u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z809 u112 112),Z5245,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u127 Z1589 127),(R Z6518 u108 108),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7204,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨Z289,Z4108,Z289,Z289⟩,⟨(R u84 Z1013 84),(R Z5470 u42 42),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1756,Z6763,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7353 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4532,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),(R Z5774 u42 42),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1911,(R Z6896 u74 74),Z1911,Z1911⟩,⟨(R u116 Z2905 116),(R Z7596 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z632,Z4835,Z632,Z632⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z6194 u28 28),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2069,(R Z7047 u74 74),Z2069,Z2069⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,Z5310,Z859,Z859⟩,⟨Z1638,Z6602,Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z7241,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4273 u42 42),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1054,Z5579,Z1054,Z1054⟩,⟨(R Z1789 u43 43),(R Z6789 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2767 u125 125),Z7417,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z493,(R Z4583 u42 42),Z493,Z493⟩,⟨(R u84 Z1215 84),(R Z5958 u74 74),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1953,Z6920,Z1953,Z1953⟩,⟨(R u57 Z2947 57),(R Z7678 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z680,Z4879,Z680,Z680⟩,⟨(R u84 Z1425 84),Z6290,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7071 u74 74),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3386⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u84 Z902 84),Z5355,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1689 65),(R Z6698 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2602 116),Z7280,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4330 u42 42),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5650,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1827,(R Z6840 u28 28),Z1827,Z1827⟩,⟨Z2826,(R Z7475 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z547,Z4711,Z547,Z547⟩,⟨(R u57 Z1245 57),(R Z6030 u74 74),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1987 7),Z6966,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z7741 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),Z4988,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1459,Z6358,Z1459,Z1459⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7122 u74 74),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z779,Z5202,Z779,Z779⟩,⟨Z1565,Z6446,Z1565,Z1565⟩,⟨(R (R Z2344 u110 110) u125 125),Z7175,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z247,Z4030,Z247,Z247⟩,⟨(R u84 Z998 84),Z5441,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1739,(R (R Z6744 u74 74) u108 108),Z1739,Z1739⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7331,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4451,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5714 u42 42),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1888,(R Z6884 u74 74),Z1888,Z1888⟩,⟨Z2864,Z7572,Z2864,Z2864⟩⟩,⟨⟨Z602,(R Z4789 u42 42),Z602,Z602⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z6126 u74 74),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2036,Z7021,Z2036,Z2036⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7799 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z5252,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1594 127),(R Z6542 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u48 Z2472 48),Z7216,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z293,Z4211,Z293,Z293⟩,⟨(R u84 Z1017 84),Z5496,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1760,Z6767,Z1760,Z1760⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7358 u28 28) u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z430 65),Z4543,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1191,(R Z5780 u42 42),Z1191,Z1191⟩,⟨Z1921,Z6901,Z1921,Z1921⟩,⟨Z2914,(R Z7614 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z646,Z4843,Z646,Z646⟩,⟨Z1375,Z6222,Z1375,Z1375⟩,⟨(R Z2078 u112 112),(R Z7055 u74 74),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z5324,Z873,Z873⟩,⟨Z1650,Z6618,Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z7247,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4284,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,Z5592,Z1064,Z1064⟩,⟨(R u107 Z1793 107),Z6805,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2800 126),(R Z7430 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4632,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1221 84),Z5974,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1963,Z6926,Z1963,Z1963⟩,⟨(R u121 Z2953 121),Z7706,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4896,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1430,Z6306,Z1430,Z1430⟩,⟨(R u121 Z2128 121),(R (R Z7078 u74 74) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3927,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z908,(R Z5363 u42 42),Z908,Z908⟩,⟨(R u65 Z1698 65),Z6718,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,Z7296,Z2630,Z2630⟩⟩,⟨⟨Z334,Z4346,Z334,Z334⟩,⟨Z1105,Z5660,Z1105,Z1105⟩,⟨Z1836,(R (R Z6844 u28 28) u108 108),Z1836,Z1836⟩,⟨Z2832,(R Z7491 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z553,Z4724,Z553,Z553⟩,⟨(R u121 Z1268 121),Z6050,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7748 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5002 u42 42),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6374,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2261 48),(R (R Z7129 u28 28) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z795,Z5210,Z795,Z795⟩,⟨(R Z1579 u63 63),(R Z6478 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2401,Z7183,Z2401,Z2401⟩⟩,⟨⟨Z268,Z4044,Z268,Z268⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5454 u42 42),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1744,Z6750,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7338,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4474 u42 42),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z5741,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1897,(R Z6888 u74 74),Z1897,Z1897⟩,⟨(R u127 Z2869 127),Z7583,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z618,Z4796,Z618,Z618⟩,⟨Z1352,(R Z6142 u74 74),Z1352,Z1352⟩,⟨(R u48 Z2044 48),Z7030,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5266,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1600,(R Z6558 u28 28),Z1600,Z1600⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7223 u108 108),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z297,Z4236,Z297,Z297⟩,⟨Z1038,Z5506,Z1038,Z1038⟩,⟨Z1764,Z6773,Z1764,Z1764⟩,⟨Z2748,Z7383,Z2748,Z2748⟩⟩,⟨⟨Z443,(R Z4560 u42 42),Z443,Z443⟩,⟨Z1202,Z5826,Z1202,Z1202⟩,⟨Z1925,Z6909,Z1925,Z1925⟩,⟨(R u116 Z2923 116),Z7637,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z651,Z4854,Z651,Z651⟩,⟨(R Z1389 u123 123),Z6242,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2082 u112 112),(R Z7059 u74 74),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z886 u20 20),Z5337,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1655 u94 94),(R Z6638 u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2556,Z7259,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z321 71),Z4303,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1074,(R Z5612 u42 42),Z1074,Z1074⟩,⟨(R u107 Z1808 107),(R Z6814 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2809 126),(R Z7447 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z522,Z4679,Z522,Z522⟩,⟨(R u84 Z1225 84),Z5994,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1972 u110 110),Z6934,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7719 u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4927 u42 42),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1434 84),Z6322,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7094 u74 74),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3422⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3982,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z917,(R Z5374 u42 42),Z917,Z917⟩,⟨(R u65 Z1704 65),Z6725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),Z7308,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4379,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1121,(R Z5667 u42 42),Z1121,Z1121⟩,⟨(R u116 Z1850 116),Z6857,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2849 u63 63),Z7516,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z561,Z4768,Z561,Z561⟩,⟨(R u121 Z1276 121),Z6066,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2010 71),Z6987,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3204 126),(R (R Z7755 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5017 u42 42),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1487,Z6390,Z1487,Z1487⟩,⟨Z2308,(R Z7139 u74 74),Z2308,Z2308⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34580 ok34580)
