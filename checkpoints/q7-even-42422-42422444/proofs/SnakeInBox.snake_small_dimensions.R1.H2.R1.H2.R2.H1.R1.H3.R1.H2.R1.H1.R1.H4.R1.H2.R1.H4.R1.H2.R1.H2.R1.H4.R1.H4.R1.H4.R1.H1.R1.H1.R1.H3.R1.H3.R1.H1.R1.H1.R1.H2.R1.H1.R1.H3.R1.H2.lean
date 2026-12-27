import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s23061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9328820300) (lf 57349) (lf 57349)) (node (lf 12148121765) (lf 1080963974583681078) (lf 12148121765) (lf 12148121765)) (node (lf 62128917192783) (lf 91268592222216) (lf 62128917192783) (lf 62128917192783)) (lf 140754200477940)) (node (node (lf 7379382255801213173892) (lf 864774695634288664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 8412679173491640680512) (lf 4228243495) (lf 4228243495)) (node (lf 66526426767385) (lf 82469278236694) (lf 66526426767385) (lf 66526426767385)) (lf 3244315)) (node (node (lf 14161207443) (lf 864785690750566444) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 1117015860944044108) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 909823886718713904) (lf 15369789635) (lf 15369789635)) (lf 3211601)) (node (node (lf 10805797005) (lf 1116991671688134708) (lf 10805797005) (lf 10805797005)) (node (lf 125357547602052) (lf 1026943868799320160) (lf 125357547602052) (lf 125357547602052)) (lf 69826438291503) (lf 819754091852234763))) (node (node (node (lf 1204359) (lf 126450682986507) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 123151745384506) (lf 15503646887) (lf 15503646887)) (node (lf 1080987069898621072) (lf 936823494653034504) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 17249018049)) (node (node (lf 11611021453) (lf 8855337958876459368472) (lf 11611021453) (lf 11611021453)) (node (lf 106114751766673) (lf 1080973869248512072) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410617757850) (lf 91270202834976) (lf 120410617757850) (lf 120410617757850)) (lf 3326247)) (node (node (lf 810731505810817156) (lf 963864884029259820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705591) (lf 117656200593492) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820014244) (lf 909831583300108350) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342687)) (node (node (lf 6375612447) (lf 9150620987438333214772) (lf 6375612447) (lf 6375612447)) (node (lf 4899528713) (lf 16442785800) (lf 4899528713) (lf 4899528713)) (lf 141303419363505) (lf 1008906378532012043))) (node (node (node (lf 2483134469) (lf 1035947770391609434) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 1117015860944044090) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48934106587159) (lf 765688908372852748) (lf 48934106587159) (lf 48934106587159)) (lf 3383707)) (node (node (lf 1140957193) (lf 8486466127796380549144) (lf 1140957193) (lf 1140957193)) (node (lf 819754100241744018) (lf 8412724213885960978504) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 105785658228184424395685918) (lf 104464611000356) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473717)) (node (node (lf 963870386017198214) (lf 8855419034664868462636) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115557105825) (lf 1117019159478976596) (lf 106115557105825) (lf 106115557105825)) (lf 8121016421) (lf 3424633)) (node (node (lf 10805780625) (lf 9150449851752004452406) (lf 10805780625) (lf 10805780625)) (node (lf 13960290440) (lf 16443228222) (lf 13960290440) (lf 13960290440)) (lf 2007251) (lf 125351036928011))) (node (node (node (lf 188423) (lf 131950724497520) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 900825487046672448) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603545) (lf 7453250299084138692628) (lf 48934106603545) (lf 48934106603545)) (lf 3260687)) (node (node (lf 11879456905) (lf 9150620972045170425880) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 125351037141068) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288929) (lf 122056931524646) (lf 6510288929) (lf 6510288929)) (lf 3440961)) (node (node (lf 84122774184073) (lf 8855337974269622157364) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 8855473100950141190230) (lf 15235375299) (lf 15235375299)) (lf 130857723052202) (lf 83572212531224)) (node (node (lf 11476967587) (lf 1026920777310175286) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 630578719320277000) (lf 6376005711) (lf 6376005711)) (lf 8523800679) (lf 963875882702389312)))) (node (node (node (node (lf 155655) (lf 123154631229516) (lf 155655) (lf 155655)) (node (lf 15369281669) (lf 105558753935418) (lf 15369281669) (lf 15369281669)) (node (lf 101553901350691461298454544) (lf 7010528434717234380808) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2105581)) (node (node (lf 352267) (lf 1026904284635545624) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 9150593972437638709312) (lf 35737416622125) (lf 35737416622125)) (node (lf 103972048137830297449857048) (lf 7453223280784909303834) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3178785)) (node (node (lf 29138736029715) (lf 94566456180780) (lf 29138736029715) (lf 29138736029715)) (node (lf 1581245) (lf 1117018059967332428) (lf 1581245) (lf 1581245)) (node (lf 15504007331) (lf 12751405118) (lf 15504007331) (lf 15504007331)) (lf 3227987)) (node (node (lf 10805747853) (lf 9150548929844295155764) (lf 10805747853) (lf 10805747853)) (node (lf 98531217785703672605851654) (lf 1080987064327864416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194319) (lf 98961684070411))) (node (node (node (lf 1335435) (lf 136348502523988) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 8456339514) (lf 11879637129) (lf 11879637129)) (node (lf 5839151171) (lf 999873890375893000) (lf 5839151171) (lf 5839151171)) (lf 1157561459784024256)) (node (node (lf 385041) (lf 1080947480969445400) (lf 385041) (lf 385041)) (node (lf 16174686353) (lf 981894675970031688) (lf 16174686353) (lf 16174686353)) (node (lf 794709) (lf 111061412429856) (lf 794709) (lf 794709)) (lf 3260715)) (node (node (lf 47832447049751) (lf 1035922479140929580) (lf 47832447049751) (lf 47832447049751)) (node (lf 12886466742) (lf 1117012562409111636) (lf 12886466742) (lf 12886466742)) (node (lf 7449927719) (lf 936856480001867844) (lf 7449927719) (lf 7449927719)) (lf 3342697)) (node (node (lf 4228112407) (lf 100061195747382) (lf 4228112407) (lf 4228112407)) (node (lf 5973286981) (lf 134699301928968) (lf 5973286981) (lf 5973286981)) (lf 1153054011731837136) (lf 1080963973643681803))) (node (node (node (lf 4630814725) (lf 1026943867054456843) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1080990361923141690) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 104463000387596) (lf 52232641372183) (lf 52232641372183)) (lf 3260681)) (node (node (lf 2214731785) (lf 8265123213309972791320) (lf 2214731785) (lf 2214731785)) (node (lf 169328347856916) (lf 8486529204579442917448) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245099727) (lf 93469628776486) (lf 122610245099727) (lf 122610245099727)) (lf 3424567)) (node (node (lf 13745439023113) (lf 819754093865517108) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231151776) (lf 136347898544212) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 8121016393) (lf 3187075)) (node (node (lf 15100813457) (lf 8486403093894271664182) (lf 15100813457) (lf 15100813457)) (node (lf 13893198019) (lf 16443375696) (lf 13893198019) (lf 13893198019)) (lf 1859795) (lf 131950724382778))) (node (node (node (lf 1237127) (lf 7895981166252251250712) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 1008911876090331200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882121) (lf 81369766608916) (lf 66526426882121) (lf 66526426882121)) (lf 3178773)) (node (node (lf 14027202705) (lf 810742494819418156) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 8456405068) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345490593) (lf 7453277332776530870314) (lf 141302345490593) (lf 141302345490593)) (lf 3195205)) (node (node (lf 720660063086346376) (lf 981883680853688372) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55530505183301) (lf 1117010363788755030) (lf 55530505183301) (lf 55530505183301)) (lf 1941733) (lf 1035911486507892760)) (node (node (lf 12013887651) (lf 963870384271835190) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 82472499068936) (lf 6375989319) (lf 6375989319)) (lf 7986798647) (lf 1008911878976176192)))) (node (node (node (node (lf 548899) (lf 136348502523980) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1116998268757737530) (lf 1368103) (lf 1368103)) (node (lf 123709085524113) (lf 9127378952) (lf 123709085524113) (lf 123709085524113)) (lf 1941693)) (node (node (lf 1400971) (lf 8412580072309605793816) (lf 1400971) (lf 1400971)) (node (lf 62126769446929) (lf 1035933475868033088) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107586587) (lf 7010555466210603302938) (lf 6107586587) (lf 6107586587)) (lf 3326241)) (node (node (lf 46732801122309) (lf 864785694911365164) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564735) (lf 1117024657037197388) (lf 1564735) (lf 1564735)) (node (lf 6778806309) (lf 720966) (lf 6778806309) (lf 6778806309)) (lf 3178841)) (node (node (lf 87971266199692) (lf 8855419039062914973748) (lf 87971266199692) (lf 87971266199692)) (node (lf 48933166964805) (lf 1035953267077333092) (lf 48933166964805) (lf 48933166964805)) (lf 1974385) (lf 98964502642699))) (node (node (node (lf 1597603) (lf 1026938369496236043) (lf 1597603) (lf 1597603)) (node (lf 11141415048) (lf 131948912214074) (lf 11141415048) (lf 11141415048)) (node (lf 14430134467) (lf 7453205258689818394636) (lf 14430134467) (lf 14430134467)) (lf 3219847)) (node (node (lf 81605370723245044590002182) (lf 1026904284635758616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 1080973869248577608) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 7674755349754201849888) (lf 53332690034775) (lf 53332690034775)) (lf 3440941)) (node (node (lf 84023517546408279848181766) (lf 963864884029325356) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1581121) (lf 1080987063388209236) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 8781650089261079969866) (lf 135805726941351) (lf 135805726941351)) (lf 3482023)) (node (node (lf 35736342749209) (lf 1080963973643714614) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852041) (lf 134700107087892) (lf 48933703852041) (lf 48933703852041)) (lf 1153054011597390000) (lf 105562444922938))) (node (node (node (lf 13221568645) (lf 1080989262411497479) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 900825483691229248) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135254830145746) (lf 7453340366678639755276) (lf 135254830145746) (lf 135254830145746)) (lf 3195149)) (node (node (lf 5436088337) (lf 8855446045267516456984) (lf 5436088337) (lf 5436088337)) (node (lf 1098981675319574676) (lf 8855473093253559795784) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123160269340878) (lf 7453277330577507614758) (lf 123160269340878) (lf 123160269340878)) (lf 3440955)) (node (node (lf 48929945346057) (lf 963869282075623476) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 9150566962934502342742) (lf 1597507) (lf 1597507)) (lf 8121098313) (lf 3383707)) (node (node (lf 1008911880453030032) (lf 100061195894838) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535388921925) (lf 134703328313412) (lf 44535388921925) (lf 44535388921925)) (lf 2040053) (lf 9329164346))) (node (node (node (lf 79791760533807327459983364) (lf 810731504266543128) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 963875879145603136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769429) (lf 7010555464011580047382) (lf 66526963769429) (lf 66526963769429)) (lf 3211543)) (node (node (lf 1812111379) (lf 810742499382820908) (lf 1812111379) (lf 1812111379)) (node (lf 1107986125593821334) (lf 1026940568519524428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140752589668512) (lf 11409227818) (lf 140752589668512) (lf 140752589668512)) (lf 3211591)) (node (node (lf 87971199090824) (lf 1080962874132234292) (lf 87971199090824) (lf 87971199090824)) (node (lf 97926681079912863791333380) (lf 9150593986731289870426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676909) (lf 810742494416699403)) (node (node (lf 55528894341157) (lf 8412724203990356328502) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 6125012661583527231496) (lf 14966989007) (lf 14966989007)) (lf 16712130743) (lf 1116998270033264704)))) (node (node (node (node (lf 1204357) (lf 117657073008724) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1080973869248479290) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1008921229322158224) (lf 882780298453483528) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1720444884563640382)) (node (node (lf 9887797105876965343236) (lf 900803493995544600) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11216124835161333678096) (lf 981894675969966152) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610245001371) (lf 122056126218266) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 12147925139) (lf 8412616112101741101100) (lf 12147925139) (lf 12147925139)) (node (lf 35738356211743) (lf 1026938369496236116) (lf 35738356211743) (lf 35738356211743)) (node (lf 130307497435301) (lf 13556711498) (lf 130307497435301) (lf 130307497435301)) (lf 3211615)) (node (node (lf 103364831641740) (lf 8855464075059188760628) (lf 103364831641740) (lf 103364831641740)) (node (lf 5436416071) (lf 9150666050922397696102) (lf 5436416071) (lf 5436416071)) (lf 7583965233) (lf 100064886882358))) (node (node (node (lf 1409359877) (lf 117656804900950) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 1080981565829988410) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973385237) (lf 91268860657676) (lf 5973385237) (lf 5973385237)) (lf 3326211)) (node (node (lf 1695883) (lf 83571340115992) (lf 1695883) (lf 1695883)) (node (lf 12148170915) (lf 8412679177889687191624) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451407) (lf 7010528450110397169700) (lf 69825364451407) (lf 69825364451407)) (lf 3309873)) (node (node (lf 118209782145171) (lf 94566456393772) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926222913568) (lf 1080989262411497556) (lf 175926222913568) (lf 175926222913568)) (lf 135255434215590) (lf 3539315)) (node (node (lf 10625756950164884619280) (lf 864791189114060854) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13960290500) (lf 1103503965503078436) (lf 13960290500) (lf 13960290500)) (lf 679987) (lf 9328820282))) (node (node (node (lf 11074183301) (lf 125353654730852) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 8265042170506912530496) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254830145686) (lf 7453178241490100633620) (lf 135254830145686) (lf 135254830145686)) (lf 3326221)) (node (node (lf 10805715085) (lf 8855464059666025971736) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1117002667207360584) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338081) (lf 11140644902) (lf 6510338081) (lf 6510338081)) (lf 3277119)) (node (node (lf 48930482233353) (lf 900818886621462580) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 9150593984532266614870) (lf 13624713411) (lf 13624713411)) (lf 16040878251) (lf 864774695634010119)) (node (node (lf 2886000675) (lf 1080963973643862070) (lf 2886000675) (lf 2886000675)) (node (lf 5436448781) (lf 134705073340486) (lf 5436448781) (lf 5436448781)) (lf 8523817079) (lf 105562445021248))) (node (node (node (lf 13490004101) (lf 8264961083723387158552) (lf 13490004101) (lf 13490004101)) (node (lf 7449485359) (lf 1035933474257272896) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865689) (lf 10067050518) (lf 66526426865689) (lf 66526426865689)) (lf 3326231)) (node (node (lf 12013707411) (lf 8043600165833586163756) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 119855223881804) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913024067) (lf 114361021104176) (lf 6913024067) (lf 6913024067)) (lf 3342663)) (node (node (lf 10404369013426501148682) (lf 1008905279020630068) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125357748953282) (lf 8855473103149164445786) (lf 125357748953282) (lf 125357748953282)) (lf 62129856897071) (lf 94567060308012)) (node (node (lf 10773348927598900822020) (lf 8855464076158700388406) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040845519) (lf 87970057289736) (lf 16040845519) (lf 16040845519)) (lf 1117028512710705334) (lf 109960223162440))))) (node (node (node (node (node (lf 155653) (lf 117656804573260) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 1116992771602710582) (lf 15369347237) (lf 15369347237)) (node (lf 62128917192781) (lf 7010510420318724866056) (lf 62128917192781) (lf 62128917192781)) (lf 16712122612)) (node (node (lf 1138699) (lf 83567984459800) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 8412697187890150195264) (lf 7449468967) (lf 7449468967)) (node (lf 103972048137830297584173128) (lf 909809594007109654) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3277083)) (node (node (lf 14161240211) (lf 900814488306401324) (lf 14161240211) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 123153758814284) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369789603) (lf 96762929397808) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 12684894363) (lf 98964502904884) (lf 12684894363) (lf 12684894363)) (node (lf 125357748953220) (lf 8855473106447699329120) (lf 125357748953220) (lf 125357748953220)) (lf 13503521126143398363182) (lf 98959939239947))) (node (node (node (lf 1335431) (lf 126453166162004) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 125351037075514) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 74772696842248) (lf 1728595) (lf 1728595)) (lf 17248952545)) (node (node (lf 11610988677) (lf 9150485864056349065240) (lf 11610988677) (lf 11610988677)) (node (lf 132504104607917) (lf 1117002666804346952) (lf 132504104607917) (lf 132504104607917)) (node (lf 794715) (lf 7453232291282698944544) (lf 794715) (lf 794715)) (lf 3162411)) (node (node (lf 1237015) (lf 981879282807177260) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 1008926169741606996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 104459510792254) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 2080595991) (lf 9150666023434607001652) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 1103489669972656136) (lf 48933703852101) (lf 48933703852101)) (lf 132507191877809) (lf 1008906381418037302))) (node (node (node (lf 4630618117) (lf 1080983764853276679) (lf 4630618117) (lf 4630618117)) (node (lf 94569476931722) (lf 1035953265466703930) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775721031) (lf 96766418878476) (lf 52232775721031) (lf 52232775721031)) (lf 3178761)) (node (node (lf 2214731789) (lf 8855401009271242670104) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 8486511190180933402696) (lf 1482805) (lf 1482805)) (node (lf 123710025195735) (lf 111061680865316) (lf 123710025195735) (lf 123710025195735)) (lf 3522869)) (node (node (lf 963870385950048390) (lf 8855464070661142249516) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197630113) (lf 126452293746772) (lf 141300197630113) (lf 141300197630113)) (lf 6913040457) (lf 3449251)) (node (node (lf 12953329817) (lf 900819986133090358) (lf 12953329817) (lf 12953329817)) (node (lf 114362699776136) (lf 16443277380) (lf 114362699776136) (lf 114362699776136)) (lf 2023651) (lf 125353654517818))) (node (node (node (lf 319495) (lf 136348771008632) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 105558754033728) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348809) (lf 104463537258516) (lf 53332287348809) (lf 53332287348809)) (lf 3293455)) (node (node (lf 14026940553) (lf 1035911485635477528) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503480342) (lf 126450682986572) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287299617) (lf 130853024677926) (lf 53332287299617) (lf 53332287299617)) (lf 3506497)) (node (node (lf 88520954929289) (lf 9150485879449511854132) (lf 88520954929289) (lf 88520954929289)) (node (lf 1017928978064244931) (lf 1035945570495938646) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 129757540335786) (lf 963853892201398296)) (node (node (lf 12013838499) (lf 1080963973643927606) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 81372987424776) (lf 7449747535) (lf 7449747535)) (lf 8523800663) (lf 981890281211904064)))) (node (node (node (node (lf 286731) (lf 126450682920971) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 981890277923356730) (lf 125906229502117) (lf 125906229502117)) (node (lf 123709085573321) (lf 7453250292487068925960) (lf 123709085573321) (lf 123709085573321)) (lf 2105533)) (node (node (lf 614411) (lf 1080947480969297944) (lf 614411) (lf 614411)) (node (lf 62126769446959) (lf 8486529200181396406336) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 91269800181786) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 46732801122323) (lf 7379562415175108132908) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685058221) (lf 125352782102604) (lf 12685058221) (lf 12685058221)) (node (lf 1859779) (lf 122058542137406) (lf 1859779) (lf 1859779)) (lf 3391829)) (node (node (lf 12684894357) (lf 963869284760207412) (lf 12684894357) (lf 12684894357)) (node (lf 98531217821735768226848774) (lf 1117015861346893920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 132507192058063) (lf 1026919677798285319))) (node (node (node (lf 1597579) (lf 136347495596043) (lf 1597579) (lf 1597579)) (node (lf 11879620745) (lf 123151745450042) (lf 11879620745) (lf 11879620745)) (node (lf 5839151123) (lf 81373255860236) (lf 5839151123) (lf 5839151123)) (lf 3162371)) (node (node (lf 385035) (lf 1116976278525280280) (lf 385035) (lf 385035)) (node (lf 132504104607889) (lf 1008916274136907848) (lf 132504104607889) (lf 132504104607889)) (node (lf 794701) (lf 10738139168) (lf 794701) (lf 794701)) (lf 3309867)) (node (node (lf 84022336846697872777953286) (lf 1080958476085723180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1573055) (lf 119855223881812) (lf 1573055) (lf 1573055)) (node (lf 6912794663) (lf 107758045675588) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 6375596055) (lf 981884780365168694) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 1103503963624030216) (lf 48933166948361) (lf 48933166948361)) (lf 1153054011731837104) (lf 1116992772475125814))) (node (node (node (lf 9463472261) (lf 1117015861950873696) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 126452293746746) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 111060070252556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449)) (node (node (lf 3288473609) (lf 981868290106933272) (lf 3288473609) (lf 3288473609)) (node (lf 169328347742228) (lf 8855464086054305038408) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008928926708973774) (lf 7453250308979743342630) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522871)) (node (node (lf 48929945346069) (lf 7896026217641687826484) (lf 48929945346069) (lf 48929945346069)) (node (lf 9445602264933595480224) (lf 8412697199984778100822) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8121098341) (lf 3219847)) (node (node (lf 15101075617) (lf 8855337975369133785142) (lf 15101075617) (lf 15101075617)) (node (lf 14698537163) (lf 2007128) (lf 14698537163) (lf 14698537163)) (lf 1859763) (lf 136348770959418))) (node (node (node (lf 1368199) (lf 8412490000317058220056) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1026926274868248640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106505241) (lf 87970996813846) (lf 48934106505241) (lf 48934106505241)) (lf 3195157)) (node (node (lf 7674638256168252833928) (lf 7379508371979579588652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 855784546461073558) (lf 1117010363385823308) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 141302345375905) (lf 792726998811541546) (lf 141302345375905) (lf 141302345375905)) (lf 3227973)) (node (node (lf 87971199107220) (lf 1008905279020564532) (lf 87971199107220) (lf 87971199107220)) (node (lf 55531042054213) (lf 8412724223781565628506) (lf 55531042054213) (lf 55531042054213)) (lf 1941677) (lf 1116976279532273688)) (node (node (lf 15235113123) (lf 8412697182392592056374) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 7231799291609604079624) (lf 7449731143) (lf 7449731143)) (lf 7986667575) (lf 1026926277485690944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495530507) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 109956263641146) (lf 56628540203047) (lf 56628540203047)) (node (lf 132505178546321) (lf 111059801817096) (lf 132505178546321) (lf 132505178546321)) (lf 140753864851644)) (node (node (lf 1663115) (lf 8855301930079440338968) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 1080969472141819968) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 7453277323980437848090) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 10182836929063844724740) (lf 900814488574951468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738356244535) (lf 131949851967564) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778560549) (lf 14898937926) (lf 6778560549) (lf 6778560549)) (lf 3227993)) (node (node (lf 103364831690900) (lf 9150566944242804670516) (lf 103364831690900) (lf 103364831690900)) (node (lf 4899528773) (lf 9150666049822886068324) (lf 4899528773) (lf 4899528773)) (lf 7584211025) (lf 100059450884107))) (node (node (node (lf 7158066364012550996100) (lf 1035945571099918422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11812520072) (lf 136347495596090) (lf 11812520072) (lf 11812520072)) (node (lf 14430134419) (lf 90169349013516) (lf 14430134419) (lf 14430134419)) (lf 3227907)) (node (node (lf 1187979) (lf 1035911484024717336) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1117002666804412488) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701915) (lf 8191264183819008819232) (lf 69825498701915) (lf 69825498701915)) (lf 3457325)) (node (node (lf 100615582834835) (lf 1008900880974118956) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356162593) (lf 1117015860944044116) (lf 35738356162593) (lf 35738356162593)) (lf 135255904018658) (lf 3359091)) (node (node (lf 35736342700049) (lf 1116992771199549494) (lf 35736342700049) (lf 35736342700049)) (node (lf 5436416009) (lf 1103512760522489876) (lf 5436416009) (lf 5436416009)) (lf 974947) (lf 109955995090955))) (node (node (node (lf 10000375941) (lf 1080989262411497483) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510409228) (lf 900825484228100160) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122060220809366) (lf 7674701295563557027852) (lf 122060220809366) (lf 122060220809366)) (lf 3244301)) (node (node (lf 5436219409) (lf 9150593950447406153752) (lf 5436219409) (lf 5436219409)) (node (lf 1098977826827436180) (lf 9150620998433449492552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610177982670) (lf 8781442903887011250214) (lf 122610177982670) (lf 122610177982670)) (lf 3473723)) (node (node (lf 18143619751945) (lf 981883680853540916) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294659) (lf 8412724221582542372950) (lf 4765294659) (lf 4765294659)) (lf 1621357445350457416) (lf 3408255)) (node (node (lf 1335331) (lf 981884780365316150) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 134703328460868) (lf 44535388921869) (lf 44535388921869)) (lf 2007269) (lf 900825483422728199))) (node (node (node (lf 9740205138888510980100) (lf 819738698957897752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 981890277923520576) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332377) (lf 7453277321781414592534) (lf 53332287332377) (lf 53332287332377)) (lf 3227927)) (node (node (lf 1812127763) (lf 819749694074175532) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220062870) (lf 1035947767908483148) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1153045214564843680) (lf 909820589123387434) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227975)) (node (node (lf 1269787) (lf 1116991671688069172) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 8486529214475047567450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 810742500255236140)) (node (node (lf 55528894275589) (lf 8486511180285328752694) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040730831) (lf 7010456377123196321800) (lf 16040730831) (lf 16040730831)) (lf 16577781975) (lf 105562445430848)))) (node (node (node (node (lf 1335429) (lf 119856096297044) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 109959619084346) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080978823360086160) (lf 7674728314962298044424) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1720444884563509310)) (node (node (lf 81000834017446539126980612) (lf 7896107267041817853976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460909) (lf 1008916274136842312) (lf 12953460909) (lf 12953460909)) (node (lf 122060489244874) (lf 909811792090808346) (lf 122060489244874) (lf 122060489244874)) (lf 3227943)) (node (node (lf 10268876933) (lf 8486403088396713525292) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956087) (lf 1035945568885194836) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820260036) (lf 130855440597066) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244383)) (node (node (lf 2214846491) (lf 9150611980239078457396) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 1080990362862747750) (lf 44535120453641) (lf 44535120453641)) (lf 132507192107217) (lf 100064618512438))) (node (node (node (lf 2483101701) (lf 117657073336406) (lf 2483101701) (lf 2483101701)) (node (lf 32438613270563) (lf 117656200593466) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933972254741) (lf 7453232280287582666764) (lf 48933972254741) (lf 48933972254741)) (lf 3449251)) (node (node (lf 1695879) (lf 8043744270026546003992) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 8855401035659521736776) (lf 12148170899) (lf 12148170899)) (node (lf 69825364418639) (lf 765702102512386084) (lf 69825364418639) (lf 69825364418639)) (lf 3375413)) (node (node (lf 819738705199775878) (lf 9150548925446248644652) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115691421857) (lf 1117018059967332436) (lf 106115691421857) (lf 106115691421857)) (lf 135255904018598) (lf 3252619)) (node (node (lf 10625756967207516225552) (lf 864791189650931766) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114362699776136) (lf 16443031590) (lf 114362699776136) (lf 114362699776136)) (lf 1666396739890462770) (lf 117656804573242))) (node (node (node (lf 13221666949) (lf 1117019160754192486) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 8412616123096857378880) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287348821) (lf 87970862596116) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 11879456909) (lf 9150611964845915668504) (lf 11879456909) (lf 11879456909)) (node (lf 11437260579116744491030) (lf 117653516222540) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690018385) (lf 111061815083046) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 10330573011789929414664) (lf 900818887158333492) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (lf 16040681643) (lf 864774700667502616)) (node (node (lf 3422871587) (lf 1116992771199696950) (lf 3422871587) (lf 3422871587)) (node (lf 1695823) (lf 1103503968053215306) (lf 1695823) (lf 1695823)) (lf 8121147495) (lf 105562176651328))) (node (node (node (lf 110511187435657) (lf 8412535036313332006936) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154468903) (lf 1080969471202066496) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 122055857782806) (lf 66526963769417) (lf 66526963769417)) (lf 3490073)) (node (node (lf 14161191059) (lf 8412535047308448284716) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 1026943867054456908) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13060754226330580041762) (lf 11811881008) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3162443)) (node (node (lf 14698111123) (lf 1026919677798547508) (lf 14698111123) (lf 14698111123)) (node (lf 109964384813188) (lf 1035947769519194202) (lf 109964384813188) (lf 109964384813188)) (lf 69826572574799) (lf 94563100622859)) (node (node (lf 12148056227) (lf 1026920779055136822) (lf 12148056227) (lf 12148056227)) (node (lf 1712209) (lf 720650711867850760) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 109960491597896))))) (node (node (node (node (node (lf 286725) (lf 119856096297036) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 900825483422728250) (lf 12148056197) (lf 12148056197)) (node (lf 101553310987325458780586000) (lf 7453232278088559411208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17181909236)) (node (node (lf 106507) (lf 83568521330712) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 8486484164185122619456) (lf 7449600047) (lf 7449600047)) (node (lf 103971162662587912732344344) (lf 936831191771381782) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293467)) (node (node (lf 7748434236364146507923) (lf 94563100737580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 1035953265466703948) (lf 12953559221) (lf 12953559221)) (node (lf 1892579) (lf 12751257662) (lf 1892579) (lf 1892579)) (lf 3260753)) (node (node (lf 10403094669) (lf 8412679166894570913844) (lf 10403094669) (lf 10403094669)) (node (lf 56629748359235) (lf 1035951068054077536) (lf 56629748359235) (lf 56629748359235)) (lf 110621361578709332299202606) (lf 98965375107124))) (node (node (node (lf 1597575) (lf 131948912214023) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 131948912148538) (lf 11879637157) (lf 11879637157)) (node (lf 5839167571) (lf 999873890375745544) (lf 5839167571) (lf 5839167571)) (lf 17248952513)) (node (node (lf 774698310208405636) (lf 1026904284635693080) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460881) (lf 109959619117128) (lf 12953460881) (lf 12953460881)) (node (lf 745557) (lf 7453250305681208459296) (lf 745557) (lf 745557)) (lf 3195179)) (node (node (lf 30238247673875) (lf 1008900880974053420) (lf 30238247673875) (lf 30238247673875)) (node (lf 96114251522628260181950494) (lf 1026940568519524436) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024039) (lf 909831584239665214) (lf 6913024039) (lf 6913024039)) (lf 3342691)) (node (node (lf 4228112411) (lf 900819985864540214) (lf 4228112411) (lf 4228112411)) (node (lf 5436416069) (lf 134699301781512) (lf 5436416069) (lf 5436416069)) (lf 132507057660081) (lf 1026920777309929483))) (node (node (node (lf 2483200005) (lf 1117012563684425818) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1080989262411497530) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 7010555458514021908492) (lf 52232775720983) (lf 52232775720983)) (lf 3211529)) (node (node (lf 3288473613) (lf 9150548914451132366872) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 8855446071655795523656) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025195727) (lf 114360215797796) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 1253401) (lf 1026915281496997932) (lf 1253401) (lf 1253401)) (node (lf 869299194305052832) (lf 1117024657037197396) (lf 869299194305052832) (lf 869299194305052832)) (lf 8121098343) (lf 3506553)) (node (node (lf 15100813465) (lf 900819986669961270) (lf 15100813465) (lf 15100813465)) (node (lf 99739700883462732043010058) (lf 2007110) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023635) (lf 126453166161978))) (node (node (node (lf 581639) (lf 774702703892070424) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 963875879145537600) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 111060607123476) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 11879587985) (lf 9150666008041444212760) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 131948912214092) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345490641) (lf 91265371258918) (lf 141302345490641) (lf 141302345490641)) (lf 3522881)) (node (node (lf 88520954912905) (lf 900818889976905780) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 9150666042126304673878) (lf 1613893) (lf 1613893)) (lf 130857051963562) (lf 1026904284635267079)) (node (node (lf 15235063971) (lf 1116992771199762486) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 666607516339306504) (lf 5302214727) (lf 5302214727)) (lf 8523800631) (lf 1008911876090232839)))) (node (node (node (node (lf 286739) (lf 126453166161996) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 1026926274868150330) (lf 125906229436549) (lf 125906229436549)) (node (lf 132505178595529) (lf 104462731952136) (lf 132505178595529) (lf 132505178595529)) (lf 2007277)) (node (node (lf 1155211) (lf 1116976278525132824) (lf 1155211) (lf 1155211)) (node (lf 35737416605713) (lf 8855464081656258527296) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376087635) (lf 7453232287984164061210) (lf 6376087635) (lf 6376087635)) (lf 3244321)) (node (node (lf 29138736029701) (lf 864785691555921964) (lf 29138736029701) (lf 29138736029701)) (node (lf 1548469) (lf 1080990361923141708) (lf 1548469) (lf 1548469)) (node (lf 1859747) (lf 111063828348996) (lf 1859747) (lf 1859747)) (lf 3490133)) (node (node (lf 12684894349) (lf 8412697181293080428596) (lf 12684894349) (lf 12684894349)) (node (lf 1646665) (lf 8855473108646722584676) (lf 1646665) (lf 1646665)) (lf 16040911055) (lf 1026919677798285323))) (node (node (node (lf 1335443) (lf 136348770959444) (lf 1335443) (lf 1335443)) (node (lf 11812520100) (lf 125351037141050) (lf 11812520100) (lf 11812520100)) (node (lf 102157552558725185994768402) (lf 675616915825278988) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3187075)) (node (node (lf 647179) (lf 963853888913047576) (lf 647179) (lf 647179)) (node (lf 1080969475564863632) (lf 1026930672914825288) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 696397) (lf 909815090625691680) (lf 696397) (lf 696397)) (lf 3326251)) (node (node (lf 84023517438318590189256710) (lf 1116987273641558060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886466742) (lf 1026943867054456916) (lf 12886466742) (lf 12886466742)) (node (lf 61029808136231) (lf 936856480538820676) (lf 61029808136231) (lf 61029808136231)) (lf 3309935)) (node (node (lf 6375858207) (lf 1026920777309962294) (lf 6375858207) (lf 6375858207)) (node (lf 4899512329) (lf 16442818572) (lf 4899512329) (lf 4899512329)) (lf 1085498367919390896) (lf 100064014286859))) (node (node (node (lf 10000343173) (lf 1117015862219309152) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 131949851967546) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631447) (lf 114358605185036) (lf 122609976631447) (lf 122609976631447)) (lf 3326217)) (node (node (lf 5435957257) (lf 8412724187497681911832) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 9150611991234194735176) (lf 99517816152213) (lf 99517816152213)) (node (lf 123160269373654) (lf 8781415882289246978086) (lf 123160269373654) (lf 123160269373654)) (lf 3359035)) (node (node (lf 18143619768329) (lf 8043600170231632674868) (lf 18143619768329) (lf 18143619768329)) (node (lf 1153027620231053472) (lf 8486484176279750525014) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 7584129097) (lf 3416479)) (node (node (lf 123705863905425) (lf 9150485880549023481910) (lf 123705863905425) (lf 123705863905425)) (node (lf 14698504387) (lf 16443490398) (lf 14698504387) (lf 14698504387)) (lf 1728691) (lf 9060728890))) (node (node (node (lf 1122313) (lf 9150359763266782461976) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 1080969471202000960) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882073) (lf 91269531746326) (lf 66526426882073) (lf 66526426882073)) (lf 3227925)) (node (node (lf 1204243) (lf 810742496027377708) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 117656200593484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 140752589668560) (lf 104465013653546) (lf 140752589668560) (lf 140752589668560)) (lf 3342661)) (node (node (lf 84122707067016) (lf 1026919677798481972) (lf 84122707067016) (lf 84122707067016)) (node (lf 55531042086981) (lf 8486511200076538052698) (lf 55531042086981) (lf 55531042086981)) (lf 16175177957) (lf 1116976279800709144)) (node (node (lf 1351717) (lf 8486484158687564480566) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 675614715594063880) (lf 7449862223) (lf 7449862223)) (lf 16712130791) (lf 1035933476740448320)))) (node (node (node (node (lf 1106053) (lf 136348770959436) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 109956800512058) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132506252353681) (lf 9127526408) (lf 132506252353681) (lf 132506252353681)) (lf 69826438225983)) (node (node (lf 1155085) (lf 864774699795087384) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 1116998269160849472) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245066955) (lf 111061009776666) (lf 122610245066955) (lf 122610245066955)) (lf 3227941)) (node (node (lf 10182981044251920580612) (lf 900814489111822380) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244527) (lf 136347898544204) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603336999258325028) (lf 15972810822) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277145)) (node (node (lf 103364831690892) (lf 8855446060660679245876) (lf 103364831690892) (lf 103364831690892)) (node (lf 40136939708425) (lf 1080989263351119972) (lf 40136939708425) (lf 40136939708425)) (lf 7584210993) (lf 100064886734902))) (node (node (node (lf 1089541) (lf 1080981567373705302) (lf 1089541) (lf 1089541)) (node (lf 11812503688) (lf 8456405050) (lf 11812503688) (lf 11812503688)) (node (lf 14698569923) (lf 7010501415318493364236) (lf 14698569923) (lf 14698569923)) (lf 3252619)) (node (node (lf 1187975) (lf 1080947480969510936) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 109959619182664) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701911) (lf 8781559994178788212768) (lf 69825498701911) (lf 69825498701911)) (lf 3178801)) (node (node (lf 118207768879251) (lf 1026915279752036396) (lf 118207768879251) (lf 118207768879251)) (node (lf 175926223028272) (lf 123153758814292) (lf 175926223028272) (lf 175926223028272)) (lf 1108016365720846502) (lf 3391859)) (node (node (lf 53330676293657) (lf 100064014319670) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973286921) (lf 16442900502) (lf 5973286921) (lf 5973286921)) (lf 974899) (lf 5100748811))) (node (node (node (lf 11074117765) (lf 1117018061242564708) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 7896107289032050409536) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108007568553951382) (lf 855760900920426508) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260685)) (node (node (lf 82209907429036952849055752) (lf 1008889887871205400) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675319459988) (lf 9150666034429723279432) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1843297) (lf 104464745218086) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 48930482233365) (lf 1026919677798334516) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033730115) (lf 8486511197877514797142) (lf 5033730115) (lf 5033730115)) (lf 16040960227) (lf 3441023)) (node (node (lf 2617548835) (lf 1008906378532192310) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 134704133701702) (lf 42336231399437) (lf 42336231399437)) (lf 2007221) (lf 105562176585792))) (node (node (node (lf 9740205143286557491204) (lf 7084369463003828371480) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288719399) (lf 1008911876090396736) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 104463671476246) (lf 66526426865737) (lf 66526426865737)) (lf 3277079)) (node (node (lf 10134659219) (lf 7084369473998944649260) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1080983764853276748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589553824) (lf 104465416306736) (lf 140752589553824) (lf 140752589553824)) (lf 3260743)) (node (node (lf 10404224882845061103626) (lf 98964502839348) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907571876035) (lf 8855464095949909688410) (lf 125907571876035) (lf 125907571876035)) (lf 69826572574823) (lf 94561892663307)) (node (node (lf 10773132750418740527108) (lf 9150593966940080570422) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14966972619) (lf 693629114103578632) (lf 14966972619) (lf 14966972619)) (lf 16577781943) (lf 109960223096904)))) (node (node (node (node (lf 1597573) (lf 123154362794068) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 5637767226) (lf 12282290339) (lf 12282290339)) (node (lf 1080987069898670224) (lf 882780299661443080) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17249018097)) (node (node (lf 9887797121270329483274) (lf 8265042148516679974936) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879686289) (lf 1026930672914759752) (lf 11879686289) (lf 11879686289)) (node (lf 122060489244826) (lf 7674755346455666966554) (lf 122060489244826) (lf 122060489244826)) (lf 3260711)) (node (node (lf 12147957909) (lf 900814491930394668) (lf 12147957909) (lf 12147957909)) (node (lf 69823350956079) (lf 1080981565829988436) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099008066820260004) (lf 13959364688) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277151)) (node (node (lf 2214846487) (lf 1026919679543509044) (lf 2214846487) (lf 2214846487)) (node (lf 5973286983) (lf 1117019159881777254) (lf 5973286983) (lf 5973286983)) (lf 132507192107185) (lf 100064886947894))) (node (node (node (lf 4630585349) (lf 1008926172627337306) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 1026940568519524410) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12544182333624451366932) (lf 7010528436916257636364) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3514795)) (node (node (lf 113259362467974) (lf 8265105198911463276568) (lf 113259362467974) (lf 113259362467974)) (node (lf 12282388643) (lf 9150548940839411433544) (lf 12282388643) (lf 12282388643)) (node (lf 105784551419033653416149022) (lf 7010555471708161441828) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797)) (node (node (lf 963853893275631750) (lf 8412697176895033917484) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115691323553) (lf 125352782102612) (lf 106115691323553) (lf 106115691323553)) (lf 1108016365720846502) (lf 3375481)) (node (node (lf 87046201075363972919787536) (lf 8412580088802280210486) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114362699776136) (lf 16443064362) (lf 114362699776136) (lf 114362699776136)) (lf 2023669) (lf 123154631229498))) (node (node (node (lf 13221798021) (lf 126453166358630) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 8855337980866691924032) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603593) (lf 91269397528596) (lf 48934106603593) (lf 48934106603593)) (lf 3211535)) (node (node (lf 14026940557) (lf 1026904286380720152) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 119852807913548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018337) (lf 114360350015526) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 10330573015638421454856) (lf 8265042163909842763828) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15235326147) (lf 8855464093750886432854) (lf 15235326147) (lf 15235326147)) (lf 130857723248842) (lf 83571944030232)) (node (node (lf 6644097059) (lf 981884780365381686) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 1103503968455868496) (lf 5436465227) (lf 5436465227)) (lf 8121147479) (lf 105558753935371))) (node (node (node (lf 13490069641) (lf 9150404799263056248856) (lf 13490069641) (lf 13490069641)) (node (lf 4228243499) (lf 1116998268757901376) (lf 4228243499) (lf 4228243499)) (node (lf 53332287234073) (lf 882787996242837526) (lf 53332287234073) (lf 53332287234073)) (lf 3162395)) (node (node (lf 10403111059) (lf 8855256905078282829868) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 1035951066443415628) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504023779) (lf 855780690921766960) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 119857170497674) (lf 1035926877187506228) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026930679425286276) (lf 1080983765792981082) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 69826572574767) (lf 94567328743468)) (node (node (lf 15369281699) (lf 8855473083357955145782) (lf 15369281699) (lf 15369281699)) (node (lf 53331750412365) (lf 720650713075810312) (lf 53331750412365) (lf 53331750412365)) (lf 206716307161176) (lf 1117002668079775816))))) (node (node (node (node (node (lf 548869) (lf 123154362794060) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 105558217064506) (lf 15369412773) (lf 15369412773)) (node (lf 101553901283135817486237712) (lf 747672310840082440) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2105589)) (node (node (lf 221195) (lf 1008889885857628184) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 8855446067257749012544) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 7453205266386399789082) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3326235)) (node (node (lf 1220629) (lf 1080958476085575724) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 1080989262411497548) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 111063425695806) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 12684845205) (lf 8855401024664405458996) (lf 12684845205) (lf 12684845205)) (node (lf 98530627489893313900199942) (lf 9150666047623862812768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175194343) (lf 98961147199499))) (node (node (node (lf 1204363) (lf 131948912214027) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 136347495530554) (lf 11208532105) (lf 11208532105)) (node (lf 5704933443) (lf 936823495189987336) (lf 5704933443) (lf 5704933443)) (lf 17248821441)) (node (node (lf 139275) (lf 1035911484024651800) (lf 139275) (lf 139275)) (node (lf 16174817457) (lf 963880277192114248) (lf 16174817457) (lf 16174817457)) (node (lf 745549) (lf 104464342564896) (lf 745549) (lf 745549)) (lf 3244331)) (node (node (lf 47832447000599) (lf 1026915279751970860) (lf 47832447000599) (lf 47832447000599)) (node (lf 12886466742) (lf 1080983764853276756) (lf 12886466742) (lf 12886466742)) (node (lf 7449927751) (lf 936853182003937342) (lf 7449927751) (lf 7449927751)) (lf 3457381)) (node (node (lf 6375596059) (lf 100060658876470) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 1103496267042521096) (lf 44535120437257) (lf 44535120437257)) (lf 141303419117745) (lf 1035927979182309430))) (node (node (node (lf 4630683653) (lf 119856096591962) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 125352782102586) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106488855) (lf 792710506137124876) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 5435957261) (lf 963853891597418520) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856932) (lf 9150593976835685220424) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025162959) (lf 7453340379872779288612) (lf 123710025162959) (lf 123710025162959)) (lf 3408183)) (node (node (lf 18143619768341) (lf 1080958477025542188) (lf 18143619768341) (lf 18143619768341)) (node (lf 1153027620231151792) (lf 131949851967572) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7584145481) (lf 3539321)) (node (node (lf 12953329809) (lf 8412616117599299239990) (lf 12953329809) (lf 12953329809)) (node (lf 12175202411205714526218) (lf 16443326538) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2023603) (lf 131948912001035))) (node (node (node (lf 1122439) (lf 774702704428941336) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 981890277923455040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287348761) (lf 9932832788) (lf 53332287348761) (lf 53332287348761)) (lf 3490065)) (node (node (lf 14027071633) (lf 1116976278928293912) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 136347495596108) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025113761) (lf 7010555475006696325162) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 720660063086346376) (lf 98961684267060) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 46734412161093) (lf 1080981566769725526) (lf 46734412161093) (lf 46734412161093)) (lf 1974509) (lf 1026904284635267083)) (node (node (lf 11476983971) (lf 100064014532662) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 666607517547266056) (lf 6375989323) (lf 6375989323)) (lf 7986798679) (lf 1008911876090232843)))) (node (node (node (node (lf 548883) (lf 136347495530503) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 1035933474257109050) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132506252353737) (lf 107761266884616) (lf 132506252353737) (lf 132506252353737)) (lf 2007229)) (node (node (lf 1269899) (lf 83571339903000) (lf 1269899) (lf 1269899)) (node (lf 62126769446957) (lf 1026926276613275712) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087579) (lf 7453250302382673575962) (lf 6376087579) (lf 6376087579)) (lf 3277089)) (node (node (lf 46732801155093) (lf 864785692092792876) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548461) (lf 1117019159478976588) (lf 1548461) (lf 1548461)) (node (lf 1876069) (lf 13556596806) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 12684796045) (lf 8486484157588052852788) (lf 12684796045) (lf 12684796045)) (node (lf 44535120453701) (lf 9150621013826612281444) (lf 44535120453701) (lf 44535120453701)) (lf 131957436235982) (lf 1116991672963498036))) (node (node (node (lf 1597587) (lf 1008923973604081750) (lf 1597587) (lf 1597587)) (node (lf 96768164659336) (lf 126450682986554) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698602707) (lf 7453178237092054122508) (lf 14698602707) (lf 14698602707)) (lf 3195139)) (node (node (lf 647199) (lf 1008889885857841176) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 1035937872303784008) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 87966836375584) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 84023517546404981246148614) (lf 94566456328236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564854) (lf 1035951066443415636) (lf 1564854) (lf 1564854)) (node (lf 131407143526567) (lf 114355115524166) (lf 131407143526567) (lf 131407143526567)) (lf 3342703)) (node (node (lf 1318945) (lf 1035927976698921014) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 16442884116) (lf 5973352521) (lf 5973352521)) (lf 1153054011731607728) (lf 100064887291958))) (node (node (node (lf 11074084997) (lf 123154631475296) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 136347898544186) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 135804653068439) (lf 9395961868) (lf 135804653068439) (lf 135804653068439)) (lf 3178765)) (node (node (lf 3288604689) (lf 8486511163792654336024) (lf 3288604689) (lf 3288604689)) (node (lf 1098981675319574692) (lf 1026930674659786824) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123160269373646) (lf 96768163708966) (lf 123160269373646) (lf 123160269373646)) (lf 3391803)) (node (node (lf 48930482233367) (lf 8412535051706494795828) (lf 48930482233367) (lf 48930482233367)) (node (lf 1153027620096835744) (lf 8855419057754612645974) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 8121000009) (lf 3359103)) (node (node (lf 123708011454617) (lf 900819989488533558) (lf 123708011454617) (lf 123708011454617)) (node (lf 981897982089117834) (lf 16443621486) (lf 981897982089117834) (lf 981897982089117834)) (lf 1108019663920054450) (lf 8456192011))) (node (node (node (lf 9739988966106397196292) (lf 774702707247513624) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 1116998268757835840) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332425) (lf 8191120063133374562326) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 1543675923) (lf 8043591158634331406380) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 1008926169741606988) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709957996704) (lf 111062083518506) (lf 123709957996704) (lf 123709957996704)) (lf 3162439)) (node (node (lf 87971199107208) (lf 1035926877187440692) (lf 87971199107208) (lf 87971199107208)) (node (lf 97926090784102505085681668) (lf 8855446081551400173658) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175177901) (lf 83572212875288)) (node (node (lf 55528894275619) (lf 8855419040162426601526) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027448523) (lf 675614716802023432) (lf 14027448523) (lf 14027448523)) (lf 16712130775) (lf 1080969473014235200)))) (node (node (node (node (lf 1138821) (lf 117656804573268) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1026930672914726970) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1080987069898670280) (lf 8781505937789120135176) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1720444884563640414)) (node (node (lf 9887652990688889487364) (lf 900803493458673688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91882494649641645491191824) (lf 109956800544840) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245066907) (lf 10335485978) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 10268876947) (lf 8265042159511796252716) (lf 10268876947) (lf 10268876947)) (node (lf 69823350956091) (lf 1008923970718318676) (lf 69823350956091) (lf 69823350956091)) (node (lf 125909316706469) (lf 114362765934666) (lf 125909316706469) (lf 125909316706469)) (lf 3162463)) (node (node (lf 103364428988556) (lf 8486529193584326639668) (lf 103364428988556) (lf 103364428988556)) (node (lf 48933703852103) (lf 1117018060370149476) (lf 48933703852103) (lf 48933703852103)) (lf 62129856716849) (lf 100064618446902))) (node (node (node (lf 872488965) (lf 1117010364392734806) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1026938369496236090) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 738667310608580620) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 1695889) (lf 1116976278525345816) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 8265105225299742343240) (lf 12282405043) (lf 12282405043)) (node (lf 69825364451415) (lf 91270471270436) (lf 69825364451415) (lf 69825364451415)) (lf 3211569)) (node (node (lf 118209782161559) (lf 1116987273641623596) (lf 118209782161559) (lf 118209782161559)) (node (lf 175926223028256) (lf 1035953265466703956) (lf 175926223028256) (lf 175926223028256)) (lf 130857387704486) (lf 3424627)) (node (node (lf 10625612834976808763408) (lf 7379562420672666271798) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 114912455598217) (lf 16442982432) (lf 114912455598217) (lf 114912455598217)) (lf 811059) (lf 5637619723))) (node (node (node (lf 13221601413) (lf 125352782102539) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 8043681241621995257920) (lf 97318390292621) (lf 97318390292621)) (node (lf 135254360342678) (lf 82473304375316) (lf 135254360342678) (lf 135254360342678)) (lf 3293453)) (node (node (lf 9731940489) (lf 8486529178191163850776) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1080973870188331080) (lf 1499191) (lf 1499191)) (node (lf 6510338137) (lf 107763280150566) (lf 6510338137) (lf 6510338137)) (lf 3211583)) (node (node (lf 48929945329673) (lf 864790090139303988) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 8855446079352376918102) (lf 5033746499) (lf 5033746499)) (lf 16040878283) (lf 3539327)) (node (node (lf 2885984291) (lf 1026920777310109750) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 16442392646) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 105558217064459))) (node (node (node (lf 9740205143287027277830) (lf 819738700702728216) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228259887) (lf 1026926274868314176) (lf 4228259887) (lf 4228259887)) (node (lf 48933972287513) (lf 111060741341206) (lf 48933972287513) (lf 48933972287513)) (lf 3293463)) (node (node (lf 10403094675) (lf 819749695282135084) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 1117012562409111628) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 111062486171696) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 10404368998033136959498) (lf 981883680853753908) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907571875973) (lf 1026940570264436826) (lf 125907571875973) (lf 125907571875973)) (lf 62129856897103) (lf 94563100622855)) (node (node (lf 10773348923200854310916) (lf 8486529194683838267446) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714443) (lf 7453178234893030866952) (lf 16040714443) (lf 16040714443)) (lf 16577650871) (lf 109960491532360)))) (node (node (node (node (lf 1138823) (lf 123154631229524) (lf 1138823) (lf 1138823)) (node (lf 15503515811) (lf 119852807847994) (lf 15503515811) (lf 15503515811)) (node (lf 8855446076609906933904) (lf 909801896486158344) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17249018081)) (node (node (lf 9887797121270128132100) (lf 8412616101106624823320) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686381) (lf 1035937872303718472) (lf 16174686381) (lf 16174686381)) (node (lf 122060489179290) (lf 7453223284083444187168) (lf 122060489179290) (lf 122060489179290)) (lf 3309863)) (node (node (lf 12147925125) (lf 94563637755948) (lf 12147925125) (lf 12147925125)) (node (lf 69823350956063) (lf 1117010363385823316) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099004218327990436) (lf 14898937944) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3318163)) (node (node (lf 4228128799) (lf 8855473082258443518004) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 1117024657439916144) (lf 48933166964745) (lf 48933166964745)) (lf 141303419363537) (lf 981884783653765174))) (node (node (node (lf 1409392645) (lf 1026940568519524359) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702001000833034) (lf 1080987063388209210) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1761367) (lf 7453250294686092181516) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 1187857) (lf 8412679151501408124952) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 8412697192288196706376) (lf 12282388627) (lf 12282388627)) (node (lf 105785658228184424664121374) (lf 792723700276658212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424565)) (node (node (lf 7896026202252887867526) (lf 8486484153190006341676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 141300197744801) (lf 1080990361923141716) (lf 141300197744801) (lf 141300197744801)) (lf 7584145509) (lf 3408249)) (node (node (lf 10625756967207516176400) (lf 8486367065097252634678) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13490487432) (lf 16443113520) (lf 13490487432) (lf 13490487432)) (lf 2007267) (lf 125351036928007))) (node (node (node (lf 73735) (lf 1117024658312331376) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 9150485886046581620800) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882133) (lf 7453232284685629177876) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 10805715081) (lf 8855473066865280729112) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 123151745450060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 11140792358) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 88520954929301) (lf 8486403092794760036404) (lf 88520954929301) (lf 88520954929301)) (node (lf 14161633475) (lf 1026938371241181270) (lf 14161633475) (lf 14161633475)) (lf 130857723248810) (lf 83571944095768)) (node (node (lf 11208532131) (lf 1008906378532257846) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 7010393326728413020168) (lf 5436465223) (lf 5436465223)) (lf 8121147447) (lf 105562445086784))) (node (node (node (lf 13490135177) (lf 819738703521300504) (lf 13490135177) (lf 13490135177)) (node (lf 7449468971) (lf 105561572671552) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 909809593067552790) (lf 66526963769369) (lf 66526963769369)) (lf 3195163)) (node (node (lf 12013723795) (lf 819749698637578284) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814563866) (lf 1080987063388209228) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876195) (lf 7453340386469849055280) (lf 1876195) (lf 1876195)) (lf 3178833)) (node (node (lf 10805797013) (lf 1080962874132299828) (lf 10805797013) (lf 10805797013)) (node (lf 1026930679425286276) (lf 1117012562812010586) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 69826438291535) (lf 1116987274916986924)) (node (node (lf 125906229436579) (lf 1035927978309894198) (lf 125906229436579) (lf 125906229436579)) (node (lf 62127843434573) (lf 6272640657369000624136) (lf 62127843434573) (lf 62127843434573)) (lf 140754200477940) (lf 9060384844))))))
set_option maxRecDepth 524288 in
private def p23061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36de0348163027534066748281010e076417b82410d4e1cec34d80631bc614ac6804d219c7604ea35bc21719b636dc67745ff8bde17fa352c23d0d4a1d2c35b8d209ccb09246254e3b81da1a12355c08905ee0904355871f0cae1a1400180969a4309dc6904db7992a076413b868501da03c40348c6502c204ea690c0cf06660a4a63fc2770d0b02240d282f70d0919fe044868f0d161cac3a586a90cfe38ea10bc2171a0d31ce2958d20842f085c6498cd119d231cc04381a505ee03cc14081d90d0b1a14120423f847e1a16355871f0d0a05d210bccdb19de32540ec808900c609dc17b82410d4e1cec34d8db703b2018c13b82170a5631fa265c4e70995398e25181b89bbf02346ef4e1585ee032c01b82491c2a08fa730c4cf09a20d3621784a0868b0d3430583449cbf336c16c8c769cbb1d2433e4e0380620e026a6ce03048127be0288d4c93db27b44f7853f13d519860318216816319840584e5b848a396602580d71bad395e1e98d749cab03a46f24e539bd6026a728c02f0701393e2cb84069c9b103c2d84db785b236da725c6ef0c8505e604381789c9309ec6db4e4782b206e2722c6f10dfb1d2c37e4e43812202f2720c0e501791ae605886b9025938fe03580bc837b01dc6ff81bc9c7b0b640954e3b848200340ba4e3985ae0cba71bc037013538d66fe86a68ccb1994058465b8162196c3a4864300e5116626f84589c6737f43814e318cb602c26dccdb9042d1cd63a687350b7538ae02f8e2a9c5f0324716c05f00ed38ae01d806e9b87017c01e83ad00e11a7e26f84088257017c095871f0d3e085400680051b8504ae02f864b0cee04aa36cc72b0db118c6058863103791a0633986809b97004c0588dcb0c5d38a638f86aa8dd71cec37546f98db61be26f5cdeb0161197632e80b09b9b0bdc0588dcd02e91166058840908b2196a713cdff036d389602f80c1012e01c4711cdfd0ca5388618b83349c3f06ac0d48dad05fa38763a986cf8e9a1b3a70dc6730d19386638386db0cb1385e11e8e15812e1aac38f86569b23073c27a470d8e821b8231ec63d0e191b366c886cc8e831d0c3a046638cc602c2385c74d0e15384e15982c89c230cd46cacd950d99369e6d382c69c1f178c25a861a9c1b0acc1634e0b856a0c8417e474f8ea21d3c6d64e0987e602f2703c287046538161fc84ce9bf70acc6fd4e038162372c35246a38e921a8a700c73b0d3537fe3468dfd8e76191a6fbc0631bed37ee1638d8b05f937e63a886cc9bb71a946ed82949adb01346b64df7807201ba328c74b0ca11ad635a8294814b02340524df58112018c0ec8de3047a1a646f9c74b0d4937c60e5834e9bdf023402a80a581ba02926f6c0631bc537ae32d87490c9d37a6025804d032d197e32f80b08de71cec3794de78c6e0a526f2c3f10179378e0ec82169bc308f46efc245014904ae0378003025537763288ddb8e961ada6ecc09307de02f2339c73b0ce51ae6339873b0cbd18de31b86b89baf0234052466f8e9219ba316c0610c591a0e39586829bab0b5c1944dd3834604aa34bc7490d2d37463a5867e9b9f072c19546ef8e921bba6e6c67f1b971d2c32e4dc9867a0caa6e3c689037136d634b87490d1118d60db80b10c6336d4344462d81e602c432d865d0cbe18b431886350d1219fc33981b902ee12c40964dc581ea04ea33ac6750e561a726e1c12b00de19bc3a486429b831a2c6dfc74b0cd536f6046808f032936ee046804b014936e634f80b10c6e198a0bec08f02f936de0ec821482fb03f40be46b581621ad46dac7490cb536ce1038d768d97023c0be463f8c7e1b2a6c5cd8b0d9918f631e87449b63364c320c6410e9d36be09b82f09b5b176430d4d839b061b326d5c2b31b5317f41648da78e7e1af63a686bc9b3f17546cf4da5882602f26d1c6e106691906320873d0bf9368618686129b3f0adc1684d9d8be218062e886210c01366e2e8861d0bfd36662ec85fc9b2f35940194d958c821b726c9c5e50c35364632086dd066d363e19b82df0d8b1b7435fc7510d8918ee35f83370c761b826c6c74f1b171d4435d4d8985620b226c3c07f0781361609382de8e6f1cdc2dd467b8c7a19ea6c1c7510e7936062e885fe9aff072c27a4d7d8c761b2416f470f8ea21c3a6bdc7430d7d0aae15580bc884317ac2338127089506ce14881b30671105e20b80b7084135e62f2831b05b935de2ea8305059d35d66ba8b0d961a14fc2a58b0e961b2c442a08b0c9aeb2c245838545160935ce5118a270a9628926b8cd71184e0e6461146058c3e18126b8c3af073a30826b7c2950d2e1d2435a4d6d80ce037c0b280809ad7001c001800107be0e5c2238387025a1bd46b4c72b0ce9359e05c80bb006535960f181e50b9d358e2d48d6187f202f222ac5c30b921152265c3f10995357e31086049abb17b430147178e921c5a6adc5d10c0935661f8841e9aaf101437784598e921bfa229c4590b8a114a6aac4eb0c25354e27286129a97024c1ac8d4a9aa3139c6a7c3f1099d353603380e3076e02026a5c3ef079d352621884330b9a170416781ff841a07fc0194d478bbe11fc2fe4d458612184a0f3c1e70485350e20584110179350630c8d3f8e7a34f63a8874e9a77177423685fc9a73177c2fe4d378bfa16d41634d35856a0c4c17d4d3383ce088a127c28f049d) (q (ReplayFast.packedGroup 6 0x51466d81d904ea01dc124823d1c52195c062808900c608540cd8df50cc61d3404e8043182634344f78d1707fe318209dcc9519b6076413a8077049208f471486570d521a3c062808900c608540cd8df50372198c3a6809d008613541ed83fd1a1a304c68b80e3076e106203bcc951896085466d80771a36304c09d857782b2346209dc19b0276033c13a8dd500a615da6eac0dd1a2e375468c413b8276319268dc21519b6012c06b819b0aef033c6ef81d9011209d4031823d18c21c7c6f985910a4619741ed85770b1e346a3a8c24b0ea11d3601b80c10e99385e04c84ab0371385615982fa9bef0f5c04c4df5819e09243a64de3858e1af436f83349bb7138c0dc426384ca098c3094dd5837a0ec41988e2d1ba70be43214dc780620df26dcc4dd088a06e470d812c9adf35bc3304d5f825a19bc3344d5d8a561c7a699c6fb1b8d348608c81fb006533a621d811499a3055468c4681825a1a040bb4c9b8ac613fc286820e8e5b032c124872c98b301bc01b8c4a85f3076417c467d9baa19f210accdb03b2334462c82151895316606582730112092401b8e16842b32a46688cdb042a0624602cc6502ae34623a1cd65041d13e66fe8072884f032c1d88742842b109c0ec806304e602240c4821518c9109e0658273048e301217cc69718b108560788c9b0072190c32286970d4618ac6df82151bda090427c8113022a17a417c8e0d084e18e435d4cd199b633446744d018a2607da674ce65192533466548cdb18260364665c04b194b377c649c71f191f14ac6874c8d86a60e22643c56b04d109ae01f809684cf09ac308826698ff06246544c6184e6376c11e4c5f9c0231666ea8214987f03646eb4c3b805a03fc168820e8cfb19fc33a867c981701bc32186491cba1a3c7318176980b075c01d823d1c6a01ba3a8c04103ae1d3611e8e290cae025a3a5c35d06b6173a3a4c1a70df51d0e2cb83e3080d1cee35f86ba8e7318746ad47378d2a1a9a399c2f302791cc602c81208e5f194404b46d7848237cc36b42f38bee0bb203bccdb00ee0b5c3978cff192633a413e82f703b209043538e0104290bae17585c705e51cbe6778cdb04ea01dc16b81d90cfe1a646f982411a02341a396c037012d18b60d3862c837b017c0de46ab84fa1aaa395c0851ca51ca60318db88e4f013409047258346387a342c27d0d091a7e1f0869e8e4702147124721810a38da38fc27b1be901ce02f807280df017c037407580be01d2038c05f00e105d60438174842b018c10a409b810a026a04fc085013d08f6044823c82ef021c0bb438980ca0e2204bc085012d0f1e04583c6870f01941c3438b80ca0e2a10dc063043508660318218825b0184096412f80c204ba098c06102610f1604583c48133021404c409d810a0272120c089048117fe2e885fe8e3b1d0c39b46c98e861b22357c74d0d5d10b639d842c8c671cec31947138e761c4a34ac73b0d2919b639d866c8df71d24718462b8e9218aa373c7490df51b9637386e48dab1b9c36a46c38dce1b0a06ac72301a91b6e39887268c731d4431c44fb8db613ea38ac6db0e5d1c2636d87288e0f1b6c39046ed8db61c1a374c6db0dd91ade38f872c8d671cac38e46a58e561c52347c72b0d1d18be3a5862e8d271d2c37446678e961a4a2ddc7390b7518e639985ba89f71c9427d442d8e1210b206ac66701a9004e31c80128c6718cc009462f8c5e004a315c62b00250c8e17b81a504fa0c8a33fc0631c9119f607980611ba518162e886048cd717446ae46478ba2357a1e7c093079d14762e9851c85a71754169422380d6088a121c0910485079e04881e6828301a40a0414380d2050a040c067010104fe034813e827b01a409e451b8ba6146a290c5d30a41147e2e9851e85a3175416842d58baa0b52167c5d5059d180e2e88602847f17b46cd421780d634ca03bc0771a0d04ee067819b01e2054c01c8df70c8a191c3a5873b0cd61a3408a84a9037101de10b86b70cfe33dc13b813b00ee32346178c8f190e021412481d90d4901de0d2823f00c601dc6058c3f194a032c01b833318fe389c037407784ee01a40ec80771a4108fe04382771996301470a8c3a827704ec6478ccb1816371463086b301960694043803901e219f209dcdc504ee022409d8c59191a2fdc617803903b2032c1248e16827702246e2827700d2069417b823f03b20904353873b18be04ec0a28cd098bf09dc0ec8e3a847f022461d8c5f049203c411f4dc580d2057c6e2467f99ee19fc67741bd89c60ec40de4de18a1600ca679c0f5194701a409d4c7f82b233ca359c15719e519f66fb86430c8a1d243a5867d0cd605dc25281148d371cc4359467f8d6e085c34d867f19b6325403bc1d900c60514044827705ee0904353873b0c8e34646548c1301920ed403b467f80d219fc63f8bf7190e328c6e28c5899470ccc0cf80cb02a6389c6fb4c7f83b201a463f813a8cff09dc0348c05191a328c06581a505ee0ccc33f8dc518bd19fe0a9867f036d1a6e04482770d6e085c66d81d90d3605140af8cd10e761a9c1208d0185ee3252668c6471826319464dc0cb1bed1a6e0ec827700d204ec00c80ed01ea1a1462c8bf70072032c0ec80d9011209dc0468de103b2018c04486a70e7618cc323869b002601cc6f18385193531fe0768c7e8d6f1adc6498d0119a1) (ReplayFast.packedGroup 6 0x39dc08e87850f2a177c158810702460c2416487b10d761afc73882de9cef009c65187b9011a023c0c881c509521ef273ac5ef0c0139ce3d887951ce30c6c3e841e983d207ac2e74e6f861e0292736c0e90839095e06d82571bad39ae2f0861884ab0954734c1e1048534de19b86df0dc21af43a08d369ccf013c0404e658a9e152c5684e638a8a15242a08aca9cbf1d3c39e4abf894a2afa724c06908a52fde2568af68b6b2fdc69c42e387be0e6c34b838a85b70b6c2da82e29c7700dc1e980989c73124c1e24ccd84f23332356c7150d5938d671984069c63194404c4ce9808e33a2715c66d0229387e317864480df01bc397c72f0c891ae603086b89bc301740194ddd8bde374e30f8d809b9b141c2fa85ce9b7709cc0eb8247047936c61f5852707110a566ee82949ac703f40a14d5d856e0c34168426184c2353606d8dd69a6335ec3704d17864236c2687c34f1caa13d2686c11d05a133be10082ce99a318843094ccb8be2366a663c42f0939330e2b38612995b187430943838ada16c21bcc379003a0e0a654c35906f532966c085c30a39327e31282a70b55327631384ec98b3039462c4c958c46184a649c07f02e13226311840f09e931fe158831b05bd31de182861298e70c141684c65895e36b2630c1c509dd31462fb813705dd312e27f855c98631894153834e985f1a4c3804c138e7e17f2605c5030a0200ca602c5fd17ef1c3419b4821839202f2405c80b095a20823a8c207059d1b6627f851c86030acc18046d78e8217f220ac3f1082a02f2181c2b506420c0a355c08d01b202f2354c6510de11a8e1ab83a107121a5e72580728d0b039c6f2467f807a032c1d680728aff14142ae4577899210bc24d450d816e14142c744b9812e34640dc4325885e130c24d421b818e010c1eb809a842b15a410a40a9848e075c6304005800a33ba03bc0571bad001600280a900ee03240608ca9180a06246254175867a074203bc175000a314460980a919b601dc115821b1ac630c210dc0a9017e01346528cda82eb02a433f817517ee062436b8c2f018e32720bac07719b619fc6e48c13045606243518696815300143a880a902e905e62868de082eb15dc65440a9992a01dc66d8c6502ea0cac03b800519b61d446328175181603940ec814503a20624273868518ee371416b8d070152312c2d186ab048a0ab2054c27b03b2018c17b81a50152090435386a91c021a0c36c821b02f20c9425c857f1a611a1607981510d0905d613d81d9067a05d2605c07719b6372468381d900c60694605417582ea341a632cdc91c691a163428d248ea3304c66d875100ed30c66188c9f195a092c6ae4751845609ec3a880e1199531466328cd11951302e6838d171a1e0f7c05446d799b600140a28077045635b44f781890dae1a5c3518e311912092c61746d781ca051419e81d1081e0ab41228c9282eb0bdc36b81748ea3312c3a88cc28d4709ec351469798a2331c1258c0a8cff325403b8dc90d2d19f6044827d1b990d0e18682ce8153022413e82f71a9900166778c95000a19fc0608c4b0152001433f80c918fd0be672f8d068153001433f8cdb00ee0d0c0648ca918ca02a419e82f90c8600e403a838d0cfa31dc5e38d0f064e0e5417482e71a1a0e1602b874b06f50d0e002867f014e02a466d8c6501e200e41c28d0686830d0c1a08612870b076403182f704821a9c6fe8e010c6601d46f683851a1d302e639871e8cff32540028cdb00ee19fc6054c8f84c2375a33fc67f1b92323a6b1c0c31895323e62580c3195119fe60980bf015207646dd8245047a1a9c700867f05ae0a6c1934c599ac613b2605ccdb000a341c0ec80a905ee09043538e010152323a351c1d905ee09043538e011c7619fc16b8dc48d2f38d466d452d856e0b3a002ccef19b601dc2968005192a1a8c0cd8c59181630c401b806f0c861a5c71c867e9817302c62cc6a31c3e066c13d8e2b0c860be419e8ca88d471a8c6e98c589c2f0f8437d4c5998b2192434786450ca2312c65480371c2d374e3518c0b84f60cf417c864318b11a8e6e9827b1c92190c0ec86a3047a09146548e6318163192731c0db1ca7014c6eb4dd384f60cf46e98e499c56387e70f8cc29c6f139c0e84005800a325265ac037074e0f5c659c0711963388c04c40058a5a00146834c5f8d8a0cd2605c0f10072302a296ccdb00ee38dc64a852d01c2304a296cc131c9214b231ac4ff0a3514b66e48c4b00ce023405e83db04f618d40cd81a71966358472a8cb5196232b42968ded0d421c542c985828c6b019c0468ca904f6022403180bd07b6317c198863498bf09ec0ec808900c6317c32f467d867a19f271bce371929392613d87510456330a71dce5f0cfd38de66d8d0704f6076417b82410d4e3804647cc8f1bd938d668381d90d0a03c46324e3184f6330c686851300921cda713c069017938962d385a50c250c8e13f865e82eb0cc419182d71b8a397a002c1750c8601bc00180050d0905d617b827d1cba1a8c0ba800d0481387e06d805504ba375a0bac2f7034a05d239bc1d7047a1cdc0fb4e1b8b1e37d628285629bbf138c2024dd586a60e1a67bc589017901de03b8cf69a371c543504d198ca21a2a03bc07719dd1d363a5837e87ff0fe42c743fd84ea14a42ca8582842b13fc2b1413b8a0a14e203bcc950276))) (q (ReplayFast.packedGroup 6 0x31ec425480380d6167e2f985388a77205c1b388028137093404d44e58e1610f21bfc575063639aa1bec5dd0bf904ae29d837f07420dfc035812b076a3392095c37f00d204ac1da8c8082572f9c1bf812b076a340a095c4e506fe3b24257838d025605440a68c6917ae32bc607837d1aa904ae13a837f019613940d58ec9095e04ac71e82d7076a0e346348bd71a46303c2cf861306fb0df476d459f8c4e0cb21bfcec909ca019c1bf8c2300d22fbc224806b180e2ea42578be5181e39241c683930a563074419837d0a6e184c2cf861f106d0dfe27284af17ca303c724838d1d8e0df41ce838d1d8e0dfc034806717da184c222861f0c4620d2763c06718230e741d48c18981f182c0c584f097cb019c5f24be780ce303c6088be597ca0e745f34c11981e0e841da8c68981f1394607853b0c1612bc1c680bb016a062c2788418981f13942578e49071a02ec05a806900ce14ec7658c1117d230545d083911c4a303c20f837d1aaa05bc7638bf8906f13942578e4900d2019c1ce8bef089220d641a8551106d3b6e1d683b51a553ade1d08bd707562f4229dc53b0bff0e8476d44e589ca0e842ff4ded83b21ca22ffc5ff1a211dae13d8dec8bff0ed4272437d817602d41be841a89cb019c2728d708a77019c6b844e58a763b74034806709ca139c6088be9182a2fe40b78eb71d8e17fc3b584750ebd3b8e1bd8c189dc315bc3094edf860e09c21bfc025002a174c1bf4edd80ce30941ce8c288a773b7429d8c7b1096019c40e84751dbe3b5c1c98c1c9dbf0e8476ec53b18f6212c0338ed7103a11d461183ad1a553b6e1d983b51a5d3b6622e875e9daf0e3476ac025002a0dea769c4991d31076e0ee81db0c713b1e0a784470ec514ee26a853a9d4718946a2453b8a7631ec7518ec7071a019c7598c269da313f428e4ecf8b92170c22b4ecd8b3e184a29dcea3071a0e841da8eb31a5d0b2e35e82ca8a6f14ec2e185369d970ed41d08d109d930e347594ea3876631ec7518ec788f611bc4144ea38732019c61141d583aa3a8a1bec025002a15b41be4ec5862e36b2761c35707893b0601086ca9d7f15b428d4ebd860e0a8c1a74de38c861bbc1c346a98d520262689c2b11bc531ee75e806908a601ac68f8d1318f6338422386030bda14ac4194ebd817601a426884cf0bde10bc22b4eb79d6e01a40338ebb982a053c5f44eb9828e2fa275bc06717f1316e62d814d02a6315a62dcc5b029231aa75ac30903a13ace05d80b508313ac618d8d931d5f0cd4756c6e50ead3aae35e82c89d5301ac03482b705e13a9e0358ea589fa14e2751c2750e51363e0d181a51b1d3a861a98391070d3a7e0ea82830cc113e620284f90e053a7602580d701013a6e2c685050a653a661ac83ce892f125c3654e9780c206ac3314e95886216be1b085ce82bf057c09e45ad8b5a18242d74a25946212b45124c8589da39246a14b2795ea129c2528ae495eb2c9c2568af4990705cc17e4c2d88da049c6168c8507a6320a749c5f70b9d39fe2f88d809ca718440ca8e53032532a628e851b00ba32a26fac5f708a1342e1ba83770065326603f816c98df0064728484f86360cda41ec093012237d23dec5ed0c011ee610082d4884310843dc8e7b0f791ee625487b8905f36043b0c0b9012602442e185ed1d1d108673d84210ec21e8e42684a910591d863d18795105e1d8440f482f8f461e5425484a310351e8e3d1882f095220623d1c7a3095e20f4423c093011e127a3d1c7a3061210fc310877301720cbc2688349038602440478c991a160c8417b876f024e31ba41ec84f107a12d4423484f896212dc42747a39cf61e8a0e7c1cf069d10862108e7e9d2301fc0b74e7f9cf6207c404c4ad10111d86252883c884715b430944219cfe024c04787e90952128c3b0881b1a8e1e5424f84a10e7a206425784230e1e10823f4c08d011e1fa2747c5630aca159c2c74e8d8ae61862745c5870b553a2623c810f1b513a1e10182669d0b0c1c0468091054639da741c08d011e065a73dc309011a023c73d4e818be6115a3d1c7a31cff12a43ce45858b0a1adc3314e7d8496091c6224cbd8e7e1af47064c35986a092465e4e7b83960652404c8090952200273cc5eb1b0939de2b7826c8d470f943514da18bbe36826becd7d0ea931de63b82de9b430b7c2fe8c778c7e1d1a3efc22b069d1ec62ea8c768f2b024c047834c8f0b00dc0388e230e411dce3c280271946050c091808d011e1ec43ef8da10ee6182c3ca4da1804e328c046808f064e1fa618481c303291f8e2ef82b505921cec16f47738ee60c240e183488fbf023404786110f2b1e540ca47738ee617546d047739cee1dcc187879f1cf22f04309479f811a023c0e281948ee739dc049879f0ee61f7c23887e9064a1f8c25387d88ee7177c15a808d0122023c1898e7119da312416f81af0d8e1b240c886bd0dc2041c19a82c904921dca3cfc0930f3a11c43d183250f3e129c3cc4e799cf211c43ef83130f3939e63f483130f4539de048808f192e33c417b8d089ce3177c15a83131b1d1ec6013878502861ec4308860b061e0c2418683270126023400b80910bfe1eac3f8877f062633b4624824b193633023d8c08d011e36f43cacdc5032d1e160138143011a023c73b8dc50f0a1f2c2ff860b03291e1673b8dc5011a023c0ca80271946) (q (ReplayFast.packedGroup 6 0x11fc26c4f5b83f608140194f598bea08847abc5070a712ba625484ab15d137362188dcc95f72bec5964ae189522b82327c6e70c9d304e2ef8c129eab0aa420985ac9ea711e422f88bc95f712b457d4f5181621acc25e4f4f82e6064a5a7c4b3096a2d3a7a6cc7b1b1a3bea45dc4b3096a22ea55bcab709413d2e69882c895c312ac5704d419a8217f223ec47d15653d26103851e9e8f10c42e74f459b7e1bc27a1caef00ae065a59acd0b0a352c0e5818b3495ff0a3414480b092f312b457f4967895212ac4b3496b92f212b44b54b01960212a42558ae696032ccc2568b0095b712ac56d421f843e14e27a0c5391e7f089c1df4f3d85620b7a79dc5f50a713ce62b68ed0987f15b42904aef832630fc0cb4add95de2b7279bca9709562aaa79ac2090a413cc67988e3c9e6711c423a847911393cc62398477158d22e659a847f11713cbe1088f2d8562177c16e4ec194ea11ec5294e3d91a6228c23788b6956f0fd42684463956e38f47608462956f3cbc55b8f2c9e5f2c5c599846915552ade22f8475156d3cb6563845d16b1118e58f846315653cae2ec85df0bb627fa794cdd7033136f605981d11b793c9e0c9819701b20742792c28f06693c8e104851e9b8304546e081b89d5f3abc30c4f219dae0c6c7574f1f851e07c46894ee589663b9278ec31b1c1d3c6e11485369e3312dc2598b589e2f0ebc1d4839d1a512d4e25b8b528a07140c0fe851c9e2b033c0ea44d78636136427084d7066e3ab46c944d9863634e4770873d09b234f46c949dd93a2129c4ee4f13894e298a595cb2b094e2ba2592cb25094e2b82591c31b1a252b7e2538ae695bb2b7425384a315bd2b7656e84ab164525de4bb84a712cd2bc625284ad15e11bde35b86f692d312944b44f11894a12b457c4d37835e34da609c2b10e6a304a4b4c4ad12d12bbe25284ad09522bba581c4ad16053c3e2de85bf0a6525b6256896c9e1b12b44b74975895a25d2785c2a7068d3c2627e8f078bea3bc2782c1f11dd33ba469c4da78562369c2fe4f0388ea34e2780c2a901793bfe1538cae9dfb07c477dc2b1058d16be1af85ae9df314dc11285ac9def103c2d44ef587ee02f2779c29f04d13bc611085389ddf05cc6634eed881e3b62775c5f30a653ba61588da6980f301c2294ee79c260b2415889ac8a7b17cc29e42cb859617f24b0c54b0a9e2582772c4b516951b5e2ec86d69dc70c4c2da4ee1863616d276ec02f003a048276dc43100653b6631184ec9daf179418d86189dab088429b4ecb8be611426c5cd8b1c290d861b083590a3507ae0f581e10a393b26238847515893b1e6c686189d83119423d8aa685970b2c39f4ebd8866173a5aac4b716a932b62e88cac85430a841384cd18ba23342180c3011b16383272fce5f0bf939ae2ba8e6a9d671b3c69a4e6588de11c45664e4d840614723fcc0bb0ff1391e03f81689c7b11bc238845b157937de23288ac9b970c847058db99c3a186227cc0cd09f1345e2f28d168973030c25c4d21840a34826b8c1a11b7119f60d2867c837b03340de4c3b81ea30ea5f3c0cf17cd30d673e8c349abf03247234d2387e21342171c0cd05c52ff60468bfc82eb03940ba409b8082026a425c063109534361d08eda9a0707142784ce58a82399265ac0c71bed32be3118e4c991f031c65a469f81a21a7a391c0370e4532061868d0c906f00fc41b4c7d8c4a3af263dc31b1b2531a606e8c8e8e4303043904c4b8ad2312a617c11d1ab930a602a820e984b1f04607c08701120c02603cdf51b892e3e2e5853895a713fc2b4851c9487152c2a28a428bcf179c2ee85e31739151e2a685470aa22e3a2ffc5ff1ae12b2629f854d0a962b4a24bcacd1cc62b22037c03700dd040e081849697fb019c06b8d60826319d40984bfb8b9e1d2c5f7c509006501be060806e86e301241d2851306e1133e1fa8499099d2fae18786231dc120ce00e8e95056e04823b1c1df0445119e1d183d70086031c1ef835308ce3a8437886f30d261c0c1b784730809119e1d183d70086031c230846706de30bc202475d810e03cc0d18dca8c831184233846d166502ee05d883300d219041cf83951dae31f2320c06900ce0e345f783911daa2faa30bc6410c2d14ee34c86608257067406786b8817702ec1d08832817702ec1ce8832817704ac083838d00d2019c29d80bb02d23b543af8c1d06ce1d7205dc067106602ec613838f1dae307205dc38d017602d4419853b0832019c2738e49185211240e287628a77019c419812b071a02d40a2814717fa3b5c60e838f184e2fec0e884e71c9230a4224853a97f7072c7594bf58356112409648339dae20ca5f6c48f02ed2f9e126809690673b6c4194be5895a1d7241ac18d0c2520ce033812b106620d4611484b8112076431748378186026241ac38d106a009400a806708763b8a41ac06700d22fb40a58107109620d45f0883717ea06045f24837871a019c0348bed029603bc0d1812d0ce236fc08a8047106d2f960b4875e906b019c0348bed01de3b045fa81a31abe20d2425c069102e114c25784c318f6207423d88289067019c1c688331842308c1d188379daa306241ac03f022920ce095806700d22fb4419883517f6051c083883500ce01a461181691db120d6033806917da139c6128445184520ce033806917da308c222846308d2) (ReplayFast.packedGroup 6 0xad448242d39666172c48f900105a52cce599891ea00717cc490892f1e3a31ec49284af1dd92cce2ef90011a721cf435f82d30b8e24147e682110a710b4e599805b05a52cce1c0835906b62cca800c47108f224945b28864966734e439e8d3d094a248c4978b3318f50dd63bc877d040e13f428f8f390a3a24ac308855112260ddc1ba8e3d059d3ffe09a8456987712bc75847519ffe24b42f88d810c1614b46cf80591b3624ac15b87790efa1d44493853f12523d641108f5b18760bc27ffcfff1ff73fec4944fff856e1de43be85f504420bb41788ffd1eb23ffc1028f5b061a30ea7ffcd7706553ff610384fd059e184428e4ffb8a82249c7fcc20715a50f0e20783c290db128c492486790ce21b238cc4bd02ee374438c4ff78a0a14d27fac3050a593fce1828ff1840e14b27f7c3cd0935085e10b822c9fdb01746204f938bca3e4a6bec5e51afa364a7f5c68508a1393e0698e4e8cb7017c32d4fe987d23a827f3c3df088e3a826f2c0e300ce37927f2c3e506ae0e1a7f1c0f1033605da659c3ab07aa32ca7f0c4dd0342357a19dc33f0676184a7efc353072210ec1b74fdd89fe157a7e9cfd30dbd3f6e66f82d91a1108be107822e9fb317746d54315862a0cd27ebcd8d1c253f56688852b19bd320e15a8c829fa71b3c7e8c2b305f91ffe40384a909561ffa7e7c06b00d2172c2e182f08c730acc31c4fcd856a0c4c16e481d8ade189415185aa900f201c256881c97cf00fc5f34ceb8ace33aa544c30d15113f2e1828c309f9315b479a409b818a026a135c0c304d5057e07a815e9b1f066c6c7462d810e18b27e3c3a7007a01c2027c04f1b2d3f16026808099df0c2c6774f4b8a36140c6854f2380b60dea753c0e71c11319e7a58f9e982b0afc15e85f51d4e13f47ac8d0b1e463502150cc67182a052463c40a181420a827e1c3171d5d3f06047809309413e566868f9518393efe09c82f09f1335047c44e61811e024c73088469f7b04cc1784fbb891e36b236cc22705e10e162b685d30db20c3c101829f0a42147413885cb0b860e127dcc309039630c275cceb914ce12b45394805894a12b44024fa98a421474280837a9f23172c2e182ee9e8f14c42e74f378612072c0cc4f19811e02f25b8c4af09e121ce18b88728aef15dc05e45ff8bfe2a6e79b84a9095a2a6a398c199032a03dc3984b5180b6048254acf1916a22dc2501ca0315293a462fb8f468bcf179c748420d841a3e4265cc30d0332065408c8cb89d8f0c5c7638e0c8307130c789818309e13c4e2618cc69d7312947894c5b98b62fe475c8be29d7b091c19a4ceb8b0e157a65fc2471c2932ee2f98ebc9973023c0194c4783ce14da61ec60b033130d62b6851c960730d46738c3d049a32e2574cae9160531060498fa8986f30dc6758c47049632fa61bcc37048e09346204c37986e092465d48f386360c5c4794fb7862e0bf27dacd411d253ece1a68d23093d3ec625484ab14c53eae2e285389e2305ec7884e93885e3a4a36ccfab0db13ebe02e851a996b010c65a4fad81fa328a7d5c56d09fe32a47ce4fa986b200ca36cc56d0db13e9e077812c9f4b11c4442435f86be0f3a7d1c13d05e118ee31d82c69f230c347c84fa1861a172c7678c8105a204646514a4f8bca31fa501ca4f0626280a7cfc317066d3e7627f856d0ac607847c34f9b985e0adc3994f99856e3a4a7cbc3cd18951cce39982ea9f2b0e4c6114f939df61cec63f4c778bb231dc6cc4f9183fe38f47c84f838bea35042e749c19f0627027c8c11905a1269618b89a49f1f00e40384f8d85e23e2e08085ce9f1317dc75e4f878486158a798c119006538f615c82bb0065350615e8d4082d304cc0b44d41857e00ca44ec89d113211fc555489d88f211c444e4a118bb2350230bc5d90c2d2706508832113812d4625a8b50966712bc24d447d9e6238f423e8b329c3b0cac17642ff862e186c70e82fe9f0b17dc21982bf0b9d3b0636581969b7317dc6d74a89823a0b5252fcdf50bee232e2e682ec91930c5c6dc82fe88df232452f8a7d08de2a22464cec108ea11c452c48bd862e0bea447c313111d22ee45d88c9096e22f2463c8cb0962231a504ca09064226ea7c1c31b062e26ca7c0c6c90ea93dfe07c80fb0b9d3df605b81d08383070405e4f7b9c1a0c5c6c54f7983a206427bbc4ff1c9b15ac7264f7581fe115a7b9c3171cd53c4621b849c9d23176c5b14b65838a322255ec381077d11de0e281371d2111ae23688b488bb11ac22e847708c22af249dcb4511ca11845b2493188ea12044564869804e3c42433c86708be11e44344867926211b443348a39ac605a2235cb1f116e11ac559445d91461174462486d926e24ec230886c9ee3328c22b4f6f8bb217745b34f6d8bb2177c5004f6b8a82152c4cf4f6981ba01da7b3c61f1cfd258e4d1854d12c53d961198e6704592e662a18b989ec7103c1e049d3894a12b44e94f6186360cd24bbc36d1ec125a64b489769e23005c0908e828b7707c42f28efd1e9a0ac4361848d0b75374e2568b1096573c445954bf79d5a1862594c5ed1ba52b7e59484a515bd2ca65fb8b289ec30dac5514f5f88fe22c24eac9df095a27527aec62505560d3a4e8c4a909562742785c5f30b9e2fbe2838bee843f142410f4bfb8be62fea72fc5d91cbd383e3128f0a8daf383c36b875489b3)))) (q (q (ReplayFast.packedGroup 6 0x233a7aacf390a9615047aa4fc988e211e44684f8996762d1429f8b409eff174c2e88ead021e23947bac53f11b53d5623c88de957b3b7c2e985bf0b7a1704299853908ae114411083f919461dcc00c802f017a01f455e4f5389562b8a79cc5d31e723cfe2a2854b166d3ce62e98ef99672150459f41c183822062755c1071d55070603f8edf020e16f42e0845107820fc40e04edf8b7a170403484569d57183c7414adb802e0e020e0c60f1d0607043078e8303323aac05e48198ba2206421c8b1e903310e42e98b190a96153c58e8aa71032205c62c8adb162d3166303860d18b13b4e6d285a898b3103c6578c5919113aee23c88be9d5b17442ea88e1021e2682755c0dd01ae0f0274fc6070822073427a48c7808e3f7a45dc8bb118e2352708c56b1c1f14142af4ddf9efe00ca6e3c01b1b8d376e7a988ae9b83080c2b88ede9b4f3e240194da587f2390269dc3f907ea15fa69bc42f06bd20d62e988350ae201da669c27f04f609cc6694d1989be06ea675c05f019609cc0584c318c22065260ac0ef033a3702609c321056a0bea548c50519d5283e07b80fb093926fe682852b19a90866140821891971714465492b9522283c19089be925303040394927833e034433249219a6a0c4c708491f9d5a213a489c13b0b1d241642a877f03e21e3a0dfc0c3106e34640df48f7807601c2476cebb02b2053463c48a39ba205da432c0f30259212e07981768efb0c240ca41e983d2090a3bdc3f51da51de61fa8e9885270924139829287130d5c1f283888eef00dc03847518202050a17ec2b505f91c2628b8b328def27bc27a463d8dd219622c5c5f10c05154e0688dda8a7703f409e451f81be0742280c5291d3e1a84384855289fb0e5c6ef44338dee160a215c5691fb90b86030806305c10f0e425853a86ef18442d8433981ea04fa169c10f1d5504d63bc877d0ea224b419c892b0a9615442a28927122624a42e984fd06ee147c0fe8209026a23dc11085f51eb230547c68032826b1d4449683391256152c493854512520ddc27e851f03da0b4c09a8ee911d90dde3a8892d067224ac2a589270a8a24a427e855112260b4c21989210bba04d4476836506ee247c1e188f70c7a219403f84a9124a07141588ee91b5207b4083851d0c22228c57743c38ea224b419c892b0a96249c2a28f0912510ce61698751125a10cc49085dd026a23b419c89130a9e1524493858b12510ce63a8892d086624841e188650856243469d87470dca13644928501050e0ce40d78c888a031364492840f08561d44496890d05a616b42b9892f14220c5c482442b826a23b43a8892d18620b4c21989210856249c2b6852103da0df439f86bd1a6d10ae153813511da1d4449683c310ca10cc4908541125234ec39f86bd085623dc1108da7045910ae3a8892d0a8204d4476850103e607bc28884331242049c09a88ed05621d4449682d30bba1dec3bb8d3b1b421cf435f82e10502198434c8c13085210ac3174501826a23b416987511dd224b21e1c2d30ea224b409a88ed0ef21df403f83c3121a0a9c119823503da369449385411252088477488f687870b4c21989210ea224b4618807f078624941be850111ee1cf469e8f1d125d1406169813511da10cc4908751125a30c403f837d0e7e1af42ee87790efa14044938541125208841188da783da34de70689048a0301fc2b68ebf1f92140c29085cb0b86140401981ed02660b2c1778107062234dc0b34da58ada0a9c31285b1081a3692618c751125a247c1b282d30866248409a88ed0c7a21942548b65124918f6212810f087a18f41be4bfb884a304c2888ee892470174701820e90db070c1848c3085a710cc490875105a624b2219c751125a10cc2f989290a921514489892b123e40043a8892d086617cc4948541124e170c2a2892b0ada14740f685f711ee175c09a8da711d910ce3a8892d0866244c4368475123d21b6219813511da1d4449689130aa224ac2a789270a9224a449785d90b173ce40f68da71e1223da219c751125a162c49585451252152c49384fd0a7210cc79f851e88671d44496858b12561514494854b124e13f410f85d30ef21df468584331eea173a2c5c751125a162c4948541124e15b428187790efa248c432891f0ea224b423c8751125a1504493856d095221b4492492380fe0efc68584331ffd21b62078caf078208a47ea458b8ef21df4436858b017a104c03e83c090db2fec2e484511eaa1de43be80bd098e1324436892297f7161c2994b3380ba083a3a8cd5b0c3e136449243758bde180a09ac135125a057449383750c3a24ac29f866b12511366254891e86eb04d46ad892c82bb081c0ae82cf0c22182c652415d8b8e172c6c086090a3904d67fd875111ee0dd4493854b0a9e24ac489815d1666243449782051c1e17543bc877d06361364432807f1ec6249436b89211dd60efc76785c90b9604d45fd46d788ca1b5a26cc4d9124a103c77c4e0f8ae624bc18d8a112002247a0aec15d121a2cce1828735865e383a0aec8f702ba17cc49090030eaa1d0469c82d388be247a0aec8f70bbe057448f90011a721cf469e86bf05a614d41088fcd12090b4e2b98ed7125d057647b891f09ee172416990011a721cfc3a2867b0e6a248422b83bf0772048c036807f081e219449281b502b91cd62ef84250e6a) (q (ReplayFast.packedGroup 6 0x88c002806d0166216c117c23104660804156861d105d05265f0814883b3171c2e5853282930014041813b011a02440a4830b040215ac13741498ee61eac3e5805f0166024c0468091011e10843bf832f0fe20c4c3f5885f055a0a3c6488ce719fa311467f8c71047608e41f28357018200dc3ae4083800a01b405c825f0292020c3f882f7045e17d411081d90a6e0a9c489422f800a097c17b80830fe201b400b8029045e0a9c3e28234845f001412f885b045e217a17bc149000a097c04187f100da023414d8e851b8208cc42f8855044214fc42d408381060244548800504be216c80b800504be020c03688550a861ff47b1800504be1e8a041c3310292001412f806d0166217c04182ad03b2216c117c53f202e21520ecc017005217d41108ea5045d020e002825f10be0cc40a4808305ee2152041c2f901050526002825f0eda1fc43d587cb06260c9c0ec885f029205143c780b9016602342dd87ef051e16643bf806f18a60c3c3cf841c8fdf02340488ce71a26311473e806e8b7702cc156830f0f3e2c020ecc00504be1e3c3b687f103b2159c3d5829f0efe024c04887ef108a405c2b1885509ee16ec43147ef8126024404787e9894217242b141d9800a097c3f4876d0c221eac3f887cb064e0c3c1898093002e02443bf8c9b03b11fa6002825f0eda1fc43d5801700521fa43bf87cb064e0c4c3e281d88fd302340488e768f633d8c3fe476d8fd20526002825f0f561db40138ca308421fc40a487cb064e0c4c653814d18e905263f8878f0f561db40138ca3064e1ec40c587cb062631d40a48c628f633a0c3e581070fde218a12fc66b0f6201b400b8029044608cc118825f053e1f1680b820e84bf1ec43e2806d0052088c1198231017202cc04980910b1e0ab412f85608fdf179470987ed0d76053435f8c7e8fdb0acc63347c59b3a108217cc0b3011a0244156857104060c3c1374005a02e0012133c5ed1b01076604680911605020e04680911d0d00160148083000a406c3d581d910b6088c19784210fe226fc18987ca83b31f140138ca320361db43d58093011a148c1978267050e08ac11482f908421fc43e583131242341463a8c4919aa33041ab812503b1099e80d832f0fd6217c29187ab011a02443f6824504ce1f2c11384210fe20c4c676871f19a91fb63d5877f0f9610843f88313051e33d23e2d01b10aa1f1442d807f0ffa153442f87eb81222a423e4c5c7171d1f162a1807f0ff9001600287b1999602e404980911cfe182470d400590aa001442f82f78a7e216c09dc5f5044204ea002c08310aa218c04980910ace2a442b0856310b615cc2e585430bc21ff403f876d05ee1ec43f88005109a06d45fb87ca800b024c0468091011e32bc2078815045608a414f8005120a30cc1e98cc48f6301fc3b6808d002e024401482a71d0a32bc3bf820f109a30dc239882c85ef0bdc3f886250f610bde198832b05ee089c1a142f7804e3e6a041c083183e02e4049809105ee216c3d3cccb0b1e39fc304856085ef020c60f8adb0a4e0bdc2a1853f0f4e1ff442f87c39ec61e8a3d3cd9d19960cac05c858f10c21fbc3e48317182d0bde05c885510b21f0c6ce832b0fd60c5c60b8ccb0b1d020e60f8adb05ee14ac041852b012602442b285c91f8220342538840810721743d385e50052088c049808d010602440478573000a0f9419784210fda1f1418d8bf717be2fcc604819b018609ec6f642f78052088c048808f17fe2fc41978c0308420bdc7394e8f8172024c0488e8e983f307c80e85f5065d407609d8c1f04420cba60fcbe1183d249e37c8926983f218c60f85f50785307e3d58c1f08421fc260fc31b18190f0e11085390b960bb20ecc27b03b201041e14be18bda3604304883c95b7406c0468be10126307c56d8c1907aa205256dc02b15b5406e048809301721d846c086090c3a386e70d8560a03308045444cad8ade32b280bc0910126085280ac30b040209a25fbc31717ee3e7a809c0df1ccd3bc62df85bd1de14046303860d0b61403e2a088dea01b174c2ea900b9ed6265c2a28998825f03bc097500987ea0fe42ae407580ea392e7258fe49ebf03741f7841a990b3d7c0e48c84a007072c2784c858c0e321405e4fdf86b20e027e3c2750cc13e9e1cf90029eff355c7f246a9818e3f941e986a89d5706a47d34abd819a3f1a40cc4390909131e1e984f8882b174c1bc41c183823dfc20a8a9b0ba611d42a7847b16591056755881903822af476f85bd0b82115c22881370ee610542634eab903207047bf8abd020e16f430785c11d563f7c44e84c708ae114426184e702fa064a263cedf0c0e183427684f50b62131c7204fdf8ba611d47ef4f7f8ba63dfc803c39d0752400a802c3791745400e1bc8bd09eff174421c8ab2957b3dfc21c85d30ba22af27bfc5d308723dfc2a790018aa22ce2450c4791142152c44f4fdf8902153c4584f7f8ba63ab6556854b15612af659d8b450a9a2aca0e0c8191dbe174c2e885d503822af47558f551fbe3ffc7bf8eac9fff174c2e88f889fbf3b7c55e8eab1eaa174462c8b00990b131c6424f5f9dbe181c6a184f49eab174c7af84791fbe31647aa88d71ff7151446c4fdf88f211c4467854111993d7e2e98f3918b23f742a08f5f16593f76597847f11653dfe7bf899b0a7e268a467c47108f2) (ReplayFast.packedGroup 6 0x58c28f4bf18be63d5a5f4c4431fd1179e2fd85e68c6b15a431a48338bee20ca027c067009d2f8e15f8f8c97c3159c7c341838c16060a5efc0cb0d4506f60ac81bc913717547cc45e78bb2179a22ec89b08b91d8e3b18232973301646cb4b93818606e2432c1a310c91e9e1db8f6904060de2386c14f1ae10a560628295012d16161c987a688fb06b430a8584874f0e9c23e839f072e0e4460d43a7874e1c341d583a318411c3669483b118310e9e1d38d2a89a73e7c38684d2971f1b2416e44238ba6108a5bec30f19592dbe31383091a1d2db60838f4e8e631cc41384b4d9f9a1c7c69a4b2d8e1a3e7a1d3c3a71a5d1cce3998ca28aef15dc1e580bc858303fc16049318b1e157244dc89b08d224c244dc89b08da11e4553489b9132117c44d4b079da616c256cc45701ea3dc2489cca118da05346004803859e171c6c046c59cb2059a31ec6c505b916ce08e8c928a4315a4290436f80860dbc31e809889ef13dc2d98e8d0abd134e23f8d9885db32f46cc42e585da14d2155c2ab0c4a0d2a011c2e50c0e008c5a6832b0612134a172c2e5065d16762a6854b15b1143658384ad16710b960118b4d06560c241fc82e509a2189c269c2a5069d0b96596832b0612066407b86cb00462d3404783f90bee3d741ff850d1d260b947ab8fb5009a016411842a3971212a45a34023965a0cac03583f905463814268832f0bee244c3128022854701a418483f90c4e008c2698edf1d9e200c5b6402380d6008c1848499065e0d3c7e78f3b07fe0a8c2ce8f8696db280c1ff4b59833a06e25a6cd61011e2cb63be832a8b4316842ce8612962f172c15f82bd1a163afa581c0df1c852986189832114c12b6e1f783ce95930eac7f08dff04312ade1f38e38956b217c1ef8de2954b065402981929483016402a81968d2f1a5c7f240fb81f63b6a501c623198527fe2f982211b5e04dc2e6845693870fdc74c4547952a2e2a24bc4970a8e270c2a785491719270e2a38b930a1e151c5cc49c19e96140c6058d0b1e6926fe77d8d8d1dad2696312856f054616c2495c3051fea01646cf491f856e3142488c30f0325242615b8db8920b0c2c100852c91e712b455446418c8223cc23c847f162d2406049806b1de9233e4678fdc91ff024c1fa80bc91eb1824308834691e719045ac864108e62c7a476c4b116cd234e5a684b516d923165b78b4f16f922be45788d3116e116c46242a1854223b462b815717d123b60a8814b17c522be6ed84711bed0e9e23e83a718452276042827304921ad2402c27b10091ec647687b0912b033c35a488f85be11146c9468181e61a02440cab7093921fe19082b5024e11b463b48758032046457742ed8b96170c17645718ae2080c768485d87c206b437d47c3819e21723b7c76f0f860c6c190888086970c241a545a38b460ab2439c0d11c2d218e1828d9e892f125c6728ac915a921862c783f70ac5130626f84c0901300f41d3880890bf0e6c404485d84f2197a42dc3f710350e3e1ef838f191921661d08db090ab03a4704484d87ea12641e74327867a0c9a297c52f1e8d11660d0845885b30f8c142865e843303240ac807082630b640988218908b0e3c6ea46798cf21be41c5484188920e2a41dc0cd0cb520be1ee8355078d20b607f8f8a88b30f8422c4823801e004409686750cc1207e096800d0cc1206e03380e1017920363a58de09013033403946ad81a61664204427f84fe08f43568582900b02246f64801848e1c7a3fec5830ff3346c33047f5861e090a3f9c25d1ed111f623e8c1d073634b223ec38f072a309a23dc47d113a3ccc240847b115d1fc623c847f16591fbe519847314811fae2b7829f20291fa653b831714591f864958a4b062627fa3ecc9fb151e0c4c52347d18fa226f41908a0c8fa30c6c18b89ac8f9724ac18d8317135d1f163e288f512020c8448847c591e623fc18989088f871dbc44788948ec71d8c11a476f8ede21fa3d8ccab17f2054463547af9382280a3d5cd3913f51e9e1a98db08f470f7c271839708111e7e02e83808f0b03043c2479d80ae174c7ef401b8ba6006c7014799819a0ec42048e3300e11e3e70c84068eff003c1c3476f90e621d23b6c0e31f891da618d89a48ebb279c51a831314fd1d6e25689c28b772ad4299c4ad15490be61d28d2e85ef32a41bc40bb81761fe425687f485df0a9c11a426f844208ca014c11d1d050016049808d011e0014618802901221fa2002c0051012207c2558800800b0714002425f851e248200bcd391b0634d2002c005011a023c00b8190845f1da423c8822800b0014014c8051036129c4004005800a05240e5884709ce12bc3ca81af005208bc3f987d10f5e1dbc41d81271ce108be013813d0126023411782390fc21d6c61687d88473247c63d422f8f3212b43ce40298292072c195808f012612842e685c5004e007e3ca813d05dd005e00f808d0056009c00b8029197204820a4c0b91cc1020e3058dbc800b08bc0a482390f46020c0a4822f04720adc002823b840e0d0a002c14910b6001403688550a7e150c3d8885e847302e404980910f4d08be0418421029200140368239045e1fc211cc149010600140368331047208bc0418331029200a4111800500da02cc1188233040e080442a82ad0a861f0c3fe422f8052088c059822e8473020c19881490052))) (q (ReplayFast.packedGroup 6 0x73a050cead1072028429989770eb60c8441689611cc6152c47988a108be3b240e28abb03063c4c261832502e62c0c6308dfb14ba3d7c0cc81f1020e19da479c321056a17642fe8da918ee1cfc39e810f0d9e1afc5fd86751e5902860508253939a2aca050c8390b3a240c75685d90642094c4508479023a0bec19489c70142152c76442fb8872318a129c59d12060bec24b40a181420c841868acb1232227c0e1811d151206640c981ed012a05cc70586d30daa1a6c3ab82530b2a1862402c321056a17645cf8d391dc61cfc39e87471a2e068436786bf0dca0fb460982dd1c42033c40240a1a0320c2c100829b11e6047c11a86090142020217dc5e506420ad429185fd1b42345c39f873d0d9e1afc17e82fb05ba03cc3b586991ba22fb24e3c1cb1cf62dbc58148a191423ab222ac57308a9240e48189c68b3b2b3c2ce8ad6940b07140c9817d02d5273e2c680bc936f1da44db876914c228123b4ca1b06261da44e7429d853a02f2672c0cd0d4533160bc85648207040c64e4cc1846208b402880e1010132f615280bc802b005478c4435802a10d2622c01518892e6600a8b98966b005459a4577802a15da5b7c01516dd2c1e00a8b06997300547804b17802a2c5a47fc01511fd03ee00a80fa97df00545f74cad802a3c2a155c015055532ae00a8cf6995300546ec480d802a2032653c0151fd9215600a8854994b00547c14c0b802a302a642c0151909316600a8c58993700547aa4c93802a3a9a648c0151fd5323600a8da4938300544e04c41802a310263fc0151f69083600a820c98e3005471e4c6b802a3502602c0151eb52f9600a8d0a95ab00547214acd802a3902355c0150d55208600a88208d0b00543424ac7802a3482551c0151ac12a7600a8e5483ff00540ff4a99802a352205ec01501792a5e00a8d4280670054019440395aa2a8c4088403158d28562568a50942717541868cc2905320a455849cd895a2a8a4e5caad12ef12b454e4403880634b2488ce65158123ce182829b040223ca481c9cb0a962732479c30b046a35b41a74839942612b450a482d905a2a642528a96905b129c4794829895a2a82408cab312ee2b323ffc015086a3fbc019475f82f2173a150c1d31c3d05e600a8178817700540fd8f5b0a16244205ac56b0c2501ae187890280d3005408f8f3080cf188c77b402581ea04f2010c82d02790056012801501760e0400a8069004202d4090806b00ce081c11840b585420c24408829b016a005479482a103961ffa05dc75f0175205e3128382902301ac0338232900f189c1848df08fb7043c6d547d58ad6157a211c62308451f360b989628f770f7c1c3479b86263af469a475f80ce0efa150c2a10f361d7c034c0690ffd1e6e1508be5095201a440345d7834206e2034c06900ce05be0e2816e8543175c15047979fb631e2150c14500d2019c010801502420a822ebc06900ce1ec43ed85d7105212b440845d78f2e175c16b81af0faa0cb43e68127102e20e43dd847916591e5e05a81450176019c3cb45d7816a051405d80670bae1e5e7248e370781175e0d787d500d601a43cb82eb1d520c442eb8c0508f211b440b47978f3612b43cb47cd80d239c463a831b0f99319e2238cde8fb718143ff47d58fb612b43ea4c5783d2158a362cd630d89314e2b6861d1949310e01780211aba3484296472187a61c8224ac495189a034c6214495818a031c67c42f987260be21afc49507ea0d7a33cc679025931461f5838a93d317744f44c498ade32ba622ce911b4d22be32088ae808f10ec02383729223173c21ac43708691ee60e28910886b10d4019433d87c6165c20441cd81ca0cf415640eb839a03aa039c073125200e4615430b86161ee2235c45f08d5041621b810488ab115429e4749810e1d22619c44510c930c654f8ae306d62c125a9cb5317012e7e69c8d3f1dad2e76033804d1bbd2e5e02883809317262c22f898290b7142c1e685648293037c033817310b605225c5cb9d173e14fc5cb449f969211cc5c54149893e02f46e78148893f02e41e5849f094235842e4856490b7037c033809110b60f2c618849f094235842e485cd086e10d42ae86110ad637a4577803302ca1c9c0f08d771ef930c6262849e985b0224139865e97f32fe47228fe48c7b18f419b46cd86261b344b14a1b8ed2286a611cfd3066d308630584ed09ea12bc61047e38c161b7c3a9833716e23b1233bc5df06260ad43f182c90d761af435f8df90dbe3cb417e8337066a09d46c780f3029e033c09686750cee15146f34c21835e08e21bbc60b06ed307e11b8e1087cf021c24983e71ea12dc60d78b708e9f1d3c35d4a2f94621514517496386260bf2098c1a9026125864b08962966b172c15f8b34970f2e1c2398b44965b2cb46cc42818ae60a1c2d5427d850209f466447d99fae3b123e8c7d10fb1306e18b8fd08ceb0bf417d88650cea1daa60cc0ff02852e4e1908d9293d3177c2ec89e896ff2a545bf44d383362e4a0dac1b509a52b2601e8ac890830fa442047a381a21e8a149c0c50525305e0448cea9813032c7164c0387c6393a5f6c1a717d9028618480a097ff17247d54bf987ca3b0a417c3d1105d2c0e313900290b7019c581484587be2112384c09310b5168e07485a283cb07943844bf39e723ffa3bbc0c10eed24a601b89288a3f) (q (ReplayFast.packedGroup 6 0x174c27f8f8482db0424299856d000a270403f8133022e05b228dc56d0a3630fc1df85c30db116c600282a7063e205a2cec00517ca302c28d456f8b123a620b4c11702d114ce1c2810889cb31f4002881d19262692151cd990e8e1b9439f86cf062e0bb465f8e2082130a8c08484e5000a159c288ccaf00ce0aa4655431186223aec58c450d8a1a2c6c23688b28a1b11e422f88c0854714341518549155a15244bb42a38546143459b84ad160914362a782a30a822abc284c4ad153d13962728afb09ca0a8c2a0844a89cb2b84151854108ed12d64b784ad12f911de2548f5288cb233423888b088972bf42568b2e887b016c1c044298ace16c2212cb5316d50f0e5528dd70ef90df617a82f0864b001405e431f881a104c05e42f5856e04f407a82d085cb294c2a78a7685473b542c3810883df25d44c1415b913e2cf209dc29f189104de59084ad15d904262fd8137021204ec24b815b0a82152c59f854b0a82001423b88df173611e42ec81ef1ed6403415b830d1aba0d0c6218ac7106612941928b7882b704dc09d85410a962e0c2fd84ab1619046e59884ab15c904262fd8109026e152c2a08b3f095a35d2084c109138e056a084c15b026e152c2a781091576046c46182a308f22c72151c54b11861b5c4c38f6f163a07be08785fd059636a439f85130b721392084c2e5021204dc36b854b036325fc086c4ad12e1042609b854b08d6152c084889314f6109408785dd06fa1cfc38582f48213152c18f810914622cb45a341098a960c7c4138825116a2d1c51881b106fa1d1c372873d1a7a1cfc35e85dd1b56383476283171c420a8c086810903de12ec30c87c3085218ca18fc37d0e7e1c2c35e873d0bba152c21282a305ea043c44542f587860b2a172c15b023604dc2a7853285473834288863882b704dc2a0854b02b622645c1415b826e152c2a7815b158a152c2a7856e82b704dc17a82a302b6152c00285f504423d6441c85d9063e0b944ca8b3111a21f6c51f431f963a261c46187db1471056e15182f5044204dc2a5815b026e152c2fa831f0ae63fda1e1c51308790c7e18f8a110c2e0c5c51f84b514710c7e18f8b5708da234218fc47f08ca230a17ac2f50bea0cac1e142f58bea088417a80051eb201fc1188c050a110a8e09b854b0545056e53d84a9150d04de0ad87d90bf604ec24b8137171a001423b88d91672176c2fb831f13320adc1868d5d023214b408f8742863f1f6c52241378fb2271c09d85450fb2056c2fd813711ae2a2c2a28b911486228423c8b36826f04dc4ff849700fe05ba18ec005152e361a188c46d08be22c217ac2bf1f7905c67068d311c41056e0ad85fb092e1f64286854516b62e444e3817085a72dcc2528b3682e31514545817111ae11b44508a4282e3151461781c500fe265c0b88b37020e117c7ec8a4282b7056c28642af895a22920adc7d9138e056c53b87d902b6154415788b105a62c64516846d11410b4e0ad8b3c855f2ab44e3811a82b71f642ce89c702b606ce2568a6a82b71b5c11085f5113e11e44508d990e8e1b943a2867b0e7a1c3c39f870b0bb215443e08955146e043c1698425112e06cc165843d055e0c4418e831f00920bd4091844b02b612ec32d48a1862e225a44fc4ad161516762a887d9000a167440382a51142227c54b8c9d15463b52450c7d9100e001415280bd0dae08842a88509157e2ffc444c4c507970f2c24d459d8aa21f642ce8a5b023622422cec59d11ba22fc22f8897062e22222cec5510fb217ec08d859d1572117c44b8317142d046e0e282210bea00147ac807f02e2046c6358e1c8fb32b8457d47438baa129405d8b74820b05ec08246d78bea30bc18682b7000a3574621852d04422b1c1788bf102790b962fa86d70fb215cc18882e48a1308842fa8309038601fc137823105363c1c2e485bf0a121d0c614811b033122662fd84ab1ae9225e6cc87470dca284443fc595066920e615b88630b7603d4178482d97c63e8a3ecc4b508ca185a2ddcc051fe915be2548ab08a67152c55084ad1d5913862188cac88df051c60a445583da26fa17dc0a104a507ce2c38c9e8143028454d41b5895a2562050c1b51f7202820dac75b0bbe26dc19480a10b7620e40f987d9036a11bc52c8d170bfa1b5c25784b30e7e295452b86cf1906331a0dac2fb155606d436b8533154e1154270823888ab12bc26e84b30d9a3bbc55442fb905a11c423d846305f625742b7875318ca11522b7c6bd0d9e3bf47068c13122e07b411b856f061e3bca17dc82d023a0bea22ac2b50bbe1b1c3a98fcd05be150430c821102461154561482d856a34e468b8b9f165a3684299873f07da06840da887f024a1b3c25287191f6d1f665568a5b158224440da853283e720e40508329136e1d6c2dd89cb03e6285452941f3912e188c26a82b5105a256c44c8145038a13c42578d7d1d6208e43ec8f4d019e07cc60a489992b622645e08beb122a07c47828f93029e18ea416c623056a177c4168145038a14cc22f84f1095e186c6be85410ea61d5436786c90cea3f32299c2b51a72345c5cf8b2d1b421cfc3a383ed0d9e1b946098fb71c4209cc29948978c46284a416c82d08f212b444b482d8c46345c5b88b2c8fb711e43ed475b8eb62712316cc1f1c2914ce067862c8697189c0e5834a8143028412941cf8c4e) (ReplayFast.packedGroup 6 0x125a4bbc97d059a0aec0a18305040a25dc0e1897f912a06624bec343060a050c54482d5023225de2e385cd1ee125766bb82310572088a4adc37912b9192e6e2845685330f545fc42939252192c31b8299052633321a5c32f069525667ca8d0d1821189e28286268807105c1bc84028c4f32ec27080328807256420141438c8e050a0b3d01312b5050e3138167060a218c16a82d104560aec4bb834f187a050c0b58e9c92ef070c809462782ce047408f8d6d01023f2c15283450c4e081c197837d092d189e7fa832e82cf191c0b38379040e059c569837882cf18d40b3862708c625da201c0a1080525e64f284a913e9059e4e3816708ba25de4bb841712b2100c05280a08807105c201495992b20e941d68c2692ef189418285d51985059e0e1811d02cd25ae734896b0ac525864b08c00896f2bac58a84b715ed0df6110837c8a9b23942a688da92eb08a43e4497199be0544636483b9076196c0608c4c92df25bc294852b1a2925be66c852719c525b62bf896b865e23d22bfc9cf0afe0f2405e496788360fcc65480b91989258666c839b19b92186430855e8ac3157c2b0809302f125761d382fa8c430c14310834e92b735b416a49599a5a0ecc60e41658c4a0c141158165068e367c1974167860a059c1a44631818618c2125ccb71872092c664437d860a0adc2fa837c82cf0b44460816691db00e401b8c2a918b23b45ab8b89096e2312476cb4f11da23123efc0e7083905960b287de921f12b4487492583da094248bc9d313b924561908e6a92232cf422f8b5e920712b449248fb819a01c2479c4ab14390c664b6897a82530c6409482de91c73ec453a84ad14d1234e23c8a2a91670d4c45946c58b8e1b12468ca7b095a29b207bc5d501ed233653884ad14c922d606088b4867b034c19e44c187c2130227ec0d109f919ee068867a9187039c71b48c185ce3062447c5e3111d20ce0178832913b031444e48bf8172324245ac04319651c660d3871891670e6c55a4873834221ca260c1a1098121d61868874906b036441a48a9800a326a27ec3df09f919ee0d08d18841b083433d4339867204fc15d8c728f2b1d2c21e41939042064a178c795085e32b209cc2b70bea088417885d50272373460248a7840a016c16a42f5856e17d411082f1061a0bd2452cb950a822e6a44cc0051131227e0bd8f129133189c54b8d7e912f172c15c82bb17ca3d2244ac25d1a99224e5ae854116c121de80788d88efb189c6c846e9885e130c765446b88d62c7423c88c286e71df4238847f10ed004e00986e906e50c1e05289f90a8227f20e7c3070536073a445c2b1136121e646e887b0636224241cc0a513c6152c4f048278a821f2a412c07d0179201e77284248fc3383477d89ac8f971f2c3f047f195e22c923e1ca2d095a288a3bec87908f2277a3a2c8d309662d52387c0a50e1d1196467854108c91d0e5a1847911c51c3e4f9854113e111963f884648e170a9c3b146d98ada174c751441392ce25aa192c40d08260c9236bc9d113a918e633d820503f618e2362c5cd05763dc233dc30d06860b5408f8c708c730c340348c7105a10aae05b81c7065e0aaa23ec3ed08f918ce18f85ac8bcf0d9c61841b5836a256a2dcc207151116260cc86c50325146e5bb84b116bd14362ec86188a133c440b644958c4616aa240cd390e8e1b945cf83ed1dc23d840d0889488ef177c1588e88863b362452781471dc106ce0d98a7685db12b44eb40a18bf6028211dc48108ea22c20b7c10f1dcd05a615188fa821b39640cc4109816e0ab2082c477023502960528109020a2b4c103810d12fe15142dc897c821b04245698207020a04342a285b91e190436084823b020a029408641058a36029408481690a8a04140a28ad303da16e42f3850d02de2d0c1768a2e85972a5c1e04105820a05a42a285b9116615445578ae309560c74597410582d216e408485690a06151400282cb13822cd425284ad114e041457942cb8a8a154428441058266045c08241698a3602940848f6f15a607b40b4816f168e2c7423682ed146105be0878479059505a60848569014a00142dc8169167e22d42a48ab1138201fc099816f023505a608485690a3602940028589092a117c23a8abb118605a44e044958b12029424a85490c6604242b480a5000a18e44e084ad115205a603f81c502d118e60848ad303da02941768a18892b16242dc810915a607b42b4851b014a3dbc161800511be0b2c08381c5092a05ac09989c0892b029424a8ad08c6712b458945db8c4e35122dccf09021108ee15b823a8b630a6c403451b8a36042223bc545089711dc2254589814a046e08d84a912f114ce7e48b3108fe22d228dc5f70ba6001427f856915a618d42dc8e4d0a0605b4653835b18ad12562a4899f167e2e6c524847505d905b610481fd00650296084856d014a14cc65782a900ce001465540f7861a3252052c1091eee042429985b10ada00144e0801902da176c07b853b01ea02941e08e590a3e0642052c413014a3de207bc16d0bf6176c4578005021215b42818533138200bc58b851b15a63e742c48ad31f3a15b4281859101ee18cc1e082430456396463c8cf11a22325c6278cfb1a3a125403083df03462272319c40d1a9613447884589820a0f3c2c485dd848610aa2edc1090a6615b400289c10b73))))) (q (q (q (ReplayFast.packedGroup 6 0x163441082cb02872b4c09f82fb0a361ec40a180e306f20be2018c0291bba1754018834305a23ff40fd820502320bc410b86390d9602340ca80b3012217cc32585c90a72089c1c083bf0bfd085e0158626806317cc01485cd02ca00c4362416589861142018c11d140900a603480310051057608d80798a7e112a018c03100f2142c39a855d038e15ac12140838b7612b42528a67143e0c5c57c40298c7200a46de40798fee01e40418d9b0b8a17bc56e849b07f21342041c07901060594640408380f205743fb8083114e0e04018835b06ba085c10082671ab6182407d42678402175413385ed0c12315a10bc079059e05962e38602827300ec672408380d204e41a182d103f6081408c808302ca17146c0860919de0426084853901f504260f385628107170c0848d8101062fba0b2c5d506c6173c3b08638827301a42e685c70b9636041b180830c7104d605b858e821315642aa834e80fb17342e5807c80f31fdc03c8c810b7204742e685cb021216cc64c8d870ee6324a084c37906c6039e002863880fb0d8c747863880f301e4100807d053e1fac2c3821680fb01e467785cd0576171c7b888af0616172c10087f71c9a1fec03e80e70272061420140e78b9a25d41ff849b0a9901f61e08165046901e603487f700fa039c0848079074e04d40fd820706fa0e0209ac10900d201f43fb80e7074e0edc72c85d50b4204d21d3c06900fa039c2ea874d07710df62858be0821301a403e80e70baa1d341e040e788f60e141be837912b20e9c17c407d80d21fdc3fd80e700f2396403e8109076e0ab409a8207044e0e0421888af17e21192218c069065210c429787459a4a349c72b8c54886301a41948bf1028210c209ac06905aa0b3c08c85cd0b8e3dc44578135045a079c61b413586521f146928d2718aa0f4c09a41098e8a0ee2073c0690baa0efc1e081091ed20fcc2d1841d0e1e08d405980e70a6218e43a582cd03311fee034847b082e0df417c8ff906f111962328b008e8b0fcc3a241098b1e04243b147f781261cd431c475d87720be417d474d8b363b323a2c41d00fa0efa1bec32906f91cd61e68adc8793179430c8b8f0ea90d261e483488e1f14dc2d182328c4315242a78b3685f33c5c17c8d2d073234aa1b4c3cd06c50d9e1b483671675187e2c380668c033be45a245ff92ce256a2ddc75d14120c5c18d89a88aff088c118436786ce0dac584436986d20dac573456591ca3dd44704305860a2e2a2a6c1671a3d151e29f88e48a5f1f4441387ae8947201c5bb84a31701146e2a685510a9e2362210c61f10050e9e071814286fb26dc68443399522161c6234305914a15142a58b9082cf0e9c462410d939e14da034c069021a070c2d940fb84862182034c9c7060a01a4431873500d2218c197806910c60df419c810d060a0b442e3860102ce0804210820518e207ec07d88af044610c63cb86d681f7172c2e380fa86fb0c1403482d110c61b121a6c6cb15dd03ee29c8e9b044a089c4b5834506b21f7c1de4069860a17540348625198501a608c80691b3a059c102820103f603ec1be8005014a16ec121834d115e1334218434d90b60ffc3ff40fb823204340348167059a08140fd85d50bee00142dd80fb1bea1d2c1a68de5077113267478c4489630294580434f8a1615846b3858e869b07ec08685d5101a0efa034c3050e6a01a2106c47911a901a60348167084207ec106820515ba10d425841c78a161592034c11915ba328c0b3842103f601a40e3820d060a3e8422984c9079a24c41a6860902fe0d3a270c52f139e01f411944b1910205fc4bb41c782ce1084563820d065e0d1447a81c70afd127e3a58f4088630bbc68f4425893e239a20fcb8711c90b4e2a5854505a508362108167158e0434152822b04aa0efc1e0820d06ba21542b244199ba62d121d3c3a7079214fc772851a87931d145bd84b116c50e9e1a4853f08490d263a28b84868f3cac2fe4167860a3fd439a816685df2a542a38b7f09622da20b3c2ef045a35dc7fa81670572088c2ea830505aa35dc2e385cb05723fd42108b9d021a01f44b642ef821a35dc0b385d5060a0b542e385cb05723fd42108b9d12ea0a6c121822900fa180444b85cd10c218243628339115e0bbc19783490f2e0d1c0bf84a0868f27b44bc84a30e1d0bbe1ac83c9083a0ee20b3c2ef046a04346bb8ff502ce2572138c8ab095a22da106c35919520eea0b3c1d9078205961f98e6c8287399c040804d05a904e62b58270821b08340a1830502ca04347fa8863125608ac1138d6d0c4224240408ff1016604e424b410d841a0c140b381c3023a40640864167884218e400e820d060a059c04082a512ed05967e5820d060a35b40b3816505a908364e38347070a08340a185f7056e24ac2ea874d086202cc05c8419074e107a218c20d056e050c2fb85d5068e218c31c8fcb08623a540bf840389422b721a3c20d1fe6100c1a3441f8fee12b43fd4403816602e420f85fe868f08340a18ff50272367424b420d938e0d1c0a1820d03861b146d9420d92ee10841a3820d003a0c140a18a99080604744bf8a888807050c201820712b9100e01785f31ee10d1e18284e10806189419783468807138420181c312ef0cbc1a24403828639d423d840289c30a9c2108977060a0b4408f81190286175431c84e11cea) (q (ReplayFast.packedGroup 6 0x39321aac35507aa2adc327809885570aac4cd432381120c8a011cbfd00450d8641e89ce863f0a942bb82f7938e2b7216ece69186909966c58e12844f179416e8f811b25082e0f68ad283ff0e6c1b941438ef2352c276401f8ada0bdc1b0801f079e18d456983f703ce09542d6401f8ada0d8417b831f0b5a155c75f851d00ba007c11383c106f5007e17b8465063e205c2d685730ada0d841c1861d0aae161c28e81ed06ee10dc049842503fe007c726827b02d9007e00f8d091faa1f2a00fc2650286179400f86190ea61af477d841283ff15b428e820b10ea07fa21bc4250ada0bdc18f85ad0aae147475f805d06c20fdc23280930ba631fc21b84d10939109617b831f0b5a15b41b0855708ca133c0498f110ada05b428e431f95a60c7c23284cf0ada0d84049850886e723b4038431f8ada13fc28e856d06c2024c235847084cb09941b989e508e627d200fc321003e1fbc18f41438286109223ec13d18fe328a238c49d086f10dc0b6446b87ea024c65c446585ee024c2b68623070616a41fb8cb88583078c160431f91ce0c8444642f78c6a13fc18f856d05ed0c7e049831e85df0bbc05084a288b310341b34431895223ca169c5b705a613da10ace69042910a62f98ad884cb0dcc43e405580aa39bc6f782651aa50e3e1eb8d57071d10860628c2c882300e435143e981a6396c35a42638cde1bbc22483e90efe2fd205dc263017504d609a81d088071a640d180f311450ffe087898887cf271c6ce84b086c717141b143c399b20fa467043a7861e1cc215fc5f7057d0df62b485da86d30c7c1b3c567195616a21a7c34f19110afe15f8fbe86c717242e6882c869f2c1c77642ab934614fc4d0426f80fe09bc15282aa869b24740f8896486872c541b68b48861b162c580430b882607c403442ab8a0a0aaa02cc059041d0aae2fa8221139e14d213dc01902f6045c57742018d7a1b3c10040a1803a02820bccf1104f5050e0bc88b88143143c0a1854f113202820a1c00502860c2c40e82ab1955050e2a0854f000a0c2c312886d054e0b3c21488cf063e050a185c54b0235050e48d89c91e0a257a00fc01f028508067098b6d1fa101a603489031265040e73d8201152e040a17cc2b311150bd62b38efe85e334f435f888e85ab15cc70842d3846e22f2168c5671d1506660528198859f159c0f942cd856a19d2165c3170fc50aee0d383e685730a1423e42b781a2116213dc8470ffd087603f870a842f03b4386420d8d9e3852100ce7b111202f209fc3ed027d07ee49784ad127103ae493838680f7104403d80ea83cf13fc2b485630ade10aa0e5c1cb06120f0a0e3c27b0e6d05e6238820c823f159c30f4119881e3082084c56d195d02ee5208aee80d312ac26c401f88fe3e9200ec01d0176007c15b80690be6088470e40bb803a30bc00f82f50039007e18680690baa042400f801d04020adc6ae852d023e04640fd84c91b7a05e200fc109061a02ec6ee801d0402357429685f7023e046400f8ade82130c3405d80690baa079c00e8905056e30bc6ae852d023e04640fd81c702f218e40848ccb1601042658085f11cfe16bc304810883cf0c3405d80690baa280c00e8ff1185e3574296811f023207ec0e3863902f23d9c56f84350ffe0f3401284c5094224c40bf860903ce1bdc3d88564840f0d9c40840fb843a03ea01dc03b10bd0816487890c840301a4195891e83cf10d41b441d9856e0d0a0e3c32b1d1e04f47c840bb814a007200fc2b700d2175405d832b003d06664fc854513ed064e15a83131b4105962568a2a8287234c443413f81e61c6208eca35095a28a2073cb41095a2c3a041cb3b095a2c2203ecaeb095a2c7a018c46b127500ae1b386210a92179a014c02906420c6c5034029934e0c5c4dc401d861a00a42ea8a030052181400e82d1006201f407381190bf20d0c10382050baa00ac05d819280fb039c034801d05a204641a18205040e07ec6408329006200a4015807d0106342456f82d310ee0b4c23c8ef880fb130c3ff401d806200a42e58e8f0c72007403e9019023a2a240e281c7033101f601486050062172c7478639003a01f40a183cd05720aec3ff8207059a059409f8069065214bc63181d9059615940a58c7483b300c42e58e8f0c72007410082cd040e00a40e3819909ce1d120e3c8951cb21d8a03ec02908420aec0b2813f0062172c7478639003a0ae4034832900fa225c2908569044611741ac855d12621e5c1fc87ff122d01f616a80310b963a3c31c801d05760ae42e680290afe064c3ff83cd094213140bf89310c121bdc03e419395be099c3f841658062172c7478639003a171c2e6802902ca050c54486c482870b3410082bb069900c60738507005600c416883431ffa32040148b290baa050c113822b0a7214dc2e284e105f60de43b682f8828700c41a18ffd19de00a459480690baa064c0f3814305f60de44ac41438a0e127c1df85310285064e387875d07820de20a1c359038d00c601480310286406408e81c50b11050e073814305aa00a401880690f92089416a87c9044e076401582bb027e0ca4291858d1042064c62d876f0d960f346068c631a0a33d4683803917bd050e0ec82cd00560aec0188029165216344108143104a085a165c46b0a960c42133c54b164d085e01882bb059a00a459481d90056) (ReplayFast.packedGroup 6 0x172c2e38bbb071f0514010897086bf00ec0dec5c70b9a2eec122824903790ade0bf8ca080f70adc03d8cd8867b337c0a78c6c80f701ec66b80d71872010c0748cdd07ae10fc42286f10ca20e6a15bc43f00f6335c0748cdd1802336401e88b280f703a466e807b03d30f7c66c41bd83d23322075c4e3037a02c660083091c5d01ee03d803b0b8e173422b803b05ce0cba03dc43f061203a466e80b7016633540588c3900f6328406f8acd1802333c13b8cdf01d606946458cd9056e1ddc32186ef0f763f941a8884d19b50ade0ab817f18b903ae6008037010a0c2405f865a80f733540d7823d18020384028834519be08f460080e1199e0ccc13b819f016230e4042843f00760c240748cdd0166138c03d814502aa053c62e8c6d19e63364635806506a203aa03dc0850c621f943e9807b0eb108f60cf80b118720c240748cdd006e337c2718219843206f6324868f1abd02c60748cdd01ae036c06c8c01199e3284199819f037a337a01dc03b0137104c61c403b99be03a466e803b19ae026c2338cd8813700ec66b8159016602dc0588ca1159a333c04d8c0119be0c240748cdd0eee1e14321864d04921b9c3768cc9084e338c2ad882f19b500ee0ac80b3016e02c46508acd199e026c6008cdf061203a466e803b0eee1e1432682490dda33242138ce30ab60adc1ee8cda8077056405980b7047a02c46508acd0136300466f80e919ba2eec0a2897102ae317401280f5089e11343a58b99007633620acc0e907b23372058c09b180200dc66f823d061203a466e84e30432056432286490ca21a3c2698c8b0162335c1c783d3067902c604d8c0119be00dc18482190c8a19440748cb519b9026e66c80d71872021406f8ca101c2333c66f823d01d2337405f80b31776026c66b8051078e0f4c66d835906be1de4426848b1916066c0588fe302ee317407680f30ebe31b42278161027902c61ef806509c61a1c3418e5d0dda02c434487a3051606ea1e3c0e919ba0f7c06f8ca101ae30e466f830909fa1c0c38086f30ca220dc62e839b000e0e1c1e2c43f088e31b40b080248737035c61c838f817e026204dc0df1942035c61c80e919ba02fc1eb804309fa38c4380403b999e32dc01d8e2301350df6645833d8ef6336a11ec0e919ba338411e82e989b6337a15bc30901d2337405f89290b3238d211ecce119b2104c61c82b71942037c03c830b19b501e606f8c01006e01e40748cdd07c20c2427c80e5199e037c600808500ca03a466e83e1061202fc05b80b317760f5c2ad855719ae33241ac8e9904e608f43538df31c5237f432e8e970eee00ec0d38c6d028a017464580fd08f908f6124827300ca08f46dd81d3196e329c1e78421034e06ac64580fd18d90ade042806501d233741f08309017e068419e82b70cbe0ba460080e10b32333a19ec07901d233741f08309067a30040708ccf04e633241be87030e021bcc37e855b19b60d5c1e98fe5156e0f142248c8b091605f4636433d81d233741f08309017e0ba438183d908090ba601b83091bfa0e6a03cc0e919ba0f8418480bf00f2336c1ab83d3080a1c0437e83c680f3338c1748ccf01c230040728ca100ca0c240748cdd067a0e3c34f87030dfe37f421487170eee160426081451226054c21f8078871f0ba466780e5194206840708c0101d233741f08309017e02dc2bc857d071e335c214871b097e122c74c442986121bcc6fe8c5110821ddc21f8c6d028a054c03c433d980200dc650808501d2337418488730c860e6a174c08500ca03a466e83e1061202fc05b8bbb04f2165c19e82b70e061c0437f8ca11bfa194437d885d0e92037c01d81ab19aa322c600830b18da00dc3bb8cdb01fa02640a283d7194614ec66b82e91a6e359465344258886337a209c0db01ae08ca01dcc01007632da1e7cdfd12510ed67f08cde8737086466f437d861203a43568cdc861b111466f430b980200dc0748cdd07c2131c184c0e904f7337410bc3af19bd05960308c6c82370ed466f40e981c603a4119410582b2337a03cc02518b901a608286d7003a104c034807911c6046c3ec8efd0d7637e435e86df0d7e34f4122830b05622ba40b2831b1646364c4df8d791f3e3dec6078289051a06841f685291bd9046e002801d082601e447181050dae0ac4034830904f60a3c146811b0ada140c1868b0115a618d40f68ae9070a2f947748f931e9a085c31d430d80d201e447181050dae0c2413d828f0236314c034807911c6041436b830904f60a3c08d856d050e18742d58573003a104c0f689bf15d10c2603c88e30626059213dc01d082601e447181050dae082c689417b8bd20c6c2ba8eae820b0294186407980f202941be811b15ba01a41228079061202843ec8ad303fa08240028551020a18d421a856902f22a6c69d89c104f605ec26884291e850df603c86d90fb2057605280a080f301e458083090ad2334203cc7d9061201e46688b0080f30c24304860d160201e4661811a80f31ef403c406982ba0df40344383803a25ea1becb0106fa3ddc3ec437d800a15042a5854f0896046c54d8587053e18ca0aec15d00d10dee3a981af040105761bd815c82cb10c40b28a2082bb3ddc335815d0fb10dee5be806886ef0a3c59142f398d60bca0f3c1e70c690dce2e9837c822f015c04689ef076e3da408b83791816))) (q (ReplayFast.packedGroup 6 0x6340c0802719ba2eec2758d5519be02ec0ab8c01009609841164027804e0104650818918ba00ec03d40d987ee336a01dc027008232840c48c5d01b200ec636814b19bd0366013804b008232845dd809b016309841a0409b994233641ef8065199e06046458087031a06242cc809b067e33540d2827707d1026e1168bbb017500ee01381451d3a0104650851f0c0a135400e838d031231740c08c8b19b20f7c04683fb19be00ec21f8f13077202c437a86f30d4a1c0c3568ccf0456026c08784791326036478d896f01cd0366646870919c202ce2498cda8137135404d8482816333647f2838b19b6270c4b7409b814a2b4c6378ca2807705140208ca10a3e050409e802f004e05140208ca11d3a062466f8605003a317466c83fb0772029401684e919c2110c1ff8b1e805b20d45cb4027804e31b40598c39008232840168cdf12e2052c6008c5d1ada0e3401d832719a900ee66c8447000a02c403080c7010a06a401d8ce1191a338c4b782d90de6314201dccd9018e021426d803b0e12336c1e98f7e8077338c4b78593057100b60208ca11b920baa013c0b300823284013815f18ba01ec0a28041194204f401681410a76057c1158cdf0b16065c18787f50496219a013cc39008232840a2809b19e6317401f80b31946009c0588019087e031c1fd800119b2019401d8cdb0d520e34040896080770104650814519e6317401f8fad1916328c076802d064e33540d2867d0076332204dc43f0166026c66b8c39008232840a285f7057e036462e803f000a029407c8acd02ea377466c80eb0732087c35480e719b60fdc4b740f99872026c66b80d918ba00fc15f843f028a1ccc15e80eb800a000466c83990d52336c620805118020b8c4b780e987ee389a03dc07b1801036e6008037087e0fec1ac8cdb19b2258435440d98136335c15f80b3008232840a2800501b20d6c1ae889b16a1036602d8dc905e502ce6678233045a02cc63680411942026c66b8cdf0296317466c83df00ca05142cc801d187205fc64581a3113a332476e8b970a2e393473440bf83a214cc323841e8167026c66b8233000205147b28cd907be333c2cc822d0082328466f80510166007461c83fb017e317401f80d90a32145c0fe8e4d0b3a03f406b83d319b6036c0e88647102e14cc20f40db8c0a042457780310c16060c0a140d9828a026c66b801d046602fc06c8c6f0279036661c809b19ae02cc66c8c5d007e08b421f86a919b60d643cf40d7818e1e3c04c40bf80a203d409040b3828a00041c68f64813b0ec466f409b874a30e404e8c011012026c322409d813a30e41158cb707ae02cc375837106a63362059c653196902c61f183e119c63234670409d98720f5c0638ccf0b3207a420387010137194465a404180820cf2009c22b04ae32dc66480490a26075c009407987ae0dba027cce30e12336a020c04118ba055466f4041820a30040a280f5003a1c9a01dc0850486156c1228ce3012e0a146f54021803a0482000c09b0042338401d8ca101d2337426f83e1061202fc0428159080a1c0437f87050ca21a3c33d80990002010401b8873196e30041158ccf0512027201dc03b016e1aac0728c39199e06f403c8653016e1aac61c80df1802013c0748cdd04361c8466b8e9919b501e603c8c5d016e1aac61c80df18020c246fe877700f7055c66f4079804233840bf8c8b034e00ec03c81e3016e1aac61c808501be300401b80e5199e03a466e802119c20f8418489291076191413c82730ca2338c66482430ab609143908cda80f302dc3558c39010a037c600803701ca333c0748cdd004233841f08309196e24a441d824d0c8a09e4139865119c63324390855b19b5013e24580e919ba008467082e900f6328406f804f18720084670830b19b201e466d407b81d233740108ce107c200ec05f84df034202c466a807b18da02cc25e87070d2206e40a78cde816700841868ce08163008467080e919ba013c61c80b10cf60ccc66780e1076a3002058c02119c206840748cdd09be02141f08309017e1a2434887170dda12fc202861507a6338c66d855b04fa1bec0328cd8809f03a466e802119c20f8401d80bf01ae036c06c8c01199e328402f84df009e01ec66a8345066609dc33d868910ba13bc3f3407b81fe068446082e7087e328c25e81450e0e1a440dc404f81d233740108ce101b2328426f80d7017e31b44898b590d1a37f4058402381e631b2010c04f19ae03a466e802118020e6c647809a8043013c66b803b00f60e3c65080b30b96171c18480e919ba02fc5dd80e101ae333c61c804307ae32d41af86550cae196434786370dda300c671802319aa0ccc13b81bb036e0a5c0a2840100420594395404f99be08f40758c0101ae30e401d807b071e328405980e919ba154c34886ed01f2013c1ac8cd919b60f4c27e40f981d2337411e838f194200ec03d80b309c603ac60080d718720384667835f097102ce0cf819d19aa2304636404f81ae30e401d85c70b9a02cc5dd8041007e32dc62e80f9009d08f61c78ca100f600ec2e585c7177605140a7802118d903ae1c78ca101d23374036839b047a31b40ce80eb19bd08f601d807b118233541c7823d19410e3e03d803b0b96171c5dd80df18020e3c05980b7159a333c3558c3901be3004184835f0e450e6e600807b0076) (q (ReplayFast.packedGroup 6 0x33740c48ca1030a322c0cd84d501a206e43468dfd157a30043798cd9078a2112011c02719ae000c61c818919420614645819b00d213540098023180203240dc868d1bfa370a011ccd9004e335c1a98cdf00ca000c61c818919420614645819b010e063c029806900022eec6eb803b18d2097412b8d53196e3324670804903ae2fa4378862f0042008a01dc24509aa004c5dd8ccf019e06e434686f30d2a2fa467080551aa632dc12d80491992075c6804027800630e40c48ca1030a322c0cd8069004e00ec08b8c008077336426a8013019206e4346868f1bfa00ec65b88f7073e337a01dcf6917761fcc12c8055199e33241e18c16804f000c61c818919420614645819b00d213540098cdd01a206e43468dfd004e30044b08e2e804f337466c83df000630e40c48ca100d2135400980d119be0e5c01d400380d213540218cd7000630040138ca100b6337404e804d8182004c3bb804d0c92338434785d680b7016c64580271942000c6008cdf011e004c0008cd9073e1ddc32286490ca21a3c7f08ce107e22b5454e806199921cb4667405b804e32840018c0100d2135400984d30d1a37f408d8776804f000c60080370086335c02d8069002607140bf818b1916018463680f502be10fc789802719ba036c4b080f907a6336c0498779180e048454c843c804f004c6a58cdf19b6009c66c40618026068c03084e719c2337c61986711ba2212c24584931a96336a030cc0109aa33740d180370182004c1d980f90eee0f4c321864d19b63974376884b09163a644e183db19c6164c204400380d2004c66f800319ba0184650817f1ada322c1c68cd9000a0f7c0108c6d088e068c0798d6b0cf21aa44b780d9104101860018cdd00d2010c66b80af19be13540098cd9072e0f7c01dc03b004231b201dc19d16b2111c0758688800733640218cd7007631b4009806909aa02bc1db8d6d19422d6434686730d1206740308001138e337c0428447025a21940018c8b0972061c1228f2306f20d642118cdb08360f941f986fb055a338c13c8cce815f031c0618cdd194207144f74043812a01a400980010086031c06080c5018633746008ccf194207146b6822b081632dc56a80050a26092c14e8ad310d5010e66f80af18da010c07f8c8b00d2135400983ab191e22d43bb8cdd19b619241f7868f09a632842738dc502be17dc69b8450808702bc63680f502fe328466c839100860f5466d802118022b2467084990d95010e021801301f203fe0108c00815f02bc2238cd8815f01a44e380ff0dea02bc66c410583461a0207fc06909aa004c6b4868f10ca2d6415b8c8a815f0d4c1c8804309aa004c7f38be9070e3f9466e8ce1015e0fac66d84e719c6328425c82450b46333c124855b199103e63bb80c1196103ae377866f070e003c096404d81a2004c3bb86450c9219443478e3b09a60df2010c0f5009a058401040bf8e72356205dc4e3194102ce0598ffb11b502ce2a0854680f7004c26688bb19c1017e0028041800202f201dc16113dd009e1cf8e4b0eed004e00081450082328401d8c0119be25c40ab8c5d1b8a017c00981d11b3a11ea009c01d008232840138cdd007630044b88cdf02ae31740af814501ea05fc78984e719c2322c0098c39006e030476e8b5119ae0d5456d8cda80bf0104650803b1802337c0ab8c5d02fe02cc6678041194200ec6008971004e337403d840b00022b54664827309ce338426a8cdf02ae31740af843f1b8a004c61c80c100be05145dd8c8b1e260aec66d883315b501ee5dd8001028a0104650802719ba004c61c803b180225c466f815718ba02cc66780bb02be37142fb807b0082328401d8c0119be055c62e8001028a25c40bf8c8b03a2057c6e285f701ea004c61c80370182009c66e8bbb05ce0cec6548fb319b63544670835519ae2d443ca851903b102ee1c680c10b22103c20681d11d6a0cc431286130b362b5414940b3808232840138cdd028a00045dd80b3081e16942d38d4503a102ce0208ca1004e33740a280b3081602ec56681cd003a0c3c43440bb804e33740208ca109ce00ec600897119be055c62e815f14be3712059c041194200ec600897119be055c62e815f1b8a17dc0138cdd028a05d403dc8cb117e1f7a025c245049209346648e69196d011e1f381408077009c66e803b19be05144f78cd70002012c62e814b18da011c0408019027a328c6ee8cdf087633641c880a51565011e66f802719ba05144f78cd70096317421d803b008232842738ce109aa00041c6840f19b200141a9844317d21bc437a86930d4a011c24185410a96043459f404b804e33740208ca10076139c6708cdf028a27bc66b817f003a322c66c81a717d21bc43938edd1ba203b45078adb016605da01dc02719ba05140208ca10076317400e80050e4e03d402586851e21012e0138cdd1a9e337c0208ca1028a338422986411ab6191c30e866b069204d44b7403b804e33740a289ef020e01046508cdf029631b40008eb50a3e335c0098c39032e03f47d6853b1b3a10fc760847b091610bc1c68df519b2133c14c8cda80270104650818918ba01ec01d804119420604645808703123174078818d004e33740a280011d3a012c4f78e59071a335c66f8cd9087601941a980131e4e333c272841d017e0fcc2ca8ce280770104650818918ba) (ReplayFast.packedGroup 6 0x32840008463017e13340048881030230e2017ccd919be110c670802d087e003c6508023177600bc01f81c3028214ec1b1888100f500fe21f802d19b2337c2218ce1005e008c01d803f0ea2358c2508cdf0886338421f84cc807f003c6508023000210fc0168cd919be110c670802f03a230041cf800318ba00e401d8cdb06ae01940458013026600fc0208c39011a060464580f11a4633741dd80cd06b601c41508032807f336466f844319c210fc01f8c390083348c004403f801e328466c8cdf08863384016843f0076060425084cb078100be0078ca10046071427384e9027a00241dd802f187220d41c0402d887e003c650802319b200040b18141027a0064017808107ce147c66f844319c213a446183b9001200b461c402399b231b46338c6d0076336c66c803f00463f9201fc00318ba004c37a8d69025e3aac16b832f19a9007e01d8cdb00262af432186e7105d003e00f800f19ba336401f839719bd00fe01d8cdb06ae1bcc0078cdd008e1eea00fc00f0082337426f80d10342004c34681b8801f337c01f871100063174020800f19ae10ec26e8013003e0ea4242403f801e335c02086ef007d011e2128040804f13540dc400f99b2337c1ce800e803f110c66c400f99be01040d081af0006317400984dd008e300402883b713de05ac00781b90186033c61c8ccf0f4e3da414f801f082e03f43dc400f8082068401d8cdb000631743458dd1004e1a2c328800f0006317402081a109ba011c60080510f4e06bc4f7816b01fa007e046822d10aa31a412b8560801f06bc0018c390322023c007800318ba09ac65b801f17ce2154667404780720862020c03b19b601041f28cd880833384000804107e22b546648cdf0076336c66c8357000a0e745518a9d19c6334c4b78ccf1b621654219404199be33740008ce1001230e40468aa319c6085c66c803b19b60d5c020404387a2231a020c5931b621bcc38187a28077017c6708cdf19b2000c62e8041191603c40238c39002600ec02d8cd68083010c66e8cdf008233841fa84991d32335c0018c5d0026012463680ef19d219a43778fe719b10126020804919c101060218cdd008e30e466f801309b6060465081a101a206e43468713075e0102024c49902f9011e02180088083136c0018c5d002633642218818807f2fa466c401f803e32dc1268ccf012a00240018001007e01042d2823100a23ea41bc4041848a3cdc156403f8092002200fc00318ba00fc0078cb719c6007c6678009012a011c0208049876e08c2020c24b082e2eec02040478006317401f800f196e338c00f8ccf008e0024009872318020edc20b40478012004c3918c01003a0edc65b82a7053e2b4c4858bbb12320d34712806b062e0cac66a404195a638946e387f4803f093413c85950529003e0018c5d007e003c600822b199e007c67182790b2a012c14a401f800a00241f98040801f0014004800318ba00fc009806d0eee1c8c3218645048a1bbc6df8e07199e003c64580f102260b0c0f2892310aa1464000801599521572007c00f002a338c2158cd910b20d443cf401580020fcc00a400f84aa333a004c04f0466013c6008cdd013a013c02982451802011c007805d0006317402480f11916023c0778c6d001203b400f8cdd018e00fc009800101f21ddc1e98dfd19b60d64620884d03c2338466483e1009a328407481cd19c633540d68322809f003c0018c5d009203bc63680f1191603b400f8cdd002608ac6678599009e085c414404f80fe14ec6518375014a2392007c00318ba01240778c6d01e2322c0478047003e33740008cb70462003c122824d199e0ab4198804f00fe0c7c29d404f800631740098cc102c6337c65083af09c620a40df859307a6013a007c231196e000c62e804901e2322c0778c6d001a003c023801f19ba031c01f8013012e194c37986950e2607d40fb810b00c2330466f83af1052152c0b180bb091101861c6807f19b214ec21f87ba80a73004009806e809333741ec8cdd19b20f7c66f8049075e031c0018c5d007e000404c86590dda101426d88ff19c1012666f8cdd018e000c62e803f0026336c1e980990ca619b408a83af0006317401f8cdd19be336c1e980c70132196437683dd080a116c3548cd8808f337466b83a519ba335c009800318ba337c65a86530cda031c21d8ce9001e01e200fccdd018e000c62e803f0026337c00f8cd7074610ec65a80790ca6003c715401f99be164466e80c70006317401f8095002633641cb83df01ae0f4c66d809306b2014c6508061008e21343bc8c8b0916007c600804903fd007e1ac8149003e2e5a023ccdd19b20f7c66f83970b22004c67084db0f32102460086ff04c631b476c804680c333742c88cdf19b20f7c0018c5d007e0e5c06b83d319b6031c030405387be000c62e803f072e035c1e98cdb018e004c27187a30e0a1a3c0dc84d30342014a030ccdd19be33641cb83df087e024c2c8800100be338426d84090e061bcc1c58cab12dd017e1fa805e80b7000403b805706b23ddc1c0405593861772026c4df0099014e645884d19c101260018c5d01e2190c3228e5d0ca205dc00081a719c20fd456a8acd00c1011e0b180470a3d010e0008ca880772fa47a28ce8804f322c078849302ed008e1ce8cde8007337c03480031872004c0138cd70046)))) (q (q (ReplayFast.packedGroup 6 0x3c3c112885507f2240424d80c317562f645dc8bdd02722f6a061c5d30ba20bba060c0c1176902fe06180bf054a031c0028e3f0b7a3a6a063c0bf0b7e16f429c40c58b7e16f4114853881870314061832c818b02fc0618bc10ba6183441e87d10b7601a4642803f06f20dac5e140c39de202fa060cba1029a2eda05fc005017e174c2e88497190a01a205fc005017e03842df86070c1a32ac00a8366817f001405f8c5900d102fe01f85d301820de405f40c18ba6174401540bf807e2e8c1d08bd08177178c1908d8480971b7c0258336816b2dc419b40b382e20a04763404b86361b1c36f87531af239e4025833518f63b5c14180cf09760262017c5750bc200ba020c28f1f8500fe03d803e805f0c5c0178f72807f010401f82fa808301041c280b3105202d4147801d0eb62b4c0f687691a2606d205cc37f012502d600e80b30eb620a456981ed040623ac48e89bf0b2a2c8a059c06906e62944256809c8163082456940af802e1e6c0e38fcc815b3bec70689a681570b740f3408b8356022a049ced718f60fb418d82b10dca1b0c31f8335066e3bec6bc80cf0342024a053c09d014e029404e40a78b1629f204eca7f013a29ec00e8957014e02ac53e89bb15a607b477d86bb00d234f45948a790b7639aa055c0a71376027453d8ad303da00744ab82b114c63ba402d84a71df615143aa8a730d7629e435f8a7f00d21ba453885bb111d029e53b80a714fa02742a58a7a814f029c3358a78814f027453d853f14ed02760348023013a181453e409d94ee02742a08a78813b01a408f823f14fa01a401182e481370074478400b8016120204cc00b1a65025e0058f14812b002c57f409380160752048c00b0255023e0058e968117002c35c408980161992043c00b0cc5021600587288103002c35a40799c1e039a03bcc5f1e59009e013806880cf17946e5402f86f62fda005c077014a00bc3e7808b011202043d68d350da235ec03b8921012e177c3638fcd014e002c05580670a82152c77e8d6e80cf022404087ad1a6a1b4402d8856805f00bc03380870112020403b85d9119215cc04b87531d8a1cfc36f8d991c423e7c143859509ba1ea43d085670929019e0438089010201dc2ec88c9012e1b1c00580ad01563f3403c8920805f01dc01785690ace1f042a587c6805f01a404b875301021e4c63d84af1dae15cc03b802f0f82152c2a787c700ce1eca017c4ff189610ac31a802f03d6025c39f80771a7205e43db8d4b08f201a46308056810301dc04780910142026c00e80810f1a1e043c187910362021404480930da61b5434d8757122a202c2b88ad3124a1dc2040c077011e0244050809b003a026403b808701120254405854510a602043e3409580ee02742ec8d990a0a02bc04a87c10f4a1b4436a82b506421b243ab8619111e15cc7758830815f021c04280890ae22b4c0f683010f261dd402d86b104a10276043808910ae02043e7409b80ee029404786d900ee023c050809b139615242b381f31015026e04783e70132023c03b80a10db21e9417a82cf109208746a3876681331cfc04bc01d0d9e025c3db8c0f0f11025e36784ad0f0e303c3da4095984a1e32049c08701120c0a048c3e7011d02060408ad2811f1f5c25687dc811b3654710408b803a1e42040c1ed060101de03b807b8c0a01a203cc3fd0a521fe203bc82b095a204a03ac46d024e064a036c54b00d901ce04880930172386a038cbaf0c2501be4e3806880db00740d8406b80da152c035830680db01b40cc812716b501b62a08545033201ae093889280cb018400e800f021e180479f8f8880c302cc46f88d70a96039a02fc30f0169017610a8ad280af015c441405b9af6082c77d4057895a2212029c4d500d101462ef8f3c809f068c425404d82620b32015c38d0055012e2f5812880931abc2158237049d011e18b82d28087082c59140418b1600fe052825280771b3c316403981821cbc039403382da2b4a016c069004700b4311802309e900be7d7851c805b15b4311802d09ce0014583402d8c4613b4011c40f0709007e2f08eae8033007443840139ca6065406e84f2801f402c15540098e763832001c31b1d5d00060078ca10076336c0018c5d002633641f2802300320004004816313de335c66f843b1d4222b437883751b7e22dc67480a501da36da004cc010236000c62e8039003200ec66d8cd9002601d2000c01919b200ec66d800318ba004c66e827b1fca1be43268001180200e447d40018076336c00c8cd904f63f9437987030dea1a943788693001e328400084d5000631740048c390302063466e802307ca004c6f48cdf0086121c66b86ad014a333c6db822b15a63942000c00f1942002461c8181031a33740118bbb000203340698c01199e37a4058851e800300ec66d801919b23f9437c864d001e32840048c39031a060466e80230006317400980011f1e30046f4851f1bae0a6c04d4019805a300421f800f1942008c66c8cdf088633840178019027a07140208d231872337402b801f19ad00be66c8cdf088633840168c01087e003c6508023005e00cc0e281411ece1172019ccd919be0e7c01f80230202000c62e8039001e328401d8cdb19b20d5c032808b0026010461c808d0302348c6458cdd01e2033400f807119ae190c1ad862b03a600ca01fccdf001e) (q (ReplayFast.packedGroup 6 0xea024c01f048a0ce4021402180862b7c17b805d003e091403280611506135c4f5401f80c2007c51e8f770041007e010806100e2007c7bb804880e3018417b8f7715050086030804300ca24f200fc05d00c2007c7bb89ea803f00840388adf062e0acc03080430b223ddc41f801e80e3018449f8f7716e5008618b82b300c22b7c02e80430a462a4411b88bd1ef61b5436781ed0eae1b7c5698ec50a1a38847cf893d13d60fb40d0809700410186000804315be01a45f580610a820ce449f40618002010c56f856700d203dc0308beb067215044c7406180c22b7c17b804300d2188c2b385d903e215042a780b3007e047c542406185ee017402180690ace03dc31189ab1416254c0308efc80bb029456f4049803a2632021cb2715be010c00e82f7014a152c2a28a8313d626345958b730bbe0ac418d8505009224f41478f2500ee000c37086dd042215cc3a086c91a7a14f42fe888f1695012656f80a50086152c4f5801d131a0bdc5418b2b06360ac4122802b1479010e17b8eb915ea2b4c0f68adf00860124595805d051e02940b889aa80bb2b7c7bb80a511f1012600e80a51299010e5958adf1eee007418d8049108626444a0805b00861b843aa828d066e3b5c63d81a107da0254347820b1f263ba40a784dd16b1012618d8adf0bbe3ddc00e805d008623bc792800315a61b7c2b981ed009101767bb801d051e23bc02d87550b2a3b5a02acad300ba18d40fe805480d717941908b930176382c30c813f05bd019627f80aa80c715cc2ba807880c30c6c35d86bd1a7a1b7c05a8c7a80b30dac01f4053819e160c01ec7150d6e0224047806305b500ee2b38cae806f176418b82b3006e0b2401cc6bb0d7a34f436f887f0c3100de450843913c100c60b885951d8d00ae2a285d9002a2a2c282802104221c7c2cf8e1515021b4436a87410d921d5c44785fc80433cb41e486c70ae600ea00ac545002a1c7c79683c90d9216546d140159c2a248436a85950eae1432004c7d10362291417c8009128615ac010400993f206c454687d10bb20024757801500ed00263e88a8d036229144fc82f9001221442ec8289051a00ac00a850d1d8e1d4c123820c802b08443e88a8d036229144fc8009171a141415185730a7a00545ae86bb08d214043f0402b879218f411383ed0b06068435b80868013176400d8287051a00ac01880a900123cb2010c9f910a22a34010801f806e006e00f83350a52006a01bc5d9050e00ac1398031079218f411383ed019e06840404031842214a411681ed1d8d00ae70a8f7b0da207b43648f2f045900862ec8b8d0a0a005e010802b1c2a099400b86d10daa1b3c36487570dbe3cb402886191b5a223c19b8275029603bc1f68090805708dc2af85731d8e20041e440218bb23abc0b889211d620fb40eb827e80371b843648f2c802b06c45ae89f905f20bc2000c5c10ba216f400a801b179600dc03f8f0f004200dc00a801b0002183430385ab00fe2f2c2e88031179e16545df4021887e115c0e0802117662ec4454802a806f00fc5e585d3200d00ae29380e6804b21bc23c8938803701a400d8005002a181c27a84ed01be2a8a00dc01b000a2a5a00dc3f3002a038c20d85d30ba2006c207803f06f22f0c2c3802a802b00540128325002a006e0009010802b006c00a83c1007d00562e9838d002a401400d8015174e0e8c5d4401580360ecc00a401b8036000411a4035928a152c4a340258ba600fc0128ba917ae0e541bc8bd2804b00fc2e98025174a0e448024025807e174c1d58fa68037006c00085d30c1e18342ea8ba1178600d40ef8b33178a0e8401c85230a4e2fcc5e780370f3a009201bcbcb048a2e840008bbf019616fc3068bc70ac609645d680370d2e1184391403997862f141d08001177e032c2e9860f0c0e18342ea879f06b22f1c208838900e21be476e864d028a302201ac0010465006e00d8001177e2e845e7867f0c861bbc2c28bc48037000411985d30b7e18342ea81df003630a412c856306ca0efc7af401b83be0d9400085d30baa006c01e820f0ab6016401a8bbf17422eb45de8eb7049200e201ec0010c1e1834012c55b04d9006e00d82230a4600045df8ba1178a2f1c01e8bde8037174c2e88221175a2f1c1ea8d74802b0e845ea40018036000401f85d30b7e16f42e8801517a20eb45d282290a7200aa00dc001007e0e741c98bd3002b1054000c0050ba2006c00a80bf00a601840128229000201ac03280e680d702fc00d801500a6018401285d30c0e02940a08bb51036031c03540618036174c30385d100c20aa41b44053802a174400d8bb7071a02fc0628ba1004a03241388e2d014a19240a0868f176a014c5ac4025976e183c303860d174203040a9802500e101962958bc4802b18342e885d50036039405f85d30b7a183c30380bd018e3a6c0668015018601940308bcd179201c40c4815f1dba2eb45da806b096e10f41eb8bc2802b02dc2df860d10aa0052066c5bf0c1a4022063c0b708b1030e2e083ca803701fc00d806908160f0200dc06918b23a7c00d829d0559006e65e801b152e1df200dc29b054e01fc2df85d10c1a006c13780a501ce2f1429580fb0001006e152829b054e02fc2e985c10186006c6548a9d0936059c5e6401b877a006c2e985d5166615fa061c0bf0b7e16f42e085230a72) (ReplayFast.packedGroup 6 0x29aa002c0a5000e00943e8806500d2007c4a2805d13f62a3c0a28b65172a0a3c79280770dc200640024025814a01a41a58069014a019400382a50396040c3f8401f803a07bc034801d004a06c4013801f06e6029c0528949003225a200fc035003d00e67bb8054806b00d42b9802715a610ac7bb8e68806b009c034801d006612bc1b984c30c2e029422f894b119a004c4a84033816205e40fe8ad2804f00740038318804b001c034802300c1005e2ec80391df5001e00382450a1e17ec05280a100d215ac04080250a9615040368d751eda27645898a6d0a0a35cc18d82b1002d00962568025014a001c03480810142143c04e854b1072004c5a34025800e01a404084ad0a9628c2006c49b0035001e0ae80a5004a0034003802703e2152c2a082f91eda0b1c35d86bf1bf200cc5008b13149a0c4c69a8fcd05be258c25384030ed500ce012800d00d2001c013854b1eda07c417c82c70d861d1c2fe86bb0d7e150428784d5006620e40098a24806712b42528a2500662762013c00700d90096003854b11a1003610280a5001900461458314801b001c287854b006a241c00988fc800f0294008850f00ca01a45b2840f0ace047c31180f70652001c00687c5004e1cf469e8d09004a319427640278c46103c0078541045e0d3a008c50f0e7e1d4c052806500d22d94207811f0c463cac00784ed0a8212bc3a187cb0c35003e0528346801b1af40f88efd014a150470689ae800f150419c84b4800b001410880070ace144403440078036177c3a085fd0bf6099c003800f001a14142cf838308be00744c2400f8d9235ec6c48107149e048c25280691162071472340078bf624440038304801b007400740078a0a167a001c5df0e8236643648d7b00260c6c26b8d7905be06ac2228003066e1b7c36e86e30d5e34f428683ed001a11e40a58151024a3624003801103b61234216871b0979001e1f68283010a198434c869d0d4237cc32886670d661c5412084bd0b060ff4253848d0a96164c38e80d509f6001c04f81f9049d00361f68283088a06ac02640038e8236642ef831b0d920b7c0d58d79029e00f400180cf001a3f1c34e868f004d0036006870c807b1d046cc85df06361b2416f814f088a06ac6bc84d705060fb401e8f610dba013602684bd0e3619cc700881e809b0fb414184450356123438e81db0ffa152c411866109f61a8201ec3ed0506033c01e83fc80270c6c2ef82b5009a004c3648fcd05be1c94027807500ce382c36682830daa1b3c3ab86df1b5a38841f68052809f177c00986c91f9a1d0415a8d99009a135c019831b0d920b7c24784911d6208e438e80cf029e07745ac8db51f8d004e18d86d10eaa004c17e8dad091e006a026c31b009a006c02786d10eaa3eec17e404f809a006c15a85df0d923f3429285290e3a1244033404d856a0c6c2ef848b00261d043648d991f9a0b7c29285290e3a2fdc0338441029e0412009c31b0da21b843aa82fd18260cdc6d6850d02e608dc0d784af0ae6127403485c90faa157c3048611002500ce15a831b1f9a0b7c0198e21066e033c13a814f16b21a343458e011ba219843b5804f001a1c3417f4033856a1b7c36e86cf1a7a0bc4035804c803301a400c831b0a8a00cc03a81731e2602346d684af093a17240448573011e08dc2af860908560c6c2a2808d1b5a12bc03488050a96340c188408f8b2a2482046c5df0ea61d543ab86cf0d921b947928b4c81130ad418d85450bbe186402083c90ea61c7c759403380320c6c2ef80330c32000c2a58755051e1f0c00e8f7700b623a2019c5730b2a3ac425788471e22152c3e18f97006501d60338e0b0d9e1b7c2ca8e208033152c0ad811d062601a42ef8ad31eee07b4044896302e63c4c09b807503f63c9414786e11a261d0400c85fd0b72262a044c6d10d9e016c36f8f250135017e0468c1a8003000402f40878002189a040c00117d501fe0008a0280f7000465240798002173a032c03f0a9e002e037803f00ca00740d9814500161e2c4a7899d12f60c6c23a8f030b6a397c508873f0e7a1d1c25781a107da1b3c69e86e51ec2033c13c80991e3a12cc4c2801b198e1f344aa400b8002002c0a287d100f211d403489e1167a24d451681c500f61b7c1658f2514062ce203dc6bd0d9e08043f08d350c16091c61d84f080f31f44010873f0e7a1d1c35e86cf0d7e1b943f08ee7008a0b1402889fb02d226b2028c337066a033c2ef80511e5a0b840ce8275015e291c26b8b9f1cbe0fb404c400b848a15ac18787d100f2008439f873d0e8e1af43678d3d0d7e1b943f0833503da0a1c13482371c2a26b43df8a47012602e47968e5f0426002a03cc00108ea01a45f5900080cb01bc01f823b0086018600e83188087008439e86bf0e7e1af402e8061048a019402189e1063a029a032c0210e8e1b9439e86bf1a7a21ec3b28879112231ec05c8f2d1ec209d4005406180ba00843a386e50e7a34f4030887b0eca21e4458886b112231ec19a8a110b6a0684146828907da12a404c406180421d1c372873d0d7e1cfc35e8043014e2784527884f028e362202ec9fb11ba11dc59e4049855e22c2021c0210e7e1af40b740219b321eaa00fc4a5003701ec595804305ee2b7c02e8061003e09140328a8313d60c6c0248b730a9200fc00e898d0042006c5b58071850e))) (q (q (ReplayFast.packedGroup 5 0x1a201dc0630076010e04080688077014c0168051008601a41b6805900760a1c0b8800e80a70d940f68c3f00a20db40294083803a016a02ac4ad0029009e256802680633b440244025804a009c014805506ee00c203fc4ad002d01f600a84ad002501de0048075895a003a036c4ad005501ae256803080cb12b40124063803a015a002c049000a014200dc3cd00350186261801a80bb10bc00d405b803e015e256802880970c6c0254035804e12b401a400b85660ac400540558052014e0f8802a8007000c20c40518006020a027c00300c5013600182708093000c073404380060d0a01fc003040d00f6001807c8073000c3d740378006205201ac00314f900ce0018ae68063000c4ed402b800624b2014c00312e5009e0018a6e804b000c58840218006203a00fc0031301006600189e4802f000c49b401580062c52009c0031691003e0018a268017000c4d94009800628ca003c003168900162a1803e800700147bb8002800b00140038049000e056c00f85d900121f6c00387c2801301a40048003048a007c0038a2d0fd20acc052806513c204ec0158b38801301a42d88002800b000c7bb80a5000a007c004800f0016001c77482ec801f000c1878069038a00240028145003e001c00780210e7e1cf43a386bd0d9e1afc37287d11dce080408882c5135a0144506400f80120014005c45f095a10e40018245003e001c3e189d70cee29aa002c0031eee001400380a5001500260048002800b000c0028009839e01a2002c00700063ddc59e8245003e29dc034813b167202944f082b106360054516400380d2000c1b9800315a607b40528009000a007c01c8033095e12b405680290e9d00260028003003e029456981ed0012003c4da8ee908be151451d8a4b0dd20152007c003014a2b4c10481fd03da007c00e8e0d0d861d1c80b80130bfa003c4f480870b9a0b0474040138006405c2b4800508ea117c01f89c100aa227c09b400980060dcc00180a515a607b400f802314023bec35d8df9149a00145498ee912c6117c0b98b671e260152002c0a5000a000c0118b4713ce01541b98019014d0016001800506e6029a002c0030bb2008c00f800515a607b405289e3006226a2002c01f0046016c18d86d10eaa3b5c2b9842b046e34d456981ed002e28c2001c01f000e001449a8b3d004a29dc052806513c20ac418d806900122ce41478f250a8a3ac400186e08013046403f4005814a007c0038025000a0024021847900ae21ec009889080130014052802500ca01a400f800716ca00244d689f9006e26f2004c069014a01945b28005014a001c012801d0012129400d84ad0032) (ReplayFast.packedGroup 4 0x1c0198029001e00dc0158317061e15ac0008629094a002c0d782010dbe1d4c7108f73050e01242fa8505002227fc030805d074e003403c80a3003631aa008c03d1daa178c746400b862e308c3f68173020e043c3dc804c801300d4001828f010601dc0b881ed03e22b4c0284003800a000a003c083000a002c03b80390022001c00980a7003201a426a8009061e007c00a82870522008411b8016804322f47bd86d10d9e011436486df149e11bc7cf40178ad6321c0278454802b24840bd8f21046e0b540244009802e0ddc1478f1f001100460028065000a020c03b801100d6009c16180550bca12b4015802504be010402882370ad2013a008c0270072001403b808300160194035830f00d212a425680150042007c083810f021601340e287b9040205cc36386df0ea6012c02f8067149e004463d82910af6022a00fc5e5048a384c35d8d3d0d7e37e47b98b4c801301440f6817b0ad200c2002c069005a00140218016800b00b4009801d003e008c0288623006a07c40048171050e159c1688caf000900b600e8057006a00b401d86c10d761b6c69e8df900ea008c02884ad0102005401581f10a2a159c023403b80ea008c0288e0d03e20204036402d806a007401d801f0086005c0168385007d00b60098009005a01440f8817100e2)) (q (ReplayFast.packedGroup 2 0x1f400e8009001601fc03b8005000218a42b5807300b60c3c00580350006001c18b84a7005e0124007800d0ea627fc008400d862e016c00786df0ea60032007c56b061e1b3c1008e15039208dc1b08e10801b141418b856b1c423e7c14381af00220e9c030805d0146003400d807a801700d400480050006) (ReplayFast.packedGroup 0 0x34860500de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23061 : (runProg 6 (evenMask 217) (s23061,get4 s23061 0) p23061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h79 h84 h87 h92 h93 h99 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4516 u102 102) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z901 84),(R Z5507 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2038,(R (R Z6808 u28 28) u92 92),Z2038,Z2038⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨Z189,(R Z4813 u93 93),Z189,Z189⟩,⟨(R u7 Z1146 7),Z5619,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2262,(R (R Z7274 u99 99) u108 108),Z2262,Z2262⟩,Z3445⟩,⟨⟨(R u65 Z428 65),(R Z5222 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5736 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z7712 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩,⟨⟨(R u78 Z680 78),(R Z5380 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5842 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z2843,Z4255⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4571 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R (R Z5535 u93 93) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2082 u102 102),(R Z6864 u99 99),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u78 Z287 78),Z4846,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1222,(R Z5660 u102 102),Z1222,Z1222⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7413 u28 28) u92 92),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3506⟩,⟨⟨(R Z490 u106 106),(R Z5259 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1566,(R (R Z5760 u106 106) u127 127),Z1566,Z1566⟩,⟨(R Z2612 u116 116),(R Z7776 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3757⟩,⟨⟨(R u7 Z714 7),Z5410,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1828 52),(R (R Z5990 u28 28) u92 92),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2913,Z4343⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u53 53),(R Z5570 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2193,(R Z6978 u108 108),Z2193,Z2193⟩,Z3341⟩,⟨⟨(R u7 Z335 7),Z4871,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u93 93),Z5687,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2426,(R (R Z7522 u28 28) u92 92),Z2426,Z2426⟩,Z3568⟩,⟨⟨(R Z544 u79 79),Z5289,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1646,(R Z5781 u106 106),Z1646,Z1646⟩,(R u52 Z2668 52),Z3860⟩,⟨⟨(R u78 Z795 78),Z5441,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R Z6534 u28 28) u92 92),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,(R u121 Z2952 121),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4728 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5597 u127 127),Z1118,Z1118⟩,⟨Z2246,Z7112,Z2246,Z2246⟩,Z3386⟩,⟨⟨(R u71 Z366 71),Z4896,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R (R Z5711 u102 102) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2467 46),(R (R Z7594 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3616⟩,⟨⟨Z574,Z5360,Z574,Z574⟩,⟨(R u65 Z1704 65),Z5808,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u117 Z2769 117) u125 125),(R Z4012 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5467 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),(R Z6724 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3029 57),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4528 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z906 84),(R (R Z5511 u93 93) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2055,Z6820,Z2055,Z2055⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4820 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,Z5636,Z1184,Z1184⟩,⟨Z2268,Z7314,Z2268,Z2268⟩,Z3469⟩,⟨⟨Z443,(R (R Z5234 u93 93) u127 127),Z443,Z443⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5741 u102 102),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2548 121),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3701⟩,⟨⟨(R u78 Z689 78),Z5388,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1788,(R Z5851 u127 127),Z1788,Z1788⟩,(R u117 Z2854 117),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4582 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2097 57),(R Z6878 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z305 7),(R Z4856 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1227 84),(R Z5664 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z7447 u28 28) u92 92),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3522⟩,⟨⟨Z512,(R Z5263 u102 102),Z512,Z512⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5766 u106 106),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2620 52),(R Z7798 u99 99),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3800⟩,⟨⟨(R u7 Z722 7),(R (R Z5421 u93 93) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1832 52),(R Z6014 u108 108),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R Z2925 u116 116),Z4359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z5578 u93 93),Z1079,Z1079⟩,⟨Z2207,(R (R Z6992 u28 28) u92 92),Z2207,Z2207⟩,Z3355⟩,⟨⟨(R u7 Z339 7),Z4876,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5693,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2438,(R (R Z7568 u28 28) u92 92),Z2438,Z2438⟩,Z3575⟩,⟨⟨Z548,(R Z5317 u106 106),Z548,Z548⟩,⟨(R Z1655 u92 92),(R (R Z5788 u106 106) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u52 Z2674 52),Z3866⟩,⟨⟨(R u78 Z799 78),Z5449,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 Z1909 117),(R (R Z6550 u28 28) u92 92),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2961 121),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4775,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R Z5601 u102 102),Z1124,Z1124⟩,⟨Z2250,(R (R Z7154 u99 99) u108 108),Z2250,Z2250⟩,Z3412⟩,⟨⟨(R u71 Z370 71),(R Z5194 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,(R (R (R Z5716 u102 102) u106 106) u127 127),Z1386,Z1386⟩,⟨Z2490,Z7637,Z2490,Z2490⟩,Z3633⟩,⟨⟨(R Z594 u108 108),(R Z5365 u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1724,(R Z5816 u127 127),Z1724,Z1724⟩,(R u126 (R u117 Z2803 117) 126),Z4032⟩,⟨⟨(R u65 Z854 65),(R Z5480 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),(R (R Z6754 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4546 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z5519 u93 93),Z917,Z917⟩,⟨Z2074,(R (R (R Z6841 u28 28) u92 92) u99 99),Z2074,Z2074⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4832,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1202,(R Z5646 u127 127),Z1202,Z1202⟩,⟨(R u46 Z2302 46),Z7344,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3475⟩,⟨⟨Z460,(R Z5246 u127 127),Z460,Z460⟩,⟨Z1553,(R Z5750 u102 102),Z1553,Z1553⟩,⟨(R u52 Z2564 52),(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3725⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5394,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1820,(R Z5856 u127 127),Z1820,Z1820⟩,Z2878,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4599,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z5548 u93 93) u106 106),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u121 Z2123 121),Z6940,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3320⟩,⟨⟨(R u7 Z317 7),(R Z4862 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z5669 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,Z7474,Z2402,Z2402⟩,Z3530⟩,⟨⟨Z518,(R Z5268 u106 106),Z518,Z518⟩,⟨Z1606,(R Z5771 u106 106),Z1606,Z1606⟩,⟨Z2657,Z7841,Z2657,Z2657⟩,Z3830⟩,⟨⟨Z764,(R Z5428 u93 93),Z764,Z764⟩,⟨Z1836,(R Z6142 u99 99),Z1836,Z1836⟩,(R Z2930 u116 116),(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4681,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5587 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2236 u99 99) u108 108),Z7003,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3373⟩,⟨⟨(R u7 Z343 7),Z4886,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1337 u92 92),Z5699,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7582,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3593⟩,⟨⟨Z555,(R Z5331 u93 93),Z555,Z555⟩,⟨Z1659,Z5794,Z1659,Z1659⟩,(R u52 Z2683 52),Z3881⟩,⟨⟨(R Z809 u79 79),(R (R Z5454 u102 102) u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1925,(R Z6602 u99 99),Z1925,Z1925⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4798 u127 127),Z163,Z163⟩,⟨Z1128,(R Z5608 u106 106),Z1128,Z1128⟩,⟨Z2254,Z7239,Z2254,Z2254⟩,Z3424⟩,⟨⟨(R u1 Z392 1),(R Z5207 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u92 92),(R Z5726 u102 102),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R (R Z7648 u28 28) u92 92) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3644⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5370 u102 102),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1735,Z5821,Z1735,Z1735⟩,(R u126 Z2816 126),Z4191⟩,⟨⟨Z882,Z5488,Z882,Z882⟩,⟨(R u71 Z2012 71),Z6766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3048 121),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4556 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z5529 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z2078 u102 102),(R Z6856 u99 99),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z269 u14 14),(R Z4839 u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1207 u20 20),(R Z5655 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2336,(R (R Z7359 u28 28) u92 92),Z2336,Z2336⟩,Z3500⟩,⟨⟨(R u78 Z472 78),Z5252,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1559,(R Z5755 u106 106),Z1559,Z1559⟩,⟨Z2605,(R (R (R Z7755 u28 28) u92 92) u108 108),Z2605,Z2605⟩,Z3752⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5405,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u52 Z1824 52),Z5866,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u52 Z2897 52),(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4618 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5556 u93 93),Z1025,Z1025⟩,⟨(R u46 Z2149 46),(R (R Z6961 u28 28) u92 92),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3327⟩,⟨⟨(R u71 Z326 71),(R (R Z4867 u106 106) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1270 121),Z5674,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2415,Z7503,Z2415,Z2415⟩,Z3550⟩,⟨⟨Z535,(R (R Z5276 u106 106) u127 127),Z535,Z535⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5776 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2663 u99 99) u116 116),Z3841⟩,⟨⟨(R Z780 u14 14),(R Z5432 u102 102),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),Z6390,(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,(R u57 Z2947 57),(R (R Z4384 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4692 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5591,Z1108,Z1108⟩,⟨(R (R Z2240 u99 99) u108 108),Z7062,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3380⟩,⟨⟨(R u71 Z362 71),Z4891,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5707 u127 127),Z1358,Z1358⟩,⟨(R u46 Z2458 46),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3610⟩,⟨⟨Z564,(R Z5352 u102 102),Z564,Z564⟩,⟨(R u65 Z1692 65),Z5800,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2758 117),Z3997⟩,⟨⟨(R u1 Z823 1),(R Z5461 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u46 Z1939 46),(R Z6642 u99 99),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z3019 57),(R Z4428 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4806,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1139 7),(R Z5612 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2258,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2258,Z2258⟩,Z3430⟩,⟨⟨(R u65 Z421 65),Z5214,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R (R Z5731 u102 102) u127 127),Z1464,Z1464⟩,⟨(R u57 Z2521 57),(R (R Z7692 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3651⟩,⟨⟨(R Z623 u14 14),(R Z5375 u106 106),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5829,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,Z2832,(R Z4210 u102 102)⟩,⟨⟨(R Z888 u20 20),Z5496,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u71 Z2023 71),(R (R Z6783 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3069 u127 127),(R Z4474 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4518 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z5508 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2044,Z6809,Z2044,Z2044⟩,(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,⟨⟨Z194,(R (R Z4815 u93 93) u102 102),Z194,Z194⟩,⟨(R u7 Z1148 7),Z5626,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2263,(R Z7279 u108 108),Z2263,Z2263⟩,Z3446⟩,⟨⟨(R u65 Z431 65),(R Z5223 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1473 u61 61),(R (R Z5737 u102 102) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2542 121),(R (R Z7714 u99 99) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R u78 Z681 78),(R (R Z5381 u106 106) u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5844,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R Z2848 u53 53),(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4572 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z969 u87 87),(R (R Z5536 u93 93) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2083,(R (R Z6865 u99 99) u108 108),Z2083,Z2083⟩,(R u126 Z3304 126)⟩,⟨⟨(R u78 Z290 78),Z4847,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1223,(R Z5661 u102 102),Z1223,Z1223⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7417,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3517⟩,⟨⟨Z493,(R Z5260 u102 102),Z493,Z493⟩,⟨Z1574,(R Z5761 u106 106),Z1574,Z1574⟩,⟨Z2613,(R (R Z7778 u99 99) u108 108),Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u7 Z716 7),Z5415,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,Z5998,Z1829,Z1829⟩,Z2914,Z4344⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5572 u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2194,(R (R Z6982 u28 28) u92 92),Z2194,Z2194⟩,Z3351⟩,⟨⟨(R u7 Z336 7),Z4873,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,Z5688,Z1288,Z1288⟩,⟨Z2428,(R (R Z7525 u28 28) u92 92),Z2428,Z2428⟩,Z3570⟩,⟨⟨(R Z545 u79 79),Z5300,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1652,(R (R Z5782 u106 106) u127 127),Z1652,Z1652⟩,(R u52 Z2669 52),Z3861⟩,⟨⟨(R u78 Z796 78),(R Z5443 u102 102),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6538 u28 28) u92 92),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u121 Z2955 121),(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4732 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R Z5598 u102 102) u106 106),Z1119,Z1119⟩,⟨Z2247,(R (R Z7128 u28 28) u92 92),Z2247,Z2247⟩,Z3388⟩,⟨⟨(R u71 Z367 71),(R Z4897 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1366 u28 28),(R (R Z5712 u102 102) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2472,(R (R Z7596 u28 28) u92 92),Z2472,Z2472⟩,Z3618⟩,⟨⟨Z577,Z5361,Z577,Z577⟩,⟨(R Z1706 u99 99),(R Z5810 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R (R u117 Z2770 117) u125 125),Z4014⟩,⟨⟨(R u65 Z845 65),(R Z5470 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R (R Z6738 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3030 57),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4535 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,(R Z5513 u93 93),Z908,Z908⟩,⟨Z2061,Z6823,Z2061,Z2061⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4823 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,Z5638,Z1191,Z1191⟩,⟨Z2295,(R (R Z7322 u28 28) u92 92),Z2295,Z2295⟩,Z3470⟩,⟨⟨Z450,Z5235,Z450,Z450⟩,⟨(R u126 Z1544 126),(R (R Z5742 u102 102) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7738 u28 28) u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3708⟩,⟨⟨(R u78 Z690 78),(R Z5389 u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1790,(R Z5852 u127 127),Z1790,Z1790⟩,Z2857,Z4289⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4583 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1008 84),(R (R Z5544 u93 93) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2099 57),(R (R Z6891 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3317⟩,⟨⟨(R u7 Z309 7),(R Z4857 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1228,(R Z5665 u106 106),Z1228,Z1228⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3524⟩,⟨⟨Z514,(R Z5265 u102 102),Z514,Z514⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R Z5767 u106 106) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2623 52),(R (R Z7799 u99 99) u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3823⟩,⟨⟨(R u7 Z723 7),(R Z5423 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,Z6018,Z1833,Z1833⟩,(R Z2926 u116 116),Z4364⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z5580 u93 93) u127 127),Z1082,Z1082⟩,⟨Z2212,(R (R Z6995 u28 28) u92 92),Z2212,Z2212⟩,Z3357⟩,⟨⟨(R u7 Z340 7),(R Z4882 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5695,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2449 u79 79),Z7572,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3579⟩,⟨⟨Z550,Z5318,Z550,Z550⟩,⟨Z1656,Z5790,Z1656,Z1656⟩,(R u52 Z2677 52),Z3868⟩,⟨⟨(R u78 Z800 78),Z5451,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u117 Z1911 117),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2962 121),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R Z5602 u102 102),Z1125,Z1125⟩,⟨Z2251,(R (R Z7192 u28 28) u92 92),Z2251,Z2251⟩,Z3413⟩,⟨⟨Z386,Z5196,Z386,Z386⟩,⟨(R Z1388 u92 92),(R Z5723 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2500,(R Z7639 u108 108),Z2500,Z2500⟩,Z3635⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5366 u102 102),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1726,Z5817,Z1726,Z1726⟩,(R u126 (R u117 Z2807 117) 126),Z4042⟩,⟨⟨(R u65 Z856 65),Z5482,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z6756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4547 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R Z5521 u93 93) u102 102),Z935,Z935⟩,⟨Z2075,(R (R Z6842 u28 28) u92 92),Z2075,Z2075⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R Z5651 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,Z7347,Z2310,Z2310⟩,Z3489⟩,⟨⟨(R Z461 u14 14),(R Z5247 u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1554,(R (R Z5751 u102 102) u127 127),Z1554,Z1554⟩,⟨(R u52 Z2576 52),(R (R (R Z7751 u28 28) u92 92) u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3727⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5395,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u52 Z1821 52),Z5860,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u52 Z2884 52),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z5549 u93 93) u106 106),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u121 Z2125 121),(R (R Z6949 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3321⟩,⟨⟨(R u71 Z318 71),(R Z4863 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5670 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2404,Z7476,Z2404,Z2404⟩,Z3531⟩,⟨⟨Z522,(R Z5270 u106 106),Z522,Z522⟩,⟨Z1614,(R Z5772 u106 106),Z1614,Z1614⟩,(R (R Z2660 u99 99) u116 116),Z3833⟩,⟨⟨Z775,(R Z5429 u93 93),Z775,Z775⟩,⟨(R u52 Z1837 52),Z6166,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 Z2939 57),(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5588 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2237 u99 99) u108 108),Z7004,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3375⟩,⟨⟨(R u7 Z344 7),Z4887,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1338 u92 92),Z5700,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7587,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3594⟩,⟨⟨Z557,(R Z5332 u93 93),Z557,Z557⟩,⟨(R u1 Z1663 1),Z5796,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 (R Z2689 u20 20) 52),Z3882⟩,⟨⟨Z811,(R Z5456 u102 102),Z811,Z811⟩,⟨Z1928,(R Z6614 u108 108),Z1928,Z1928⟩,(R u126 (R u121 Z2996 121) 126),Z4421⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4799 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5609 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2255,Z7242,Z2255,Z2255⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R Z5208 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u92 92),(R Z5727 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2504 u110 110),(R Z7674 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3645⟩,⟨⟨Z599,(R Z5371 u102 102),Z599,Z599⟩,⟨Z1736,Z5823,Z1736,Z1736⟩,Z2825,Z4192⟩,⟨⟨Z884,Z5489,Z884,Z884⟩,⟨(R u71 Z2013 71),Z6770,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3058 121),(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4560 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R (R Z5531 u93 93) u127 127),Z943,Z943⟩,⟨(R Z2079 u102 102),Z6858,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z270,Z4840,Z270,Z270⟩,⟨(R u84 Z1219 84),(R Z5656 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7377 u99 99),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3501⟩,⟨⟨(R u78 Z477 78),Z5253,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1560,(R Z5756 u106 106),Z1560,Z1560⟩,⟨(R Z2607 u116 116),(R (R Z7758 u28 28) u92 92),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3753⟩,⟨⟨(R u7 Z707 7),Z5406,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R Z5867 u127 127),Z1825,Z1825⟩,Z2907,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4620 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R (R Z5558 u93 93) u127 127),Z1028,Z1028⟩,⟨Z2151,Z6965,Z2151,Z2151⟩,Z3333⟩,⟨⟨(R u71 Z329 71),Z4868,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),Z5677,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2418,(R Z7508 u108 108),Z2418,Z2418⟩,Z3563⟩,⟨⟨(R Z540 u79 79),Z5283,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1635,(R Z5777 u106 106),Z1635,Z1635⟩,(R (R Z2664 u99 99) u116 116),Z3854⟩,⟨⟨(R Z782 u14 14),(R Z5433 u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z6410 u28 28) u92 92),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4704,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z5592,Z1112,Z1112⟩,⟨Z2243,(R (R Z7072 u28 28) u92 92),Z2243,Z2243⟩,Z3382⟩,⟨⟨(R u71 Z363 71),Z4892,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1362 u28 28),(R (R Z5708 u102 102) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2459,(R (R Z7591 u28 28) u92 92),Z2459,Z2459⟩,Z3613⟩,⟨⟨(R Z570 u28 28),(R Z5353 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2761 117),Z4000⟩,⟨⟨(R u1 Z825 1),(R Z5462 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1977,Z6662,Z1977,Z1977⟩,(R u57 Z3020 57),(R Z4430 u106 106)⟩⟩,⟨⟨⟨Z185,Z4807,Z185,Z185⟩,⟨(R u7 Z1141 7),(R Z5614 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,(R (R Z7254 u28 28) u92 92),Z2259,Z2259⟩,Z3437⟩,⟨⟨(R u65 Z422 65),Z5216,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5732 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2530 u53 53),(R (R (R Z7693 u28 28) u92 92) u108 108),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3661⟩,⟨⟨(R u78 Z632 78),(R Z5376 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5831 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z2833,(R Z4211 u102 102)⟩,⟨⟨(R u84 Z892 84),(R Z5498 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2030,(R Z6786 u99 99),Z2030,Z2030⟩,Z3071,(R Z4476 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4524 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z5509 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2052,Z6812,Z2052,Z2052⟩,(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4816 u93 93) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5627,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2264,(R Z7283 u108 108),Z2264,Z2264⟩,Z3447⟩,⟨⟨Z436,(R (R Z5224 u93 93) u102 102),Z436,Z436⟩,⟨(R u126 Z1539 126),(R Z5738 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7734 u28 28) u92 92) u99 99),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3692⟩,⟨⟨(R u78 Z683 78),Z5384,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1768,(R Z5846 u127 127),Z1768,Z1768⟩,Z2850,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4577 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),(R (R Z5539 u93 93) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2086 57),(R Z6866 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z296 u102 102),(R Z4853 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1225 84),(R (R Z5662 u102 102) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7428,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3519⟩,⟨⟨Z496,(R Z5261 u102 102),Z496,Z496⟩,⟨Z1579,(R Z5762 u106 106),Z1579,Z1579⟩,⟨(R u52 Z2617 52),(R Z7783 u108 108),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3774⟩,⟨⟨(R u7 Z719 7),(R Z5419 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1830 52),(R Z6002 u99 99),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2920,Z4347⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z5574 u93 93),Z1076,Z1076⟩,⟨Z2196,Z6983,Z2196,Z2196⟩,Z3352⟩,⟨⟨(R u7 Z337 7),Z4874,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1296,Z5690,Z1296,Z1296⟩,⟨Z2429,(R (R Z7526 u28 28) u92 92),Z2429,Z2429⟩,Z3572⟩,⟨⟨Z546,(R Z5302 u127 127),Z546,Z546⟩,⟨(R Z1653 u92 92),(R Z5786 u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u52 Z2671 52),Z3863⟩,⟨⟨(R u78 Z797 78),(R Z5444 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1893,(R (R (R Z6542 u28 28) u92 92) u99 99),Z1893,Z1893⟩,(R u121 Z2956 121),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4773 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5599 u102 102),Z1121,Z1121⟩,⟨Z2248,(R (R Z7131 u28 28) u92 92),Z2248,Z2248⟩,Z3390⟩,⟨⟨(R u71 Z368 71),Z4901,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,(R (R Z5714 u102 102) u106 106),Z1378,Z1378⟩,⟨Z2488,(R (R Z7614 u99 99) u108 108),Z2488,Z2488⟩,Z3619⟩,⟨⟨Z583,(R Z5362 u127 127),Z583,Z583⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,(R (R u117 Z2771 117) u125 125),Z4025⟩,⟨⟨(R u65 Z847 65),(R Z5471 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z6741 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3031 57),Z4441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4536 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R Z5515 u93 93),Z910,Z910⟩,⟨Z2062,(R (R Z6839 u28 28) u92 92),Z2062,Z2062⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4824 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1196,Z5640,Z1196,Z1196⟩,⟨(R u46 Z2296 46),Z7326,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3471⟩,⟨⟨Z454,(R Z5236 u102 102),Z454,Z454⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5744 u102 102),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7742 u28 28) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3713⟩,⟨⟨(R u78 Z692 78),Z5391,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1818,Z5854,Z1818,Z1818⟩,(R u117 Z2863 117),Z4291⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4584 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z5545 u93 93) u106 106),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2105,(R Z6913 u108 108),Z2105,Z2105⟩,Z3318⟩,⟨⟨(R u7 Z310 7),(R Z4859 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1232 u87 87),(R Z5666 u106 106),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7468 u99 99),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3525⟩,⟨⟨Z515,(R Z5266 u102 102),Z515,Z515⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5768 u106 106),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2632,(R Z7808 u108 108),Z2632,Z2632⟩,Z3824⟩,⟨⟨(R u7 Z725 7),(R Z5425 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u52 Z1834 52),(R (R Z6062 u28 28) u92 92),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z2927 u116 116),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5585 u93 93) u127 127),Z1088,Z1088⟩,⟨Z2228,(R (R Z6996 u28 28) u92 92),Z2228,Z2228⟩,Z3359⟩,⟨⟨(R u7 Z341 7),Z4883,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1322,Z5696,Z1322,Z1322⟩,⟨(R (R Z2450 u79 79) u127 127),Z7577,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3589⟩,⟨⟨Z551,Z5319,Z551,Z551⟩,⟨(R Z1657 u92 92),Z5791,(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u52 Z2678 52),Z3875⟩,⟨⟨Z802,Z5452,Z802,Z802⟩,⟨(R u117 Z1914 117),(R (R Z6558 u28 28) u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2963 121),(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨Z141,Z4782,Z141,Z141⟩,⟨Z1126,(R Z5605 u102 102),Z1126,Z1126⟩,⟨Z2252,(R (R Z7217 u28 28) u92 92),Z2252,Z2252⟩,Z3415⟩,⟨⟨Z387,(R Z5197 u102 102),Z387,Z387⟩,⟨(R Z1389 u92 92),(R (R Z5724 u102 102) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7643 u28 28) u92 92),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3641⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5367 u102 102),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1729,Z5818,Z1729,Z1729⟩,(R u126 Z2809 126),Z4044⟩,⟨⟨Z864,Z5483,Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z6757 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3046 121),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4548 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R (R Z5522 u93 93) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2076,(R (R (R Z6844 u28 28) u92 92) u108 108),Z2076,Z2076⟩,Z3231⟩,⟨⟨Z247,(R Z4837 u127 127),Z247,Z247⟩,⟨(R Z1205 u20 20),(R Z5652 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2332,(R (R Z7356 u28 28) u92 92),Z2332,Z2332⟩,Z3491⟩,⟨⟨(R Z462 u14 14),(R Z5248 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1555,(R (R Z5752 u102 102) u127 127),Z1555,Z1555⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z7753 u28 28) u92 92) u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3729⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5400,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1822,(R Z5861 u127 127),Z1822,Z1822⟩,(R u52 Z2885 52),(R Z4316 u93 93)⟩⟩,⟨⟨⟨Z35,Z4610,Z35,Z35⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R Z5550 u93 93) u106 106) u127 127),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u121 Z2126 121),Z6950,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322⟩,⟨⟨(R u71 Z319 71),(R Z4865 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R (R Z5671 u106 106) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2407,Z7478,Z2407,Z2407⟩,Z3545⟩,⟨⟨Z523,(R Z5271 u106 106),Z523,Z523⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5773 u106 106) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2661 u116 116),Z3835⟩,⟨⟨Z777,(R (R Z5430 u93 93) u127 127),Z777,Z777⟩,⟨(R u52 Z1838 52),(R (R Z6194 u28 28) u92 92),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u57 Z2941 57),(R (R Z4379 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5589,Z1103,Z1103⟩,⟨(R Z2238 u108 108),(R Z7005 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3376⟩,⟨⟨Z360,(R Z4888 u127 127),Z360,Z360⟩,⟨(R Z1340 u92 92),Z5705,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2454,(R (R Z7588 u28 28) u92 92),Z2454,Z2454⟩,Z3596⟩,⟨⟨Z559,(R Z5334 u93 93),Z559,Z559⟩,⟨(R u1 Z1666 1),Z5797,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2746 117),Z3883⟩,⟨⟨(R u1 Z814 1),(R Z5457 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R Z6634 u99 99),Z1931,Z1931⟩,(R u126 (R u121 Z2998 121) 126),(R Z4426 u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4800,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5610 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,(R (R Z7248 u28 28) u92 92),Z2256,Z2256⟩,Z3427⟩,⟨⟨(R u65 Z415 65),Z5209,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5729 u102 102),Z1393,Z1393⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z7688 u28 28) u92 92),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3647⟩,⟨⟨(R Z620 u14 14),(R (R Z5372 u102 102) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1741,Z5825,Z1741,Z1741⟩,Z2830,(R Z4199 u93 93)⟩,⟨⟨(R Z885 u20 20),Z5492,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6772 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3059 121),(R Z4470 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4562 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2080 u102 102),(R Z6859 u108 108),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z271 u14 14),Z4842,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1220 84),(R Z5657 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7383,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3503⟩,⟨⟨(R u78 Z478 78),(R Z5257 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1562,(R Z5758 u106 106),Z1562,Z1562⟩,⟨(R Z2608 u116 116),(R (R (R Z7759 u28 28) u92 92) u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3754⟩,⟨⟨(R u7 Z710 7),(R Z5407 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1826 52),(R Z5868 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2908,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4624,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),(R Z5560 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2160 u58 58),Z6973,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3337⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4869,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u121 Z1276 121),Z5678,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2423,Z7513,Z2423,Z2423⟩,Z3564⟩,⟨⟨(R Z541 u79 79),Z5286,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1640,(R (R Z5778 u106 106) u127 127),Z1640,Z1640⟩,(R Z2665 u99 99),Z3858⟩,⟨⟨Z783,Z5437,Z783,Z783⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z6454 u28 28) u92 92),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R u121 Z2949 121),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4708 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5595,Z1114,Z1114⟩,⟨Z2244,(R (R Z7097 u28 28) u92 92),Z2244,Z2244⟩,Z3384⟩,⟨⟨(R u71 Z364 71),(R Z4893 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R (R Z5709 u102 102) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2461,(R (R Z7592 u28 28) u92 92),Z2461,Z2461⟩,Z3614⟩,⟨⟨(R Z571 u28 28),Z5356,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1695 65),Z5804,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u117 Z2766 117) u125 125),(R Z4006 u102 102)⟩,⟨⟨(R u1 Z827 1),(R Z5465 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z6678,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3021 57),(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4811,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1143 7),(R Z5615 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2260,(R Z7268 u108 108),Z2260,Z2260⟩,Z3441⟩,⟨⟨(R u65 Z424 65),Z5219,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5733 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z7698 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5377 u106 106),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1761 u102 102),(R Z5836 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2834,(R Z4212 u102 102)⟩,⟨⟨(R u84 Z894 84),Z5500,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2032,(R Z6789 u108 108),Z2032,Z2032⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4526 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R (R Z5510 u93 93) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2053,(R Z6814 u108 108),Z2053,Z2053⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4819 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5635,Z1182,Z1182⟩,⟨Z2267,Z7301,Z2267,Z2267⟩,Z3449⟩,⟨⟨Z440,(R Z5232 u93 93),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z5740 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),(R (R Z7735 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R u78 Z684 78),Z5387,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1787,Z5850,Z1787,Z1787⟩,(R u117 Z2852 117),(R Z4271 u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4579 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),(R (R Z5540 u93 93) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2091 57),(R Z6874 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z302 7),(R Z4854 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1226 84),(R Z5663 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z7444 u28 28) u92 92),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3521⟩,⟨⟨Z503,(R Z5262 u102 102),Z503,Z503⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5765 u106 106),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R u52 Z2619 52),(R Z7787 u108 108),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3780⟩,⟨⟨(R u7 Z720 7),(R (R Z5420 u93 93) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,Z6010,Z1831,Z1831⟩,Z2924,Z4352⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4648 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z5576 u93 93) u127 127),Z1077,Z1077⟩,⟨Z2198,(R Z6988 u108 108),Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u7 Z338 7),(R Z4875 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5691,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2432,Z7533,Z2432,Z2432⟩,Z3574⟩,⟨⟨Z547,(R Z5311 u127 127),Z547,Z547⟩,⟨(R Z1654 u92 92),(R (R Z5787 u106 106) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u52 Z2672 52),Z3864⟩,⟨⟨(R u78 Z798 78),Z5448,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1894 u53 53),(R (R Z6546 u28 28) u92 92),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2957 121),(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4774 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R Z5600 u102 102),Z1123,Z1123⟩,⟨Z2249,(R (R (R Z7133 u28 28) u92 92) u108 108),Z2249,Z2249⟩,Z3397⟩,⟨⟨(R u71 Z369 71),(R Z4903 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,(R (R Z5715 u102 102) u106 106),Z1379,Z1379⟩,⟨Z2489,Z7634,Z2489,Z2489⟩,Z3620⟩,⟨⟨(R Z593 u92 92),(R (R Z5363 u102 102) u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1723,(R Z5815 u127 127),Z1723,Z1723⟩,(R u126 (R u117 Z2800 117) 126),Z4027⟩,⟨⟨(R u65 Z849 65),(R (R Z5472 u106 106) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z6744 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4545 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R Z5516 u93 93),Z915,Z915⟩,⟨Z2073,(R (R Z6840 u28 28) u92 92),Z2073,Z2073⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4825 u93 93) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,(R Z5642 u127 127),Z1197,Z1197⟩,⟨(R u46 Z2299 46),Z7337,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3472⟩,⟨⟨Z456,(R Z5237 u106 106),Z456,Z456⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5745 u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2560,(R (R (R Z7748 u28 28) u92 92) u99 99),Z2560,Z2560⟩,Z3716⟩,⟨⟨(R u78 Z695 78),Z5392,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1819,Z5855,Z1819,Z1819⟩,(R (R Z2876 u87 87) u127 127),Z4308⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5546 u93 93) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2121 121),Z6926,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319⟩,⟨⟨(R u7 Z315 7),(R Z4861 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R Z5667 u106 106),Z1235,Z1235⟩,⟨Z2401,(R (R Z7470 u99 99) u108 108),Z2401,Z2401⟩,Z3528⟩,⟨⟨Z517,(R (R Z5267 u102 102) u127 127),Z517,Z517⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5769 u106 106),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2652,(R (R Z7823 u99 99) u108 108),Z2652,Z2652⟩,Z3825⟩,⟨⟨Z758,(R Z5426 u93 93),Z758,Z758⟩,⟨(R u52 Z1835 52),(R (R Z6130 u28 28) u92 92),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R Z2929 u116 116),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4672 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5586 u93 93) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2234,(R (R (R Z6997 u28 28) u92 92) u108 108),Z2234,Z2234⟩,Z3372⟩,⟨⟨(R u7 Z342 7),Z4884,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1336 u92 92),(R Z5697 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z7578 u28 28) u92 92),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3591⟩,⟨⟨Z553,Z5321,Z553,Z553⟩,⟨(R Z1658 u92 92),Z5793,(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R u52 Z2680 52),Z3880⟩,⟨⟨Z803,(R Z5453 u127 127),Z803,Z803⟩,⟨(R Z1919 u102 102),(R (R Z6566 u28 28) u92 92),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4783 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1127,(R Z5606 u102 102),Z1127,Z1127⟩,⟨Z2253,Z7235,Z2253,Z2253⟩,Z3422⟩,⟨⟨(R u1 Z389 1),Z5200,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u92 92),(R Z5725 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z7646 u28 28) u92 92),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3642⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5368 u102 102),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1734,Z5820,Z1734,Z1734⟩,(R u126 Z2813 126),(R Z4048 u127 127)⟩,⟨⟨Z873,Z5485,Z873,Z873⟩,⟨(R u71 Z2007 71),(R Z6760 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3047 121),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4554 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R Z5526 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2077 u102 102),Z6855,(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z268 u14 14),(R Z4838 u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1206,(R (R Z5653 u102 102) u106 106),Z1206,Z1206⟩,⟨Z2334,(R (R (R Z7358 u28 28) u92 92) u108 108),Z2334,Z2334⟩,Z3498⟩,⟨⟨(R u78 Z467 78),Z5251,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1557,(R Z5754 u106 106),Z1557,Z1557⟩,⟨Z2596,(R (R Z7754 u28 28) u92 92),Z2596,Z2596⟩,Z3750⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5403,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1823,(R Z5862 u127 127),Z1823,Z1823⟩,Z2888,(R Z4326 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5553 u93 93),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z6955 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨(R u71 Z322 71),(R Z4866 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),Z5673,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2413,(R (R Z7491 u28 28) u92 92),Z2413,Z2413⟩,Z3546⟩,⟨⟨Z529,(R Z5275 u106 106),Z529,Z529⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5774 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2662 u99 99) u116 116),Z3837⟩,⟨⟨(R Z779 u14 14),Z5431,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1857,(R (R Z6310 u28 28) u92 92),Z1857,Z1857⟩,(R u57 Z2946 57),(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4691 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5590,Z1105,Z1105⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z7043 u28 28) u92 92),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3378⟩,⟨⟨(R u71 Z361 71),Z4889,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z5706 u127 127),Z1341,Z1341⟩,⟨(R u46 Z2455 46),(R (R Z7589 u28 28) u92 92),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3608⟩,⟨⟨Z561,(R Z5342 u106 106),Z561,Z561⟩,⟨(R u1 Z1672 1),Z5799,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2757 117),Z3886⟩,⟨⟨(R u1 Z817 1),(R Z5458 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R (R Z6638 u99 99) u108 108),Z1937,Z1937⟩,Z3018,(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4803 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5611 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2257,(R (R Z7251 u28 28) u92 92),Z2257,Z2257⟩,Z3428⟩,⟨⟨(R u65 Z418 65),(R Z5211 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z5730 u102 102),Z1461,Z1461⟩,⟨Z2507,(R (R Z7691 u28 28) u92 92),Z2507,Z2507⟩,Z3649⟩,⟨⟨(R Z621 u14 14),(R Z5374 u106 106),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1754,(R Z5827 u127 127),Z1754,Z1754⟩,Z2831,(R Z4209 u102 102)⟩,⟨⟨(R Z887 u20 20),Z5494,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2019 71),Z6773,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3060 121),(R Z4472 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4564 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z947 84),(R (R Z5534 u93 93) u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2081,(R Z6863 u99 99),Z2081,Z2081⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z272 u14 14),Z4843,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z1221 84),(R Z5658 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7405,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3505⟩,⟨⟨(R u78 Z483 78),(R (R Z5258 u102 102) u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1563,(R Z5759 u106 106),Z1563,Z1563⟩,⟨(R Z2610 u116 116),(R (R (R Z7763 u28 28) u92 92) u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3756⟩,⟨⟨(R u7 Z713 7),Z5409,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,(R Z5872 u127 127),Z1827,Z1827⟩,Z2912,Z4340⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4625,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1047 u53 53),(R Z5569 u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2189,Z6976,Z2189,Z2189⟩,Z3339⟩,⟨⟨Z334,Z4870,Z334,Z334⟩,⟨(R u121 Z1277 121),Z5681,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2425,(R Z7518 u108 108),Z2425,Z2425⟩,Z3566⟩,⟨⟨Z543,Z5287,Z543,Z543⟩,⟨Z1642,(R Z5780 u106 106),Z1642,Z1642⟩,(R u52 Z2667 52),Z3859⟩,⟨⟨(R Z784 u14 14),Z5438,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R Z6494 u28 28) u92 92),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,(R u121 Z2951 121),(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,Z5596,Z1115,Z1115⟩,⟨Z2245,Z7101,Z2245,Z2245⟩,Z3385⟩,⟨⟨(R u71 Z365 71),Z4895,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R (R Z5710 u102 102) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,(R (R (R Z7593 u28 28) u92 92) u108 108),Z2463,Z2463⟩,Z3615⟩,⟨⟨Z573,Z5358,Z573,Z573⟩,⟨(R u65 Z1703 65),(R Z5806 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u117 Z2767 117) u125 125),(R Z4010 u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z5466 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z6722,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3022 57),(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4812 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1145 7),(R (R Z5616 u106 106) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,(R Z7272 u99 99),Z2261,Z2261⟩,Z3443⟩,⟨⟨(R u65 Z427 65),(R Z5221 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5735 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7699,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3689⟩,⟨⟨(R u78 Z679 78),(R Z5379 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1762 u106 106),(R Z5837 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2842,Z4248⟩,⟨⟨Z899,(R Z5502 u127 127),Z899,Z899⟩,⟨Z2033,Z6806,Z2033,Z2033⟩,(R (R Z3118 u108 108) u116 116),(R (R Z4514 u102 102) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23061 ok23061)
