import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26351 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080947481909264408) (lf 155653) (lf 155653)) (node (lf 11812503688) (lf 8855446061760190873654) (lf 11812503688) (lf 11812503688)) (node (lf 9076798001593970114710) (lf 1130496975025029142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 11543879812) (lf 85770363371548) (lf 11543879812) (lf 11543879812)) (node (lf 169328347856932) (lf 1080973869248512072) (lf 169328347856932) (lf 169328347856932)) (node (lf 1859683) (lf 16443277380) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 100065759912082) (lf 94566456393772) (lf 100065759912082) (lf 100065759912082)) (node (lf 5033730115) (lf 1117018059967332428) (lf 5033730115) (lf 5033730115)) (node (lf 1657386792661942320) (lf 7231979437793722482700) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 105558753935367)) (node (node (lf 35736342700049) (lf 98964502904884) (lf 35736342700049) (lf 35736342700049)) (node (lf 1663051) (lf 1026943867457142880) (lf 1663051) (lf 1663051)) (node (lf 1720444884026638398) (lf 8781505956480817807402) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 8855247886883911794712))) (node (node (node (lf 872488965) (lf 8855247889082935050268) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 1035937878343483456) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 1130507970409906202) (lf 1794139) (lf 1794139)) (lf 3391797)) (node (node (lf 5436088337) (lf 1080990364876013596) (lf 5436088337) (lf 5436088337)) (node (lf 855784546461073558) (lf 981894678385999944) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1603336999258325028) (lf 134703328395332) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408241)) (node (node (lf 10805780631) (lf 126455380787244) (lf 10805780631) (lf 10805780631)) (node (lf 46734412161093) (lf 1080981565829988436) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023651) (lf 90170020102166) (lf 2023651) (lf 2023651)) (lf 117653516222475)) (node (node (lf 11476967587) (lf 9150666023434607001652) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 125352782151780) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293443) (lf 13556645962) (lf 3293443) (lf 3293443)) (lf 8412580072309605793816))) (node (node (node (lf 13221601413) (lf 8412580074508629049372) (lf 13221601413) (lf 13221601413)) (node (lf 1958055) (lf 126456722784320) (lf 1958055) (lf 1958055)) (node (lf 794709) (lf 16845668388) (lf 794709) (lf 794709)) (lf 3440961)) (node (node (lf 29138736029715) (lf 819749695282135084) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685058205) (lf 1117002667207360584) (lf 12685058205) (lf 12685058205)) (node (lf 1108016365720617126) (lf 82472499068936) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3416479)) (node (node (lf 14631002258) (lf 7896071253637961613364) (lf 14631002258) (lf 14631002258)) (node (lf 125357547602052) (lf 125351439925332) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121147447) (lf 111061009776666) (lf 8121147447) (lf 8121147447)) (lf 1080989262411497483)) (node (node (lf 15369281699) (lf 8855337975369133785142) (lf 15369281699) (lf 15369281699)) (node (lf 62127843418185) (lf 16442785800) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244301) (lf 107759119499332) (lf 3244301) (lf 3244301)) (lf 1080947480969445400))) (node (node (node (lf 13490004101) (lf 981870486714155036) (lf 13490004101) (lf 13490004101)) (node (lf 16174686381) (lf 8855464081656258527296) (lf 16174686381) (lf 16174686381)) (node (lf 105785658223678075989245982) (lf 1130512369530224682) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244363)) (node (node (lf 810733705035423890) (lf 94563637755948) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 175926223028272) (lf 1008926169741606988) (lf 175926223028272) (lf 175926223028272)) (node (lf 131957302001836) (lf 891787499989942280) (lf 131957302001836) (lf 131957302001836)) (lf 94563100622859)) (node (node (lf 846764701413228684) (lf 981883680853688372) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1646665) (lf 8855464093750886432854) (lf 1646665) (lf 1646665)) (node (lf 17249018103) (lf 8781505953182282924068) (lf 17249018103) (lf 17249018103)) (lf 8855139800492854706200)) (node (node (lf 161631833481222) (lf 1026920777310175286) (lf 161631833481222) (lf 161631833481222)) (node (lf 14698569923) (lf 1130534357749841932) (lf 14698569923) (lf 14698569923)) (lf 3293463) (lf 963853891597418520)))) (node (node (node (node (lf 286739) (lf 774704902915325980) (lf 286739) (lf 286739)) (node (lf 11544125602) (lf 1080990366620844086) (lf 11544125602) (lf 11544125602)) (node (lf 16711868617) (lf 1130511268676403222) (lf 16711868617) (lf 16711868617)) (lf 3309863)) (node (node (lf 253969) (lf 981870487788011548) (lf 253969) (lf 253969)) (node (lf 1098981675319574692) (lf 981894675970031688) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7181459491) (lf 16845979722) (lf 7181459491) (lf 7181459491)) (lf 3424613)) (node (node (lf 117659959222418) (lf 1035947772606103596) (lf 117659959222418) (lf 117659959222418)) (node (lf 13624713411) (lf 136354877866060) (lf 13624713411) (lf 13624713411)) (node (lf 132507124990128) (lf 87970862596116) (lf 132507124990128) (lf 132507124990128)) (lf 109956800512011)) (node (node (lf 106113677893785) (lf 8412697181293080428596) (lf 106113677893785) (lf 106113677893785)) (node (lf 99740291179273090748661770) (lf 126458870448224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17249018049) (lf 107764890763326) (lf 17249018049) (lf 17249018049)) (lf 7379517368183718068248))) (node (node (node (lf 1409392645) (lf 819740899189112860) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 981890277923455040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107521051) (lf 137999044706330) (lf 6107521051) (lf 6107521051)) (lf 3359031)) (node (node (lf 1812111379) (lf 1080949680932519964) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220062870) (lf 1035953272043372616) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1099008066820260004) (lf 138001997496390) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391859)) (node (node (lf 10268876937) (lf 94566456573996) (lf 10268876937) (lf 10268876937)) (node (lf 46734412128261) (lf 126458467663956) (lf 46734412128261) (lf 46734412128261)) (node (lf 2056403) (lf 108861718052886) (lf 2056403) (lf 2056403)) (lf 15435726859)) (node (node (lf 15235113123) (lf 864791189650931766) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 136354877866090) (lf 5436465223) (lf 5436465223)) (node (lf 3482023) (lf 15972810832) (lf 3482023) (lf 3482023)) (lf 900803493458673688))) (node (node (node (lf 7231862348606289805445) (lf 9150449837458353291292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416605713) (lf 105561572671552) (lf 35737416605713) (lf 35737416605713)) (node (lf 696349) (lf 16845684774) (lf 696349) (lf 696349)) (lf 3178821)) (node (node (lf 29138736029701) (lf 8855256905078282829868) (lf 29138736029701) (lf 29138736029701)) (node (lf 4362592311) (lf 125351037141068) (lf 4362592311) (lf 4362592311)) (node (lf 66527500738633) (lf 91268592222216) (lf 66527500738633) (lf 66527500738633)) (lf 3441023)) (node (node (lf 2214830107) (lf 1035933479491600436) (lf 2214830107) (lf 2214830107)) (node (lf 12027628456416746422278) (lf 15435907156) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712130791) (lf 104464342564896) (lf 16712130791) (lf 16712130791)) (lf 131948912394247)) (node (node (lf 11611185285) (lf 963870381587398710) (lf 11611185285) (lf 11611185285)) (node (lf 101553310987325458780586000) (lf 134699301863432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162383) (lf 981868287690965016))) (node (node (node (lf 221195) (lf 85769021128732) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 126456723128384) (lf 3691421747) (lf 3691421747)) (node (lf 15034212570) (lf 138000118644778) (lf 15034212570) (lf 15034212570)) (lf 3211601)) (node (node (lf 1237015) (lf 1026915279751970860) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 1080983764853276748) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438324303) (lf 7453160222693544607756) (lf 69826438324303) (lf 69826438324303)) (lf 900818886352863239)) (node (node (lf 2214846487) (lf 98963160662068) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 1008926170412744794) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056429) (lf 107763280150566) (lf 2056429) (lf 2056429)) (lf 6715389545532692463640)) (node (node (lf 1892519) (lf 100064014532662) (lf 1892519) (lf 1892519)) (node (lf 5704818709) (lf 1130496974890811412) (lf 5704818709) (lf 5704818709)) (lf 3195163) (lf 8412724187497681911832)))) (node (node (node (node (lf 1204357) (lf 7084360458003596869660) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 1080963974583681078) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101141145) (lf 1130525562327777302) (lf 15101141145) (lf 15101141145)) (lf 3260715)) (node (node (lf 1140957193) (lf 1008892085552283676) (lf 1140957193) (lf 1140957193)) (node (lf 1098981675319459988) (lf 109958277005384) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15504007363) (lf 2007144) (lf 15504007363) (lf 15504007363)) (lf 3309929)) (node (node (lf 18143619768329) (lf 8412724198492798189612) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161600707) (lf 8456585292) (lf 14161600707) (lf 14161600707)) (node (lf 974947) (lf 107762072190996) (lf 974947) (lf 974947)) (lf 125351037075467)) (node (node (lf 105563922071704) (lf 8412724202890844700724) (lf 105563922071704) (lf 105563922071704)) (node (lf 14631395522) (lf 123153758896224) (lf 14631395522) (lf 14631395522)) (node (lf 1157561459784024256) (lf 122058542137406) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 8412535036313332006936))) (node (node (node (lf 4630683653) (lf 8412535038512355262492) (lf 4630683653) (lf 4630683653)) (node (lf 1450155) (lf 105560230428736) (lf 1450155) (lf 1450155)) (node (lf 1126021967331868874) (lf 1130496975696117792) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359035)) (node (node (lf 10403094675) (lf 810742496027377708) (lf 10403094675) (lf 10403094675)) (node (lf 172627486720042) (lf 1080990367828803656) (lf 172627486720042) (lf 172627486720042)) (node (lf 131407143526567) (lf 1130525565817438282) (lf 131407143526567) (lf 131407143526567)) (lf 3408249)) (node (node (lf 6107144219) (lf 819754093865517108) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115941660810297348) (lf 119855223881812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1728691) (lf 8191210135125922136086) (lf 1728691) (lf 1728691)) (lf 136347495596043)) (node (node (lf 55528894275619) (lf 864791191127326774) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989323) (lf 136354877915256) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 882809985938522174) (lf 3178761) (lf 3178761)) (lf 900803496814116888))) (node (node (node (lf 581639) (lf 7896107269240841109532) (lf 581639) (lf 581639)) (node (lf 1369129474381414416) (lf 8412697187890150195264) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53332690034775) (lf 137999850012710) (lf 53332690034775) (lf 53332690034775)) (lf 3162439)) (node (node (lf 99516071190675) (lf 8043645201829859950636) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956087) (lf 136347495596108) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076604459) (lf 111059801817096) (lf 61030076604459) (lf 61030076604459)) (lf 83567984181259)) (node (node (lf 2214830101) (lf 8265042163909842763828) (lf 2214830101) (lf 2214830101)) (node (lf 127007083520195) (lf 131948912394324) (lf 127007083520195) (lf 127007083520195)) (node (lf 16577781943) (lf 91270471270436) (lf 16577781943) (lf 16577781943)) (lf 7084252369413516525592)) (node (node (lf 15369281669) (lf 126456051630134) (lf 15369281669) (lf 15369281669)) (node (lf 5839167571) (lf 1130485979237498892) (lf 5839167571) (lf 5839167571)) (lf 3293455) (lf 1080947480969510936))) (node (node (node (lf 42334217805837) (lf 963856087936303132) (lf 42334217805837) (lf 42334217805837)) (node (lf 417811) (lf 1116998269160849472) (lf 417811) (lf 417811)) (node (lf 6510338129) (lf 1130507971886301232) (lf 6510338129) (lf 6510338129)) (lf 3342675)) (node (node (lf 47832447000599) (lf 94566456328236) (lf 47832447000599) (lf 47832447000599)) (node (lf 869299194305052832) (lf 126458870366284) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16108085478) (lf 765688909446594572) (lf 16108085478) (lf 16108085478)) (lf 1026919677798285323)) (node (node (lf 4228112411) (lf 963869282075836468) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 1026940570264436826) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105533) (lf 122056931524646) (lf 2105533) (lf 2105533)) (lf 9150359763266782461976)) (node (node (lf 11208532105) (lf 963870384271835190) (lf 11208532105) (lf 11208532105)) (node (lf 12618104422856248672326) (lf 1130514567077117972) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178785) (lf 1026904285038542872)))) (node (node (node (node (lf 1597587) (lf 8043591149838238384156) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 7896107289032050409536) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159665246360) (lf 1130494776270176282) (lf 123159665246360) (lf 123159665246360)) (lf 3211569)) (node (node (lf 2214731785) (lf 1035953269090582556) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 8412679177889687191624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 57731139264549) (lf 1130512370872401982) (lf 57731139264549) (lf 57731139264549)) (lf 3457387)) (node (node (lf 88520954929301) (lf 1035953270164324396) (lf 88520954929301) (lf 88520954929301)) (node (lf 8338874188302428700867) (lf 981902372551442516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1666396739890462770) (lf 9932963860) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131948912148491)) (node (node (lf 2617548835) (lf 8855464075059188760628) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 1117019166726881380) (lf 44535388921869) (lf 44535388921869)) (node (lf 3219847) (lf 111063828348996) (lf 3219847) (lf 3219847)) (lf 864774696976515096))) (node (node (node (lf 11074084997) (lf 864776895462899740) (lf 11074084997) (lf 11074084997)) (node (lf 1400999) (lf 963875879145603136) (lf 1400999) (lf 1400999)) (node (lf 794715) (lf 137999447359520) (lf 794715) (lf 794715)) (lf 3522875)) (node (node (lf 12013723795) (lf 1035926881884864556) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 1117002666804592712) (lf 12953559221) (lf 12953559221)) (node (lf 1108016365720846534) (lf 138004682096720) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506553)) (node (node (lf 120407060603027) (lf 819754096684089396) (lf 120407060603027) (lf 120407060603027)) (node (lf 125357748953282) (lf 1080987063388209236) (lf 125357748953282) (lf 125357748953282)) (node (lf 2007221) (lf 909809593470238742) (lf 2007221) (lf 2007221)) (lf 119853881704455)) (node (node (lf 10773348923200854310916) (lf 900819986133090358) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449862223) (lf 1130484879457419272) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 891817186803892286) (lf 3293449) (lf 3293449)) (lf 1008889885857775640))) (node (node (node (lf 9740205138888510980100) (lf 8855337961075482624028) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174686381) (lf 8412724209487914467392) (lf 16174686381) (lf 16174686381)) (node (lf 69825364451415) (lf 1130500274902138922) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 99516071190661) (lf 900814488574951468) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953575607) (lf 117654858416204) (lf 12953575607) (lf 12953575607)) (node (lf 1630361895557480490) (lf 7453340364479616499720) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85767007469579)) (node (node (lf 88521223348365) (lf 9150485879449511854132) (lf 88521223348365) (lf 88521223348365)) (node (lf 126457260597442) (lf 131949851967572) (lf 126457260597442) (lf 126457260597442)) (node (lf 206716307161192) (lf 104464611000356) (lf 206716307161192) (lf 206716307161192)) (lf 8043483061248158040088)) (node (node (lf 8412526040113556504708) (lf 100064014467126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 102157552558725185994768402) (lf 1130500272888872972) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3277077) (lf 8265105198911463276568))) (node (node (node (lf 81000834017453136398098442) (lf 126454306865180) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12282388643) (lf 1008916274136842312) (lf 12282388643) (lf 12282388643)) (node (lf 17248821471) (lf 138000521101360) (lf 17248821471) (lf 17248821471)) (lf 3490135)) (node (node (lf 84023517546408279781031942) (lf 126455380607020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1153027620231053472) (lf 123153758814284) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129856716849) (lf 111060070252556) (lf 62129856716849) (lf 62129856716849)) (lf 1026920777309929479)) (node (node (lf 6375858207) (lf 126455917477940) (lf 6375858207) (lf 6375858207)) (node (lf 110514274869385) (lf 1080983764853407834) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438225983) (lf 111062083518506) (lf 69826438225983) (lf 69826438225983)) (lf 810731501447970840)) (node (node (lf 11812520100) (lf 8855419040162426601526) (lf 11812520100) (lf 11812520100)) (node (lf 16577716439) (lf 1130488178931875862) (lf 16577716439) (lf 16577716439)) (lf 3326241) (lf 126454038773784))))) (node (node (node (node (node (lf 286725) (lf 1116976278928293912) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 1026920777712959542) (lf 1400875) (lf 1400875)) (node (lf 15101255881) (lf 1130500273559961622) (lf 15101255881) (lf 15101255881)) (lf 3211559)) (node (node (lf 11544002701) (lf 1035945572509073436) (lf 11544002701) (lf 11544002701)) (node (lf 169328347856916) (lf 1117002666804346952) (lf 169328347856916) (lf 169328347856916)) (node (lf 7181475939) (lf 16443293766) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 117657945956498) (lf 963864885371519020) (lf 117657945956498) (lf 117657945956498)) (node (lf 5570601027) (lf 125352782102604) (lf 5570601027) (lf 5570601027)) (node (lf 1657386792259289136) (lf 855760901994168332) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 105558753935371)) (node (node (lf 53330676293657) (lf 8412679166894570913844) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979623499) (lf 8855464099248444571744) (lf 58829979623499) (lf 58829979623499)) (node (lf 14093884494345342271550) (lf 104465416306736) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 9150395792063801491480))) (node (node (node (lf 1409359877) (lf 9150395794262824747036) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 900825487046672448) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376087627) (lf 1130511268944838682) (lf 6376087627) (lf 6376087627)) (lf 3424565)) (node (node (lf 5436219409) (lf 126454307209244) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161190) (lf 8412724213885960978504) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1603338648727093284) (lf 138001863278660) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457393)) (node (node (lf 10268893321) (lf 1080990365949755436) (lf 10268893321) (lf 10268893321)) (node (lf 55530505183301) (lf 1117010363385823316) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023635) (lf 91269531746326) (lf 2023635) (lf 2023635)) (lf 123151745449995)) (node (node (lf 12013854883) (lf 1080962875072053300) (lf 12013854883) (lf 12013854883)) (node (lf 5436448781) (lf 9150666049822886068324) (lf 5436448781) (lf 5436448781)) (node (lf 3318163) (lf 13556842570) (lf 3318163) (lf 3318163)) (lf 864774698452910104))) (node (node (node (lf 11074183301) (lf 1035933477880987676) (lf 11074183301) (lf 11074183301)) (node (lf 1958079) (lf 105560230494272) (lf 1958079) (lf 1958079)) (node (lf 794701) (lf 1130496976098770982) (lf 794701) (lf 794701)) (lf 3473729)) (node (node (lf 46732801122323) (lf 819749695819005996) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992669) (lf 117653516222540) (lf 12684992669) (lf 12684992669)) (node (lf 9076870067985174806694) (lf 7010438362724686807048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359103)) (node (node (lf 1286173) (lf 8043645206227906461748) (lf 1286173) (lf 1286173)) (node (lf 125357748953220) (lf 1080989262411497556) (lf 125357748953220) (lf 125357748953220)) (node (lf 8523800663) (lf 10335420442) (lf 8523800663) (lf 8523800663)) (lf 131956831289351)) (node (node (lf 99517413499043) (lf 9150485880549023481910) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192781) (lf 16845438984) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260685) (lf 108858631127110) (lf 3260685) (lf 3260685)) (lf 1116976278525280280))) (node (node (node (lf 13490135177) (lf 1008892084881031196) (lf 13490135177) (lf 13490135177)) (node (lf 132504104607917) (lf 1026926276613275712) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025195735) (lf 1130514568553513002) (lf 123710025195735) (lf 123710025195735)) (lf 3342667)) (node (node (lf 810731505810817156) (lf 963864884029259820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926223028256) (lf 1026940568519524428) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 74773770665992) (lf 1957999) (lf 1957999)) (lf 94563637493771)) (node (node (lf 846763051944411276) (lf 1008905279020564532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535120453701) (lf 1026938371241181270) (lf 44535120453701) (lf 44535120453701)) (node (lf 140754200477940) (lf 93469628776486) (lf 140754200477940) (lf 140754200477940)) (lf 9150287705672744402968)) (node (node (lf 1324087979878400006) (lf 126456051695670) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 14698569875) (lf 1130485979774369812) (lf 14698569875) (lf 14698569875)) (lf 3326231) (lf 8265123213309972791320)))) (node (node (node (node (lf 548883) (lf 774704903452196892) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 126456052039734) (lf 1417261) (lf 1417261)) (node (lf 14430052505) (lf 1130512368188047382) (lf 14430052505) (lf 14430052505)) (lf 3162411)) (node (node (lf 647185) (lf 9150566931048665137180) (lf 647185) (lf 647185)) (node (lf 1098981675319574676) (lf 1008916274136907848) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15504023779) (lf 2007120) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 1253401) (lf 981879283881033772) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 15436070988) (lf 14161584323) (lf 14161584323)) (node (lf 1153054011731837104) (lf 91269397528596) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 5637767175)) (node (node (lf 123705863938201) (lf 8855419039062914973748) (lf 123705863938201) (lf 123705863938201)) (node (lf 99740291233317385788735498) (lf 1080990369439416416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952545) (lf 108864402407486) (lf 17248952545) (lf 17248952545)) (lf 819738700165857304))) (node (node (node (lf 2483134469) (lf 819740899725983772) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 1008911876090331200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909840411) (lf 1130525562596212762) (lf 52232909840411) (lf 52232909840411)) (lf 3408183)) (node (node (lf 5570207763) (lf 1116978477951549468) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1026930673317609544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099004218327990436) (lf 1130525565549002822) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424627)) (node (node (lf 10805780617) (lf 1080958477025542188) (lf 10805780617) (lf 10805780617)) (node (lf 55531042021381) (lf 119853881704532) (lf 55531042021381) (lf 55531042021381)) (node (lf 2056371) (lf 10066984982) (lf 2056371) (lf 2056371)) (lf 7114227723)) (node (node (lf 8338730055520019054755) (lf 8043645207327418089526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 15436071018) (lf 6376005711) (lf 6376005711)) (node (lf 3514795) (lf 130856782774366) (lf 3514795) (lf 3514795)) (lf 900803493995544600))) (node (node (node (lf 73735) (lf 864776898818342940) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 963875880487796800) (lf 62126769446957) (lf 62126769446957)) (node (lf 630813) (lf 1130507971215212582) (lf 630813) (lf 630813)) (lf 3195205)) (node (node (lf 46732801155093) (lf 819749698637578284) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592287) (lf 15435726924) (lf 4362592287) (lf 4362592287)) (node (lf 66528037642313) (lf 104462731952136) (lf 66528037642313) (lf 66528037642313)) (lf 3473791)) (node (node (lf 15944730714125) (lf 8855301945472603127860) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027664488512367419398) (lf 131956831289428) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16712130775) (lf 111061412429856) (lf 16712130775) (lf 16712130775)) (lf 131948912394251)) (node (node (lf 15369347237) (lf 981884780365316150) (lf 15369347237) (lf 15369347237)) (node (lf 101553901283135817486237712) (lf 137997836746760) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211535) (lf 1026904284635758616))) (node (node (node (lf 352267) (lf 1080949679992700956) (lf 352267) (lf 352267)) (node (lf 434227) (lf 1080969471202246720) (lf 434227) (lf 434227)) (node (lf 15034212566) (lf 1130534359763107882) (lf 15034212566) (lf 15034212566)) (lf 3244369)) (node (node (lf 30238247673875) (lf 126455380541484) (lf 30238247673875) (lf 30238247673875)) (node (lf 141300197744801) (lf 1117012562409111628) (lf 141300197744801) (lf 141300197744801)) (node (lf 1648379043718709326) (lf 675616915288408076) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 98961147199499)) (node (node (lf 4228128799) (lf 1080962874132234292) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 1008926171754922074) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056381) (lf 108862791794726) (lf 2056381) (lf 2056381)) (lf 774702703892070424)) (node (node (lf 15503646887) (lf 1035945574253903926) (lf 15503646887) (lf 15503646887)) (node (lf 1531270608053633044) (lf 1130500273425743892) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277083) (lf 8855446045267516456984)))) (node (node (node (node (lf 1335429) (lf 7379508363183486566428) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1116992771602710582) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950489) (lf 1130534358420930582) (lf 16711950489) (lf 16711950489)) (lf 3309867)) (node (node (lf 2214731789) (lf 8855446047466539712540) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1080973869248577608) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 2056296) (lf 15504007331) (lf 15504007331)) (lf 3342697)) (node (node (lf 18143619751945) (lf 1008900881645305900) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 1117024657037197388) (lf 15235342531) (lf 15235342531)) (node (lf 974899) (lf 108861583835156) (lf 974899) (lf 974899)) (lf 15435661323)) (node (node (lf 123156108116120) (lf 1035951071677906996) (lf 123156108116120) (lf 123156108116120)) (node (lf 14631395522) (lf 1080987064327864416) (lf 14631395522) (lf 14631395522)) (node (lf 3162371) (lf 12751536190) (lf 3162371) (lf 3162371)) (lf 8855256894083166552088))) (node (node (node (lf 4630814725) (lf 1035927980322766876) (lf 4630814725) (lf 4630814725)) (node (lf 1450151) (lf 1080969471202000960) (lf 1450151) (lf 1450151)) (node (lf 1126021967331868826) (lf 1130500274231050272) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3391803)) (node (node (lf 12013707411) (lf 810742496564248620) (lf 12013707411) (lf 12013707411)) (node (lf 172627486720026) (lf 1117019164847833160) (lf 172627486720026) (lf 172627486720026)) (node (lf 127008828350631) (lf 1130534361910591562) (lf 127008828350631) (lf 127008828350631)) (lf 3424633)) (node (node (lf 6107160603) (lf 7896026217641687826484) (lf 6107160603) (lf 6107160603)) (node (lf 97926681115943860034904068) (lf 1026943867054456916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9224480056518695862450) (lf 855766399552307222) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8456405003)) (node (node (lf 55528894341157) (lf 8855301946572114755638) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1117024657037197418) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 882809987549134910) (lf 3211529) (lf 3211529)) (lf 83568521478168))) (node (node (node (lf 1122313) (lf 8265042150715703230492) (lf 1122313) (lf 1122313)) (node (lf 1369155862660481040) (lf 981890278997311552) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 69825498701915) (lf 1130525563401519142) (lf 69825498701915) (lf 69825498701915)) (lf 3211591)) (node (node (lf 99516339626131) (lf 864785693569187884) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341879) (lf 8456405068) (lf 8523341879) (lf 8523341879)) (node (lf 1630363545429098570) (lf 9127460872) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 83568521052171)) (node (node (lf 88521223397525) (lf 8412616116499787612212) (lf 88521223397525) (lf 88521223397525)) (node (lf 127008023060679) (lf 136347495776340) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577650871) (lf 7010510435711887654948) (lf 16577650871) (lf 16577650871)) (lf 7379400274593406222360)) (node (node (lf 125906229502117) (lf 100062672289846) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107619411) (lf 1130493675819008012) (lf 6107619411) (lf 6107619411)) (lf 3326223) (lf 1116976278525345816))) (node (node (node (lf 80999653353768227677749252) (lf 981870486714220572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 109956800544840) (lf 12282405043) (lf 12282405043)) (node (lf 6510338081) (lf 1130512369932877872) (lf 6510338081) (lf 6510338081)) (lf 3391829)) (node (node (lf 47832447049751) (lf 981879282807242796) (lf 47832447049751) (lf 47832447049751)) (node (lf 1153027620231151792) (lf 123152416637004) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1974385) (lf 792710507210866700) (lf 1974385) (lf 1974385)) (lf 98964502642695)) (node (node (lf 6375596059) (lf 981883680853753908) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 126458467795034) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007277) (lf 11140923430) (lf 2007277) (lf 2007277)) (lf 774702707247513624)) (node (node (lf 11879637129) (lf 8265123229802647207990) (lf 11879637129) (lf 11879637129)) (node (lf 12618104422856248672278) (lf 137998642053140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211553) (lf 8855464059666025971736)))) (node (node (node (node (lf 1597603) (lf 8264952078723155656732) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 8043681241621995257920) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354475983000) (lf 1130496975293464602) (lf 136354475983000) (lf 136354475983000)) (lf 3244337)) (node (node (lf 3288473609) (lf 8855464061865049227292) (lf 3288473609) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 8855401035659521736776) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 57731139018789) (lf 1130514569895690302) (lf 57731139018789) (lf 57731139018789)) (lf 3244399)) (node (node (lf 84122774184073) (lf 1026915280154820652) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 1026938369496236116) (lf 1613893) (lf 1613893)) (node (lf 2023669) (lf 7010456384819777716246) (lf 2023669) (lf 2023669)) (lf 136347495530503)) (node (node (lf 2885984291) (lf 1026919679543509044) (lf 2885984291) (lf 2885984291)) (node (lf 5167996997) (lf 126459139047524) (lf 5167996997) (lf 5167996997)) (node (lf 3227907) (lf 13153992772) (lf 3227907) (lf 3227907)) (lf 7896071238244798824472))) (node (node (node (lf 13221568645) (lf 864776895999770652) (lf 13221568645) (lf 13221568645)) (node (lf 1564843) (lf 981890277923520576) (lf 1564843) (lf 1564843)) (node (lf 745557) (lf 1130534359092019232) (lf 745557) (lf 745557)) (lf 3350935)) (node (node (lf 14161207443) (lf 8855247897879028072492) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 109959619362888) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365720846502) (lf 1130534363252768862) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539321)) (node (node (lf 10470252690) (lf 7379562419573154644020) (lf 10470252690) (lf 10470252690)) (node (lf 109964384813188) (lf 1117015860944044116) (lf 109964384813188) (lf 109964384813188)) (node (lf 2023543) (lf 91269800181786) (lf 2023543) (lf 2023543)) (lf 1026943867054456839)) (node (node (lf 10773348927598900822020) (lf 900819986669961270) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 62127843434573) (lf 1130485978969063432) (lf 62127843434573) (lf 62127843434573)) (node (lf 3326217) (lf 104460584615998) (lf 3326217) (lf 3326217)) (lf 1026904284635693080))) (node (node (node (lf 9740205143286557491204) (lf 9150485866255372320796) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581233) (lf 8855446067257749012544) (lf 1581233) (lf 1581233)) (node (lf 69825364418639) (lf 16845717546) (lf 69825364418639) (lf 69825364418639)) (lf 3342663)) (node (node (lf 99516339626117) (lf 900814489111822380) (lf 99516339626117) (lf 99516339626117)) (node (lf 12886466742) (lf 1080981565829988428) (lf 12886466742) (lf 12886466742)) (node (lf 16175177957) (lf 855758701360300040) (lf 16175177957) (lf 16175177957)) (lf 85767544340487)) (node (node (lf 103914654638221) (lf 900818889976905780) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035945575462789314) (lf 136347898544212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 206716307161192) (lf 111061680865316) (lf 206716307161192) (lf 206716307161192)) (lf 8412417942723020161048)) (node (node (lf 1368103) (lf 963870381587464246) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 16845471756) (lf 14698602707) (lf 14698602707)) (lf 3162391) (lf 8412679151501408124952))) (node (node (node (lf 95118293049477) (lf 85769021194268) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 1026930672914759752) (lf 12282388627) (lf 12282388627)) (node (lf 15101321377) (lf 1130525564072607792) (lf 15101321377) (lf 15101321377)) (lf 3178845)) (node (node (lf 100615582834835) (lf 94565114216492) (lf 100615582834835) (lf 100615582834835)) (node (lf 1153027620096835744) (lf 126459138834508) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 62129454063665) (lf 9395896332) (lf 62129454063665) (lf 62129454063665)) (lf 1026920777309929483)) (node (node (lf 1318945) (lf 98963160727604) (lf 1318945) (lf 1318945)) (node (lf 13490512009) (lf 119855224012890) (lf 13490512009) (lf 13490512009)) (node (lf 1720444884563640414) (lf 11409358890) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 8043591147639215128600)) (node (node (lf 96768164659336) (lf 981884782781349942) (lf 96768164659336) (lf 96768164659336)) (node (lf 14967038103) (lf 1130491477466808342) (lf 14967038103) (lf 14967038103)) (lf 3178789) (lf 1080947480969691160))))) (node (node (node (node (node (lf 548869) (lf 6641602571436743295004) (lf 548869) (lf 548869)) (node (lf 7181017131) (lf 8855464076158700388406) (lf 7181017131) (lf 7181017131)) (node (lf 16711950551) (lf 16845553686) (lf 16711950551) (lf 16711950551)) (lf 3227943)) (node (node (lf 94568470126724) (lf 8855401011470265925660) (lf 94568470126724) (lf 94568470126724)) (node (lf 169328347742228) (lf 109959619117128) (lf 169328347742228) (lf 169328347742228)) (node (lf 6778806339) (lf 16845946950) (lf 6778806339) (lf 6778806339)) (lf 3375461)) (node (node (lf 963870386017198226) (lf 963864886713696300) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 5033746499) (lf 15435907148) (lf 5033746499) (lf 5033746499)) (node (lf 140753663541484) (lf 82473304375316) (lf 140753663541484) (lf 140753663541484)) (lf 105560230330375)) (node (node (lf 87046200935750735069642768) (lf 8855401024664405458996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979639883) (lf 9150612004428334268512) (lf 58829979639883) (lf 58829979639883)) (node (lf 17249018097) (lf 111062486171696) (lf 17249018097) (lf 17249018097)) (lf 810731504266543128))) (node (node (node (lf 2483101701) (lf 810733703289798684) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 105558754033728) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376087579) (lf 1130512368456482842) (lf 6376087579) (lf 6376087579)) (lf 3473717)) (node (node (lf 1204243) (lf 1080949679992946716) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 1035951073020084296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 125909316706469) (lf 1130534361507938372) (lf 125909316706469) (lf 125909316706469)) (lf 3482023)) (node (node (lf 88520954912905) (lf 126455380951084) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042054213) (lf 1008926169741606996) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023603) (lf 104463671476246) (lf 2023603) (lf 2023603)) (lf 125351037140999)) (node (node (lf 15235080355) (lf 7379562420672666271798) (lf 15235080355) (lf 15235080355)) (node (lf 12248998395249496195084) (lf 1080989263351119972) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3326211) (lf 14898937936) (lf 3326211) (lf 3326211)) (lf 8855301930079440338968))) (node (node (node (lf 13221666949) (lf 864776897476165660) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176731369638) (lf 1080969471202066496) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 794653) (lf 1130500274633703462) (lf 794653) (lf 794653)) (lf 3522881)) (node (node (lf 29139004497941) (lf 8412535047308448284716) (lf 29139004497941) (lf 29139004497941)) (node (lf 864795044384964764) (lf 119852807913548) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 66528037642341) (lf 7010456377123196321800) (lf 66528037642341) (lf 66528037642341)) (lf 3383707)) (node (node (lf 18143888236565) (lf 8265006135112823734324) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 1117018059967332436) (lf 1630279) (lf 1630279)) (node (lf 8523800631) (lf 8191210137324945391642) (lf 8523800631) (lf 8523800631)) (lf 131956831289355)) (node (node (lf 125905692565667) (lf 900819989488533558) (lf 125905692565667) (lf 125905692565667)) (node (lf 62128917192777) (lf 1130507969201946632) (lf 62128917192777) (lf 62128917192777)) (lf 3293453) (lf 83571340050456))) (node (node (node (lf 109961364447364) (lf 1026906483658948636) (lf 109961364447364) (lf 109961364447364)) (node (lf 16174817457) (lf 126456722964544) (lf 16174817457) (lf 16174817457)) (node (lf 123160269373654) (lf 138000118448170) (lf 123160269373654) (lf 123160269373654)) (lf 3391821)) (node (node (lf 810733704834072708) (lf 981879282807177260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1441187619047604256) (lf 126458467663948) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69826572574827) (lf 81373255860236) (lf 69826572574827) (lf 69826572574827)) (lf 981879282806915079)) (node (node (lf 846764701413179532) (lf 1026919677798481972) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 57729259987013) (lf 126458199523414) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056411) (lf 96768163708966) (lf 2056411) (lf 2056411)) (lf 702645113209454616)) (node (node (lf 15503515811) (lf 100062672355382) (lf 15503515811) (lf 15503515811)) (node (lf 5704933445) (lf 1130491477332590612) (lf 5704933445) (lf 5704933445)) (lf 3490073) (lf 9150566928849641881624)))) (node (node (node (node (lf 548899) (lf 1035922482764546076) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 1080963973644107830) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711868569) (lf 1130514567211335702) (lf 16711868569) (lf 16711868569)) (lf 3195179)) (node (node (lf 647199) (lf 8412724189696705167388) (lf 647199) (lf 647199)) (node (lf 1098977826827436180) (lf 1026930672914825288) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15369789635) (lf 2056272) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 18143619768341) (lf 8855419034664868462636) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 131948912394316) (lf 15235326147) (lf 15235326147)) (node (lf 140753663541424) (lf 93468420816916) (lf 140753663541424) (lf 140753663541424)) (lf 5637767179)) (node (node (lf 123708011454621) (lf 9150566944242804670516) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663170) (lf 126458870612064) (lf 1663170) (lf 1663170)) (node (lf 17248952513) (lf 111063425695806) (lf 17248952513) (lf 17248952513)) (lf 819738700702728216))) (node (node (node (lf 4630618117) (lf 8043600157037493141532) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 1026926274868248640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610245066907) (lf 137999044902938) (lf 122610245066907) (lf 122610245066907)) (lf 3424567)) (node (node (lf 1812127763) (lf 7084360466799689891884) (lf 1812127763) (lf 1812127763)) (node (lf 4228276267) (lf 1026930674659786824) (lf 4228276267) (lf 4228276267)) (node (lf 9003074083391570215076) (lf 1130534361642156102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3252619)) (node (node (lf 720660063086346376) (lf 7084369478396991160372) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926090784102505085681668) (lf 1080983764853276756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859795) (lf 10067181590) (lf 1859795) (lf 1859795)) (lf 131948912214023)) (node (node (lf 1351717) (lf 8412580088802280210486) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 1117024664419238000) (lf 7449747535) (lf 7449747535)) (node (lf 3547567) (lf 15972810856) (lf 3547567) (lf 3547567)) (lf 8412616101106624823320))) (node (node (node (lf 188423) (lf 900805692481929244) (lf 188423) (lf 188423)) (node (lf 62125695672337) (lf 8855401031261475225664) (lf 62125695672337) (lf 62125695672337)) (node (lf 12839366270349736509468) (lf 1130512369261789222) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3227973)) (node (node (lf 46732801187861) (lf 864785691555921964) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523358271) (lf 7114227788) (lf 8523358271) (lf 8523358271)) (node (lf 1621357445551784008) (lf 107761266884616) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3506559)) (node (node (lf 1946378261) (lf 900818886621462580) (lf 1946378261) (lf 1946378261)) (node (lf 12027664488512300269574) (lf 136354877866068) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712130743) (lf 10738073632) (lf 16712130743) (lf 16712130743)) (lf 6346382606463792283672)) (node (node (lf 12148056197) (lf 1008906378532192310) (lf 12148056197) (lf 12148056197)) (node (lf 101553901350691461298454544) (lf 137997836943368) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244303) (lf 126454038429720))) (node (node (node (lf 614411) (lf 1116978477548535836) (lf 614411) (lf 614411)) (node (lf 3557187619) (lf 105561572851776) (lf 3557187619) (lf 3557187619)) (node (lf 14967062742) (lf 16443113520) (lf 14967062742) (lf 14967062742)) (lf 3342673)) (node (node (lf 47830433718291) (lf 1080958476085723180) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115557105825) (lf 119855223881804) (lf 106115557105825) (lf 106115557105825)) (node (lf 1648386740367253582) (lf 738667311682322444) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 98961684070411)) (node (node (lf 6375612447) (lf 1116991671688069172) (lf 6375612447) (lf 6375612447)) (node (lf 57729259986953) (lf 1026940568922259546) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105589) (lf 111061815083046) (lf 2105589) (lf 2105589)) (lf 774702704428941336)) (node (node (lf 127005875298467) (lf 8855401025763917086774) (lf 127005875298467) (lf 127005875298467)) (node (lf 1761367) (lf 16845537300) (lf 1761367) (lf 1761367)) (lf 3293467) (lf 1008889887871205400)))) (node (node (node (node (lf 1597573) (lf 810733699934355484) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458404) (lf 900825483691229248) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16711753881) (lf 1130491477735243802) (lf 16711753881) (lf 16711753881)) (lf 3391789)) (node (node (lf 3288473613) (lf 9150593952646429409308) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1117002666804412488) (lf 34638307581975) (lf 34638307581975)) (node (lf 1035953273856082082) (lf 16443621486) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391851)) (node (node (lf 1261021641035644936) (lf 8855446056262632734764) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161633475) (lf 131949851967564) (lf 14161633475) (lf 14161633475)) (node (lf 811059) (lf 111060607123476) (lf 811059) (lf 811059)) (lf 7114162187)) (node (node (lf 123158188531864) (lf 8855446060660679245876) (lf 123158188531864) (lf 123158188531864)) (node (lf 44535388921925) (lf 126459138883684) (lf 44535388921925) (lf 44535388921925)) (node (lf 3187075) (lf 130854635290686) (lf 3187075) (lf 3187075)) (lf 819738703521300504))) (node (node (node (lf 9463472261) (lf 819740901202378780) (lf 9463472261) (lf 9463472261)) (node (lf 1564849) (lf 1116998268757835840) (lf 1564849) (lf 1564849)) (node (lf 1126021967331803290) (lf 16845635616) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3440955)) (node (node (lf 14161191059) (lf 8043591158634331406380) (lf 14161191059) (lf 14161191059)) (node (lf 172627486654490) (lf 126457259999304) (lf 172627486654490) (lf 172627486654490)) (node (lf 135805726941351) (lf 138003608223824) (lf 135805726941351) (lf 135805726941351)) (lf 3449251)) (node (node (lf 6107127827) (lf 8412535051706494795828) (lf 6107127827) (lf 6107127827)) (node (lf 125907571876035) (lf 126458870366292) (lf 125907571876035) (lf 125907571876035)) (node (lf 2040053) (lf 7453367393773962166294) (lf 2040053) (lf 2040053)) (lf 126458199195655)) (node (node (lf 55528357404677) (lf 9150449851752004452406) (lf 55528357404677) (lf 55528357404677)) (node (lf 6375989319) (lf 131949851967594) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 8781532989073698357310) (lf 3227913) (lf 3227913)) (lf 963853888912982040))) (node (node (node (lf 9739988966106397196292) (lf 8412616103305648078876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369155863667154960) (lf 8855419045659984740416) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53332690034719) (lf 137999850209318) (lf 53332690034719) (lf 53332690034719)) (lf 3227975)) (node (node (lf 86321931657349) (lf 8855301941074556616748) (lf 86321931657349) (lf 86321931657349)) (node (lf 8523341855) (lf 1026938369496236108) (lf 8523341855) (lf 8523341855)) (node (lf 1630363545429098538) (lf 9127657480) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 810733698323546119)) (node (node (lf 88521223397517) (lf 1035937877538177076) (lf 88521223397517) (lf 88521223397517)) (node (lf 127008023044291) (lf 8456585300) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117028512710705334) (lf 765702103586127908) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 702645109854011416)) (node (node (lf 125905692565637) (lf 1080963973643862070) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839151171) (lf 1130494775330652172) (lf 5839151171) (lf 5839151171)) (lf 3195157) (lf 83571340115992))) (node (node (node (lf 81000833945388945089052676) (lf 1008892084881096732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 963880277192048712) (lf 12148170915) (lf 12148170915)) (node (lf 53332689952801) (lf 1130514568956166192) (lf 53332689952801) (lf 53332689952801)) (lf 3490133)) (node (node (lf 84022336846697872777953286) (lf 1008900880974118956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1153027620231151776) (lf 1080987063388209228) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129856913489) (lf 104463000387596) (lf 62129856913489) (lf 62129856913489)) (lf 100060658843659)) (node (node (lf 4228112407) (lf 1008905279020630068) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874249) (lf 1080990369036763226) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941693) (lf 130853024677926) (lf 1941693) (lf 1941693)) (lf 7379508360984463310872)) (node (node (lf 11879620745) (lf 1035947773277192246) (lf 11879620745) (lf 11879620745)) (node (lf 12618104419007622332438) (lf 1130525562193559572) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244321) (lf 1026904286380720152)))) (node (node (node (node (lf 106663500726404) (lf 8412526031313100505116) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119232770189) (lf 8265042170506912530496) (lf 95119232770189) (lf 95119232770189)) (node (lf 136353804779672) (lf 1130500273828397082) (lf 136353804779672) (lf 136353804779672)) (lf 3309873)) (node (node (lf 5435957257) (lf 1026906485403975708) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 963880279876485192) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603338648727339076) (lf 138001460625470) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3285391)) (node (node (lf 10268893333) (lf 8855464070661142249516) (lf 10268893333) (lf 10268893333)) (node (lf 55530236715075) (lf 126458199195732) (lf 55530236715075) (lf 55530236715075)) (node (lf 2007267) (lf 8191048005539336503318) (lf 2007267) (lf 2007267)) (lf 136347495530507)) (node (node (lf 3422855203) (lf 1080990366486626356) (lf 3422855203) (lf 3422855203)) (node (lf 42336231399437) (lf 1080989262411546724) (lf 42336231399437) (lf 42336231399437)) (node (lf 3252619) (lf 13288210502) (lf 3252619) (lf 3252619)) (lf 8043645190834743672856))) (node (node (node (lf 10000375941) (lf 8043645193033766928412) (lf 10000375941) (lf 10000375941)) (node (lf 1958059) (lf 1008911876090396736) (lf 1958059) (lf 1958059)) (node (lf 745549) (lf 1130496975964553252) (lf 745549) (lf 745549)) (lf 3375425)) (node (node (lf 14161240211) (lf 810742499382820908) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 9150666034429723279432) (lf 12953559197) (lf 12953559197)) (node (lf 1071983720075411622) (lf 7010393326728413020168) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3187075)) (node (node (lf 14631010459) (lf 864790089602433076) (lf 14631010459) (lf 14631010459)) (node (lf 1026930679425286276) (lf 123153758814292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523817079) (lf 93468823470106) (lf 8523817079) (lf 8523817079)) (lf 1026943867054456843)) (node (node (lf 11611185315) (lf 8412616117599299239990) (lf 11611185315) (lf 11611185315)) (node (lf 62127843434569) (lf 1130496974085505032) (lf 62127843434569) (lf 62127843434569)) (node (lf 3178765) (lf 999903577860980798) (lf 3178765) (lf 3178765)) (lf 126454038364184))) (node (node (node (lf 9740205143287027277830) (lf 900805695837372444) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1974449) (lf 1035953271506501696) (lf 1974449) (lf 1974449)) (node (lf 105784551419033653416149022) (lf 1130507971483648042) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443)) (node (node (lf 6641530511650192507012) (lf 1035937877001306156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1581121) (lf 1117010363385823308) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 7305793433487435923464) (lf 16175177901) (lf 16175177901)) (lf 85767544340491)) (node (node (lf 720662262378037388) (lf 98961684267060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126458200129735) (lf 981902374967394390) (lf 126458200129735) (lf 126458200129735)) (node (lf 25233924214) (lf 7231979450987862016036) (lf 25233924214) (lf 25233924214)) (lf 1035913686402957336)) (node (node (lf 1324087979878400006) (lf 981884780365381686) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 14430134467) (lf 1130507969470382092) (lf 14430134467) (lf 14430134467)) (lf 3227927) (lf 1035945572240637976))) (node (node (node (lf 94568470126724) (lf 1080949679992766492) (lf 94568470126724) (lf 94568470126724)) (node (lf 819754100241744018) (lf 126457259589704) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 17248821409) (lf 1130534360165761072) (lf 17248821409) (lf 17248821409)) (lf 3211615)) (node (node (lf 118209782161559) (lf 1080958476085788716) (lf 118209782161559) (lf 118209782161559)) (node (lf 1597507) (lf 125351439925324) (lf 1597507) (lf 1597507)) (node (lf 1657386792662138960) (lf 9396092940) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1080963973643681799)) (node (node (lf 35736342749209) (lf 1080962874132299828) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490495625) (lf 1080983765792981082) (lf 13490495625) (lf 13490495625)) (node (lf 1720444884563640382) (lf 7231979454286396899370) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 8412526029114077249560)) (node (node (lf 11141415048) (lf 8412724203990356328502) (lf 11141415048) (lf 11141415048)) (node (lf 14430036119) (lf 1130493676490096662) (lf 14430036119) (lf 14430036119)) (lf 3227941) (lf 1116976278525526040))))) (node (node (node (node (node (lf 286727) (lf 6715389547731715719196) (lf 286727) (lf 286727)) (node (lf 10994736873683535806474) (lf 1026920779055136822) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15101255833) (lf 1130507970141470742) (lf 15101255833) (lf 15101255833)) (lf 3260711)) (node (node (lf 139271) (lf 8265123215508996046876) (lf 139271) (lf 139271)) (node (lf 99517816152213) (lf 963880277192114248) (lf 99517816152213) (lf 99517816152213)) (node (lf 7181459523) (lf 16443326538) (lf 7181459523) (lf 7181459523)) (lf 3391845)) (node (node (lf 117659959230615) (lf 8265123224305089069100) (lf 117659959230615) (lf 117659959230615)) (node (lf 13356277955) (lf 131956831289420) (lf 13356277955) (lf 13356277955)) (node (lf 1153054011731837104) (lf 84672327663636) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 109956263641099)) (node (node (lf 87046201075363972919787536) (lf 8265123228703135580212) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 1026943868799320160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17249018081) (lf 11812012080) (lf 17249018081) (lf 17249018081)) (lf 7084369463003828371480))) (node (node (node (lf 4630585349) (lf 7379517370382741323804) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 963875879145537600) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586587) (lf 1130514567479771162) (lf 6107586587) (lf 6107586587)) (lf 3522869)) (node (node (lf 1543675923) (lf 85770363551772) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 8855446071655795523656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1099008066820260036) (lf 1130514570432561222) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359091)) (node (node (lf 10805780629) (lf 1080958476085968940) (lf 10805780629) (lf 10805780629)) (node (lf 55531042086981) (lf 1026940568519524436) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056419) (lf 107762206408726) (lf 2056419) (lf 2056419)) (lf 125351037141003)) (node (node (lf 12013887651) (lf 864791189114060854) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 131956831289450) (lf 5436465227) (lf 5436465227)) (node (lf 3449251) (lf 852048) (lf 3449251) (lf 3449251)) (lf 864774699795087384))) (node (node (node (lf 13221798021) (lf 8855301932278463594524) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1116998268757901376) (lf 1450033) (lf 1450033)) (node (lf 696397) (lf 16443031590) (lf 696397) (lf 696397)) (lf 3547567)) (node (node (lf 46731190542357) (lf 819749697295401004) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 123151745450060) (lf 1564735) (lf 1564735)) (node (lf 62129454227529) (lf 87970057289736) (lf 62129454227529) (lf 62129454227529)) (lf 3408255)) (node (node (lf 18143888236557) (lf 8412580087702768582708) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 125352782102612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986667575) (lf 91270202834976) (lf 7986667575) (lf 7986667575)) (lf 15436070923)) (node (node (lf 12148121765) (lf 100061195894838) (lf 12148121765) (lf 12148121765)) (node (lf 62127843385361) (lf 1130514566271811592) (lf 62127843385361) (lf 62127843385361)) (lf 3326221) (lf 963853888913047576))) (node (node (node (lf 106507) (lf 126454306799644) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1080990367291932736) (lf 1466419) (lf 1466419)) (node (lf 123160269373654) (lf 1130525563669954602) (lf 123160269373654) (lf 123160269373654)) (lf 3178833)) (node (node (lf 810733705035423876) (lf 1008900880974053420) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 175926222913568) (lf 119853881704524) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129856929871) (lf 7231799293808627335180) (lf 62129856929871) (lf 62129856929871)) (lf 94566456066055)) (node (node (lf 2214846491) (lf 126455917412404) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 1080981566769725526) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105595) (lf 104464745218086) (lf 2105595) (lf 2105595)) (lf 6641602569237720039448)) (node (node (lf 1499303) (lf 1080963973643927606) (lf 1499303) (lf 1499303)) (node (lf 5704933397) (lf 1130494775867523092) (lf 5704933397) (lf 5704933397)) (lf 3162395) (lf 981868290106933272)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855211860285916020764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 100064014712886) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950537) (lf 137998776270870) (lf 16711950537) (lf 16711950537)) (lf 3244331)) (node (node (lf 9961593097067841011718) (lf 1035951070067294236) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9002857884217955877012) (lf 126457259655240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15369789603) (lf 16846143582) (lf 15369789603) (lf 15369789603)) (lf 3228009)) (node (node (lf 13745439023113) (lf 981879285223211052) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 136347495776332) (lf 13624729795) (lf 13624729795)) (node (lf 140753663525040) (lf 104463537258516) (lf 140753663525040) (lf 140753663525040)) (lf 125351037075463)) (node (node (lf 123708011454617) (lf 981883683269722164) (lf 123708011454617) (lf 123708011454617)) (node (lf 1786059) (lf 1080987063388291168) (lf 1786059) (lf 1786059)) (node (lf 17248821441) (lf 12751339582) (lf 17248821441) (lf 17248821441)) (lf 7896026202248525037592))) (node (node (node (lf 2483200005) (lf 8264961085922410414108) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 126456722718784) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245001371) (lf 1130534358689366042) (lf 122610245001371) (lf 122610245001371)) (lf 3522871)) (node (node (lf 10134659219) (lf 7379508371979579588652) (lf 10134659219) (lf 10134659219)) (node (lf 4228210715) (lf 126457259835464) (lf 4228210715) (lf 4228210715)) (node (lf 1099008066820014244) (lf 138002265931850) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375481)) (node (node (lf 1269787) (lf 819754093328646196) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1117012562409111636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859763) (lf 130851950936086) (lf 1859763) (lf 1859763)) (lf 131948912214027)) (node (node (lf 55528357404707) (lf 1035933479625818166) (lf 55528357404707) (lf 55528357404707)) (node (lf 5302214727) (lf 131956831404144) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 7305793463174249873470) (lf 3383707) (lf 3383707)) (lf 8855337958876459368472))) (node (node (node (lf 319495) (lf 900805693018800156) (lf 319495) (lf 319495)) (node (lf 62126769446929) (lf 963875881829974080) (lf 62126769446929) (lf 62126769446929)) (node (lf 1826911) (lf 1130514568285077542) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 83418980732527781374738436) (lf 864785692092792876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356211743) (lf 131948912214092) (lf 35738356211743) (lf 35738356211743)) (node (lf 1621361844068098120) (lf 108860778528776) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539327)) (node (node (lf 18143888187405) (lf 900818887158333492) (lf 18143888187405) (lf 18143888187405)) (node (lf 118210990497987) (lf 15436070996) (lf 118210990497987) (lf 118210990497987)) (node (lf 16577781975) (lf 130852622024736) (lf 16577781975) (lf 16577781975)) (lf 6641530511643681980440)) (node (node (lf 15369412773) (lf 1026920777310109750) (lf 15369412773) (lf 15369412773)) (node (lf 1728595) (lf 1130484879725854732) (lf 1728595) (lf 1728595)) (lf 3260687) (lf 83569997938712))) (node (node (node (lf 1155085) (lf 85770363306012) (lf 1155085) (lf 1155085)) (node (lf 450611) (lf 1080969472141819968) (lf 450611) (lf 450611)) (node (lf 1843297) (lf 16845766704) (lf 1843297) (lf 1843297)) (lf 3277139)) (node (node (lf 47830836387863) (lf 1116987273641558060) (lf 47830836387863) (lf 47830836387863)) (node (lf 141300197630113) (lf 1026943867054456908) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175194343) (lf 91268860657676) (lf 16175194343) (lf 16175194343)) (lf 1026919677798285319)) (node (node (lf 2080595991) (lf 98964502839348) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874309) (lf 8855464095949909688410) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105581) (lf 11140726822) (lf 2105581) (lf 2105581)) (lf 774702705905336344)) (node (node (lf 11879637157) (lf 9150548930943806783542) (lf 11879637157) (lf 11879637157)) (node (lf 52232641372183) (lf 1130507970007253012) (lf 52232641372183) (lf 52232641372183)) (lf 3326235) (lf 1035953268822147096)))) (node (node (node (node (lf 1335443) (lf 810733700471226396) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458380) (lf 900825484228100160) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 136354475983048) (lf 1130493676758532122) (lf 136354475983048) (lf 136354475983048)) (lf 3178801)) (node (node (lf 5435957261) (lf 1008892086894460956) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 109959619182664) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 16846274670) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 1261025489527668744) (lf 1008900882987483180) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15235375299) (lf 136347898544204) (lf 15235375299) (lf 15235375299)) (node (lf 679987) (lf 9932767252) (lf 679987) (lf 679987)) (lf 131948912148487)) (node (node (lf 1335331) (lf 1008905281033994292) (lf 1335331) (lf 1335331)) (node (lf 5436448843) (lf 1080990369707851876) (lf 5436448843) (lf 5436448843)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139)) (lf 864774696439644184))) (node (node (node (lf 10000343173) (lf 8855256896282189807644) (lf 10000343173) (lf 10000343173)) (node (lf 1958065) (lf 105561572606016) (lf 1958065) (lf 1958065)) (node (lf 1126020317460381850) (lf 1130507970812559392) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3473723)) (node (node (lf 10403111059) (lf 8412526040109193527340) (lf 10403111059) (lf 10403111059)) (node (lf 172626681348122) (lf 1080973869248757832) (lf 172626681348122) (lf 172626681348122)) (node (lf 135805189808295) (lf 16845176912) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 85232590831888008332066826) (lf 8855256909476329340980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571875973) (lf 123152416637012) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007269) (lf 882787995705966614) (lf 2007269) (lf 2007269)) (lf 126458199195659)) (node (node (lf 55528894275589) (lf 864791192469504054) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731143) (lf 1130480481410842632) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 891817185193279550) (lf 3260681) (lf 3260681)) (lf 981868287690899480))) (node (node (node (lf 79791760533807327459983364) (lf 1035937875927564316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450157) (lf 981890280339488832) (lf 1450157) (lf 1450157)) (node (lf 69825498701911) (lf 1130534359494672422) (lf 69825498701911) (lf 69825498701911)) (lf 3260743)) (node (node (lf 99516339658901) (lf 864785694911365164) (lf 99516339658901) (lf 99516339658901)) (node (lf 69823216672799) (lf 126458199195724) (lf 69823216672799) (lf 69823216672799)) (node (lf 1630363545428901930) (lf 130851011411976) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 810733698323546123)) (node (node (lf 86322065875085) (lf 8855337974269622157364) (lf 86322065875085) (lf 86322065875085)) (node (lf 117661167575234) (lf 1117024657037197396) (lf 117661167575234) (lf 117661167575234)) (node (lf 2039929) (lf 792723701350400036) (lf 2039929) (lf 2039929)) (lf 702645110390882328)) (node (node (lf 125906229436549) (lf 1116992771199696950) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839151123) (lf 1130496974353940492) (lf 5839151123) (lf 5839151123)) (lf 3227925) (lf 8043744270026546003992))) (node (node (node (lf 81000834017446539126980612) (lf 1026906483659014172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 981894675969966152) (lf 12148170899) (lf 12148170899)) (node (lf 6510223393) (lf 134701986218032) (lf 6510223393) (lf 6510223393)) (lf 3359063)) (node (node (lf 84023517438318590189256710) (lf 1026915279752036396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9445602264933595480224) (lf 1117015860944044108) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856913457) (lf 107761535320076) (lf 62129856913457) (lf 62129856913457)) (lf 100061195714571)) (node (node (lf 6375596055) (lf 1026919677798547508) (lf 6375596055) (lf 6375596055)) (node (lf 13490512069) (lf 126458467958874) (lf 13490512069) (lf 13490512069)) (node (lf 1153058959936815292) (lf 792726999885283370) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 810731500911099928)) (node (node (lf 96768164659336) (lf 981884781439172662) (lf 96768164659336) (lf 96768164659336)) (node (lf 14967038151) (lf 1130534358286712852) (lf 14967038151) (lf 14967038151)) (lf 3277089) (lf 1080990364607578136)))) (node (node (node (node (lf 1089541) (lf 1035926880811122716) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 8412616123096857378880) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354475868312) (lf 16845586458) (lf 136354475868312) (lf 136354475868312)) (lf 3375413)) (node (node (lf 3288604689) (lf 126454307045404) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 8412697192288196706376) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603338648727339044) (lf 1130525565012131902) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3309935)) (node (node (lf 88520954929289) (lf 1026915281496997932) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042021443) (lf 117654858416212) (lf 55531042021443) (lf 55531042021443)) (node (lf 2056439) (lf 87970996813846) (lf 2056439) (lf 2056439)) (lf 117653516222471)) (node (node (lf 2886000675) (lf 126455917822004) (lf 2886000675) (lf 2886000675)) (node (lf 5436448837) (lf 1117018059967381604) (lf 5436448837) (lf 5436448837)) (node (lf 3260675) (lf 13288407110) (lf 3260675) (lf 3260675)) (lf 8265006119719660945432))) (node (node (node (lf 11074117765) (lf 8265006121918684200988) (lf 11074117765) (lf 11074117765)) (node (lf 1564839) (lf 1026926274868314176) (lf 1564839) (lf 1564839)) (node (lf 745501) (lf 16443015204) (lf 745501) (lf 745501)) (lf 3408193)) (node (node (lf 1220629) (lf 7084369473998944649260) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 1080973870188331080) (lf 12685058221) (lf 12685058221)) (node (lf 1108012517094375590) (lf 81372987424776) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3219847)) (node (node (lf 119857237680274) (lf 864790090139303988) (lf 119857237680274) (lf 119857237680274)) (node (lf 1026930679425286276) (lf 126459138834516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121147479) (lf 104463939911706) (lf 8121147479) (lf 8121147479)) (lf 1080989262411497479)) (node (node (lf 12148056227) (lf 1035937877672394806) (lf 12148056227) (lf 12148056227)) (node (lf 53331750395977) (lf 1130500272620437512) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195149) (lf 891820485338775620) (lf 3195149) (lf 3195149)) (lf 83569997873176))) (node (node (node (lf 10268778629) (lf 85767544733724) (lf 10268778629) (lf 10268778629)) (node (lf 12953460909) (lf 1026926275271098432) (lf 12953460909) (lf 12953460909)) (node (lf 105785658228184424664121374) (lf 1130511270018580522) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195211)) (node (node (lf 702645114753925252) (lf 900814491930394668) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35738356162593) (lf 117656200593484) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 882780300735184904) (lf 15906676909) (lf 15906676909)) (lf 94563100622855)) (node (node (lf 846764701413228692) (lf 963869282075770932) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 126458200121538) (lf 8855446079352376918102) (lf 126458200121538) (lf 126458200121538)) (node (lf 25233924200) (lf 7305766427282834440228) (lf 25233924200) (lf 25233924200)) (lf 702645111867277336)) (node (node (lf 161630826807302) (lf 1008906378532257846) (lf 161630826807302) (lf 161630826807302)) (node (lf 14430134419) (lf 137998105182220) (lf 14430134419) (lf 14430134419)) (lf 3277079) (lf 8855401009271242670104))) (node (node (node (lf 10470137988) (lf 1116978477548601372) (lf 10470137988) (lf 10470137988)) (node (lf 1482805) (lf 109958276939848) (lf 1482805) (lf 1482805)) (node (lf 140752589668512) (lf 16845881406) (lf 140752589668512) (lf 140752589668512)) (lf 3277151)) (node (node (lf 118209782145171) (lf 1116987273641623596) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 1080989262411497548) (lf 4765294659) (lf 4765294659)) (node (lf 1657386792662138928) (lf 130851279847436) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 100064014286855)) (node (node (lf 35736342732825) (lf 1116991671688134708) (lf 35736342732825) (lf 35736342732825)) (node (lf 110514207752328) (lf 1035953273653985376) (lf 110514207752328) (lf 110514207752328)) (node (lf 1720444884563509310) (lf 855777394668585002) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1035926880542687256)) (node (node (lf 11812520072) (lf 1008906379203444790) (lf 11812520072) (lf 11812520072)) (node (lf 122609976533143) (lf 1130494776001740822) (lf 122609976533143) (lf 122609976533143)) (lf 3260709) (lf 9150666008041444212760))))))
set_option maxRecDepth 524288 in
private def p26351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5cc038808f1c6e173416e859d05b6181414981e080e33a3c633842b02e601b40278071011e16660518c6480e3082c036804f0b9617342cc859d0bd2197c30281df0012003409b8387028601c40418bd6849b021c7478e3d192e31bc11f824d0c0213447318c190d36314a731c06b009e067c61c8207196b180c39cc6bf0c191a6e64b823f18de021c126860109a21594293851f085612ec5b9460180d63a3c2b28dfd1c7a309c6278cb102e6067c1dc86011cc509360358e8f0aca37f471e869b09f213dc1268739184e313c658817318ab013c61c83b91c7d1d2673b86048e7315942688cb50e92013c74c87388e930ecc65a806b0e9216743028c3918a93a560c682fa8e931734047817318511a6e7478e3d1d2a0ecc26884eb0d361674302874918a63a6e0278c388e9315a42b385070aca1d245bc8c391d3310ac60c4e9580d63a3c2b28dfd1c7a309c6278cb1009e30e41dc81730c0a16742e6808f0c03028c65740879c7a325c637823f0ad2159c293851f0986021c3008e950a163a6274ac56509f209341028b7300d63a546288ca9185230e41db8e9b0c093a661028ba68c03021c11f8e950a3e149c2618e3d192e31bc2b485671d46306461c86010b2a185c2858c29014613e474c4ea38ad2021c11f851f0a4e130c64b8c6f0ace142c7518ea71d493aa62728b769d4f15941c74ea580d615946578ea1189e028c27c819f1cc604cc5ba4ea38aca13442148b72996f172435e85bc810f021c11d8bbd18c232dc1b58c64810f08ec0434e9d89ca228a736c56b1946019408f811b02bd328e2b58bdf806a00dc0b14087992e3184043823f0a3e149c2618c6f0ad2159c2858c6509f22ac41b18c5f02463a22043ce9d1c7a021c1b0823f192e31bc65180a3012a2f7a043c361047e38f46378c97010e32dc7368ca29d430ecc1db8ca69d3716740998e72996f08fc11d8e950a3e149c2618e3d192e32dc6374e738b9a023a65bc5690ace142c73685651cde306c6308c65177a0edc27c8b7502661d1604785c90b9a16542ce85b10caa39cc02c408786c208fc74a851f0a4e130c71e8c9718de15a42b38565010e3a6c2858cb70e8a2e9c5ba8baf09d20df411d8c1b18c2317c09982ff011e0d242e68e9f8d5a195274ec23b18b53a6e1b08ca29d2f18243408658994701ac74a851f0a4e130c2b485670a16328c74b8c390c0218142ca859d0c2e173474c84f9195230a465a83b702e6023a74ccba7040a094a74bc06b18a2306462983ad09f205cc5d3808f040a174430e82529d2b013c0288c4c994701ac2b28ca3075a13e45d38b75040a094c30b85950b9218040478c3902663062651c56518a232a461c83b71945021e11f808718dd328e30485a30cb20d2c045c3ed08d9021e0518035010e08ec6324087810e022c6248c39833e077a045c0a3013e022c04386090b461964642836106920bfc61c8de519453a4e10580809d2315ac2b3852b0a3e0a9c17d82da9d1f15947454c339cc230ca746c18d08d13a2e1ff846c9d1300ec0324e8788f611a265bc4f909ee32da003c06b041e02540034e859bfa32aa741cc251bfa309a740c055000203d273fc07304a216fc73ec6bf0c3139ee35685dc9cf3177473bc6ad0b9939d66f580f48c3b168c30e4e73800a0d22003c56504a238dc30b8007009a01442ca8c011816182c6fe82071ce313446064e6f80d201ac60d4e6d8146026c5e54e6b9882083462d4e698d7a176a728c04d1ca1399e02a8e33811e38cc2d84e658d3a17aa6facdf504a1398e027808f1c6e173416e859d05b6181414981dc9cc3055472a4e5f8d7a180272ec6bf0bd1396e35e86509cb31afc2e54e578be2061272ac5650279394e2ca85b100a93946056808f0b92172c2e685950b3216742f885e90bba061409b845101ed393e05781009c9b177c34e86069c9703d402a85db0d7a16c2724c5f31c8f1afc2ea4e458d8a1a9a721c5e1033e07742d186089c83063423f46958d821a5271fc609011e168c2e84e3d8aca38e271dc19f03b938e605b81409c6f094471ac08f0c2e38ce35e85c89c6315941da83b10d4732b46fe8cb28b5316a43514e2f889e11fa6e7cdcf0ab138b60e78dfa9ba715940a0462f8a7a374a2d6c5ad0c5d38467088630834b068c0d285328b5716ac35c4e2b9c2e16be2d786c29c5303f41534e278a7a15fa704ce090c6138961358e238aba38861418e1f8d62188636086209c3b14e470e45a78d66169c32082e08b5f16bc357855c9c3b09cc1454e1b8a6a16142b14e198a7a157231ec5af0c79385e2a2857e9c2b0b8c14c863d0c531b143144e138d863846362861e9c1f09a41414e0d81e20a62705c911088623a2355c6ab0a3117962d585e49c131b1435746778d8a19da311c6b50c45381e127818105cd381600786490d7a164a701c54505a20a5a700c01100320cea6ffc3f708c937f618783929bf714e415c828881bb046405780dc9bf32bec6fbcb07098a2c226fac6011be71af430b4df1857615da6f7c12500c937b632b8deb8d3a177a6f4c11f0321379e08f81929bcb04ac6f1c37d00c937861e48ddf8ca2377635e86669bb714e40e784ae9bb30af42bb4dd78ab6127c6eac6b10d0f1b043434dd38ab637462be8dcf8d5e373636286c29b9714fc2ae4dc98a8215726e3c24b0a05371613782c90561) (q (ReplayFast.packedGroup 6 0x166478a8ef90ba6001c64e4f13871e326a2e9c5991df2090c64e45999e2a1594647846908de3be4034804b07520dac7898241192e08fc63884f9079a19b431d85d30b313c4e1b583a90aca323c23683ed1df201a40258f1d192e04cc789808e9e3b0dac1d4804b048608f462e8c4b033e3c741a382fd060a3c5c64d4f1d8cb23c6e340860903bd3c6611c8c649e2b3be478a823519393c5e2b283929e2b012c647856508da0fb411b8c9706d63c4c1db80690b31377e1a58ddf07993c4e1db85cd0d5a19541a54ef38b9a1ab432a8ef29df33be404d809d18f23c46157823118c93c3e1b883c89e1b0fdc6534efb82e201a477d4f0386d632ba77fc04b000a016277cc2af0aca0e3c6478ca91df23c247504ef982e2323c034804b0aca023c2e686ad0caa3be411c8c631dfe3c1c6304eff84723c0a77cc06902e2323c2b28ef91e1610a46538e8f1dfe3032785c5651e0e313277cc06902e2012c04785cd0d5a181432a85c90d7a16c47858c4f03be0784006800305260a541a68055181a0fb477c4f0b80d2022e182804b011e173435686550aca022c1a64f098aca3c1e1fb846c9e0b012c71f4f039de63192780c3a719713bfe23680ad052a0fb42ca4eef846231aa654c2410aca11b477783f71dfa329c1d38ca89dfb0ebc1d48cae9ddf05c4034804b011e173435686551dde3bf42b2846d07da05c40348e8f047a310c77d8c009dfb08f46304eef8aca11b41f6804b1dde0c141a64efb815a0a542ca4c8f884a323a77cc10b020d3bde01080769de70e9c02583051de53bd60258ef386d60d225ecc09b01222f62778c09b076a1d12777c23d18c53bb665d83ef18253bae11c8c5a9dd3174c04746a38aca1a8a773c5651932327c6fe842b19353b2e74c842b18cd118676582af1802319c2bc83ef08c13b9604785c90d7a16c402c4ee3821e03da73ac9f71cea30ba1c5c4d107153b86342866a8e8b0db402587449d433a8465683af19653b7e2e4808e9da3067c71f4e838aca0ec41da8e829d0b3a146584e3f9c7e077a354c6c10d52146252bc2c91da126ae2b289ab05a6295a76ec3070675394e0258e529db71a1430d4ed987ee326276bc0991dab012c02e4e53804a01525eac04b1ca504fe010802317aa04fc5f34ed38096009c1b980568b3b15942ce4e4b88ea0f32004c04b1d021a0430481dd0012000c7254e81809616e42f08e809c630ee471847498e920782768c565059a27ea729ce530b913b3e638829518053b360b48565028202940cf8e6e9cb3003c0478e590b2d184e34086129d973b1c617421983420862764c3fb02053b1e1578c6a8c9b1ab4326465b8c76196a65bccb7011d377604783c91bba1722282c2370a09316662c82af18e13b1675f82e6843308641044ec38d0a17025e7c2cd05c118ce36086328c231a74308413d8ad6159409e8dd3016205940378e3d179e2f8c0898bfa9d8319b431d85c6810f08840434ebf8d6619023afc75f018a032c43d475f8f9e03343af46758d0216822d5c5ab0ce93af629e855a8d671ad435946cd8ba2023a341cc211c7a301a33cc6790d061b32339c6c10ce53aee08682829be709ac141460b8c1637cc128463d83d60a8a318c2e10c7a18c275cce1f050127de75689f69d6f150c22b857e93ef27dc63f4eb584d60a02758c209002e374a4ffc197041127de60f82c713ee0b4c1648a6d0aca2dec2b5856705ea04f40c68439172127de71e82c71d620b3471e856b0aca14ac28f8567054a27dc4d882f5027a063421c89fe9d670a0431386470d761572758c52b0a3e0a94507413f8aca04fa757c5650042008c5ee8bef027f02c40ab813e9d5b090c755c235000d2f9613782d305652f3e088810f17ca39845e746c38d8a1b0c7134ea584d60acc31886c50d5e156a73acc1b09a2309a2cec3b507621672737ce75009e181c0f14bd39cde2f4c5eb4e998aca318c6fe8c609d231ab43024e8d821e03d273ec09b012a2eda737c213041e30f2604c5f50d0b1ab42da45a3809e3a622cecc4f1bfa31322cac04d011e39e407c40718aca168a003c23f192e31bc03880070b3a165462745a387da0fbc2368c528b2b15946fe8c4d076e2ffc02686850a56147c1538e9105b60b7411d8e8d188601ac04785c918a2165427c861704a916760388c9718de08fc2b2804f1d2208ec73e8dfd0726005400c82fd0612374c2ce8c0b181230041db8c390c12168c32c834906c20d9c5dd8c85825601922cece6f0aca37f40278c5b190a307c0cf83b702de077c302859d0b9a3234751c0a3011d39f60038c889cef1b14318460d9c3e156a300c60d1cfa094a003c071180a08fc0388e910a3e14ac15382db000e05bc0bb8565183e39dc6474007847e01c4748823b0a3e14ac15382db05ba325c1d98c6f18b6001c5ed8e61183e325c11d8c5b09a23a8c1d9806d18de15a42b3850b191a028c27c860097a708345e94def806e37ba751c23f18913a6601180549d1b15940b781771832314c73bce8d1ca939161358e219c42156a71ac6bf0b7d1a6e71a82528d0b028c6284601809e15945bc86010266165404786170b9a09542ce82dd0c0a0b6c1498e3a8c0317242ccc133011d093628c8e450d09021e01f807c80e338f464b8c6f047e15940438dfd1d1e093411d8c4318ce306c63183b900da16640278e8f18ce) (ReplayFast.packedGroup 6 0x2c411885d30ca201ac04785cd0d5a19542ee8c5f16e60fbc73843bf813a0d147508001077e309a626c0011ce92f860008c2896eb0fbc5b245d38a3e149c1a284c30ba6319a5b9c04b18262fdc3518c5693ff05d46098c0d1357134460046a3852a3a322f4cc0d0bd22fc232fcc3b1cc22f82328c00108be012c6338c5318222fd42f4c19f052a043c73745d398d6310c6008579052a282a2e8c3ef1dc5166601184ed821e0152230ce5b0b61117e0ba8179182238f461543bf809601b476c438b8aca149c28f84c316e509561928b3080030004003c09d191900061df8001000e090c000405d8ad6159c02e852b0a3e0a8a02ec2f3032d000602e800118c1065e52b89aa80bb065c02e80010aca32e41d98cab1bfa32ba0cbc05d047a31740cb8e9907020ec46548c66832f3a9c77e405d877e0174003824300bb000402e8c611e3101760008c61000232741c5845f0b32065c62b8f0b00ba314a0cbc00108c201a402582550b32319404785c90d7a185c3a48e3f0526065c52b8209041609421c5c00108be0efc2cc851f0a4e0d1426185650ace15a42858cb907162dd2230c1711939117e22f800100d2012c6288c9d033e05c471f445f800208f46324255877e31ba02ec5790aca149c28f84bb16ed00062b2800107520eb41d385d30d46090c02e8dfd19360abc654405d87520e9c7538ca680030efc3288007077e159c2b486510a1601742cc856508be000411c865f04aa13b462642558ca2000411c859900ba0efc2b385690a16117c763865e8003117c1df85670ad21944285805d0b321594230800102e205bc62c89088003194422f83bf0ace15a4285805d0b3201a40258001192e312c32f84f90d3638fc10589fe80031944034804b011e172435e861708be0efc2b385690a1616642b2800109f22df4166825480031944034804b011e172435e85b10b3201741df85670ad2142c22f846118ae000402c836106e23294183835707da0ff477d8c12800301a4025808f0b961afc2f48599003e00040018021026e17445f081430416021232fc565192e326462e84f91bfa3bd22e8c0690096023c2e686ad0c0a166471b81dd0526295a276c56509f215e45be44618a4e147c65684c31e29117e1df865100ba15946388c7318fa37f463a8f0918f605c4034804b011e1744340869f0b9e1a7433f85cb0d7e197c2e486bd0b6216642bc845f09da0f141e184608ca3090c120805d0aca19440b8816f1212326462cce8b180d19460348c59189608f43288c5c98b30abc11e8eff06ea31a202ec3bf0b321594293851f0ace15a41a28ef90a16017411f8c9709863bbc1c5cea916e501761df8ef906d6012c2b2805d047231641c58909192e11b423484f907da11bc6ef438b9df2017411c859900d2012c2b2808f0b961afc32f8f11192e31741c58f129e233be402e823900d2012c04785c90d7a199c2cc83bf0ace15a42858c5906d60abc2b28c6b09f22df41e6857908de11a4633405d877e159c2b48ef90a160d142cc80690096149c28f84c300ba023c0b88c971e2a31c202ec3450a3e149c26185670ad2142c1b585650b92173435e86ad0b6219543028c5f07da11b4788805d1e2b13e4777405d87da012c62b8eed00b20174001810b03ba0a4c0834f11868a147c29384c30aca31c463e8f1518f53be612182410aca3be40b8890908da0fb478e4ef986d601a478882af1df2312a788c36b047a3bfe0348ef918853bd664d84d116f13bce63d83ef18053bbe2b28b749db33bcc04743bf84660efa630c2af19393136626846d055e0fdc6304c4d855e319a1c5c305071524260b88173193d0efe11a83be8e931d2404743bf877e313464e4259992e1594293851f068a130c5b98b7709ca08c45ba8c5d04b208144844cab8aca0e3c7504c4d877e3c42328c19f1e090efe6558c4d077e16642b2846d08d208dc1f6846f192e3b642b285270a3e0d141b58c5f098619445bb8b730d7a139433383cc9d0b1afc32f4c4d989a32ae1d483ad074e08dc3514c4d877e159423683f70aca11b41f6806902e2012c04785cd0d5a195462f8c4d1df60fec6054c5f80960dac1a544619dfe0e1a1dfc59900d2012c2b284610ba60efc64f8c4b193205cc6fe8c9b046e325c04785cb0d7e197c6558ef48ba715941d583a71d090efe2308599046e174c03481710096023c62f82af077d32ce1fe8102877f173c34e867f02e216641df8eee9957003471f4c5f99560abc2b285cb0d7e197c2cc80691dde32cc2bc8aa104623a641c38377072a317a77cc04b011e172435e85b100b2000c71f4ef587163aaa1dfc565196615e422f83bf15d932ce1188c669957172435e85b11dfd174e2b285270a3e32ac65684c31e2911862cc806900961594293851f068a0ea41b582370986118464f8c9702e63be2230c23706d60ea42cc8069025e012c2b2852b0a3e05c404785cd0b9e1ab434e86550cfe0d2c1f68cb30726006411885d308c132ce2e686ad0caa147c1a2852709860ea42cc8ef50aca0c146588cb31e2b15e45bb4ef9811e2ddc5b985c90b9a139435e86ad0cce19541e6845706953aae1188c5c9cf300641c84c798a56147c15181068ba70a8c08445999df2166404d809d193a08d463c45998ba63aac2cc4c8f811e39e407b45d3848616662cc8c8f0aca11b477c8ed88b33))) (q (ReplayFast.packedGroup 6 0x43c5b985a30b621af42ed85c900da0294025808f01ee0ec41f6846d193d001e2b2838f000d002627c83ca800f00044fb8007003e08e46268e3d13fe001c00f8239189a15940a080b1077e2dcc71e8009009601c46538c0d17e2318c011810f00d62f540478e311e0e32c2038c007003e08e46268565028202c41df8b731c7a012c0368071011e3a841d883b31e0e32ea038c00113ee08e4045804b0b921af42d8807109a216645f440718b921af42d8804b0b322fda00fc009000e0efc0008565003e38f4038817508be3c1c6054071877e001c004801f0aca05040588b731c7a2f6400383bf0012007c71e852b0a3e0aac03880f507663c0207aceb100da15940a080b1014a2dcc71e804b011e17242e686bd0d5a16c42ee80f5027a04fc5ff84ed17cd04f6036804b011e173435686050b921af42de820b000227dc71b8a571c7e07841c1800303320a5403b8bfd043a2f4207ac04b18062fac3518c4480e315940a080b1014a38f407a8650803f00046178c4d183a309c6128c1900da0ecc00f817508be3a3c5fc401f81360004025808f0b921af42d88617003e2fe414a8748803f026c000801f002e0824105825309f230a200fc001009601c47298055182e007c01381a1003a0c1c6114071821632ca004c007077e00044fb80090472313471e8b7313fe31342b28141016238f41a28ea1009601c409e8c63181a2fc40358023021e023c2e486bd0b623c0c02b413d8aca05040528e3d000227dc025806d0116023c2e686ad0bba11b423483ed08f604f407b4071989a15940a080b1014a38f41a28ea1000227dc025807100da023c2e686ad0bba022c16a84d11dda3b8c5fb42d580962fa42e88c66811726ac60940718096318c6068bf1196201ac08783ef191d002600383bf001238f45ba83bf000e00242b2852b0a3e38f41558b73068a3a84038846d08d211ec2018407027a1d1c781806d011501c600383bf001238f45b985650282029405883451d42012c294808f0b9a1ab42ee8071000e0efc0048e3d0a5215940a080a50a56147c1558b73068a3a8416a850b1d62082c2ca45298a52147c1a284010a4e130c0368c0d19620fbc39b4595809638dc16487488a1731d47678c031de601b42ca42d5801238f45b983451d42012c2e9806b1da100261a2851f0a4e130c75080010ace15a46178c1d184e00242858c2909f20b545d7400980da000460e809b0e8a30b2003c2410bd20efc3c48e3d16ea0efc2f487891c7a2dcc2b28141016208f4052804b0b3a11b41f6800918862ffc5f38c4f00d6043c07b85db0bbe1af434e85b10b9e001c04740098aca167423683ed077e17a43c48e3d16e60504058823d014a012c0048c3900d6067c3048f050d0216e42f08007181a0a5407c4007874e001a2cec3bf0bd21e2471e8b730aca0504058823d00962f5c621813f17fe2f9c629806b021e16747334bd7877e17a43c48e3d16e615940a080b1047a00245eb819f00d6012c7828c39076218246088bf50d020a540878e8080132fa40048c008f1300042b28c27184a30647838001047a306c0cf806d183a026c22f8c2b1d063c122f4c2410f1238f45ba83bf16e615940a080b1047a17a45eccc4f17af30345f88009852a043c0044b75800215940ba816b08be3a1c5fd4b738132026c6198bd88bd30c141d7806d0aca050405880a51c7a012c04785c90b96173435e86bf0d5a16c42cb85dd0c0a17a45b9807197fe2f9c0388ee296e715940a080b1014a38f4025819f001e008c5f182951c7517a62b28141016238f45f48c010bd2310a3c4c001184e09041df8001183a15ac2b2852b0a3e159c60c878908da11a41fd840308f62fe41558c2905ee305414a836b05be26923c4c00100da117c6158ef11859001e0038c51181e2fcc2f4c10f0b450efe00089f70aca08dc1df8c21192e050400c85e909a2197e1c98c9a8bd33aac1dfc233000215941df85e91bfa0e4c6128655803205022f4c3bf046e00044fb85650caa38f40a080a5016208c42f4846d0ca2197c2688f0c8cbf38f46318c0102ea03d2328c04b182631ac62b8175052a390c5b945e9846215940a080b1014a38f4000804b08be194407a8e990bd2313a07ac565028202c40528e3d000227dc025806d076613446218be91802043c14a80f50bbe1a742e7808f013202446188e6117ad1946000845f0aca050405880a51c7a012c6358cbb16e601ac71885df0d3a173c328808e8cab08c462643bf846e00040258565077e11b41f686550726006417e8dd3185e30641db834d0cb21a0430482310002012c61c8c1a8cab15941df846d07da11a411b800113ee14ac28f86551c7a0aac1188407080611ec09e865f0e8e0dac78184d118c91d1e3c482d30f61197e09e8e3d0096304c6358c5718760a547664655868a3a84000804b1832309c626830504320d3460b865903323c6a1dfc51f046e149c1a284c30002012c2b2845f077e0e4c00c82fd0612374c6118c2f18560d9c1db857906921d1c32a86ad0b9a001c04743bf8a3e08dc2938345098600044fb852b0a523a841df8be11c7a0aac20082310ba601ac32f84d1196230342bc8b748cbf15940a080a51c7a000422f8c131dda315c14a85950ca30264048865e877f08dc1a28ea10002117c4fb804b0aca14ac28f809d077e38f40a082ab014a) (q (ReplayFast.packedGroup 6 0x171617f8346800300046c242f9808e0cea16ac10300320d5a04ac18500ea38d42f94001800235e203cc13f001a0d22000cd411ada067c16a820f040e184c2e2809500d6013c0008167028e1b3403c8da10776180216acd4119f200046b682d505f2334230ccc0903090be617c803d0c310be617c8d1485ab000416a8d6c8cbb09ac15846519d6a3844158464f874201d231cc0451db9089e14086210c7e0b82112c227044a15da30cce931cc518462e88e5685ab067c01a8e9305a90e0e06981bf00390b5604f8618845b0fec083407d819e001c2ca4001800208b46b6809b033e368467c820f0042081c300860f0c261a142e280590782179a000cd4b045a35b416a810b013600040cf8c870c72356c01f807d070618440ca4383807e01ac16e8e930705192e34280588c2311f4308857685ab0e1468a82d50b62397c74d4639841a398a12cc303093908b611682590c7118ee17f83488c73025467c425999a200d47498e631ad908b66b6863b04b218e2114c22d0aea08a2300c601040d18ee31d8cd08c8f199c1e4407d807e08940ad807c8c7703e431d4645802e02e414581d88c7735b431cc19f0c33081c39c861904a6368c27d8da08c5b1a1476a46278d0a015219fc307067d185e186830b0a65185601f8611844e0202305c5d50c1d181604a802b042618121c2c03d07090aa6081855305450a861508525055107860f08e970691077e0ef8d8c80bb013c02e460982e63942302c0671cfd17f60278e3e8bef150475245eb813a3c3a2f4c3ab1c95179e0338ef680b3012c02c40558096015202dc04b00b5015e025805680ef019c03b420780d6081a09bc069026d0d260288348871301b41c4434780a20d1a1a6c05106990d2e028834a83c7013c0f141e1809e078207bc04d01ed0e1e036838680eb019c03a407980ce01e22f0c6b50d55177e35a862c8bbb1ad434445db8d8219922ecc6c10c29164e35685928baf1ab434745d58d5a17f22e9c6ad0bad174635e8ede8ac71af42b145cf8d7a19722e6c6470c89172e32386388b93191c31345bf8d4a1a622dec6a50d151466362851887b318ec1ec45b98c761a4a2dac63b0cd9169631d864e8b471a0434f45a18d021a422ccc69d0b31167e34e867e8b3b1a742fb45798d7e15e22cdc6bf0c9514663538518889b19ec22643d98ce20f622ccc66f07b1003e2d2800e8b2f168400745958b3e003a2c9c59b001d15e62cb800e8ac7164c0074529809e38ea285c47b1bfd12a629b84a8851b14e4146428f8a720a3a219c565086510d62b28434886f159421b44318aca10c2253c537094d12be29b84ae895714dc25544ad8a6e12b2145c53905150a4629c8290851314e414444f98a6a158a276c30f06ad117e01d8de4877f00045e343b380022f121c5c00117990e160ac807e8707182c10342f9813e059c0548113028a008c2d185b30b6a1afc35685d50bea033c220818485e3046472742df807a01fa16ac09b0b450aae15d822a84b3083c67c41df855e35020eec03500fd065e23d8192827b18442f5408b85f215c417840738c76198a038c6bd0bcd007e00f8c8880bb38ec1028df4803f31fc02e801f1caa054c730806d025e14ac28f8e3d054a27dc2b381dd0ad60bcc0398197070a0e0c0ef8239180a01340ba808b03e22f4c6208bed17b600bc04a807081170774637405d98fe007c0ee805d00da04bc295851f1c7a0a944fb85670ad60bcc0cb838503be08e40f8808b18de30d40ba804d013e0b7c7358e36811701b471e8bfb180604f416f808a83bf007c097852b0a3e38f415289f70ace07742b582f303bd087600786750c1104f671e8bfb18062ff40b5809f05be38dc105820d1d623002039c06d1caa054c0a18e611c7a00045df8bbb1cfa2edc5dc804d02ea00a410e80730b7e1afc2e5813d17950876000820b041e3ac45de408b84721c14120808a83bb00040ee81f31785077600f8e3d0a56147c1558c7f046204bc4fb8e3d04b608dc0ee41df83be065a0eecc89032e022c1c181dd052a310c2688c5683bf0e0c60281dd052a31220eec1dd134d007e60f8c7f055e3bac00f405d80022f0a00fcc1f18fe322400f842900b9077616689d8827f013c0ef408f8b9e023a09ec3a71d4504ce203840300c903e610580f5806a020200fc231003d01c665b8076803f007c11b8e7502e205bc4848c9b18ba325c6038e8f09a204cc1c5401f98fe08dc09e82371cea14ac28f801f055600042b28bbd18ba318c6218c0118d6013c056829500e20d1407a846d07da03e42ef869d0c0e07d461e819903b903d62b28c671d9615e44fd40718aca149c28f84c3085227d200fcc5b046e39d4038801f027e0ff407a413f98b608dc73a801f1d1e0d1409e8c9b1dce325c2688c9f186e15942b3847f193a11d45b4413d855e39d200fc071003e03d412d813c803f147c29384c300e215ac1578c9b1932325c12c84d10262227c651801f02c104f608f81951bd2100c73640f5823e31e2038c001055e2f1200fc2570101001e34e85d880033ab40008565000e30840a080190cbe000400389f7003e312c11c8c5d09a2090464b401f80da00040038683184215940a080b117de043c72a8143077e2dcc75785a30b661afc2df801f02d230dc64e8e6117ba0e6403a401f877e001c0008683184215940a080b117de) (ReplayFast.packedGroup 6 0x390e06680cb0ec9130626086b089b3120c26c8c4a9c7f0b1c6584e3d819a032c3a84bb78a6a2eda71dc58b08fd2ee63598e111d6913665dc84d88d871b0c2ae4e3189ca131468e4e2b89ca18ba654cca91b911b2e39b84e50b7e1b2c2be4e27839612ba42dc85b098a2162600c3251801385611e85089bff131c6254df5816203921bcc37903f537c62728c188c970274325402b80ce00aa5e6c54517990e0e0e683828c8b02bc3224095812602525f9c09d17e50fd629f83f48c9f025c3274d1b8b16143a305c0970c1517a605085e898d30e9c68d4c27816e31a25e5c2c11795306e1688e168bcf02442f344c380d215940368c271bfa01ac60d8239047a149c28f84c29bd3035c5eb4de5807e07626efc06900d61aca261c4c30d7937561fb86a29b9f091c17b4da38dd6111c3764d978a5e12fa430c43b10c10fd61e883f490c3112422388609b0b14fc2a18bb09b03360421d84470f6d36063e4843f0ead35e624f84831609356e26384cb1731351655a84e5155d35065a68327161110b626384c5156502f605e842c83c706640f14d37806e02bc08d80de9a6314cc30b8d1f8926007268ec53d1b9e15ea68dc301072a0e1a68ac03306de126c1974469885e11a2657c2c30b1632ba626c193189a0642684c433072516be2d7857a812b00a404a4d0582a20612675c17707de03da673c425026d189e12582e680ab05a404c80548c33189c2fa4095829e025202ac1110c320152668c4db1881330635b855e997719cc1f54cb982aa01fa65bc2051b8917f60cf85fc99631b0c75e4caf89ba15da656c60d1c1d32ae1f6841c99531ac43108e0e994f10bc3074ca5891612a2260c621050912f626085210979328e1b38d9a993f120c628cc510abd327629e857a993706642fe4c99859a389a64bc62105013086610855e8d2732346674003801a000c3494c8f89b6129a646c36b06e2365a644c69900e9321e2a68c2a98ff137c2bb422784d2089a63ecedb04a531ee0868cc098f331e408881131a0931e6684810f1a3d31d61708c738b9a1b3a638c621050531be24584be98d705bc0b88e1498d30ff4091810298cf066409f464b8792192c3354c65806a0192307c309072500ae015819b0422164c3078206885b10b40a04c6387ba318618b8532823304640814c5f885e37f2286c04506811426284856f0a191afe35f855e98bb0c5c1c64c5b98b610f421d8ace98b72cb42238ae898b304bc1c0843498af04bc1594c5398a6315c3ad80cb10ed315e06280cd0f95314e3be881d018e25da628c6b10d0e1272627c5530a6531362c78df098970c94622c48309392ef61ed8431177a1002621c3230992127232fc57502c2197c0af4c418916129a61ec4a9094e011c5b94bbb89062eec2694c3b866a0cdc00e4c3985a20b8a042c041010930de6648d6906ce35aa268cd631ada13446ba4c358a9230aa52bc483093e1a3652b868c9867071c1484c31878213f2617cc2f19d60e546734c2f87320e7469b4c2d8a9213e2615c58909f130a60c782fa984b0b4c5e84c2389b615da610c6b10c4237ca60fc0cb1c45307613480c505053066169862e982f1ac43108eb4982b120c24f4c138a8e3832608c5a909f918de2df8636981f15046074c0d981a0a62607c2990aba30362d686ba8f1314e43c441a987b610da0d3c1a7035214ca605c47b08d5302606c82908437086c0404c0780720192602c4c9098a2ac2361c6c30d5d300e2418dd6980313142518bff9baa156a5fec447162d2fee24184a097f310f45664aeb888e2baa5fbc4ff0b521ada5fac6bf1b912fce1d4836b0d220d2a5f8c021073201d25f7c04301c52fb673285c300e92fae31385c097d315e42d94be7809a323a5f1c4910aa214ca5f0c19b041a081a5eec3b706912f6e05b810897b30fdc1ae4bd784e60b041454bd588060cea5e9c2230101190623d84328c47188c3204bd1840a13946c04bcd85a638aa5e5c0d705152f1e0e38288978b153470d4bc387b610ca073c0b102750386073801101c12efe272857c977b0c3c1ac4bbb893a2ee62ee8696976f16142bb434389b6143a19cc339002a0d0a5bac04116e70c2419d4a578b920a0210bc06700d6085a4ffc1d3051d27de2a9840093eb0ae40e782909357162c2bb490984d20b4414c489f8a5a12a4253804706160cea3c4c2b90aed1d26139828c8e8f0ae414547458c6a188c6f94739889e10ca39bc4e509ad1ca60c682f48e27163413282fa8e0b1ac42ae46cd8b1a15da362c48f091a0072360c06d00d6135a35fcebf05c5085e12582168d7b1c4c22387288d6b073c14446b384d60ada356c06d00d61a92355c25f05e51a9e359855c8d4b120c26c46a3860e0ddc1ab469f808201fa34ec69f02de1a7234fc69f1a3605dc6a2469f82ea05c40bc8d1c8d3b05cc0b88d308d3338d4329469386921a4623080588d1f0d2423080568d1702dc09d468987b6118c218468387f60422340c0b102a604ea1ffc30707fe0d5a33fc097005a0e8403b467b8082020233ac2e903290c4618983110a6519c616082888cdf0104177c61706750bb617782ed0aed19b61fe81048ccf148427c466584e60a22331c37b00c900060008d788cbf00f4040460b80420dc41d0805703bf3b0c03a4001800208d40ef4601807e088611080808be7066c103860b0371)))) (q (q (ReplayFast.packedGroup 6 0xac23ebc7d70fc611643ec47e18fce11443f04fd385a626a27e8c54d1f9d02ce05980b50a6527be29e89ee9f9f09ec1514e119d6a0b347084fcd85a636427e5cc171d793f261f184329f8f1394168862e9f8b1a1c6224fc38a9e12ea621c48318853f0629e853f16cd3efe29e854114213ef65ed815e9f77138474049a1860e0d6a4acc9a1098e25627dcc48309a53ede0ff8c0703f13ed67aa85589f67163c27087889b9f38ac79e82c71b9d272e21d8447139538be0bd8e2e956f06cc55b4fb183663986730851519810a1629f82849f5f154425d4b2d965a10f45674f1985a20b824bdc3dd18c60c624b4c969088e25ea787cf091e1d3c463438dfe97f30b447884b13888e2c4a573cae708762fe2573cae7088e2caa785cf0b1e313eb67858b309e2313941258c7493df150c2a289ee9d7331cc2be4aeb95d610ec7884aeb95d62cba4efc44f1d7127364ef844713993eae2208443138d3db62a785331a3f124468f449389263db2776c1b3050919e633c83f29a63153c69846c38a7a1b0a660ccc1093d2fee0518e368d93163477646a79d6e1a9c364468d8d1a2fea7d4c1bf039a00727d3c55103d612441a884be9f4b06b46fd4fa38882110c5694e298aa638a27d0c3dd17c53e767ce8b329f3f11047c74ec19d820f22660c5bd19811c162a087049f3b111c5774e51811e167c22e4b8d9ca22e327cdc26901960a0a7ccc44116a923ce097815e887310e422088f28faf114c22b87d69f2f120c26a4f9584d23e4e0d98a569f23188c1414f8f88862b227c6c9e10f9603c458d4f8b83ea0dfa7c4c31106bd3e1e27085769f0b057c0b0803d01c537466e8855c9e6f3cdc59b4f83839e12aa79ec4e51e79075e06d81d7051d3e0627c854b08313dfe1be81fc9efb13945a74f7b9ec63de602081629eef13947384f75849613fa783c33709552cf67838b3c9677111c57a47b981961ee24bac441088625724b1c975088e258a57bcaf70882110c5684af79676111c57b4f7387b63cea7b8c44315993dbe272824b1e793a662458e989edb079425f4f6b891612aa74cc3531d313d962a88f649ed3136c6524f6789b612ba7b2c353097d3d8e04081629ec3139427e4f5f8026006c19d4ae1807607ea563cae1158d3d76539844315153d6e0e884ae93e710ec22089f29eb318a40ed8f5784d2150414b477b8ef610ec3bc4f558a7a15045054f5382060a827a8c48f038212b27a7c1e9097d3d2e221896a930f3d2c4c34f4d89ca34727a5c443087225827a4c19502c13d1e0e884aa9c93033c72481849e8b0c241c64f438a7a388a64ec4e5193939ae735838c9e8315bc27c4f3f8aa207ac24584ba98eb31d42be4c118d6e0f042658c109e7b2fdc75e4f3b86ae12fa483c907087a239a64bc1b3098a2ade29e8c9695572adc26284cb15552ade5ce84c9156d325e75e8dd70d62145464b4f398202100279bc44308722b9a448c891088a110c434489195e6112c4484f3585a23ada4c3c963087a261a57ccaf90872110c5764f3384d2388a57ccaf9087a2daa19ec04506793cc624781c109513cbe2a78532912b079424981aa90db3cbc436844311293cbe225844515ed3cb61688dc91d0e1abc2398dcd1c2d22364468443088a219241fcf2d1456112c41f4f2d8886111441c488d95de112c44648979e5a2be422588969e5b110c222886e9e572e1c794c44316053c9e793881b92c6112c40d4f278886111440a4f2592ca112c40e4e6b89b639aa791c9dd0872277a790c43d10bd2c964e3843d13b921d65928439087e21d2592cb25088a21ca2d3c5a70ab53c7e51d8f1d887a289278dcb29087a2b2a78ccb31087a2b4a593cb27087a2b22113c2d1044d3c565ff8c449e2310f45684ac79e2210f421c8ac69e272b2c2218b349e232b142218b249e1f25cc21e895c910f11244434f0d8876111c5714b69887611045b44887887611044434f0988763c22785c43b088e2bb2382c2690d521c12784c44712c12b8621d844708822b82783c44715f11e1606387849e0b112c4704f0392ba112c40b4f01888e21b277fc44710d13bf62d086589df709942844ef98892202277bc44711d13bd6223844910293bce223892e9de3111c4b24eef888e25ba417c441105d3bb613282f28a0b14142874eeb8aa20a9a773c0cb0ea53b8e0d98e8f9d1e372276fc2691d6529662208a58850b157435886870c422fec1f482849db3110440d4ed58992312a768c54d09f13b3e2258ac89d9b111c4324ecb848e1422763c1b31d8b09a41404c61862a3182761c1b305093ae60bd8e3a90c7218c758885f088621d2758c44508962b1a431c447088211244314eaf807e01fa755c87f08962b42754ca25089620ea752c26104553a8e123822a9d4309847494495862e125274cc54f09713a5e187838c9d27072c1154e8f84d23ae2746c4c709b11306260855c92af1314264895690b313142648858957313142638ab89d1718d4353c53d0d4d177634b85dd18892fd61648bf49d0f0b445fa4e83803200540714e818a6a161c2bb4e7f87ba007273ec24705cd39d6762855c9ce31514168857c9cdf07ac25e4e119c221972736c2cd1d7a382432e4e1f9be6387c75e4e6b862e0c242534e6789961562730ceb90abd395e26284fe9cab1a5435084fc9ca7152425c4e5189ca2e2a725c4e51695) (q (ReplayFast.packedGroup 6 0x4154473858b20ce091c173817b08fe113c47083d101960fcc1f883eb1c4603b417f803309360cbc1368e04a0cf41646a588ef119a142427188f120c70b346e84c7d813631f402c4ddb9a9623bc82b88e30ed603ec458853f1bb6130282cc0fb1162352c477906320ae238c82c88e909b612bc0d68c171b95416613280fb1162352c4778f350ed6415c47188eb1b961ac43109059118207ac83281f8a0b303ec4589059036e06c424c905711c603c407d88b104d2352c477853f0dc21b7c6e586af0c520a6c09f86030e0a0f541eb8578a0b303ec4588d4b1d1e23ba79acd4b11de03ec45880631e6a233413281ff040206b482c88ea9e6b415c4718d4b11de10444738dcb20ce23043578dcd1e6a23c2833c0fb1162415c4718d4b11de018c6e586b10c4223ac0f581fd20cb06b475a501389b6404a831cd4b11de16ae470831b20ae238c07d88b10b561dac220841111cd16ae1e880cb07d616ac6e5506187a21c1424c8e8ea0bf062415e8712a0bb413c7eb8e28a0af415c07d88b11a9623bc46c84cb11da132447488eb11e214f444fcf69035a334476f889f1181416e0d68e8ea0af100c82b505983d63a3c4604ddb819623826a5d0591a9503ee07d88ef1bb641662c3905791ce415622088e09bb703ec4778d4b89f2152447548e5839e239414485750ae2199c25448e58a4a14bc27c856f095103ee47580fb11d2131480b88ec90130b446e8466f84ca19ba35ac3d1072309bc35440fb81f6230429c81cf091612ac7b484a9063623b42b485750996236419b83351fb2238414780bf1b921ac433983eb079e0f44299854f11c503ee07d88ef0a9a13e42b886651c3a010c70d88ed04e61ad447484c711b223ac7d381eb1f52191415340fb91d609cc29c855103d60a8c15382c720a623a426284c911da236407d8fa70ed6376c0e68fa90c8a02dc05d856b05720b0429988cd101223c4826817f03221b0c1c888e50846352a829c1cf0916414614485750951413e2488355097d376e12e81f881f72f1447782731bb623a426488eb11b215440f58fa700c60a9c0fe80fb1f51376e26d81cf1e62376c254828d061a0114068801ca09b14b462e84369e3b14e478e467d88ba04dc72e867ca0970e5c280504989ca3c547dc839509f92fee1d5817917f5411e15c8664a08b0ae4821c1cf0cc9404e1329012a05b028c1d58e368b7b120c2de85bf205a127a72ace5509a5002605180089dcb012c7725041804602a40a280991a6304dc6988056a07f0ebc1828346a07340e431f503d84d63d0a62bc26f18ad40ee16386c2a07318cc81a50378aae106a7efc2691fbd40d613582b2a0670f441f84dc186ce3702818c26b0a312fa65f48058a05f09bc1648296a05b3e5c0d682030455087626e858d04c6141a0f1c199043a078a815c10d20551f8e16087e29d630ae438941d78582075a720c58f1c81221e2248eb090eb221c43a4e2789be389a0e2c4df03890466057811898d7059c635460980d21822815c1691fed40a61b8802700ad409e7ec8bcaa04b00dc0324bc7857e2f1a811c4a71e6230ea4e9c9e5088e274a810c0450675407e1358fdf818a388a41ac8350896274a7c8cf911fe53d1e13d827909163e9c61d8f471fad129626d84a50582073c7ef501d8ae2143a80dc0ff054d406607d82a6a02f0974337c4ef0a11129626d8537094a0b0c0e58261095e12a411785270a5e14843374f3b8aa207ac79d5015857a06343894c7b98f628ee514844714753d46102865c9dbb12bc254848d067529c629785210549129626d84a504ba3d447ad84a7091a29c2735c1e7054d29c668d8a709a6339742d94a7194e22b1a252c4db094a30f62c58504896b12d42994bef857a06340b244a589b6129412e850f0ae2404c33d901517de105c284824303ce1f9a5f7c19517dd227e26d8ca5091607ac24781d11db9129670084db113e14dc12e901305b640540e884a5038230f413e801f202e34c42358e6b158d405e26d825d202a129461e889f0a6e404c16d801f1c02070413e85330aaa2b1c1fc8e6aa02b14dc26d84a90a4e14bc29082ef00760802809c58d0a1d3d767ae8441088e29e2247c551097d071624781c509512fbe0b2816101622fba808c04501c529c61c6801c9427284c538500f891e40121eec3dd063136166c28b649e3b09cc5f14cc7888e260210ac205042932fe2318bc298f710ec78e4c7998f2331c63d8cbea01b0834170500b927e111c49e5009841a1972803c57102c9401626d84a89f4703540244b3d9f462cf2735c4db113e39ac2185003859a0aca800c441088628927b9c5231ee53f0e25e8fc309d93f2609c8fc8989f0f6c627464f805a193a7ffc1a104113ff605b81009ff70c2400e4ff98722123418484ac9fef029c07b4f179e2e007a7fac103054d24262a2890894270b245094ff3859a0b8a7f8c273189d0aa615482a0871b0f8c09c838d086d3fbe1c68430981b14f46068e189fdb15447eb8532936b0b344da4feb8046015a7f4c3071fb13f9e1028a6c8d071a0c0964fe5859a291a7f1c2a71fc302ec2994fdf895214bc1444fdd895214bc246848f051e3f6e069801c9fb309d413b801c9faf09e413d801c9ba314f46e845af8a7a16ba4dac2d313690f7e2a983df04f614ca7eaceb513011f9e07e82a08fc7035c14847d9859a) (ReplayFast.packedGroup 6 0x31467628e131ce1143e2c684dd04c6143a5bed0a91c592dee2458f0696d70ae482380431c392d7613980d905192a8610182b08d7f05fc35f414d9a7a0534686453b8586057a12ac53b0a7a2ddc2a089fb0a7e2d7412a890f86a639ba12ac53d121e2dc42888aa109920954628498f895215d4332490f8a7a15044fd8f3f16ed14ee29f85410a7a144c29d8b6b16ba27ec5bb90f7131e2df45bd8f111ed233440d6804703d62af40e0904f121e00747eb80ff05020a9430f82c71ea13c4629e898f16e214f429f8b5d1e2213242018aa09e2314f45bb854113f6144c7c9890f14ae06b484e4b7d8a7a2df45bb854113f607ac87d90fd16e214fc5ae8b7b0806157c5508b311e221ac287ec53d16ee15044fd81eb0a7e2d7429d848b18de413c87e8fd703a207f401d84aaa1fb14f429f8b5d0a8227ec29d83fd054d43ee29e8b770a7e2d7429d84c509962dc455090f986a631ba87bc53d16ee15044fd827321ee43e45be84c520a62dc287cc53d09de2dda87bc53d16ee43dc2778b7ca1ef14f429f8b5d080e43dc550853d0a7e100c5ae50f78a7a2ddc2a089fb09c6157c35b85a909fe091c1b081eb1f6d43d615f81c70cc943ce1028d7a9513111c5444ae5888e2b92679ccf3018e032c4104cf390fa03144be4cf199da21cc062897299db031c06588188427084c6798ced041a33c2878c56f0aea0bca877cd2b1a2e043c66950ed990e106a394c58f057a1ca24ffc2bf04ee034c4ff50eb89be12b2874c09f0d3504f68368be5040e04f409b50e785a609bc0788c0c8e732f94169812f0e721b0a7dec20520d93b2e70c82d10d7637442e684e31aef3b2c1704d579f7a04b26aac4830e0909b6134826d0d62372a602c52f0a420a8a55ec4df03963292366c3ab02f21742331c2bd0d9917be04f8e728b870af417b4073806e198a002c3ab012e0e6421581370bde399403985c3070e001403a4213842635dc1088d568427084c1078d5495530ae470e442d955230142168abca1cb11ec23250e3804e0dc402c4e9186d6016203cc3a906d20f343358e9f1d2201e231dc3a906c618ea870c12102050e4e2178392896f11bc1e444b59bd616dc02d44b3896612dc29944b1896212d286fc3ad1ce543762da83c8a1b70d8c2e24ee586ea02741d58ee4a1b302747724efd9dfa133a7f0c0b91fc1435e0358e72a1ab048476450d3824643461fd88e0a19f00446424059813a0162266c4cd06910f3605184fb079943361068252899b3bf426645fd80d617f2865c2891c3a010c06f50c997862b1a863c4dd04c24252862c75708761d62834d0690592282a721ca070592298a6a0c2cd05a626b25ccc2cd20d122fe5cc88bf05a6235a5ccc2cd0592232a509c9b5142520166e48a068edb1e143ea474d8e9a1db440580cb10091db606280c711651d363b6874d019a1d9a2ffcd411731001e00385fe81cb0114072400b80160d1a3aec75d10f2032c40f47859c861e1441250c393d20b2452450c1950e111c53a50bf888e26e285eca972177111c54250b986d60d8c66f50b78892112c56550b59b9238246e250b3839e3da2858c5250a5e12e2857c1eb03fd18c61028630a03b15d480e4f519cee3d42856cd4902223492855c10f1a1d3e461358f90a15314bc25550a78b0a30b2852c37d095d365e2928d96a147051c0c246ab85761aaa850c1eb097e14bc15150518a421494828509f8036006413e509d83d609840fc509b838e1f8a5dbc4dd176d426609d8436a12f13248375095857e071c1154eb9859a3ae47f95093864e31122b9c18f082d15b62b685730a1d03de053817701ed31de0a18c8888cb10bc232409b813a026c63b5091846612ea306c5410c1a3b1228ac51505011186230903e8c930c0c2b1800f0c920f6421e832c849b093424e508f88961eca846ce5b0c9137861d48de1207d322604b903f07323222845c1751fed40a604e9028a113063c3895087911610ec43f433f80760cfa842ca8d098a2a4a411c87f0196208a7c7c44315951fb67c78b3284bb09743f0c1e703fd1f5e3eb87e10fd9420e1359081840a0ada83fcd731a5a0a546c94ea38592371417082031d4541f612385bca0f70fdc276507989be074c65250778aae107a83ac1cb20e7137c25450718aea058233cc5650aed15fe2a186790afd392605381691c913c5e78b8309003d41be5ff8ed4a0db0b4c13782b0a0d7153c249904f003941a653482d3135d419e04880588c6337141648630a0b307ac0fc4a4d949a0b345b346198042186282bc0ad01ed3cd605681369db70af40b042519db6094271bc305075e0d22702c02100ad378e13782b29bb737cc45d429f853e022a6a5c01b003209f430b48e980d6083471b48e38076378a2e3c5a50b8d238605b8102913f00dc071476b861e0d7a36fc04d009e0a6a2d5c4fd18d23ee2155c4dd05550fc6057810484db032c63840fb9a9623bc13688ed098a132c47488d911d614dc24583f1188212ac2b481c103a203ec46081eb0aa23e9c7a38fe3003903ee6a588ef04da23b426288e911d60fc424584ab035a03ec74788b087e3352c477826d11da132c2d588d884db352c477905711c614fc07d88b104da236426488e9113e23aa136cd4b11de415c471853f01f622c437086df06c23cd43b59059119a372c35886af0d7619cc33b85cd1bb6))) (q (q (ReplayFast.packedGroup 6 0x31e06680c70ee93a5619387a8942b111c50a4dc1889237026a4c1ad182931ae22488508ea711243a9444d9a922a4a0a4c26f12b20b246078c6b05c602b40a4813700e21132541c44715053a2e5468a7b888e29ea733c2b904be071c73349c384d63c541f48e2089ff16a483e84fe9383270426289c29ccf21241008def05f5370e5448a77087629ca544c43d15113706223884c91bf271477188de9a93111c5404d39888629f269ac327142d33c60a981908cff0fbc33f4ced81b63f6a0f6c1ed1f5d30466088e6699d302bc0814ce39fc2040a665c4c51f6131c615c858f031e0bd2619c58f057a3a52617c0cb1c492ef60978958868f0ea41a34bbb88c62ef25d9c39717752ec6164900d1b892ea616184df1d012e7e0b68184965f0c6c1f54af5808a3de255ccab919c637046e14ab9991a42e46704aab97b62a821dec4e7077a13f241fc83f09f92a7600c8bd7070619924fbc205170126d629d80f4931b08e4115463b95562e7c55c8bb2865f0e84016836305fe18ec846832e915714fc86d489789ba346a445c6530b360cc243ac5650a660f8e1f188749103062c29d487587c20072437cc2f1a6a33a41d08d38840f112c567419f833e081a425d0ab1995212615f8c328d33448c435844515e919fe70286990cfd11462298451153920fe1ca84d29047208c755483d99e61d840668780904b112c569482388923c0240dcded20ad20665d48bb083ab137c0ea81c51875205e292852f09751e1613085710685144e2898c708f070b343a844738ac617ec0dc4131826211cc16188748ef740e4171476d8886219a3acc26106851d461718ebf1d7907560ea84a68daf1e143b68881018a2602345c43b1115075636281d5095d04c62038130896706f40e4801c81cb380407241a5834a12cc0f5827c84ab2174264889c826311cc16182bf080a1a2c12a81310dae421c862853d0aba1ac43108df31d16445c2128cf0826309543458405057e11cc16181310ef605fc21f910d131904c6098817f018a3e42098c7510ec6033474581310f911d46224903d0fa509562398255089210fc598474f887e2cba12ac47305860afc12a86d7903210ec40b4255857e1014161847304aa1b56790887284ab11bc21d888b0eb209546768e248d17101423982c305761b5c36a868a8daf0aec15f82c30dae1a2e41e843b107511ce16182bf0576448434584730e9e212c42488110ea209ac7c98f428e9f1b5436bc4490f3224fc88d8a468dab11245244473880e11ca345c68b08e6101c15f82c3197e04bc237842107da1e0c3a7881b104a1b5c36a82cd222e44346e883b902fa0604728481b857e0b0c2398cbf025e101c34587831d161d96440844710dd1d3e3b28e8b0e9d1e0e65f812f0f06206c2248e8b0fa9206e22487788f0705fc224844b221a2b4a345c2c3224211cc20382bf080632fc34584630d120aec1ed881b0f063a5c4fb47638ec6208c06380c512fd1e0e07082db136a343c41f87638fa61d8c0668782907f343c3458d251a92043c09d90cf199511ce44b912508e60aec161883e88e70f6c2398433089e445a239c2c3224211cc436481b915611245ad447385860afc15d812f112e20fc2398e8b1035449689082c310d9225e1618896a247110c225889292b30b246f1495792ae2562890c4050586218a76cc4491db1447e4c98445103d44762208b92914f229c2248b549d173a2c88a4d499a1e35240868d24a23714f480f5119828a3fca88bc2cd0d85390e09d8cbe9a8335047215115859a40d242cc859113539366f182b120ae393474d410981720422889c52f0a4a08e4888c23d0975443e1698e16a1b7150429e89f08127059c0494183830644325bec1cf16f93f5e0b38fd6a1730da485c4009875a0022673c17319cd3dce2968f729c0b0ea486d4073825201ca155c0911c09098e13182aaa0cf008483350a3823e0652827c54f209d36162ab8d848a3f147c29384f1097e15946fe8243003d3f761608fdc9fc709ec7f14f7387c23dca322c0110c893fc629c8ff0989f15946274d858a7a3612750c4df1d41024e04990a2a0af05bc82b46938d263672886cff31d7e3862885c2c917ed308e29b8c22976f0b0c5db5109891631bc12084b897ef09bc60948f397ee156a077c0bf11e503b607780ed1cb131fe29b8c7ea20f04bc65f5105848207fa881c17f1b963afc7f94bad89be0aec12f8e9297532eb42728ba8a15b42b466543b7855204020f0c3b703c144060b6816b19611e262c78788a1ff011470080e291b3236c22388d8a1fb351c6918111199143ee11f81f6954303d409645c7858e2a82196c3a9079501d6016832d0b8e01d228ac1b30d0e188428a849e88e70b3470c86c30d7611cc2e68ff2a1ef305c70c4eb7980a12ea690c2cd1d6d0a566a88d59052a3482854c37d06712b0626384c51581427657f8447168541065c9844116b1408e0b481849faf044c8204f93818a032c41d4d35985e34d27adc9531ea32534193894e9e231524783c58709f11d763ae8f07018e03343bf4f078f9a03144bc4e7f89ca3e5a511c2c905a6288a6adc161007a057a0b1c043007e058a31bc0b51cfd135626a86370561074e36281d321d510b62168d5b1e0e13245cb4f079ab62eb25f6c02d0126051c5f681369c271b142554d3da0463cc43628c3b1eb5) (ReplayFast.packedGroup 6 0x397442c47618ec20f4c43e417d82fa017c77184c50e5b25f42f7c44712d505f602f84c502fa12663d28a4507a70f44065853f1b961ac4339849882fb131440e817d221a2d620bec4c5103a1cbc39687d116b205f46e586bb0b9a1abc6e686b10c4214fc7128eb519322f3c1e980c9018206c422d85ef07aa164a40ecdcb0d621884357853f07a20f4a24cc95309810fd6074841100be132454043d39d6a126481840e980be13140748e6f171503a602f84c5099203a4553855703d62a6c74d8a2281fb11244be40e981d2017c262844508922ce2074c05f01d2207407e84c50aa207ac7d3848f0a7a0f4c74d8995167230bc3f543d39642261461787de81fb207402f84c501d203f4449844110f903f6771805f098a15fc02f84c507a6017c2628e190d6219cc1fa8b5f16721fac1e880cb01fa254e24d83ea87eb0fd40c187d0903b03a402f885300be13147718fc1134620046178b588aff3d2c4ca43f587ea11044ca43f588822d7c3f582858a7e30ba07ec44116be0a145c740e980be131407e857f1c321abc6e680e916722c846908a4481d33864357867703d6154472682a321420a8440b834501d2138c1fa8a4d1ba115fe02f84c520810f4e522844114b5017e1e98f2f0aae254c40e857f103a0f4c7978ee313322d0c02f87f3174a215629e8c2e80bf062c02f481d903a21542658a8a90ab0f4c797855710aa254e201842c90ab155c79783d30996101c40e8a2310aa1eb429e8ee312a630bc842481d87a6100c79743d387a63de42bfc89b08922d0a1e9c3d31ef215fc44c475b85b2096c4d2457f8aae112c6fc43d38aa2132c797857f07a62a645b181eb1f4e104429e848f0fb63a944c143d38a7e15fc2a884cb1ef2155c0f58a1f0eb6288c42a87ad203e254c139848f103a0f4c54f481d8aca3dcc78e475b8aa207ac7d3848f0a7e1d6c40e844912ed207629f8449203e1f2a3adc877103a30bc3ad4a1f89963de47978411151621522bfc4cb0aae3f6c51184cb1e76287a1e9c45907a60a8c15382c701d215fa75bc5511d6d3f6e79784111cbb315c72e4fcf88922072766c4491d993ade11a82371d6d3ebe13d90188c473ad43118bce9ef33de484e4f9d888e1eea7bccf2f1f2e3de451f8f3b168e3de67978f791f2f0b643944f799ef23e4e2238a2c9ef33cec7b2c44716053d0e394823518653cee16684f69e5f3e7c7ce4ee38aa237a4160827317ae2a7433281eb07060a9c827810295ff110c57f4ea5985e2c6a74dc55108ae16bc36184e3058e3ada07ec06304b642ba02fc1eb0aa203f482e80d500be04b2737c557088637e272ec1eb054215447e790a106a6040a726c063046a42ba27bce190d7617346e884f705c1392668f887494bf297c5df8a6298af08d412190af06f639ba247c2731552315c05782a686233ab424783111e75378e7f18ff49b8707ac7b24b5d839a2d72551caa309962e0a6e0c4570b5d315e7d4904698532cfc60cc449113130362208a9295031314540844721092fd631b8f2e979b1ca41638cb11583113c7204a8d9522111c53f4a8b8892421253dce0f12d128760868e4888a709dc2294a1b81d62a0a50cc2b90d9126960c7808a81d727040758f5c929b0f6c39c4683888e253209ec3810d1103ae07590150279114e0c58165195e03d43418e3a81d726f42a089a5217a29ec0758a1d179a1574353844f08a61ac450c8a1b0c66315c5e140eb828603ac5468a8a81d7050c0754abf840613741618ea481d709bc6e48bcd1012443460786090d620ee40b6818321ce03ac319843b0cfa400a546c1830c1129ee09e89bd217a29ec50a8a168c1309bc6e48bcd1012443460786b10d760ee431985cd200618245e747a9888e1ea253dcbcd13be44320c0c16d0772060421d8e50937b42fc4dd4609813e18222fbc2051cfd170e79e820d1cfd10962c7818d0b8504f6541813d13810e462c78c28827b26f40a18391152e2a344dd8a93210a253c1698ebd0bee398464b8e1f183232c43588173084a06c405484e50c6604f21c8c9bd217629ec85f8dc30722255c169826f0a7a15747118c0d0d621abc06586330c5241847268f56872342ec169853d1d7a111c65886b10d5e113c319862917ca41b40978433079e0e44241894d1dc62a567318f56937b26f4541ca831529216e224885a937b26f44e0cdc10ee9209e2248826937b2afc51189c1137917f6169826f0a7a20246e48bf50d621abc35d8bcd02da18cc31485cd077241b414b8bcf013e17f255fcdc3217a3af435886af0c66373455f89bb05a62f9470b812f089e2f0c2198a870a62439c5e587aa957f3af43578dcd0d6218cc22389b905a62f9470b812f089e2f0c21985311796107227fc4e509fd27060a1854505a609bc2ae8c0f179a1ac435786330c52378c1588297015a3a6c3018e5d19cd26f64e089bc94472ab45608abe934b3d0c51189a480ab009402a4f4385920b344e241a7834e0822790c2051f2d3666240887499f7338c1504a79840a1a92426c84d0896111453c4853898a1a62426c8530886213267cc24100ca07ea67bc44b15010e761ce8cf907320e5467b4cf99b320e8467c439d99f636841ce8d9a9a73050476d4aa59a722a92780c06503f93b9e74481fc9d7f08dc8824eab88be31940b243418c2e0d02427c0c71dcd1dd6427844b14e5)) (q (ReplayFast.packedGroup 6 0x2cec5b18a5916ff17f43f54a59808e155c07584c9080e17f452c4b63808e155c07584c913c2110420389fc9677011c2ab80eb0996132450c8c7111bf2d0c2208b828c0f181c0bf83111eca011c26488de8c0f181c02385571676286c1638dd109c6386435886331df6241a59dc04705b52cd6023826520be2bec7478e19035a1abc7ac81f895f72784418c4491061264e0238557099203aa303c0470aae181c50d4985808e1df62ab80ea8c0f26141f680470992386457d86af1b9a181c216877d126a1bc4377894710123a1c60d8f2d0301181e02383ed132614f41348e231c321abc31486b10c42011c6a086c3181e181c75d80cb1d0e1faa57dc0470992132c29e866f15e326645028b430f521fca545cfbd116d264e70c86b10c421e444f0898f819637ca4c2c0470aae286c1f6881f8992042c0238e190d621abc31086330c52241c4298d410d86231440f86079d1e3d5c1348df318ce303c30381771bd63fda462c9ad126a221446249078996132402385570c7628147de891c903f17f44a347a984d2307a341c2c318fd10e607a816487bf10e448340e9846e07fa059c0b301bd0316097908280bf112c583404781d20f7c023805f018a132c34187a904e641140e7867120a6290443c8b4f22062c723d4c97915f6253a341c0c500be0f7c3418273039e1d24821898f20a615d45458d3d01624134578468387be0314341899f0f523cec4a447a987be1a0c220899308923e5c40f4683818a0f7c265805f15f61a0a1efc0e9018a011c1ef8d850aba1abc6e687a916922d3c58e84e5177e37041638b35203e3cec43c87291481135e102908318b2135a3d4cd85185d03a63d480c501d22d3c5a484e5008e1f342658a8f163a37042088b3481d3132c02f8f3f15f61eac121823701d11ea606287a9130a2cec22384110f792d7e2238ad6967703143d487e6930b132c4c247a980be1ea457dcf3f0aa207ac1218f4705451ea602f8f3f046e090c26580e90f51031606283df15f62d2a59cc5751a792bee0628447160d225e2c78dd887bf011c062805f0a6e154424581eb1e7e147c121823719f603a60f582a1024642ba023c05f018a011c44b83df01d2100c5454af184e6073c3388860954b0b1c3944a8b8996017c55a8955208a3cec51040e980be03141ef80471696267413981cf0ce203a253ec25f18650f7e1ef84cb112e017c062804714fa100c5474a7d80be03140238447080629f242aca8b0f990f7e02f83df018a011c42a49518fa21f0622387c090ab2d2c5d788550fed225e062805f008e1f9e4a88896822f045c2208b3a87bf102c20380c500be011c0a684cb1549011e29b848b03d63cfc6e1904f0a3e0f7c3f38047038307440e0801c808f08dc7b5804719f11f9e0f58f3f04861f9a570cca50ade3dac570847e829b05345a54ae19baa4422553cf8b1ecd031602f84db187a031254fc58b153709941a140c580be031426d8d3d0032218c54cc38d158d223e16689448edb08c470a40c5818a017c2ab84a50eda223a451c8a3169d255e26d8c8f05f212a2062c557018a105a442ce190d7617343588633059a43dc8048bce90ef3b343adcecf10ed017e02f89570b161d6c4428a99169e111c5854a99a21a38bc88b4a8b888e1ef2442c75b110a2a065208a4d888e28ba433c44710cd288e85b8878914711244514a1f967e268e2238afa932b2a3c4c2c44714f9255e4ab875b112d260e2648b7e92af1d6c4a8495392ce111c4bc495188823e3a44bcaf1088e2cd2447c88f08922cd23b6c4450ed9224e0088080910b0b6402f885384ca214a42dcd5b01023b6a42cc58d21e2141a429c58d203a0bca410c04102c918f62a8863c903b09cc08180af05150446695811119a507b668f81ed00391fae50b84c9147d03160629076808f011c57040c583d6031471447b18aae10723d7cef51e051d8677789808eb7405c02f457f8b9a35da28bcf65168d130613088968933423c3ab448f92a213244c8442d929e13244bb431192b613244cd417f952e13245a3417d8fea13243d840fd8aae105a062c4ef102d017e2ab80c501fa10b4201805f01fa13145c58557088637da0a6c441171503f62ab80c500be132407e8407098a100c51187af152614f426485570a2e255c771885a81fb03f4429805e81fb017c26284c901fa2a9c02f84c9098a303207ecee300be13142bf805f098a07ac06283531b2e38a407e81179672110c56740fd80be131407e853d223903f6262851708821faa062c557018a017c2628b4b088e37e2074c4491141031607480c502fa07ac2a8805f098a03f413990f505460a9c4708103015e08ec0a6844911fa08145a840e9818a03a402f855703d615447d7841112ae14e41398b5d0546347c18840c582fa017c2628fc1203e031402f84c502fa11243e840c58eb603a402f84c50992031454d8411098a20743ef40c580be03a40be84c9098a123c7e084990892372c3e886b9018a05fc2f284c11cea045c0db81b318f9123e2088cf682fb07ac2a880e900be13140be88850ec23e5c42c88211f4e123a442cf9711091d86449817d00be13140748f970ec1224e0be875b8eb603a20bec0e900be1314264817d110a2a6c20884c50fbe3b8c4c2881d9f822c8428bc0cb07eb15742608e230d62126c28b8cba82fb017c26283f502fa) (ReplayFast.packedGroup 6 0xaf455780c511b9210602389be903f017c4e04297955e23742168a2080bf017c06c895280bf132c41780d900be207c2a0829712462e9c2168a67031a0af40624297903e155c14b84a50992036448c8b95085a297240fc0d9008e20364f187eb888e274202fc4cb01b21fac02f88a08fd703643f584c9101a2cfc809881e901b32a440680cd202622623f5c0470fd520be7ae80d9105e210426580d9029a210e2ab84a49083132459f88338882260a417c0d9223e03643ba84cb008e1fac0a69013103e20362a08ca91d1e157406686b10d76203442186330b9a2ec240fc0d91692290421688f88fd7278c3d4c44910651dd62648c288e7f25a445d842d12951bc65ce8a05123a10b453040c59c4a157405f86b102be18cc06246a7839e1f8a337c1651556057a318cc650401141e21e8988852f0994075c5410aba1abc3148425058e3d5c0ed8e8f1e6606b405f81fb01ea2fba06cc0d9157a03ac02382970cde26ec54888db1526141c50b824b0c61141e06c866f09161a9c7c181cf194a38047af855713ea01147fd86f10a0e3d72378c2970cde1dd2353c2970cde011c4dd894f20b60a5c33788db129e011c4dd82690a822a4406c8f6b0d4e10b450b46a7929e3d7437889c08cdf036414b80eb0996122c3538f83039e329402389e716a223f4337873f085a291239fce011ebe073c2ab89f501b63fec28381168d4f03ac14b84cb008e279c5a886a7148a1be621688fc8d4f03ac14b84cb12fa011c4f3854101b21a9c37c81ad1dbd1be64be89e704d215047b581170de3388c05f867b17dd1a9e07582970cdf132c103c20710f9141e0c687e318662f4c20e90710d120502277c2d11e3231cc5df4453971e296c500842d12290b1622389d4852f03ac1628047052e111c53f8a85137213941698dd0858b03ac2658047052f3efc2ae84470d62275458a88ed161a18cc7de426d8892111c43540eb81b22af4075417f8c3e18a470140eb81b23da40e780d91ed209b40bf81ad008e03ac455855d0d62188431982971faa25a44598fbd126103ae13680d919a2122c023854f0a6e0b6c78b80ea852f3a3c4d488c3110a27a20bfc0d92166036414b858b0aae12947b481ad008e05fc7478ed8852f155c06c84a504da0b1402382db19a23c5c611426d8b1a2a6c06c417f889220ba075cd4b12ad036606c80470aae03ac50d84c909962e945b08b43140a1d0439f817f041609b4530821d85a20874361426d940a0aec12f84411706163c733899904da0e443f9417f808e03ac06c88ab008e155c50d84cb09922e942ae86b10c66241a075c99301d6137406c80470a1e0a5c4f0817f16361fac13082d110121a9c27184ef16650a5e4c98f6501b203ac4c9850f0df2137410584f3008e22ac130855d0d5e37342208447145a202460d84e30a0e162c39e873b043909561e88d5481d7264c74580d90f6203644c980eb0cde0a5c08580470aae09540c1841684ab18245bf80471a82095214bc04713c211044fe8831030714e45e582c101ae14ac22940eb81b2155c20e899301d6011c0c182970c13298c5d0891f085b081485a4297808e036445580eb05b6157435786290d6218cc4c981831a82207c6e886c316fe0f4422384e3089e116414b8a8b12d10a5e7ab870503b6120425d8fc30a4610c45714255889218244204183918a281a075c0d90aae03ac20e417d8c0e2782075c993008e03644558853058e417c0758fcf085903ae0238afb04d22cd4711817f019a095206cc17d01d604c406c8183038e264c55684cb174a13743784183808e155c50d899302fa03ac02384cb030628140e38dc90d5e18a40238a050a7a09bc1698dd1052e138c0ed88171bf617f453046f184c2431c377c22f18ca08e40fd44ef8b16141a06cc0eb026205f40e38291051203647ec831183d2413a0c1c0eb0262060c0be421d9b921aec2e6880907723a1c78c816d21d1060e0e390c722260a220bec183043a05fc188817d09de011c2478a0689df011c26489c5091f15043d4421d8a7a060c07580470aae264c10e8a1b09962bc210ec4ef091e386435886210d5e18a43e58977043a0fd43f5448f89de098426e84f30a1e1bbc4a3880909c6141c2c58f2d091d1bbe70c86bb0b9a1abc3148dcd0d62188410583ed1f26306c7cd86ee89df011c29e89350f2230bc4f043f59c1e24240868e86843b13bc10e4183830605fc1888f65008e132455d89c5090615041fa83e70e09060e08580eb04160fb402385571326060c52c8e190d621abc35d86211b9a18a42e68aff1436132c3788a6095ff264c0758a591c321aec2e686af0c52373435886210216082c1f684f315fe1bc660d86ef90120ee47438f1902da027c129861b1cf62d8c37886ef0d352d8e7078ff712112bfe075899303062a8e7c98a3e94b3011c37dc9e10df3011c303c447139d060e09880470aae097c287839114362a8c2658afe81d7011c0758993155a132c52c40eb8c0e0fb44c980eb0306099431dc1e91f6d060e0238d4103022dfc2fe8f92830326b43c886fb0df2278488b8183221a06046e840eb808e155c07584cb0c76281448e8dc9167738247de4607808e155c07584c90996181c52cca071742247c5d282051676214c85a8a628c0f011c2ab860701d6132c2648a5916762d0c220840717052cee33782da94b3))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac4178abd10c607442a0855d19523a3c35880bf035a18cc65285751ec604bc07d8441088e2bcc84188e681f703ec3a5cf71166d03ee3a58443210603ea3a5d08311e917be22084470f7116be02f84f7157a122c14681cf04ea3e0c6528dfb0aea0a3c05f874b01b309d40e78ca50aea0a3c2b481d1091614dc06c81e517e913de3f380eb80be104407541c596aa292465b890081d7017c0e281db0bde100c2d7877903a22af474781ad194a03ac2a082550aba1abc31486b10c66011c27b40eb995202fc5f78bd301d516be3bc81c503b617bc55e854104aa111c24780fb0f7e1f142ae84e50d6220242d78633158213223bcc05f038a076c2f7840303a22af42a089690aba1ac435786330cee1e044b8877921ce26023c0c4471e1222c43bb895f01e20f441f9844f1f9234f407185751ec604bc13790808bdf017c20885ee8d7b25a44a48f77133d17be0e2805f12a6074c5a484030f9a09a435e85411d1e32a42ae802f0d621abc31486df163a0304078829b033204fc3018579090e0f5435441d3888e123c3de41c583a6017c0e7827505820a3c06981d71c2630ec18d80bf038a38b414685ef03ca03643a5c54104aa011c2ae86b10d5e18cc33986290e9613de29387a705a213da3a5c31b0a82095422383eb01f60f445138ad917f22b7a2f7c05f080615042ae86af0c521ac433985ef163a290488587cc8bdf111c1f583d115ad074e02f82751c5a1d0c2fe8758838b07144ff8c3b03a5095612a8898858b0b144f3425580be104412a45a596a22d647de88fc851b073c13a828d0512034459c449989220f7212ac8990b4a0a5c02f804704aa2d2c24c854f06a60f4c5964499852e095459084990fa221ac432425584aa126414b805f0b4a011c2ab843b088e37e4574854f06a60f4e231878484ab126414b80470f820f4c3c987fb0fe61f7c12a878087a71f0414b84990bde011c49b8a0507a627b22f7c7c1052e17ba3a0c74b0d5a1d023e0c2970b4a12643c488c511761f02462c297008e0b1245dc2971b921abc314844715b6442c519478985820634619876504be006400a84e101021e246e9816089330a5c24c811691330a5c08b4757827232fa24cc05f08060a5c24c80471f7e1d5c4f387d1164221ae8738b588eaf0a5c3e08297008e17bc61789368bdf123c2f744998b4a017c13a81d7039e0b0414780d31c260c6c05f84990eae100c02f4757808e0a5c7df855d0d621abc33986290eae279c3e88a4522162c8213ac52f04ea09dc61d8f82893327d47168b7d01b61262423c0b101c51d5e1f5844707a22b6a3aac837114a203c65b884689330cd47ec41db8f5e0534435805f10c6011c10e841104d215046548e8f0aba06b4357862909321d543ab8f6b08060ddc1be887101e20a6c0ed84bd046e07ea3aac0cb088e1d5224cc54108923f7c24c45278a4e29220e8c1d116f5169614b820684db2184136844b087e2b12198c00f0b4a0cc236ac6d51dfe21ea36ac44908962b32136c8610da9081e13682068a0f141c4b2487d8a7e15044f6487989ca2e6a435c29710cf219c3ad84c5040d219e13684c51d99219602389e7098a278242ccd8f1b1634946c48cf50cfe364242bcd8f1b1a364469f800519e90a5e14b84c110ad214e4c681f890732e6483446c39e1a2c9a2bfc9e1168223dc65b8a3e85cb006454c4297a02e0b9414b8857202a20e44928bab085a29a2172c29710ae21642c59017008e214c2bf8e191ba21b0c35886bb09c6113c31985cd0a1211fc123817b05ca149c062c447018915fe80b80471c32374435d84e30afe26ba42cce4104ca113c81d842490af405c3f34853808e2e6214bc863052e213626d8c3c852f1d6414b80470e863b2c10e4297852e099450c88418486142214bd017008e087414b8a229073011c50546098c12281a419c26503fe090411f88588cc7136c29b8662905f25d44b147a7905220943d3882f088e240465b8b54905f1f148858ade9053276422389e88f4f26dc5278bf70f4d2096861844713b20b2451b481f9352111c4d348159fce235a3bacfab13991d963ba81cd037e1d923c2c3db1f923ce23bac2c10ce20a4406d8fd88ecb0b046768fd905151d663b2844910491d0e7548449088e20e2293c8cf1f7a290a264cfbd14610a5e2a08449088e03ec43288691dda205210ec21d138e112c415421d8892111c41440d98a9e43e202fc0d9132a036402f84cb160e111c5a5405f852e017c10e42979382017e02f82970992136c0e78fdd200a14bc0eb44c981b2132450f44ef8a7e15044f5429781b2053685b886710f1031658289d111d610b4517405f81b2011c2ab805f018a053450d8a8f0396112442b8297048e097c06c88410a822ac45578a2109de2ad214bc2c309be1dd20a6c0c5029a08762ab84a513090536062805f029a162c3ac8984829b2134062c05f0416036402384c909961af40628b9714122d2c3a1853709be41d4293814d0892228444b8a67043a2eba062c05f01b2155c06282970f0a129426480d913450a5e2c584c9052e1d6459f42978b161d642648c18818b017c06c80c5052e1e1616184dd09922cfc13081cb0eeb08bc03d8edc852f155c25280d91065031602f80d90eea1e1413081cb1d4208e40fc405f80be03644aa805f105e207c06c8841052e03644208541031a) (q (ReplayFast.packedGroup 6 0x74450686fd136623244f68a11193e300c10a8c99035e2f3c886832b063e09c422d816d049239620e8c05f0ab21abc31481d107be17f453543df8ab21abc137821589063c541f2851883a32004537910b16cd03b60008fbf00be155c07681d10ab21ac431981c508923d0c0d541d18d321d941ef841e81db00047df805f0ab61ac4319854f0aae06040e2844908761d5437880ed07b60f4c1a98a1b20de283439c8bb4838b16944f341ab914a20dc4078fbd1151069e48a8b8f14023ef45c9418188a6110407eca4513ce1be45a840ed96f229544fc842d1219000602f80fd0aa209cc0f582a3058e00046f487591c561b52000c0fd01da0604139855103d60a8c15382c70a72017c756813d19c62384081852d0902124405781a70e9206b475e8e2b19621ac422786870866342424f800108462db209ec2730aa207ac1518ead046a05ac09e418184e615440f582a70a72017c0c082b9208e2dac40e86451e1615941ed8f6c830309cc2a881eb05460a9c75682c70a7208d409e81ad02d6338c40e8481058233043fa8a630d7e22720b5c2730aa207ac153853901fe3e847d4413d8e9240940fb40fd81da155c50d813d042a05ac15c84f701f905ae0e288ab00be05ac0c088ab0356135c1928c01035a1f8c2fe81d0838b22ac02f8429057215643588687038a13de1c8823518e1071602f8f2b10c6071426ccd490fc510a6455860909ee27a484b8a0e842b04f42b141c59f322e4209ec215080e04f20c0c83513ca280c3f181ad180105ae75e86b10d2a38ac2728d411e4222fa09ec21501da155c50d805f02d604f475e8bcd0d621a1c34a8181106a076c57d85c31829060602f8ebd0d6218cc5e68df10302112421d894d1111060643d8be5087e04bc65f8b2a827b017c0c089e9141e281c465843b040a27ec09e84d88303017c2a085590d621a1c3198695030207147a188a6838b3b54480826f040a1a9415b838108521a245984181968e247c5d0843b040a09bc5b89107056d05ae1f6805f0bca3af435886bb0d0e17340e281810bf605ac46345fb9daa0f9e1f388c2830335040c041c580be179475e86b10c6606ac0e284d7087617ec65f812f17c917ee2fe8a528357017c75e86af1b9a14f42fe81aa8bcb017c30484f713d2283c1928c9e89ef017c2a085590d621aec0e285cd125213dc53641c58c661a1c76a81c4842b03b42ab8a1b0a72017c2f2886305822f2c06b87e30a5609dc7d48355042a06240b2833901ea2ae210ac557042917de6f488628bcb03b483b45af8b5e112421d882c8b5f277421f882a8ac703b43d8448993c211044fe40ed81da09cc2a881eb18ae0a8a1bcc2730aa207ac1518243121d03b61bc80ed0f121d941ef903700c6035c14d43df86a212442a78f4e81db0de4160853900be155c07680630716104410ac5911f0d03b61b0805f07be122407688bf118e38ac46540ed80be22ac2ac86bb0b9a03b4507816b936204561258bce81db22ac2ac86b10d2a0f9c07689b70bee26b2076c8ab0ab21aec2e686b90bca1adc2d486b10bb2092c10b8dc71eea3cf41d687950dfe281c4f882151e2a189c1708e07036a06bc1f4831f02d643640768114891322ac02f8489117e156435786290ac638ac48190e70edd158e46b877322162412244c8ab00be12242ac86bb0b9a13dc3d18a4b21ce29b227bc24b05920b8226bcb550bfa290a244c8ab00be156435886af0c6637340e2842d035637c452784830d6907160e280fb0a4d121e1668e2a87cf26a47b789e887bf0de4201854f06a6124c10482db00be155c2c8848715f20f9c1ef82d31afd121e16085390aca3e1a1f5c30b06fd0f7e1ef83eb040a2da21f5c2051e6d0f9e4f98f2286f3017c12a886319263eca14bc4810a5e3e9424f41d183a2017c78a425580be087436a87431f8e1d620edc8c30892201a0e8c8450892290a0d5cd4114bd03660f280d9035503ae0c68bef01623b6a06cc23d04620de425e405f80be076c20880eb008e2034023805f03b60364075840303a2111c497878b050a27220e8c25501d6074402f81db008e03642018abd13b6279449889c71186372c21e86b10d5e277431986951b9a20a42728c9d089e135a06cc04701d62034023805f04aa03ac0e890790916073c13a80d91f063294716821d06360cd42ba828f017e33b40f281ab115620a4101855d0d621adc33986950b520a5c22383eb07a2272214bc9e5138e230c4d484e50e6e092c82541db808e03ac3ba41d1808e095426280eb0df504fe3f887a11eee1fd2075c1d103b6050c0758255098a04fc14b87ec85370af40c48d56852f150421d844113221cec39e8b811d1e32a42ae802f07ce030c35887050c66122424385950ac639942fd81b913ee420c32e8171026d06662208991091e1fa209fc05f08220744075854104aa131402f855d0d5e0a5c39389770f961c945a082691d1e32a401780c1027e100c58d413f8c5203c414d8199027e180c2bc848707aa146214bc255098a03ac22387bb088e095407584c5091e25920e8c1d101d6095426287ed098a111c2208aee83a3017c208825501d613140e882971682111c57e42978a82131402f82970f121574357862909ee28fc3e5840322162c6a27bc4c5052e1e242238a2d01f62c0a0e8c29701d6219a07dc4e5101103ae2d7805f09ee) (ReplayFast.packedGroup 6 0x251215fc05f0a820324047800f0396137c55e81310a2608ac1238a41057e0f963d28c2f12950afe79e8a688193032402f82db0592364a064c05f001e023c06280c8827f3e6c3cf40c989b63cc41048d7b05b620541698d92818b072c0988260811f032409f808f00020312076c0ed146d06662208a2a811f04fc0648541001e0fb402f85590d621abc35d86211b9a17340cc8563088210ec22382bf183620242748e871e32440404f845d0b3e1c3c388808e857f266c7cd87f48333017c2a085590d6218843438ed508821df416d8d93117e100c763888f132d04fe09f8001057e268c064413f857e37243588621019204fc6298e0f1f9d04fe15f8dc90d5e373435886210192017c0cc83e5027e42721f2c5571922324c657841e83330afc0648199001d04fe1f28f9b027d06662018198857f0fcc00780c900be166400085990a82111c15f8b0b01f62c1a2ccc4ef088e372435b813108a60f7a277cdc90d5e150427745638f423e6c4a343f387e6000452680c8857f0afc2ac43f380be0fcc064426184c2137442944ef84d208521f9c541088e24f43cb80cb1c890cd650b8c43144903260648001066a2a3c59f8dc90d621a1c6218aca866b0324000800f08063c4a15fc6b7057e114a064c05f0a8215643588621001e0fcc27780c912ee383c6298ac908861b0c59983350a9e2cfa064c3ed0a8215643588687182a311435786290d2a18cc31080c9084f00cc35684830a8209a470781b10e0a1b7c18180ab0b2a1664213895889df13bc7cf8403166513be1b085410ab21abc31486b10d2a188434383ed09061ab46228c1509de100c41744ef806615041348e0f03621c1436f80ab0c910fce2a085590d621a1c51f8a251886285c20184431479003e1f9800f13a50fce00783f30b7a2c7a1f9c00f0ac6017c00084ef0ab21abc31485c30bca0fcc02f84ef0b4a15622f2c4471461170e3e7910b148516f62238ad88b4b1abc314910a8ac7003c4e9805f001e157c358862112d2383c3af8563159a1f3c58f843d01e22cac696829d0209158e3108f9b07e7111c3df43d9926227847d888c2850b310c4e341d789be12a429781d6818f031c4278812801f155c007841c819313244a7400f81920a14000800f0fd50a160648001001e278a064c00f0192276c22389c88193032400783d90192003c1428ef2819314fc007878d1262032480f882a8193169400789310f1a03244f3805f0abe1aec2e683f313c2041c69685131186189c0868e448a27072c1618e2709be10a67bf823310a50fce02f855f0d621a5478a89c707363ee41a2c4e513d1032602f855f0d62003c064878f1266276c06585131c8903262ab841b001e03241a283d9888e1e2a1a2c5a5001e155c20d853f01920f442c5805f0abe1aec2e686af0cee1ac433983d90686091c173817b1c76113c81983f3068a04345978aa687b30f4429f805f0abe1ac43038483088e1aa4135892e8193130402f88c30eda43ca007c429001e1f1c22387b4801f10a4007800116be2c72007c4291b921ac4310856308523724358862100be25c47628e0f183a03240d680c110e2003c58d8107158634b421e810f1632335414e837d00c2384a007c7210e3e15042418f1503621c14181800f158610f41ec45639f36111c4af4429885200042e18854885316942b184290b86254407d84470f8910a62b185570b4a3724358863300be106c26085c30b7a120c2f28f9d1ed206b430684288bcb074c3bf45bd87a21c1422387768ac7169402f8563020e34b407887d101f61f522b1c05f1d96158c3ea45a58b4a207a0ebc1d71fb9169654080010b7a017c0838d2d01e216922e1c05f0ac516f651c879b091e25022d2c799088e1e5a2b1c0f1020e34b228ccbb1123508ae377822a830737a40c1450d84663ada1c6c2c115390a7600c838c82130a7408441e3809e078a27bc04b17d1135e0b9867c800b05cc00244c99886425c4ae445384c213742de84e30a1110a665b876680ab11bc0d68ca50aea3aac02a8e7d04010c7618e8485093901560a1817b02ca057c6328ffd19aa015469643e5933624d44cc80fb128d0f7e4b5893d125e03ec4b7437987e2041413b8746845f095c11743358d123a5c1e940018002071c0f4828f84ae07e213ac23d0979095630b850c83a33af427f86b681b30c9419187b2800300040e78ca50aea036435390510522218c0938ae081b300040e7848b1f0603644fa8e2d20a201147f4910881b300040e7848b1f0603640f48ee681b300040e78f69194a15d482181ab09163e0c19a81cf194a15d413a828f01b233b20d5c255040d000680b8000827b3e3422389cf15aa03c43dd40ed89922332000c13d01da37a40008206827b03b409e81ab038b0ae427b41ab8002045a09ec0ed0002017c09e887d0302156435886870c66017c37880fd08921d5416080d70fc6062c0d6815f182a04bc506895914d504f60768001080e0602076c55701da154413981eb054e04f415c9047103a19141bc90cb0f12107a09ec0ed04e615440f582a3054e0b1c000853900be3ab409e881d0206378c16080af09021d240d68fc11bae29843f986bf113504f61bc813c81db000402f8fbf01da1564358863303a207142208449034e1e240d541d180be3efc2ac86b10d2a1d0435d85cd0d5e373431981c50de2))) (q (ReplayFast.packedGroup 6 0x101c064414993962c92064c02f000e003c02f80c9088e272429f9097082226e2064c9c713b614fc78a8323018b10444dd407d835a3982017c775000f00bc06280070a82003c02f80c90ab61ac4319815f0da900be003896900be01f424b80c90a82156c35886211d8a1aec2e68633176200ba03ec0070daa03140a4854100fa017c2ad86b10c66003c0afc18b01ae0b045de815e8303244c22088fa8293001c0a4807d12d2017c30685410ab61aec2e686b10c6614642a0805f0ab61ac431986af0c523ec46e28e63205d00be2a0855b0d6218cc30682691c4200bc2f98dc48293052400386d4829301f42a0805f0ab61ac400780c5000e18840a488810a82017c2ad86b10c662ef20a4c0bf01ae29ea062c0c5000e075c22380c5800e1d2a03ec0c9000f031403e800681fb0c8c69a407d880e003a003c07d000e03ee000814c80fb001c16080c5001e062c06b815f17b6059403e8aa081db0b0443140c590c603140c08006818b001c076800f01f6218c02f80c5057d03ee431807d801e426c003c0070f5e001c0d5805f0c1a06b4003807d1ed20532003c00f01da01f40a4800701fa0f7c10b80fb198d085e223897c81fb155c02ac4110949001e0a4800f028611bc03e849701da017c085841110860b2407e80fb00aa001c22388f080ab15042ad86af0c5209a436f86bb0b9a1adc2d486b10bb2085c3138f750496371c05084e700aa169a003c143000d03f607e8447085a23b2164c5410ab61ac430681ad0d76173431984df05863a8a0a4c14901da045c07d8b3c858b111c47341b9813a015a0a4c82f00fa017c30681ad1ed21f9a003c60d0a82156c35886211c1e00bc13486af0c5218cc21682c912b242d414c80ad033606e400380ce80fb03b400782c5059e1ebc02f810b08de21dc2a0855b0d621aec2e6863300fa13bc225843f02910b3e167833507a73bc44bb4335859e0b1400784110a82017c2ad86b10d0e3c542648f5a859f003c162854101da017c2ad86b10c42383c05f810b028601f4007854101da017c2ad86b10c660b3c5de8880859f1504076805f0ab61ac4319842d1dee15fa162c2c51e4e0b14076805f001e042c446888700f90b16797814301da017c007810b105e01f62a08c031e2a00cc2ad86b10d2a1ab424186af0c5218cc31082691c1e06c438284ef0dbe109c1ea83d700f903ce16780f305310afe2168e0a8457139461840ed8e86003c11586a701d90a16217846c81db04c4007822b00be0afc2a085590d620a141628633088e03b2162c633110204bc2238be5146d0a162a0855b017e0a1215fc5410822210c5128a17148a29242728c10845708ac02f800f026210442a085590d621a1c5518c4b14290a1635886211c1e402a115c05f001e04c42a0841117fe0cd451f41818d4e003a098d001147a111c51540c58a821564358868709b101561678610801f01544e98055043a015400780011019003e02a805f018a003c0c081311272121c49b413184560f9c0988769110a1e52115c7930262279a0c0c92d0f0e26a4098c0cb1841003e2ab800f0302100c252800f00aa031402f855f0d621a1c0c084030c420f643be8c4b057d031602a800f00be04c406282850396137c55e85130456091c1628f3d14150a160c0805f001e0154062855f0d62188414282bf93c224d44c78790850b017c2af86b10d0e0b14201877d1bfe0a120c0c0550ee9031626080c502620604244428189ca3cf47158c9d17f613f20c0c55f08a61ada02ac181000201540e942618e96111c0ebc44115e5060602f854100aa15643588621030225a4707800f0c6609840eb8ae684c317bc3a541d39692111c582418180aa032651884471485023e1e288e680ab023c00080550299023e02a808f0a82003c02f85570ab21adc35d85a90b9a03240c0826103a6122c2a780e11a3204fc3a68f750c4e092c271817b1b0e3a6425d841f03de2b820e9c05f0a821564358862103a603ec451426180aa017c04782611ed206b430687ae84c3015402f81a581c21d7468c418180aa023c00781cb026209840d5413f907a33cc3e840c980be15042ac86b10c4201540648799127e307441d40c98892204471e8e0e80ab023c2a0800f00be15643588633027e01540008181019203ec5a78441087606945bb81d7977a32fa0d2ccb7122d032604780c900be04fc02a81810bfa10b44954181839e0b042a085590d761734358863309be3a8a02ac13f00be150406485590d76173435886330c42023c00781a503ae060407d8b3d0806015465b88bc8303017c2a085590d7617343588621001e0604201873f00ab3b1470781ad017e01547b541d780be15042ac86af1b9a1ac431081d301f62d3c35e8f9b0ff1074e4ce8b4b1f361fda0d2c13f00be150406485590d7617343578dcd011e003c0e584df157a04c4289822b048e06940e986bd1339069678c8b4e827f017c2a080c90ab21ac4319808f027e00040d282bf11aa3ef453741a5839e075a09fc0c9011e003c02f813f0a8215643588621028614dc1f2854f1926100c14083f307b61d5c1e9810105b6069483f42818a82156435886211492291449f8f3d04d20a0412381ad0c0a18c467e43e58a8229041f282bf94d220e4715413f857e017c2a085590d6218cc310813f0a4d0fce21d89431f361e7209fc441027e) (q (ReplayFast.packedGroup 6 0x104c08042a5a1860b347e9429b839a3022119c201046607f213bc321064a2c0211fc323064a2b42064c0c910c6103c08042178116001a0ebcd831b26359c6c780791b1507163228104824b13c409241ab8ffa1ffc3b88bd11005032612680c883530d8c6d941a786d20d946d841018116039a064c0c901160642064c8630192161c616814c819303241458277052206fc0e6801d10c61074080828b0a4a14c463c8d8108c61a241878400819303244318587185a10141f8808b05b620e48568854824f284c092c8191b29039e00388228193393c20e8863011603240738cbe81930b6c06490ad1b0103262d782d3104902d623f838f019102ce20c841f0a96386a045c08b038a02cc2fb808a8167022c01f806310c6035c205829a81170ae409282b9011614e405989f510920a2c295858f1f0d02ce0458f43029a0ae4045858f016602d40fa82f3048607c425e837b007d02d604582b90b1e085c05981cd0116037c05a80b10572049c2c7847b07a902ce045803f0a7237ec29585250a5e3d0c0598061040208d415c808b1bf614c47a1858f05ea1a0423d8127886609b2045c2b9024a022c09382b905161494615841a824f0ae4045828b04ee0de40e38aa9039a3f640e7803f069e049c0d3823f046a04041ee83d0834f00fc15c8379037e071c0e781cd01162aa41458fd904ee049c2928c2b069e14bc0d681a9041204041e8831b03ae13c40d584f11eaa3ed435886870c66128c0d382219f3e0e2a0d4c34f1e9d049e292812718560f6a093c52518560d3c0d68127047e365c4368f5507b1049e12d833c8117022c643841b01160b641bc808b0aa60a1c0938681054a0fec864408b8572022c092c26510821b22045c08b06f206fc4318ced0706096c14381cd0a722b1c2b283e307be1a04092846b0aaa3184218408b811600fc2048af68117218c56383790706096c2ab81cd038e06fc31b8ced050e073c0d6853900be0f0c0d484310d02113c1fc808b044221d21e1c05f1f6a1adc2d486b10c663d542b28c6307f22f0c340808b058e069c1f283c310f209821e1c4fd0c5e2c0c1e18b8687cb1a1c02f8c031af2111c5a441a780be069c46f844318062c321eec37d03fd0e0e1bc88630706034c01f81cd186a0d441ee841a87bf11ac21943dd83d241aa110c2c704410a5e5fe8b5a8443073c7da8cb10d621a1c14b8f2904410f6e02f886c87b32234601889087af2c4c5ab43d5846a0bd21bcc25b03f207a43f341d780be2bda043c7c3088e1f4a01fc1d7007e021c15c8407049b301c03280370521075e431803f0572075c0c480d7213610e20ebc765002a019401fc24d1e8600fc126909b007e0ae40e3825f03ad08865c28cb1170d00fe110824d05720de40c480d70fc60bec803803f01010f4600a852f0a4a14c41ee840108d23d8a0ebc1d7083d0886110824d17960de6043841f0a9630aa110c22106f10f164258d24871727f45c08911184a2e1a110c2870a4a093415c81cd1856107c0c4822102c90de612686710a4a1f8c615841e849b218c12d82b90b1e085a0d5c8191b59049e15181ef0115042619c8126810f0ae4084808703560932043c109010e105c61981f50fc61072084c0871e86021c1bc8589021210621bcc087082e163c20e81098312035c084434589da057a15fc2bf19910cf60c9808a866b148c18c42cf93722a147e68a8514ee116453a42c9990e10720ebc58903ad0afe6b5826f86d635ba093c15f1435049615c858905f5021e15c8087024a049c7588def052104960928c07024f20cc0434125810e0ae409381250b1a0ae40fa884105e5049e043826f024e3ac2137c58d05720a2c2928e1b0ae6042615c810905e9049614881250e2509366158525180e0a220d5c2b9185604a4292828a810f1b540438557083a021c12682b90356155c15c81f504dd0936126825b040109be1c88416849b073c0e380870aae105c02f838b1f65021e16e808682130a2c084812c8457008c0108ce4842f07fc11f82f283af43ec17941ab82520a420afc69302be328c66940f18a5e0c62043c087083a30d40d581d7190e0de42788d451a5e085c3a9882701e231aa10bc7ab137603c454341ab83ae321c1bc82b9186a2394615852505120a2c0e680df00320cf41ad81ab042e093411580f10f5109366968d2706ca34a210bc217098e1fba0d5c4f103563e342638f7d1b59085e3ee83d10fde1ea42a38216835706ac5a7422b8892220a10bc483064a09bc12641d783ae30d445041d7990e11245908b590fa20de44f380f1186a06ae2788e4b1a5d021e04384131045061e10288fe82fb05f4224868a82fb1d3c43f408790da30d4278808709e205f423588a11d3a36ac6d483c510a2115c42e417d986a13c42228087971a162408582b9185614946fd828b024e04a408e82fb1a9e335c6978087013205a467f8619030d057e6468363199903265ec8318818b159463f40559e0a202a017cbe31a3e3fb2007d115223237ca003c00f000e274a007c02f001e101c003821d019200bc003800f00be155c40f80c500aa057c22389d51182092c79e882882bf017c0078007005e032440f80c513b6279c461853f04960d1447940c58292159429b8caf115620a42ad86b70b5203142238abd13a103164e389e704560312064c0c9000e05f2064c00f005e) (ReplayFast.packedGroup 6 0x14e400d8273011606b40df81cd034e011c2a981870332313c24a8688830f2b1c7978b3d0a7a061a0d3c08b035a006c0238d85143e300c0e9408b803619942b885750a0a022a07dc2730ce209cc1518749046a0a9c69b81f681170004045801b008e03ec1398671034e2e6c52e8b95090e2e5a0d3c08b035a011c0d3855918061aec2e68bab174e248408a8a64834f144466041999e3610ec57241878ab21ac43438d99093d018e5ac806320c5060e0318f7511f104f60cc8a24824f0ee48744125815a135a084cb4d088e2c22064c2a5088e0322080cb45088e2c02078c23904e903b684c826c81cf2b742238b2281af1eac74a87ac816b329419c401b803602d4160814c816b022c05a8f1100360b0407340c985a60b344d340b581da006e07881cf038e006c06480d7030604040e2808b000e02d42078109024a021c16d8a13078a0df42ff8d88824b035c05a80f1039a071c08480810202006c2078555039e03240458539000e284c0c181c5037e06b416d8287024a07d468d85090ad2138c3b28617052e27bc5758c6107c221d42188481089e160c36386870c66061c437813d0bfe1282092c3b31f120d041bf4109a02e035a05ac01b0192035c07881cf038e060c08081cd024a107470d80810a4614942908339051602d41ae87650632049c0b0842f1c7502d6045801b0192035c07881cf038e060c0e68101038a049420e8e1b0a4a0a2c06985210a4602040a1824d0eca0ce42c580b508f6050419c883905b6069c6c98d91073a0424167837306ea36c20d3c33905b60d1454482ce824b006c06480d703060404082cf110839040600d84030116006c20280f1039e286c0038a1305b60ce40808d8881e3022c064801b0a72035c0c18291051214c42958525195e26ac70d8105083a08cc09281e101e2049e0a9864081e338ec32f88e306f610bc07841258eca0322082c0c90036035c14485251c36022c00381a715d5035e06487650116001c00d80d7081e284c16d81a90249035e00d8539024e23942c381050cf2035c42484e081af032400d8127020a14e42c3867911ca035c0d581c709c10416093801b0826006c09388e5020a2124145852b1f75041600d812711ca022c16d81a9049a04145e3883907663eea084ccd91986331466d8cbd015a0012082c01b024e161c064852b1d0214bc298840500320414472808b03520ce405a829b09c205640a9847b04160ce404582db02862164084869d1a4a34fc0568856824f06a4278808b000e0b6c09341ab849a08ca0d4c0c90eca03240f481a91796006c78881f3011607a45e380c90ce207bc0d4801b1e222f2c82981c5000e284c20e8fff05b611bc29c81ab03e2075a0d5c3b303fe08240d590ad08fa3e1a104c3eb096107be0f78237097907a600d81a9019207a484d80d7031619ba0f4c0c90eca06a400d8f1103d207ce1a8841c83d342c41208d9683c3001c57541a981920c443b241a78d12118c3b2830f080e1e1200dc0c90eca006c11f82f51c35061e51a89d711de32dc58740e980c611045c68b888167061c5a94063969e392c5a4401b8fce006c059835106aa105c189854903d212ea00dc0e9034e006c0e3837d0465006e00c801b01d2069c61d84e1019208fc204830b01160b6c031801f0a7242a411981a90c2e15842bb41a98a4a0a1c27c8f7b04ee19ec80341a780c602cc3f38491066a12e2074c0c901d223940d440e9867202cc04581a70922394c07440f18a6203c20d4c6a7083d018e0648315047e06a42048063178e071c424852509f215bc1c7822f02ae0f7a031c309016606a41bf801b0412022c16d806303e207d4122406381160b6c11f88e50036082418480b3062e394c0d4840906fe018c41c80f506c207cc0f08db51a0236c46d98d7d1aba13d4108892283e70b6c11088de83c303d400d82090032041416d81e108d60ae424d8d5883c30bf40f98d93093635846a98d5f052a07820d4c0b3062e08fc72983090116069e16d8f5d107206a40d38daf06de36da0d4cdb9035236ea14dc2a5088e10ec51482cd15d903a625c854f082d02ce06487650166090414d823f1c361494145807301d10a6e059824101920a6c278823d06a230b411b863b03fe15bc84a80d701ea04ac803429b816613c41a88355082d04261878764816702cc11f81091c36148c2a58ac708d610c2084c23f11ca02cc064810905362f2c298852f082a0ce418c9026821302cc06482f302120d3c338828b039a034c1bc833d0a460e0c25f84f0870707c41bf43799a3e13c21a7c5310a5e0cf618c876485e708fc47280b301920ce43b284f10932106213bc141181610c211fc08b05e504261be8ebe816703240598bcb0a4a042470d823e8213032405987650612042420b806306fd042606480b31796035c84d86a70eca0c24205810902460f42059c0b3047a431c5e3823f8a4a31747a784f0816703243b28c5d0a7202cc13b823f08360bd62a487e6847f14e462e80c90eca02cc045823f05e7001c57b4277802a006c43a838e847f0c24753823e816709dc23480c90eca0c2462e808b01660dfc07a8f48816702cc17942778a4a317413b841b1c360bce27885251e9d0ae616d8213117e34cc6dd8db91b6636f433f8d0284ef14940648765062a006479c423f8a9625ea080c23f04ee2d12064c0c910c6)))) (q (q (ReplayFast.packedGroup 6 0x2c5c1938b5a829b20bc0d9801a8087010c0ec414183ce0a3a077c6210c660392069c00100be034a072cdf301de40d2069c0e5167a05340a0825f01a6039405582bd02c6062417d856f0156034c15e8ebd0d6e045c27f826082c73af435786290d6218cc10582dd02c6045c3ba8443088205f41698df11529058e75e86af0c52373435b85a90d6218cc310853d139a09ac36f81171c1e17bc391828105a62a54836414d81ca20ba0a0c0e5105e3ec400dc01b058a23d2072c0e514fa02aa072c0ab1c82113c12d80ab084a38fc07240d38a1e058c3b080d3029a3e540a0416382c606043ba882f09de3ec400d88f4830325a455b818082c7405405540e581ca1d820a6cfb1125105067d888ca824f09ac10a40ab8002017c05540eb80fa003a055c00f035a015673087ae801f02ac0008759024e03ac02380550f5e1d0c36a8ebd0d76173435886330c4214f400789c310bd049e00087af01d6015402387431f62112c22386d50eb21b6c36e853d059a1e0c658862f0b4e05b42728126827b112436c40eb800e015602a886281b31eec3e583210f59035e06c80d680ab0154055c06310ed01560558047208e015412f90590299015602a87ae815703ac0318867015501567d88055088e3be2055c063027a21dc00087af1cc206c40db821d0daa150413484830ab632b41368f150d621adc35784210d2a1aa42d486290d5a02ac18186df0b2619842d584e50eb104f6075820681ff25dc70789e081d7017c260826501d6407484440eb8002018c3ac88770a7a03ac07f412d84f618f2092c16717d903fe3a681db195a1eba075cab70f5d03a6272883e81cb3ec406940db87720492069c8f1088e2402062c32706462a5a047c32709450216075819e80c7058c00f9059046e3cfa00fc085029a023c00f82e503a9007e00f8085018a3d9c02f8062818b021400f805f018a018e0318447022e098459e848702790316042808f066e0534802900f0a5e14845638537053a034a047c557010a007c02f814d094a164404782c3018a2b1a06ac07b1f45023e031855f0d6e045c07484471eba16a4047813c810b0214713814d010a0b0c26f8429029a155c06d808503320a7407280d50839039616184df01c903560c582c3018a0a747af80d51ff60f8c23c8430810b007c426805f0002021206ac0d51041036e426814d003e000402f808509be12bc26f80db1ff238042039011028214ec23e81870d05036e16184df053a1a24062840708fa036c072d0eb0d8a01ec11740dba1fe2dd40b2408580c6111c58588eb12ce2214517401f82c6007c07f8bac803f058c16c801f02c61ca40728085048e0af4364805f031d021615e820121e201842548d3d14e20a740578e391ec5007e4318085025a007a042c265003f03940b185370822021426f82bb01b63fe416c82bb0b1e0bdc00f8c4c810b0394000841101c2017c0d3823b029a3dac04282130e9a34620d3c0e5040243c485240eb8282224c07540e584b603920cfc18d057a216a0c7c11704c23cf459e412d848e017c36a82071e7a1d62072c16320b2039207fc23920e608ec60240e58fce30cc07240eb831a03ac69c40e582c6155c0728575072209b420e85531c8603fc5dd40e5895e30cc136819f000203940b18557034e00ec20e818f0259069e7008f5f06763fec1859098825b07dc14f812c833f3804721826c82c7058c0cf877482c7069c02f819f02c6001c2b286630a82156c3578dcd0a82045c1308b3d05a62efa0d3cac7033f058c7a180068307373c4ad417da0da2b4a0b1c86302c6001c26f85370576036c1364163800e404c431820702d611bc0b18361000e000402f8759043a1b5429e8ebd1e7a3d3471584e504d23a3c65486b10d6e1abc12382c705ae1a542d48629134a1b0427e86df0e9a028c1d58ee9041a16d439b8397079105ae00087ae82c7218c103800708de000402f855704da10843d78759043a1b544e0853d1d7a3cf47a68e2b09ca09a435886b70d5e091c16382d70d2a16a431489a50d820ef427e86df078e32ac728408f89fa3dd404740638abe1adc2d48a410306018a07dc58b0cf1036e2c7867881a71b1443a40d18a5232d40cf408b82c63d8a00dc44320a90006000801b011609cc2a781eb05463ab40b580fa8003022c0008c2d0a9215c400d827303d63bac70e80af023a3fd2000c08b0a72006c139855103d60a8c756800101a22d747d780fb037e0f8c01740d18002022c00d855104e607ac1518eeb1d5a14e46f188e12099000600d80011bd20342000c08b0036154413981eb00023fd41c6817c81a300040be408b8a72022c160801b04e6410c6f48bd70cca036c06981a70352102403281e701a106a62a680ed1fea07c47688567083209547c4837e834f022c00d8273058237a45eb866501a6069c12e81f103ea210415441a78116006c00082c1208613c440c8dad1bf2111c5a640ed8a9a3c1a045c0ed0116006c4318413081e037a076c08b080a218a06fc54d09f2161c20c40d183fe08d4154408b9046000600090f50035000600081cf042e410c2ba808b095a14840f380fa811700040e782170e92410c2b582730ce214e404580d1051a01141778f5f0a463fec076408b8002073c10b8749008a09cc33880df015e41447354025804a3a42000c0010115061e756801e8117) (q (ReplayFast.packedGroup 6 0x66e04c8d23021604346858027199200dc0fd8d691ade01cc6b582ff06c600044238d3b015a01a41d48169009a00cc10980991a46042c0868d0b004e33240fd8d691ade01cc6b582ff06c602846b983a903ea354468a864d0cd611dc1e440339ae60204105821103ea086c0198d511ac60c9c194819b08e500ce0fa821b1aa2358c019849b03360cc2109c069042335cc6b284fb01f101d61d08074813335cc0858099004e33246b788e107da309c0fd90d11ad635a46b881bf06ca381423a8e9f0cd60f342f48d6509ea031e11b8d748133009c664810b1a7602640fd8d69018e0044032836106f635bc6b98d6b05fe0574104c22d008e07f4103c243047a359c1578d6283fb35ac6ba8bdd09ea3bf20aec0c7002201941bd8d6b1ade0ea4050836103f635a469d8d0b028a05ec6b8847503b233bc4da81dc818f07ec6b48d3b1a1605147648d71018e0d841bd8d6f037e028423a81d919de00d408181330025031e68581fb02f6301c632800102ba35cc6a88ec91ad2126c081803107da0ff46b581bf05fe0d942e280c7111507ee1be803b1e0207d47db4099804e332408580af0002227a013c17b0216014c08990fd1a1602bc659802680930004070402780a605ec02481bf1ad6044c68590fd015e0264085810307da00048088d69186e009c34885c481c7000407140b981720ff487041d987423b0432741d186f635aa0e4c3ed1c09071e22283c8837b34ec6538d6c8093351c0248cc8804b33240128d50834f1a1483341819ade35ac0a6c3691ae5050669d90d31a4504c60918d22822f2dcc6b640f186e635ca05ec11d19d1012608590fd02260fec6748d0a80370fec691401380921dd4000882f0026006c09880bd1e5e3b1c30f8e770c4218fc3148dcd041605341348b3d05a2089c70b8c511c063fcc7088ddf049205b462a40bd800220bc0248775017a050457b40bd8026006c09880490eea02f4078824b022e091c2c2834281e3006c09880490eea004c170863f0c6632dc130404981e2011c57b804903023cba024c0f1008e2bdc5e28117158e131c3f380491eb903c6000882f003604c400980f115ee2f1408b824b034e3cbc28a863f05c20b3459e41a7800220bc0788af70303069c3f340f18026155c078401b8026006c2ab8001105e060402380f181e23ec43588f2f035318840d1d06500c50606000882f0036034c3ba8f2f0283416c0314139840a035200dc1c700362bdc1358863158e159433180130b12045c59e8261040a03541698ed10ee9006e00d8f2e81ab139415884d50b9614443678bbe80372bdc643877504d2006c05ec2d31679006e13080130366081432840138026006c05e8c350fcd02f60008af7017a011c07886b10c66188443182bd105e09ac75a81ad03b22bdc05e804701e21ac4310882f1d6a06b412f80631e5e2cf43578dcd10c60af408b82610a7a2efc0d481d0817b034c06a40138026006c05e80f10d6204c457b886305862cf4166878302f603bc0e340f18abe2bda05ecaf7017a04c206ac1cb1e5d02f602387750bfa2cf2009c01300350186363817b01dd012620a8409030100be030804880272b1c0fe87e70a92004c11c91110a5a12440788fef003b0fdc2354013805e00044318013003a14c484f8fee803b218c01780131f92152429a80bd003a0724724401d817a218c0178013157a152400085650a6a098479781170eea20bc59e84830a8a09a4272801d0a6621d41e7807b0d52178411486a10d8e1a5c12385011eee15ec7dc8471072e28aa00ecfc90a920b0c06a8d1e8027004c00e80bd837a225200ec549058614d405e8491209a04e400e84b301ab01ec7a0822e817b0b0c2b2853310ea02f40e48af517be356c06a819480270004009829d04f9004e2a48013037a068c249825708d607ec1a9840d00c900be08b802f1e5e2af43f3402f84c214d44318141053a06f40e481ad0aca0f8c259820704ce00bc3f34207800220bc52b84c70fce3e9c7ae41fd8036218c5db8565158d07de2a4854f083907ce366864683df026430841e9800225a20f3c4f517ba133432c80d30b42133a0f0c42108cd076e0e9860c8397072c03141d98d92171c13141d7808e2ada0eac501072e134a0e9c1ad00c5073e02f8f3c82cb08ac02b416180a201b41d78e72816305940b080b1113d07360698006838f000441741a1834200040ec41c5836609ac34641a9858e43c20d2c3a7072a17aa0c4c363065903e605180f90d35002e7348e5b07de0ed40058cea81170894045401f955a03145424017802e079c164836121da2a7c0d48189008e071400f81f5186606920e2cd73052607fc0fe8cd5043235ec2948e5f0b62419c3008cfc8313321c0c490ec802f43b400b8f4301c1005e16c81cd03ce43b42c782c9190e1ca4355801704ca071c15088e10462071200bc0610b1e1aac1508103002e07640fc41cd84b61f820e3c76318a61b5c09f874d192e1eba0e2cd0f1a0e0abc68641878a46061a0dfcd6b076a35c20d5c0470c5d067e2a9819e835314dc2a88f4703d6122c79f851f1bc5069e2a684f90ade31046528567091614d40f58c6f1fc60c1c0e0419f84f6406a0cccfd11ea5063e47083de83133d0c41141818aca07ac0c088e107be153429a81878a5a14c46f1418183d63bac1508243102d05f6192895c82c7) (ReplayFast.packedGroup 6 0xb52013d0291dc20692010cd6f1a8e028400c8d0b1ad200c40268169143a050c0a7814519de34ec1428d6d00420dc40ee8cc8804301b41d383951bb9006601e8037003218e46b440199ade00dc01e80190042332401383ab074e35c483d8d6c807b00640108cc91ad600dc6b782bf0752009c6b4809d0032004c23780030d3e40846778309055635b42dd839921b900de009801908220122013c019002611bc00180dd20523b842f540218252012200cc01308de000c0a1802119de00f40ac81571a8e34ec0348167004e35a46b780a1030a17d43429029199201cc00c80371ad6348c02882ff075202b407c4027808a009c6644045804233bc0ac8d4702ae34ec0b3801308de000c0a18d6f014206142fa86851dae35bc1ba8d728043004c0a1846f011235a409d8cc90042351c6b7804506c218e415f40458122000c15580930b6e35c42ce8b9e804304ec0448d69008a050c00981531a76008469182f1023235bc03a8bd4804333246b780211ae501c60b785d0804305bc010800306ea038c15583990b6235b40388f350842183a09dc089004e35a2044c089025b025c6b740898286004c237812d00e602246b78d6b06c20ea40ec412d8286000c664860b1add046e7698d7281c70aac04881de80b73324001805a8127028400182ab0b6616dc71a859d17e2024c0de4037815e00dc08d80e2824b3324001862c821f206c70240f98142000c81181d90bf233bc2da8033079103761d082df19dd02260949024810709a40bf8e0e804f04a40fd402585fe194c74f859b0cd634546a881f51aca028c27d818880330d8c1b88d6b00e63322006c00308ce1f5c6b84003800635ba002c001002e041a001c003000a020c0858003004e351c00c819101ba02242c782dd1892311c00281dd001a35ac1058c4d044a088c6b2825100490376001800501063124623810b004e351c002800300320774664809d0b1e0b740068d6b075201441128c4d1aa2087c11180dc8033000c0138d470216064a001c00d1ad60ea400280271a8e05640aa8d0b1a76006466482bf021e008c691800301f2009c6a3810b02e635c486a83fb0176063c23340f9999201a486c40dd9aca23a46b14003800a009c6a38019199202740aa8d3b02b600346b583a900a2311c624847b08fa35c42bb8173000635a402086150102009410f86850173435c6b14003800a009c6a381551a76056468580191992008c00682bf015201a46b582ff013a0ea400184f6803300140138d4702b600346b583a90216311c6248c65006a0d8405c80191a4607ec6b48d7301ba11bc23d847d1ae215dc1f78e051d3e19ac1e68bd31ac9037608580271a8e065405cc005006a009c6a3800d188e312401c808b97a60bb201ccd731a8e35ac1d480511aca055469d806902b6056427d803905d6359c0b880f8807307e46238c49011500660138d47000a042c6328361006a055469d800d1ad60ea402890a303f604cc23d8d691ae6041c6b882ff008e05cc0fe823704250036002810b001a0dec632400d800a009c6a3800d070a342a006ccc9004e351c0878d2307fa438400c835f0216009c6a38cc9021e348c1fe810721c204b4004c23503fd00160048d69001a001469180271a8e042c0fd8cc9021e342c11a8d67007233c40924039821600246b4800d000a348c0fd8cc9021e342c11a80390e52012201cc00d004e351c0028d23021600246b481fb1992043c68582351ace064c0a98124800b00246b4800d0072037405c8005057e042c0838d73008e08dc6ba84bd09ea2acc5e28ab081bb009c22f8d46817300140138d470072042c00681071ae6011c11b84bd0212103c33a8198800b009c6a380390232342c677810b11c234ec0a58103014a00246b4837707fe13b46b880051ad900e601c800d02163ff469d823501ba359a01cc3ed001a00246b48cef004e351c0858553033e00e468580290276050c6b98047017219d420283fd027e124c08440b999de00246b4800d007204ec0a18d0b0052067c1f680271a8e042c1db8279017204fe6b98d6b06d232246b68ffb00762fcc664413b833e009c6a3810b03220ba46b3813b024b34ec06ec2af0462358a03accc9004201141f68c4906160c3418483071fe235b46b582bf18ee037201cc0091ad2042c000802d815e4042006c0091ad2009c6a3845f03fd0026004836f1ae50026677800d001233241d0802d00ee438c32585b31c6a11143274009801a33246b28cef034e0e842e0866b0bce00241078d75047a358a006ccef00ea00e401b8d511a1635cc24d800d065e0742006cd7309360e84016810b1f6e01dc09285d50c9a34540068332824b0e8404b80271a8e042c2e0866b0c9e0f240a1846f032502668708d2280eb35cc085806500ea01dc67781f51aa20e8404c864d1a2a0bfc0e840998742025c2e0866b038e193a03bc3ad018d003600680cb037501d66b9800119de0e840168097004e351c0858d6503f213ec03a8d3b01320f2c3348e350c9e01dc0a1820b041e064c0c88d630b1e06846fa8343027e342a04cc3a9074e0eac6b58d6d18be35c203ac3a1021601d400482071ae901d63348e350c9e050c0a580e11a15009e085802719920264691810d1a1601cc0fd80371ad635a46b782ff06c6000405088471a7602b40cd8cef028e0e8403a843b0249))) (q (q (ReplayFast.packedGroup 6 0x1a7c6774005801a0fb400d8d47003a04840028190801b0fb400d8d47003a002c6b680191a16000c0a180171992008c8708121004a022405d8d3b001a11ec6b88d6f057e05cc215809d1a6100361ef800c802f0fb400d8d47003a002c00c8c471892047c08388e10206061c5eb8d3b0022019400b90a3081e10dc00d8d47001635b4001847b1ae235cc21580470fc900760058d6d1ad60c141d7801b1a8e348c019801d07da0fbc6b8812b08f6065c0ca8143006a31941b08001002e35bc6b9803903ce031a01ac02919dd00760058d6d1ad6348c00e8035060a0ebc1a640358032342c0058d6d060a0ebc00186530cae3a146f583892116359c121823b09a100ce6648d6b04de00646858023001635b46b580031ade027402b85b11cb638da00ecd231ade002c6b6801b1a8e0e641ca8cef1ad2010465c8d3b003a027422f8cc8803b0064685800b1ada35ac1d780510036351c036800308be332415f802300ae01c42d8401b806633bc00e801b009a012c69180351991006e00d8d6f08ea02840058d6d076205b403680191a16000c0a88610806b048c632401d803635bc23a800b1ada000c00e8d6b006a35a4013837b199100761b0801d006a35a200ec00b1ada0c1400d8d6f08ea02841d88003072a009c1e48cc90cd6007474f8346806b0d840198cef003635bc23a80a102da000c1be81250bea00f40c2401d8036113c00c804907de011401a401b9ae2006c6b5801d029a35ba00ecd71003635ac0058d6d075e0c1400180191a1600746b780a1006e002c6b6801b1ad638dc74f8160806700640198d0a806f059c0b4814080433a140f08c68803b35bc66480a100461a3a00dc3f700420072005c0191a16006c6a3800b19de00ce0a78028801735bc00d8d471e8a35a400c8d0b001600cc1f683f707f635ac69183a906c617146f6902a8067002c6b7801b1a8e00646858033006e35ac6fe84ed18be10841bd8d3b1fae332201bc00b0036006401b8cc903ba03d402d853a806f35bc00d8d4708ee000c6b783a900a2002c00d8d470032342c01b8d3b00b710bc32a8392806f01a40b3814503dd002e00d8d471ade028400c8d0b000635c40b684751a0a3d146b480030bea17c43428067205233240058d6b06f613b2005c5f100ce00cc0018f451ad217d4342902919923a7c6b8801b1a8e00647028049008a002c01ac15d1a4500ce7a28d6906c20d8c2768d6a8037000c6b7805b003600cc6b5876b006a348c7a28d69199240a4004c6851ade332404e804b0012359c0ba81ff00ee08c405c4035824200dc083403380063d146b4801b199240a4342809d0096016c0198d23011234ec034803502e6302c6b84035875239ca019c3a900b600940018f451ad2006c66490290b6239a4342809d009633ac6b8847b08ca34ec034816f1ce5009600c8d0b014a029c04c401b803633bc7a28d69006a04ac032836106f635ac6b982ff075200cc0128348806704ac00d8cef006a01941bd8d6b07523d146b482ff00a235cc1b080191a1632e469d8069015200cc0b9816f1ae208246914031806a00646858d690062000c702802500fe32e404081431a76389c05487db064e033a02dcf451ad2000c03385b120523324095805a80cf0fb47a28d691cb639a47028d6b07ee01d46b8405b87da006c6778f451ad200646858003006a31941b0837b1ad635cc02882ff1c0a0ea40128cb91a7601a4054810f0066348c0b983fb1ae1006e7a28d6900b60fb400d812b00ce35ac6b78029012e0e8470283a906c6050c74f866b096e064a033c12d00b60ff469183f71ae20fb46b783ab00e5006e02d806f1e8a35a40018cc90122006c1fb8d7100ea37ac2db811a803733241f68f451ad2006468580031ad630dc0b285b11cb639a42e2808d037e3fdc00d405b8032342c02d8d3b029600a202dc0891a4643946b881770032342c053804d00ce3d146b48031000635bc04b8093075635ac276836106f638cc02d409386c60ea467583ef0bc6196c2e24089816e438201ec1430d3d00ee2308056805335bc04b80191a1600a4001803b199200f46b68beb17e100f601d8cc9015a35bc00c8d0b0052000c01e8089057e024a01dc0ad1ade0064685800300760df422f81fb1a8e048c691811702d20e6423b8094815b35bc00c8d0b0052000c6b4860b0c9e33242e08e9f0ba602b41f480ce815b006468580a70152348c69d8123184e23840e48d6a81270e8c071408986ee13b203ac0191a16000c1f683fd01ee348a01ec3ed000600f41b0837706fa35ac6648d6f05560ea4044403d9d2e35bc03a803d199101d603a8d6b07520fb400180191a1600a404b8057011316c472d834a807b0c2401e407586120d8401e82be80e7019c00c8d0b0006029c0bb8be680930fb41f7804511c2348a022c3ef026100f601d833a80431a8c6b4846f1ade008423e803d19920dec095841d185a0d7201ec003004e3a5c6b640219ad2006468583e9004100de28681fe804335bc6a380a10032342c6b4803108de000c0108d7102da00dc664837b09da35b41ca809519de31940918d23143a050c0ee4037814211bc00c8d0b000640a401385b71ada16742768185081e10440a1814f0fa633bc757800e804335a42378d6f0006008469180371992009c6b6907b081e10443e9822d008e35ca01bc37b0246) (ReplayFast.packedGroup 6 0x73c7d6405780ae00044c5405795d6017c13f805703a601845758007182e00b2030c043002629f404240358a8a0b4c887803517ca15f406d829880b30c94006404390c22b14225887280470a4c00340058026008c29b8c8b000a0034648836f06d2320419f8c82800b32440028c6d1916010c23780230a6e14d427d837b06fa320c6408079000607c461f849b00be2e8a011c023008700142b64023800a07fc0118c9100be14d4040402399220014636802309f6322a011cbc100c20d840f28539000a026c29b8c8b0402022c2eb85b90c3616ec129805920ce082c011804281170d8402f84ce80c314dc006808b06ea0182045c37306de2f22030c33919410016030851d0a360012040c4f110323252030c5351922017c084405d8806003201ac54305a63832006c00d132900a616882690506188431f82e3089200a2006c08b001900a6168862b0c7e1b1c609803505c2306c04f845b0101007e051805c801b2a0c000805f001a3a2c0e6802d0d621a1c00f896900c2311200fca83001a3a2c00f802900be39847d888d90a7a06b474581cd005a1adc2d486b10d2a1a1c02f8a8d188a023453990490736113455f86a4811b00b429e81270d5d00a602f80ea803f3a2c0e6802d0d621a1c02f8abb003e3112006ca830026003424b805f03b600a2006c84d089a00043748969011a204c006895a811b00044b4884d089a017c046858f057a06340c1408d8002072c4578969109a113449d824b039e256a044c78302f60b3407240439bca010c672407181a61b0a012c0251d6901267388c1b07720b4413485cd0b9216b417082e31d8a380c04f816d00e100ae39a8b6518360b4461c8e7107720b8404f816d00fd009e5208049157a004c51f8a25011a0254523802d0d6e16a43588695008e009c522802b147214fc5219049149100ae51f8001004e2914512808d012a291c01686af1b9a1adc2d486b10bb618cc3108687008e01241058701127e3c7c2038cbf0d12100c5248799025e0e0450b80fd1f9637cc06080890d660f0418e802b074901260468033012228fc0138a45119e291c66580488123023404a8a47005a1ac431080010122018a04ac0330119024e1018e92811b02345204091a0ca24fa046c08b000e291a045cf110025009e5208001214e291c009884d147e24fc003805f005a1ac428a84c1119d00360068026811300341404081801a184203fc00d1ca101ee00690de80ef00340f14075801a3962039c00d205901c60068c9a80df00342ca406d801a15e2035c00d0b2d01a6006859280cf003434d40619ea20c8c0be405b931221344c34057931624347d88b6e805f01ec017405180023c3a026c4130025012e5df80611d710036006804b0d6200b402686f5088e1bda026c04b0d623724006404b800218cc0258ddf0dd9012e31984471bbe1baa006c04d0026003400084050826161c6d1804b0e061b4c3908ddf0c6a177c8858ed10ded0036009804d081e104c01f805100ae0af40c6800d00b61b8c22386e080b701b402d856509860efc73c8dd280b72ea45db805b0e121cac393872f0e1a1ab419184c70bb9016e036806b088e1c1c38887191d1a1c5202bc05b088e04f2028c05100ae016e36e844b0e19015e207803f00a2101439086ed00da01ac399854300ae1c9c426872b0e5e2a94365405780d201ac0d98bb880a3103c01f8da30826012e02584470da1012e065804a809b1cc4223871c80971d146ef4049800224fa022c4c500830004396403d92d2017c60a403b800225e201cc46f0025009e02f8ebd09ca073c35b84450c5e347422585a9004e13f201bc4c509f900d62a380f2805326f47458029006703b40094029950600a4016403180c606b47e5402d808e157a014c1a90d61009e05183ab03e500960d6800e80431014009401d909a004a00dc4af094e12340e04019888e1f2200bc11d0059003663280b08017103c0094009859a06aa002c2372121000e00480191a1600346648023000a006c6a3800b1ada01b400183771ade35cc6b49029004e16c42e78c690842142c6b884551dc900260068cc9001235a4078801d1ae2005c00c8d0b001a33240118005000612d403a401d802e0fdc00240179ade002c6b680091ad20034664800306e240a401385b10b6611bc2e7802118d211446b84009800a0c1c00483ed06ad00266b78d73001a33240028375218200241fe8d228013000c0068cc91ae60dd400c8d0b004602740048056801b001400d8d4700160064685800306f604ac22f8c6519de0e7400080290eee03343d94005800a35ac0058d6d0032342c0018d6f030240fc32d85bb001a332401181b8801b00340a1802919de006c6a38181002e062c0aa815b17be002c6b680051ad640fc3298e471ade04cc22f80311ae5005e006801b1a8e050c0148cef02aa056c6b7801d188e312400b809d014633246b28bdf0116428a00bc00b1ada00146b5903f0cb616ec006801b1a8e050c0148cef02b605546b7801d0032342c0018feb19922f7c851808104be00e2006c005003a35ac00d8d47001635b400c8d0b000635bc0068de719920afc011809d007500366b780051ad6002c6b6846f001a07746778097073205346f0400d9ade002c6b68d6b075e332415f800b1ada006468580030046027401380571ad216ec2da83c90732)) (q (ReplayFast.packedGroup 6 0x1abc6e686bb0b9a001400f80010006004c53e8027008a398401b81ad058610f400c803b1be6022405f802d0d6e16a43588687008e000c14e8b55188a0c6c1cf80c5005e13f47d384e303d9011601686b1000a000435b85a9008e25f44c0804f12d100ee00f80030076010653e80128077000c00f82c3005a1ac43198621008e009c5a78089007500de396806716b1007e00781ad0002007a002c0010009007e0238054800b00b43588005035a011c3438c1512d2011c03e4005803e00b43588005003210ec01380010006003c16186330c42011c21e895d01122b4a002c003001e0b0c26e80050025009601686b10c661884023896914620224588401f8a1e000e001803701a6007c0098001005a1ac43109015004a25a200fc013000600dc13280d3008e00b43588687182a06b4619800e800700dc02080d3005a1ac43108687008e0004001801f188a376c1f488fc803f01044938003803e00dc0698041005a1ac43108687008e37cc041801f006e034c01686b10c423ad40db80411be618cc34386af008e0a4c29e8079008a000c49040458a7a00b435886950d5e120c2728e3120623ee42278423079e0e042188018800707ac00180d10d6602a403b401f806e034c0008041117a22e40f5800312d2034c01686b70b521ac434a804705260b747b08e7f003e073a020c03701a600b435886950c661a1c0238515008a01040008969007a311427284e7036a06bc379899f03d6000c6338a79040a180c1cd83011d0a01b41c38271026a0ada020c03701a6011c01686b10a2a0102022c0370002034c01680470d62145434a8f2112d100de01b80570092011c7d88044809300dc02b804919963efc0d9826b1d65012602b8044806f00dc4668049006f015c02281cd005a1aec2e686b70b52011c02b8071125600dc12782e70142140a01bc0570002073401686b10c661aec2e6807104d6022c3108df30102011c34380851cc206dc0d886e7125601a435b85a900ea01ec02d8037077623c202dc057000202ac01686b10c4237cc04086e7008e39840db81b10d0e0214035861300de399449586330286139c5f086b3026e10ec02d407b9cae01ec281408b85960b8c0b382b2810b121424e83e900b50206061805a80f3121412c903080e307340238e61005a1aec2e686af1b9a1ac431980ab00cf050c16687831c3e39b481a8c99179e027c0548ce70bda184c30e8be1090e433202bc07100ae004c0e68047005a1abc00080810c421a1c03c80671be6020e494890107d23112040c8d7115a234c013853d024d01e603c88bc80af073402380710026145402b4079839a019c45640718d6200b40e64057800201c449e896f059a015c02385fd125d01c66638049039a019e02382cd00ad0116022802d0d761734000872d00c2111c4c08027022a22ca030c8b1127a04544b74045808a0b6c00080610192364a003c411000d0186011893880b724044c08ccb16b1015e3a889df1961014627282e118ea18fc32185110d2a16a40ea404f8d2a1a1c24180e9188901262238026800b001407d4043800a32ba015c00510e9001e0158006807f00041e94035809e1abc31486b10c42014401a805713c20fd40134035809e1aec3578dcd0f2201243d0402b807e00ac02180d3006a014650387f5091e2d1a01ac0d3006a3e743e5403580e2034c02786b10c4201440a186af0c5237343198421002611bc02d89e104d200d202dc0d300af013c3588621131d014662980ff1c1e20c2027ce191009010e02780430026001482f87291d5a138444b404f802629f4021c02b01a6017c00781ad0c1a2bea01cc43b003100ae009803f0056034c00689990996266c2c78039057a06346e78968807300fc0698f24805700fc069802b116e24d401f899b00be25a459d8ebc805700fc002858d01a60aec26e86790a0d00660308019147500a60af800c803300047878019009a010a00cc0390032004c78880428033004c59480510292010c00c80cb1f5a3e6c041861f0c42013c6e6863f080a00a4015401980321eda028c03300873eb40308aeb000e2bac021805703ae014202bc057003a010c040820515d6011c0308a51000239b44c4404380f2010c03382c315d600b435886330c42011c030805b1d6a06b4031808914a1016e03c800100b6015a03cc0010086019c161808115d600b43588687008e01e44b0909312e501e6575802d0d62011c319862100f2010a033c06111a22bac0238783005a1aec2e68bcf013e1b943578dcd193205b402b84f300120204274806681030204575802d0d7617343578dcd0d6218cc310804700ae13cc03080430286294c4858783179e002464c816d077200040428969041a3ad2040c08103d1021616687d9056a09c409b85ed0b4613aa040c04305862bac01686b10c661884023807980c2022463d405795d6015c0e58079010200044c4408195d63eb429e806100f2001c01686b70b521ac434a805f010200044c5904912c102060f4807998b62bac7d6853d00c2010c02b82c3000e00b435b85a90d621a54319862100be02245288a53209228a202bcaeb00c2001c02b8081010a01e4468890b1f5a1394004407995d601846658a5100f22db2042c08515d60184003802d0d62188475a8080810b074c575408180ae2bac0308001128625a445a80798496) (ReplayFast.packedGroup 6 0x1f0026001400380050002000c00e802306ba0022002c0050046004474440058022008c00e800b000a0194038801506b600040078d89001a362a003c01d0022008c0058071000d003e007883880073c4400140118826000a005c5870005001600782da8003000c0058003009a00146cd80170002369c02e8cd3180e321400880550006006c255856f0ccd001600b845f19a6001418382f90465005e00180130b0e005c23f8bd91b3a006474480628033000c00980170b0e11fc5ec8d9d0056366a00bc003080a0412000c02719a60094000801709da001200bc0171a9a008401390ef005211ec3408075003100a6000802502161062000c003004e00848778001080a042c741802519a6369c0028f8100ba0d642b780731b35008600180210216041c00180250216037a00bc0250002009c66981130222345c00b802907fa02f2012c0030216103c012800f0329009600184090002009c669810b1a9a044c08880251a2e238476880af01c215c47c240278006002c013802d00ee345c0859024805b000c01080030016000c085841901da041a013c0030216009c2c38405081e019474480151b3600ac6ce807106b500ae02f8da6804f003c0858194804b000c029810b0002044c0888d17002e02bc1f8866d081201b2011c40f0005007e0198002803b1014001400f8026000c2098078800f018c4d0800680130024033806100de3372004c00919be0034670400980d201ac6df4007999e00160318d9f00ce3672001c03b004a00ec0038001001e009c00e80050056000c004801f005e00c421d82cd0586004c22080230ef63e4409780bf019622040234023859a008c24184e502f603bc31f86c7179e2efc2c0824f0a8605b4016807f08060eac1d8805b1ca9007e22380098056000c00284e5004e007400f8035001200e416180130102016c201803d0a86012a015c027003a0014015801f006a002401c826b0586137c028824701260352015c01d088e0114018401d804e001402782cd04d604e400740058092004c01b80050012007401d4005806e000400f884d000600140154037800200dc002884d0006111c01d843b00ae010c018802b838a003a002c027000200ec015801f003a0014004401d806a004c21e805700850016002820b003a000c0d9803f1c2100ae03d803b0056004c021843b00ad00ae015807d003a000c020801300b2011c0658ec30c4a16fc04182470c45020e284800f09c63c82015c31b035a3d9c001832700550166426841100b10206241808109fa3954350839b1f8902061cf8bb280e70be405a406380e6018c0378cd280e701cc66a404f8002013a036cd9b19a601b46ce407580ea3682003c007088e001202cc059000501f6223803080f7000401b405580aa036203ccf43080a103c61a800100f2038468c807b1a222684689806f1a2d01ee0308d1680f33d0c0008079082630d43ae40799e8600ea03bcd2b021a353203acda50856350a039c06b1b4d01c620e81f709f100361b1800c80df0da4006406d86ce0032035c36b001901a61b8800c80cf0dd4006406386da0032030c36f0019017e1b2800c80bb0dcc006405b898e003200cc4350031015e2b2801880ab125c06b404f803e00de223802e804f009c2238036805706cc018400f801e111c0154045957a0112001c0030201012600183d6808f000c043404580060422020c00302c500fe00180b2807b000c073403b8006208a01cc0031fc900de0018a46806b000c5684031800623ba017c00312d900b60018adc8057000c5874027800628d2011c0030e35007e001897e801f000c5a94009800623fa003c003162d00165ad8003802600140048003000e018c0d6800f1d6a172435d855d0abe22ac265805c8013000c0038063035a003c4268e8f1421001e001802d0d6218840d1800e800b000c007805f0061000e0018007003e001401189e0800b001c001875b005a1aec2e686af1b9a1ac43198621008e001c001801f147e003c0028b46800f00240078003003e00d40098009000d007e00f80259e86004a004c01f0026003c01686b100120af4394818d058e03ba004c025001e007c004802d0d62188435d85cd0d5e37343198047000900960018f92803f000c43b400f82d600043b080130002007c0e580251166003c396896909ca073c6e8824704960b1c2128026804b004c00f800f00021cb44b48e190d7617343578dcd0a7a072c00081cf177e091c1638425088e018200fc00100060f4a007c0030026213401f40098006145a002c0671d69000e0e6801f000a000c007802b088e0094023802d0d621a1c622831f0656305429e86af1b9a1a5410a819d04e200245198bbf055a39fa004c02d0d7617343578dcd008e32647f98bcf0012121c1dc809f02da1c5c03a4025889221a41618001004900ae00f802b088e2c42015c047005a1ac4343801f0c42311484983e91be600044b7400f803e00b435886210d0e011c001802f001e06b475a803d011e000c0e18b6b04e6011c01686b10d0e06b424f8481160a15440158038805f00b43588687008e000c60a81ad001f0104007401f800a00b43578dcd0d6e16a402380030416007c567870b15a614f45668f3d1c623d842728bbf001205e4039401f808e00b435886210c66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26351 : (runProg 6 (evenMask 217) (s26351,get4 s26351 0) p26351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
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
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h51 h64 h79 h84 h87 h92 h93 h102 h104 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s26351 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4902 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5491,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2241,Z6188,Z2241,Z2241⟩,Z3498⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5020 u106 106) u127 127),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5660 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2507,(R (R Z6538 u28 28) u92 92),Z2507,Z2507⟩,Z3756⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5276 u106 106) u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u1 Z1666 1),(R Z5741 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7001,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4429 u106 106)⟩,⟨⟨Z775,(R (R Z5381 u106 106) u127 127),Z775,Z775⟩,⟨Z1871,(R Z5839 u117 117),Z1871,Z1871⟩,⟨(R (R Z3235 u61 61) u64 64),Z7659,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4796⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4949,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z5593 u51 51),Z1114,Z1114⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,Z3564⟩,⟨⟨(R u7 Z343 7),(R Z5048 u51 51),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1388 u92 92),(R Z5686 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6610 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3827⟩,⟨⟨(R u108 Z579 108),(R (R Z5303 u51 51) u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1723,(R Z5758 u106 106),Z1723,Z1723⟩,⟨(R u121 Z2955 121),(R (R Z7205 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4555 u106 106)⟩,⟨⟨(R u65 Z843 65),Z5415,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R (R Z5859 u117 117) u127 127),Z1937,Z1937⟩,⟨Z3325,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3325,Z3325⟩,Z4832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4985,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5612 u51 51) u106 106),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6364 u28 28) u92 92),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3616⟩,⟨⟨Z443,(R Z5211 u102 102),Z443,Z443⟩,⟨(R u126 Z1545 126),(R Z5707 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2664 u116 116),(R (R Z6754 u28 28) u92 92),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3875⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5343,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5775 u106 106) u117 117),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u57 Z3022 57),(R (R Z7356 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4683⟩,⟨⟨(R u84 Z894 84),Z5451,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2042,(R (R Z5990 u28 28) u92 92),Z2042,Z2042⟩,⟨Z3375,(R (R Z7810 u104 104) u116 116),Z3375,Z3375⟩,(R Z4856 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5004 u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1221 84),Z5640,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2427,Z6468,Z2427,Z2427⟩,Z3665⟩,⟨⟨(R Z489 u106 106),(R (R Z5258 u102 102) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5725 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z6867 u116 116),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R Z4211 u102 102)⟩,⟨⟨(R Z702 u110 110),(R Z5365 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1818,Z5804,Z1818,Z1818⟩,⟨(R u108 Z3103 108),Z7538,(R u108 Z3103 108),(R u108 Z3103 108)⟩,Z4748⟩,⟨⟨(R (R (R Z942 u20 20) u23 23) u51 51),(R Z5467 u106 106),(R (R (R Z942 u20 20) u23 23) u51 51),(R (R (R Z942 u20 20) u23 23) u51 51)⟩,⟨(R u121 Z2126 121),Z6100,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3428,(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4926 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5500 u51 51),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u108 Z2276 108),Z6204,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3505⟩,⟨⟨(R u7 Z304 7),(R Z5032 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1336 u92 92),(R Z5664 u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u57 Z2525 57),(R (R Z6548 u28 28) u92 92),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3778⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5287 u51 51),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5745 u51 51) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z7072 u28 28) u92 92),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,(R Z4475 u106 106)⟩,⟨⟨Z796,Z5391,Z796,Z796⟩,⟨Z1894,(R (R Z5843 u51 51) u117 117),Z1894,Z1894⟩,⟨(R u126 Z3303 126),(R (R Z7733 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4801⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4955 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1123,(R Z5600 u102 102),Z1123,Z1123⟩,⟨(R u46 Z2304 46),(R Z6276 u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3572⟩,⟨⟨(R u1 Z392 1),(R Z5055 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u92 92),(R Z5693 u51 51),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2608 u116 116),(R Z6636 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3835⟩,⟨⟨(R u108 Z587 108),(R (R Z5309 u117 117) u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1730,(R (R Z5763 u51 51) u106 106),Z1730,Z1730⟩,⟨(R u121 Z2959 121),(R (R Z7250 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4571 u51 51) u106 106)⟩,⟨⟨(R u65 Z856 65),(R Z5433 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),(R (R Z5864 u51 51) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3335,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3335,Z3335⟩,(R Z4838 u102 102)⟩⟩,⟨⟨⟨Z87,Z4989,Z87,Z87⟩,⟨Z1196,(R (R Z5616 u106 106) u127 127),Z1196,Z1196⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6412 u28 28) u92 92),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3632⟩,⟨⟨Z454,Z5219,Z454,Z454⟩,⟨(R u29 Z1554 29),(R (R Z5711 u102 102) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2680,(R (R Z6808 u28 28) u92 92),Z2680,Z2680⟩,Z3883⟩,⟨⟨(R u46 Z656 46),(R Z5347 u51 51),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1788 u51 51),(R (R (R Z5779 u51 51) u106 106) u117 117),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u121 Z3046 121),(R (R Z7444 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4709 u117 117)⟩,⟨⟨(R u84 Z902 84),(R Z5455 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2052,(R Z6010 u104 104),Z2052,Z2052⟩,Z3382,(R Z4860 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5008 u102 102) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5646 u51 51) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6488 u116 116),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3690⟩,⟨⟨Z493,(R Z5262 u102 102),Z493,Z493⟩,⟨Z1640,(R Z5729 u102 102),Z1640,Z1640⟩,⟨Z2839,Z6911,Z2839,Z2839⟩,Z4265⟩,⟨⟨(R u7 Z710 7),(R (R Z5369 u102 102) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,(R Z5819 u117 117),Z1824,Z1824⟩,⟨(R u126 Z3197 126),(R (R Z7589 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4769⟩,⟨⟨(R u87 (R u84 Z950 84) 87),(R (R Z5472 u106 106) u127 127),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R u46 Z2154 46),Z6124,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3443,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4939,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R Z5507 u127 127),Z1082,Z1082⟩,⟨(R u108 Z2286 108),Z6224,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3522⟩,⟨⟨(R u7 Z335 7),(R Z5038 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1340 u92 92),(R (R Z5668 u106 106) u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u121 Z2547 121),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3799⟩,⟨⟨Z551,Z5292,Z551,Z551⟩,⟨(R u65 Z1700 65),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2939 57),(R (R Z7129 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4531 u102 102)⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z5397,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R Z5849 u117 117) u127 127),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R Z3315 u127 127),(R (R Z7738 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4807⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4960,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5604 u102 102) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2342 u110 110),Z6304,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3589⟩,⟨⟨(R u65 Z418 65),(R Z5197 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5699 u51 51),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2652,Z6664,Z2652,Z2652⟩,Z3859⟩,⟨⟨(R u29 Z609 29),(R Z5317 u106 106),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1736,(R (R Z5767 u106 106) u127 127),Z1736,Z1736⟩,⟨(R u121 Z2963 121),Z7262,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4583 u106 106)⟩,⟨⟨Z873,(R Z5439 u117 117),Z873,Z873⟩,⟨(R u7 Z1992 7),(R (R Z5868 u51 51) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,(R Z7771 u104 104),Z3351,Z3351⟩,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4993,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5626,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2402,(R Z6432 u104 104),Z2402,Z2402⟩,Z3642⟩,⟨⟨Z469,Z5239,Z469,Z469⟩,⟨Z1560,(R (R Z5715 u102 102) u106 106),Z1560,Z1560⟩,⟨Z2735,(R (R Z6842 u28 28) u92 92),Z2735,Z2735⟩,(R Z4007 u102 102)⟩,⟨⟨(R u46 Z665 46),Z5356,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1794,(R (R Z5783 u106 106) u117 117),Z1794,Z1794⟩,⟨(R u121 Z3059 121),(R (R Z7491 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4738⟩,⟨⟨(R u84 Z906 84),(R (R Z5459 u51 51) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2086 57),Z6036,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388,(R Z4865 u106 106)⟩⟩,⟨⟨⟨Z267,(R Z5012 u106 106),Z267,Z267⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5652 u127 127),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u46 Z2456 46),Z6500,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3706⟩,⟨⟨Z503,(R (R Z5267 u102 102) u127 127),Z503,Z503⟩,⟨(R Z1653 u92 92),(R (R Z5733 u51 51) u102 102),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6980 u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4291⟩,⟨⟨(R u7 Z719 7),(R Z5373 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R Z5827 u127 127),Z1831,Z1831⟩,⟨(R u126 Z3203 126),(R (R Z7594 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4782⟩,⟨⟨(R u84 Z999 84),(R Z5480 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2210 u44 44),Z6148,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3469,(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4944,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5589,Z1103,Z1103⟩,⟨(R u108 (R Z2290 u106 106) 108),Z6244,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,Z3546⟩,⟨⟨(R u7 Z339 7),(R Z5042 u51 51),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),Z5674,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2564,Z6576,Z2564,Z2564⟩,Z3806⟩,⟨⟨Z573,(R Z5298 u51 51),Z573,Z573⟩,⟨Z1706,(R Z5753 u106 106),Z1706,Z1706⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7135 u28 28) u92 92) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4543 u102 102)⟩,⟨⟨(R u1 Z814 1),Z5405,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,(R Z5855 u51 51),Z1928,Z1928⟩,⟨Z3320,(R (R Z7742 u28 28) u92 92),Z3320,Z3320⟩,(R Z4828 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4980 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5608 u106 106),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6332 u104 104),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3596⟩,⟨⟨(R u65 Z427 65),(R Z5203 u51 51),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1539 126),(R Z5703 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2660 u116 116),(R Z6688 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3863⟩,⟨⟨Z632,(R Z5326 u127 127),Z632,Z632⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5771 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7278 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4633 u117 117)⟩,⟨⟨(R Z887 u20 20),(R Z5443 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1997 7),Z5960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,(R Z7780 u116 116),Z3357,Z3357⟩,(R Z4852 u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4999,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1212 87),Z5632,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2413,Z6452,Z2413,Z2413⟩,Z3649⟩,⟨⟨Z480,(R Z5247 u102 102),Z480,Z480⟩,⟨(R u87 Z1584 87),(R (R Z5721 u102 102) u117 117),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6850,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4079 u102 102)⟩,⟨⟨Z689,Z5361,Z689,Z689⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5787 u106 106) u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7522 u28 28) u92 92),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4743⟩,⟨⟨Z915,(R (R Z5463 u102 102) u127 127),Z915,Z915⟩,⟨Z2105,Z6060,Z2105,Z2105⟩,Z3417,Z4869⟩⟩,⟨⟨⟨Z271,(R (R Z5016 u51 51) u106 106),Z271,Z271⟩,⟨(R u121 Z1276 121),(R Z5656 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2486 108),(R Z6516 u104 104),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3722⟩,⟨⟨Z519,(R (R Z5272 u51 51) u106 106),Z519,Z519⟩,⟨(R Z1657 u92 92),(R (R Z5737 u102 102) u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2888,(R (R Z6995 u28 28) u92 92),Z2888,Z2888⟩,Z4345⟩,⟨⟨(R u7 Z725 7),(R (R Z5377 u51 51) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1848,(R Z5832 u117 117),Z1848,Z1848⟩,⟨Z3231,(R (R Z7646 u28 28) u92 92),Z3231,Z3231⟩,(R Z4789 u106 106)⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5485,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u108 Z2221 108),Z6172,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3475,(R (R Z4897 u51 51) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4903 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5495 u117 117),Z1023,Z1023⟩,⟨(R u108 Z2273 108),Z6192,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3500⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5024 u51 51),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5661 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),(R (R Z6542 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5281 u117 117),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u1 Z1668 1),(R (R Z5742 u102 102) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7007 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4431 u106 106)⟩,⟨⟨Z777,Z5384,Z777,Z777⟩,⟨Z1879,Z5840,Z1879,Z1879⟩,⟨(R Z3237 u61 61),(R (R Z7688 u28 28) u92 92),(R Z3237 u61 61),(R Z3237 u61 61)⟩,Z4797⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4950,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,(R Z5597 u127 127),Z1118,Z1118⟩,⟨(R u46 Z2297 46),Z6264,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3566⟩,⟨⟨(R u7 Z344 7),(R (R Z5050 u51 51) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1389 u92 92),Z5687,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6612 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R u108 Z581 108),(R Z5304 u51 51),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1724,(R Z5759 u106 106),Z1724,Z1724⟩,⟨(R u121 Z2956 121),(R (R Z7217 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4563 u106 106)⟩,⟨⟨(R u65 Z851 65),(R Z5416 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u46 Z1939 46),Z5860,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3326,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3326,Z3326⟩,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4986 u51 51),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5613 u106 106) u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6404,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3617⟩,⟨⟨Z450,(R Z5212 u106 106),Z450,Z450⟩,⟨(R u126 Z1546 126),(R (R Z5708 u102 102) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2665,Z6755,Z2665,Z2665⟩,Z3880⟩,⟨⟨Z652,Z5344,Z652,Z652⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5776 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u57 Z3030 57),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4697 u51 51)⟩,⟨⟨Z895,Z5452,Z895,Z895⟩,⟨Z2044,(R (R Z5992 u28 28) u92 92),Z2044,Z2044⟩,⟨Z3376,(R (R Z7825 u104 104) u116 116),Z3376,Z3376⟩,(R Z4857 u102 102)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5005 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1223,(R Z5642 u127 127),Z1223,Z1223⟩,⟨Z2428,Z6472,Z2428,Z2428⟩,Z3670⟩,⟨⟨(R Z490 u106 106),(R Z5259 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5726 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R (R Z6876 u104 104) u116 116),Z2825,Z2825⟩,(R Z4215 u106 106)⟩,⟨⟨(R Z703 u110 110),(R Z5366 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1819,(R Z5806 u127 127),Z1819,Z1819⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7568 u28 28) u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,Z4749⟩,⟨⟨(R (R Z943 u23 23) u51 51),(R (R Z5468 u51 51) u106 106),(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨(R u121 Z2128 121),Z6104,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4927 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R Z5502 u51 51) u127 127),Z1076,Z1076⟩,⟨(R u108 Z2277 108),Z6208,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3517⟩,⟨⟨(R u7 Z306 7),Z5034,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1337 u92 92),(R Z5665 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u121 Z2535 121),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨Z546,(R Z5288 u117 117),Z546,Z546⟩,⟨(R u65 Z1694 65),(R (R (R Z5746 u51 51) u102 102) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2928 u104 104),(R (R Z7097 u28 28) u92 92),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R Z4513 u102 102) u106 106)⟩,⟨⟨Z797,Z5394,Z797,Z797⟩,⟨Z1897,(R Z5844 u51 51),Z1897,Z1897⟩,⟨(R u126 Z3304 126),(R (R Z7734 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4802 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4956 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,(R Z5601 u102 102),Z1124,Z1124⟩,⟨Z2310,Z6284,Z2310,Z2310⟩,Z3574⟩,⟨⟨(R u1 Z396 1),(R Z5056 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,(R Z5694 u117 117),Z1393,Z1393⟩,⟨(R Z2610 u116 116),Z6644,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3837⟩,⟨⟨(R u108 Z590 108),(R Z5311 u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1732,(R (R Z5764 u106 106) u117 117),Z1732,Z1732⟩,⟨(R u121 Z2960 121),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4575 u106 106) u117 117)⟩,⟨⟨Z859,Z5435,Z859,Z859⟩,⟨(R u7 Z1986 7),(R (R (R Z5865 u51 51) u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3337,(R (R Z7767 u28 28) u92 92),Z3337,Z3337⟩,(R Z4839 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4990 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,(R Z5621 u117 117),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6416,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3633⟩,⟨⟨Z456,(R Z5221 u127 127),Z456,Z456⟩,⟨(R u29 Z1556 29),(R (R (R Z5712 u51 51) u102 102) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2683,(R (R Z6839 u28 28) u92 92),Z2683,Z2683⟩,Z3884⟩,⟨⟨Z657,Z5349,Z657,Z657⟩,⟨(R Z1790 u51 51),(R (R Z5780 u51 51) u106 106),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u121 Z3047 121),(R (R Z7447 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4711 u117 117)⟩,⟨⟨(R u84 Z903 84),(R Z5456 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2053,(R Z6012 u104 104),Z2053,Z2053⟩,Z3384,(R Z4862 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5009 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5647 u117 117),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6492,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3691⟩,⟨⟨Z496,(R (R Z5263 u51 51) u102 102),Z496,Z496⟩,⟨Z1642,(R Z5730 u102 102),Z1642,Z1642⟩,⟨(R (R Z2848 u23 23) u51 51),(R Z6912 u104 104),(R (R Z2848 u23 23) u51 51),(R (R Z2848 u23 23) u51 51)⟩,(R Z4271 u102 102)⟩,⟨⟨(R u7 Z713 7),(R Z5370 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R Z5822 u127 127),Z1825,Z1825⟩,⟨(R u126 Z3199 126),(R (R Z7590 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4773 u102 102)⟩,⟨⟨(R u84 Z952 84),(R Z5476 u51 51),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6128,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3446,Z4886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4940,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5508 u127 127),Z1088,Z1088⟩,⟨(R u108 Z2287 108),Z6232,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3524⟩,⟨⟨(R u7 Z336 7),Z5039,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R Z5669 u106 106),Z1341,Z1341⟩,⟨(R u121 Z2548 121),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3800⟩,⟨⟨Z557,(R Z5294 u117 117),Z557,Z557⟩,⟨(R u65 Z1701 65),(R Z5750 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2941 57),(R (R Z7130 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4535 u51 51) u102 102)⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5398 u51 51),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5851 u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3317,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3317,Z3317⟩,Z4810⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4961 u51 51),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5605 u102 102),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z2344 u110 110),Z6308,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3591⟩,⟨⟨(R u65 Z421 65),(R Z5198 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5700 u51 51),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2655,Z6672,Z2655,Z2655⟩,Z3860⟩,⟨⟨(R u29 Z615 29),Z5318,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1738,(R Z5768 u106 106),Z1738,Z1738⟩,⟨(R u121 Z2964 121),(R Z7263 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4587 u106 106) u127 127)⟩,⟨⟨Z882,Z5440,Z882,Z882⟩,⟨(R u7 Z1993 7),(R Z5869 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,(R Z7774 u116 116),Z3352,Z3352⟩,(R (R Z4849 u102 102) u106 106)⟩⟩,⟨⟨⟨Z141,Z4995,Z141,Z141⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5628 u117 117),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2404,Z6440,Z2404,Z2404⟩,Z3644⟩,⟨⟨Z472,(R Z5243 u117 117),Z472,Z472⟩,⟨(R u29 Z1566 29),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z6843 u28 28) u92 92) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4011 u106 106)⟩,⟨⟨Z679,Z5357,Z679,Z679⟩,⟨Z1799,(R (R Z5784 u106 106) u117 117),Z1799,Z1799⟩,⟨(R u121 Z3060 121),Z7492,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4739⟩,⟨⟨Z908,(R (R Z5460 u102 102) u117 117),Z908,Z908⟩,⟨(R u57 Z2095 57),Z6048,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3390,(R Z4866 u106 106)⟩⟩,⟨⟨⟨Z268,(R Z5013 u106 106),Z268,Z268⟩,⟨(R u121 Z1265 121),(R (R Z5653 u102 102) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2458 46),Z6508,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3708⟩,⟨⟨Z512,(R Z5269 u106 106),Z512,Z512⟩,⟨(R Z1654 u92 92),(R (R Z5734 u102 102) u117 117),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2878,(R Z6990 u116 116),Z2878,Z2878⟩,(R Z4309 u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5374 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,(R (R Z5828 u51 51) u117 117),Z1834,Z1834⟩,⟨(R u126 Z3204 126),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4783 u127 127)⟩,⟨⟨(R u84 Z1002 84),Z5481,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2212 u44 44),(R Z6152 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3470,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4945,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5590,Z1105,Z1105⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6248,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3547⟩,⟨⟨(R u7 Z340 7),Z5044,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),Z5677,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2576,Z6580,Z2576,Z2576⟩,Z3821⟩,⟨⟨Z574,(R Z5299 u117 117),Z574,Z574⟩,⟨Z1712,(R Z5755 u106 106),Z1712,Z1712⟩,⟨(R u121 Z2949 121),Z7179,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4545 u102 102)⟩,⟨⟨(R u1 Z817 1),(R Z5407 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u46 Z1929 46),(R (R Z5856 u51 51) u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3321,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3321,Z3321⟩,Z4829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4981 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5609 u106 106),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6348,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3613⟩,⟨⟨(R u65 Z428 65),Z5205,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R (R Z5704 u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2661 u116 116),Z6708,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3864⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5340,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5772 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z3018,(R (R Z7322 u28 28) u92 92),Z3018,Z3018⟩,Z4649⟩,⟨⟨(R Z888 u20 20),(R Z5444 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2033,Z5964,Z2033,Z2033⟩,⟨Z3359,(R (R Z7789 u104 104) u116 116),Z3359,Z3359⟩,(R Z4853 u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5000,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 (R u84 Z1213 84) 87),Z5635,(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,⟨Z2418,(R (R Z6456 u28 28) u92 92),Z2418,Z2418⟩,Z3651⟩,⟨⟨Z483,(R Z5248 u106 106),Z483,Z483⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5722 u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2809 126),(R Z6851 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4081 u106 106)⟩,⟨⟨Z692,(R Z5362 u127 127),Z692,Z692⟩,⟨(R Z1815 u67 67),(R (R Z5788 u106 106) u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7525 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4745⟩,⟨⟨Z917,(R Z5464 u106 106),Z917,Z917⟩,⟨(R u121 Z2121 121),(R (R Z6064 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3422,Z4870⟩⟩,⟨⟨⟨Z290,(R (R Z5017 u106 106) u117 117),Z290,Z290⟩,⟨(R u121 Z1277 121),(R Z5657 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2487 108),Z6524,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3742⟩,⟨⟨Z522,(R (R Z5273 u106 106) u117 117),Z522,Z522⟩,⟨(R Z1658 u92 92),(R (R Z5738 u51 51) u102 102),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2897,(R (R (R Z6996 u28 28) u92 92) u104 104),Z2897,Z2897⟩,Z4347⟩,⟨⟨Z758,(R (R Z5378 u106 106) u117 117),Z758,Z758⟩,⟨(R u108 Z1853 108),(R (R Z5834 u117 117) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7650 u28 28) u92 92) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4791⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5487 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z2222 108),Z6176,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3488,(R Z4898 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4921,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1032 29),Z5496,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u108 Z2274 108),(R (R Z6196 u28 28) u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3501⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5026,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5662 u102 102) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2515 57),(R (R Z6544 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3775⟩,⟨⟨(R Z543 u67 67),(R Z5284 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u1 Z1672 1),(R (R (R Z5743 u51 51) u102 102) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7043 u28 28) u92 92),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4453 u117 117)⟩,⟨⟨Z780,Z5387,Z780,Z780⟩,⟨Z1885,Z5841,Z1885,Z1885⟩,⟨(R u126 Z3301 126),(R (R Z7691 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4951 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R (R Z5598 u102 102) u106 106),Z1119,Z1119⟩,⟨(R u46 Z2299 46),Z6268,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3568⟩,⟨⟨Z387,(R Z5051 u117 117),Z387,Z387⟩,⟨(R Z1390 u92 92),(R Z5688 u51 51),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2596,Z6628,Z2596,Z2596⟩,Z3830⟩,⟨⟨Z583,(R (R Z5306 u51 51) u127 127),Z583,Z583⟩,⟨Z1726,(R Z5761 u106 106),Z1726,Z1726⟩,⟨(R u121 Z2957 121),(R (R Z7248 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4565 u106 106)⟩,⟨⟨(R u65 Z853 65),Z5431,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1947 u54 54),(R Z5861 u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3327,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3327,Z3327⟩,Z4835⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4987 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1177 87),(R Z5614 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6408,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3619⟩,⟨⟨Z452,Z5216,Z452,Z452⟩,⟨(R Z1547 u93 93),(R (R Z5709 u102 102) u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2677,Z6770,Z2677,Z2677⟩,Z3881⟩,⟨⟨Z653,Z5345,Z653,Z653⟩,⟨Z1765,(R Z5777 u106 106),Z1765,Z1765⟩,⟨(R u57 Z3031 57),Z7367,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4699 u51 51)⟩,⟨⟨Z897,(R Z5453 u127 127),Z897,Z897⟩,⟨Z2047,Z5996,Z2047,Z2047⟩,Z3378,(R (R Z4858 u102 102) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z5006 u102 102),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u84 Z1226 84),(R (R Z5643 u51 51) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6476 u104 104),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3672⟩,⟨⟨(R Z491 u106 106),(R Z5260 u102 102),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5727 u51 51) u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2827,(R (R Z6891 u28 28) u92 92),Z2827,Z2827⟩,Z4221⟩,⟨⟨(R Z704 u110 110),(R Z5367 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1821,(R (R Z5810 u51 51) u127 127),Z1821,Z1821⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7578 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4750 u127 127)⟩,⟨⟨(R u84 Z947 84),(R (R Z5469 u106 106) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 Z2141 46),Z6112,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3437,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4932 u51 51),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z5503 u117 117),Z1077,Z1077⟩,⟨(R u108 Z2278 108),Z6212,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3519⟩,⟨⟨(R u7 Z315 7),Z5036,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1338 u92 92),(R Z5666 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u121 Z2541 121),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨Z547,Z5289,Z547,Z547⟩,⟨(R u65 Z1695 65),(R (R Z5747 u102 102) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7108 u28 28) u92 92),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R (R Z4515 u102 102) u106 106)⟩,⟨⟨Z800,Z5395,Z800,Z800⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R Z5846 u51 51) u127 127),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 Z3305 126),(R (R Z7735 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4803 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4958,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,(R Z5602 u102 102),Z1125,Z1125⟩,⟨Z2334,(R Z6288 u116 116),Z2334,Z2334⟩,Z3575⟩,⟨⟨(R u1 Z398 1),Z5195,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u29 Z1458 29),(R Z5697 u127 127),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2611,Z6652,Z2611,Z2611⟩,Z3854⟩,⟨⟨(R Z593 u92 92),Z5314,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1734,(R Z5765 u106 106),Z1734,Z1734⟩,⟨(R u121 Z2961 121),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4577 u106 106)⟩,⟨⟨Z864,Z5437,Z864,Z864⟩,⟨(R u7 Z1987 7),(R Z5866 u51 51),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3339,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3339,Z3339⟩,Z4843⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4991 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1198,Z5622,Z1198,Z1198⟩,⟨(R u46 Z2370 46),Z6424,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3635⟩,⟨⟨Z459,(R Z5236 u102 102),Z459,Z459⟩,⟨(R u29 Z1557 29),(R (R (R Z5713 u102 102) u106 106) u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2689 u20 20) u51 51),(R (R Z6840 u28 28) u92 92),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,Z3885⟩,⟨⟨(R u46 Z659 46),(R Z5352 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1791 u51 51),(R (R Z5781 u51 51) u106 106),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u121 Z3048 121),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4734⟩,⟨⟨(R u84 Z904 84),(R Z5457 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2055,(R Z6024 u116 116),Z2055,Z2055⟩,Z3385,(R (R Z4863 u51 51) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5010 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5649 u117 117) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z6494 u28 28) u92 92),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3696⟩,⟨⟨Z497,(R Z5265 u102 102),Z497,Z497⟩,⟨Z1646,(R (R Z5731 u102 102) u127 127),Z1646,Z1646⟩,⟨(R (R Z2850 u23 23) u51 51),(R Z6957 u116 116),(R (R Z2850 u23 23) u51 51),(R (R Z2850 u23 23) u51 51)⟩,(R Z4275 u106 106)⟩,⟨⟨(R u7 Z714 7),(R Z5371 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1828,(R Z5824 u117 117),Z1828,Z1828⟩,⟨(R u126 Z3200 126),(R (R Z7591 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4774 u106 106)⟩,⟨⟨Z958,Z5478,Z958,Z958⟩,⟨Z2189,(R (R Z6132 u28 28) u92 92),Z2189,Z2189⟩,Z3447,(R Z4888 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4941 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5587 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2288 108),Z6236,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3528⟩,⟨⟨(R u7 Z337 7),Z5040,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5670 u106 106),Z1358,Z1358⟩,⟨(R Z2556 u117 117),(R (R Z6566 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3803⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5295,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R (R Z5751 u102 102) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2946 57),(R (R Z7131 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4539 u102 102) u117 117)⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5400,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1925,(R (R Z5853 u51 51) u117 117),Z1925,Z1925⟩,⟨Z3318,(R (R Z7740 u28 28) u92 92),Z3318,Z3318⟩,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4962 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5606 u102 102),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2345 u110 110),(R (R Z6312 u28 28) u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3593⟩,⟨⟨(R u65 Z422 65),Z5200,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5701 u51 51) u127 127),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2657,(R Z6680 u104 104),Z2657,Z2657⟩,Z3861⟩,⟨⟨(R u29 Z618 29),Z5321,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1741,(R (R Z5769 u51 51) u106 106),Z1741,Z1741⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7266,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4601 u51 51)⟩,⟨⟨Z883,Z5441,Z883,Z883⟩,⟨(R u7 Z1995 7),(R (R Z5870 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z7775,Z3353,Z3353⟩,(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4996,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5629,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2405,(R Z6444 u116 116),Z2405,Z2405⟩,Z3645⟩,⟨⟨Z477,Z5244,Z477,Z477⟩,⟨(R u29 Z1569 29),(R Z5719 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z6846 u28 28) u92 92) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4057⟩,⟨⟨Z680,(R Z5358 u51 51),Z680,Z680⟩,⟨Z1805,(R (R (R Z5785 u106 106) u117 117) u127 127),Z1805,Z1805⟩,⟨(R Z3069 u127 127),(R Z7510 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4740 u102 102)⟩,⟨⟨Z909,(R Z5461 u102 102),Z909,Z909⟩,⟨(R u57 Z2097 57),Z6052,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3413,(R (R Z4867 u106 106) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5014 u106 106),Z269,Z269⟩,⟨(R u121 Z1270 121),(R Z5654 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2463,Z6512,Z2463,Z2463⟩,Z3713⟩,⟨⟨Z514,(R Z5270 u106 106),Z514,Z514⟩,⟨(R Z1655 u92 92),(R Z5735 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2884,(R (R Z6992 u28 28) u92 92),Z2884,Z2884⟩,(R Z4327 u102 102)⟩,⟨⟨(R u7 Z722 7),(R Z5375 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1837,(R Z5829 u51 51),Z1837,Z1837⟩,⟨(R u126 Z3208 126),(R (R Z7596 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4787⟩,⟨⟨(R u84 Z1008 84),(R Z5483 u51 51),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2213 u44 44),Z6160,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3471,(R Z4893 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4946,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,Z5591,Z1108,Z1108⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6252,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,Z3550⟩,⟨⟨(R u7 Z341 7),(R Z5046 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R Z5679 u127 127),Z1379,Z1379⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6584 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u108 Z576 108),Z5300,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1715,(R (R Z5756 u51 51) u106 106),Z1715,Z1715⟩,⟨(R u121 Z2951 121),Z7185,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4547 u102 102)⟩,⟨⟨(R u1 Z819 1),(R Z5409 u51 51),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1931,(R Z5857 u117 117),Z1931,Z1931⟩,⟨Z3322,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3322,Z3322⟩,Z4830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4983,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5610 u106 106),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6356,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3614⟩,⟨⟨(R u65 Z431 65),(R Z5207 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),Z5705,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2662 u116 116),Z6722,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3866⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5341 u102 102),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R Z1761 u102 102),(R (R Z5773 u106 106) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3019 57),(R (R Z7333 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4651⟩,⟨⟨(R u84 Z891 84),Z5448,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2036,Z5984,Z2036,Z2036⟩,⟨Z3372,(R Z7794 u116 116),Z3372,Z3372⟩,(R (R Z4854 u51 51) u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5001 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u87 (R u84 Z1215 84) 87),(R Z5638 u51 51),(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,⟨Z2423,Z6460,Z2423,Z2423⟩,Z3661⟩,⟨⟨Z487,(R Z5253 u51 51),Z487,Z487⟩,⟨Z1606,(R Z5723 u102 102),Z1606,Z1606⟩,⟨(R u126 Z2813 126),Z6856,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4083 u106 106)⟩,⟨⟨(R Z700 u110 110),(R (R Z5363 u102 102) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5795 u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7531,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4746 u51 51)⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5465 u106 106),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u121 Z2123 121),Z6068,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3425,(R Z4871 u51 51)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5018 u106 106),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1282 u93 93),(R (R Z5658 u51 51) u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2499 108),Z6532,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3752⟩,⟨⟨Z529,(R Z5274 u106 106),Z529,Z529⟩,⟨Z1659,(R (R Z5739 u102 102) u117 117),Z1659,Z1659⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R (R Z6999 u28 28) u92 92) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4357⟩,⟨⟨Z764,(R Z5379 u106 106),Z764,Z764⟩,⟨(R u108 Z1859 108),(R Z5836 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7652,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4793⟩,⟨⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5488,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u108 Z2224 108),Z6180,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3491,(R Z4899 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4922,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1046 u23 23),(R Z5498 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 Z2275 108),Z6200,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3503⟩,⟨⟨(R u7 Z303 7),Z5029,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1322,(R Z5663 u106 106),Z1322,Z1322⟩,⟨(R u57 Z2524 57),(R (R Z6546 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3776⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5285,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u65 Z1689 65),(R (R Z5744 u51 51) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2926 u116 116),(R (R Z7058 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4471 u102 102)⟩,⟨⟨Z783,Z5390,Z783,Z783⟩,⟨Z1893,(R Z5842 u127 127),Z1893,Z1893⟩,⟨(R u126 Z3302 126),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4800⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4954,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,(R Z5599 u102 102),Z1121,Z1121⟩,⟨(R u46 Z2302 46),Z6272,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3570⟩,⟨⟨(R u1 Z389 1),(R (R Z5053 u117 117) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1391 u92 92),Z5690,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2607 u116 116),Z6632,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3833⟩,⟨⟨(R u108 Z585 108),(R Z5307 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1729,(R Z5762 u106 106),Z1729,Z1729⟩,⟨(R u121 Z2958 121),(R (R Z7249 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4567 u106 106)⟩,⟨⟨(R u65 Z854 65),(R Z5432 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R (R Z5863 u51 51) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3333,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z3333,Z3333⟩,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4988,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z5615 u106 106),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z6410 u28 28) u92 92),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3620⟩,⟨⟨Z453,(R Z5218 u117 117),Z453,Z453⟩,⟨Z1553,(R (R Z5710 u102 102) u106 106),Z1553,Z1553⟩,⟨Z2678,(R (R Z6783 u28 28) u92 92),Z2678,Z2678⟩,Z3882⟩,⟨⟨Z654,Z5346,Z654,Z654⟩,⟨Z1787,(R (R Z5778 u106 106) u127 127),Z1787,Z1787⟩,⟨(R u57 Z3034 57),(R (R Z7413 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4707 u51 51) u127 127)⟩,⟨⟨(R u84 Z901 84),(R (R Z5454 u102 102) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2049,Z6008,Z2049,Z2049⟩,Z3380,(R Z4859 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5007 u51 51) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5644 u51 51),Z1235,Z1235⟩,⟨(R (R Z2450 u79 79) u127 127),Z6484,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3689⟩,⟨⟨(R Z492 u106 106),(R Z5261 u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5728 u102 102) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2828,Z6909,Z2828,Z2828⟩,(R Z4249 u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z5368 u51 51) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R Z5815 u127 127),Z1822,Z1822⟩,⟨(R u126 Z3195 126),(R (R Z7588 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4768⟩,⟨⟨(R u87 (R u84 Z948 84) 87),(R Z5470 u106 106),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R u46 Z2143 46),Z6120,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3441,(R Z4882 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4934,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R (R Z5505 u117 117) u127 127),Z1079,Z1079⟩,⟨(R u108 Z2285 108),(R Z6216 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3521⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5037 u51 51),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1339,(R (R Z5667 u51 51) u106 106),Z1339,Z1339⟩,⟨(R u121 Z2542 121),(R (R Z6560 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3795⟩,⟨⟨Z548,(R Z5291 u127 127),Z548,Z548⟩,⟨(R u65 Z1698 65),(R (R Z5748 u102 102) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7128 u28 28) u92 92),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R Z4529 u102 102)⟩,⟨⟨Z803,(R Z5396 u127 127),Z803,Z803⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5847 u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 Z3306 126),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4804⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4959,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R (R Z5603 u51 51) u102 102),Z1128,Z1128⟩,⟨Z2336,Z6292,Z2336,Z2336⟩,Z3579⟩,⟨⟨(R u65 Z415 65),Z5196,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1461 29),(R (R Z5698 u51 51) u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2612 u116 116),(R Z6656 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3858⟩,⟨⟨Z599,(R Z5316 u102 102),Z599,Z599⟩,⟨Z1735,(R Z5766 u106 106),Z1735,Z1735⟩,⟨(R u121 Z2962 121),(R (R Z7256 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4579 u106 106)⟩,⟨⟨Z871,(R Z5438 u51 51),Z871,Z871⟩,⟨(R u7 Z1990 7),(R (R Z5867 u51 51) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,Z7769,Z3341,Z3341⟩,Z4846⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4992 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1202,(R Z5624 u127 127),Z1202,Z1202⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,Z3641⟩,⟨⟨Z462,(R Z5237 u106 106),Z462,Z462⟩,⟨Z1559,(R (R Z5714 u102 102) u106 106),Z1559,Z1559⟩,⟨(R (R Z2691 u20 20) u51 51),(R (R Z6841 u28 28) u92 92),(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,Z3886⟩,⟨⟨Z663,(R Z5353 u106 106),Z663,Z663⟩,⟨Z1793,(R (R (R Z5782 u51 51) u106 106) u127 127),Z1793,Z1793⟩,⟨(R u121 Z3058 121),(R (R Z7452 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4735⟩,⟨⟨(R u84 Z905 84),(R Z5458 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,Z3386,(R (R Z4864 u106 106) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5011 u102 102) u127 127),Z247,Z247⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5651 u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2454,(R (R Z6496 u28 28) u92 92),Z2454,Z2454⟩,Z3703⟩,⟨⟨Z500,(R Z5266 u102 102),Z500,Z500⟩,⟨Z1652,(R Z5732 u102 102),Z1652,Z1652⟩,⟨(R u87 Z2858 87),(R (R Z6961 u28 28) u92 92),(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4289⟩,⟨⟨(R u7 Z716 7),(R (R Z5372 u102 102) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1830,Z5825,Z1830,Z1830⟩,⟨(R u126 Z3201 126),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u84 Z997 84),Z5479,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2207,Z6136,Z2207,Z2207⟩,Z3449,(R Z4889 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4942 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5588 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6240,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3545⟩,⟨⟨(R u7 Z338 7),(R Z5041 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R (R Z5671 u106 106) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,(R (R Z6568 u28 28) u92 92),Z2560,Z2560⟩,Z3805⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5297 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),(R (R Z5752 u102 102) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2947 57),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4541 u102 102)⟩,⟨⟨Z811,(R Z5402 u127 127),Z811,Z811⟩,⟨(R u46 Z1926 46),(R Z5854 u51 51),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3319,(R (R Z7741 u28 28) u92 92),Z3319,Z3319⟩,(R Z4827 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4963,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5607 u102 102) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2346 u110 110),Z6316,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3594⟩,⟨⟨(R u65 Z424 65),Z5202,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5702 u117 117),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2659,(R (R Z6684 u104 104) u116 116),Z2659,Z2659⟩,Z3862⟩,⟨⟨Z621,Z5324,Z621,Z621⟩,⟨Z1754,(R (R Z5770 u106 106) u117 117),Z1754,Z1754⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7267 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4603 u51 51)⟩,⟨⟨Z884,(R Z5442 u127 127),Z884,Z884⟩,⟨(R u7 Z1996 7),Z5956,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,(R Z7777 u104 104),Z3355,Z3355⟩,(R Z4851 u102 102)⟩⟩,⟨⟨⟨Z163,(R Z4997 u51 51),Z163,Z163⟩,⟨(R u87 (R u84 Z1209 84) 87),(R Z5631 u127 127),(R u87 (R u84 Z1209 84) 87),(R u87 (R u84 Z1209 84) 87)⟩,⟨Z2407,Z6448,Z2407,Z2407⟩,Z3647⟩,⟨⟨Z478,(R Z5246 u127 127),Z478,Z478⟩,⟨Z1572,(R (R Z5720 u51 51) u102 102),Z1572,Z1572⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6847 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4059⟩,⟨⟨Z683,Z5360,Z683,Z683⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5786 u106 106),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z3071,(R Z7520 u116 116),Z3071,Z3071⟩,(R Z4741 u106 106)⟩,⟨⟨Z910,(R Z5462 u102 102),Z910,Z910⟩,⟨(R u57 Z2099 57),Z6056,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3415,Z4868⟩⟩,⟨⟨⟨Z270,(R Z5015 u106 106),Z270,Z270⟩,⟨(R u121 Z1271 121),(R Z5655 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2469 46),(R Z6514 u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3716⟩,⟨⟨Z515,(R Z5271 u106 106),Z515,Z515⟩,⟨Z1656,(R Z5736 u102 102),Z1656,Z1656⟩,⟨Z2885,(R (R Z6993 u28 28) u92 92),Z2885,Z2885⟩,(R Z4331 u106 106)⟩,⟨⟨(R u7 Z723 7),(R Z5376 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1846 108),(R (R Z5831 u51 51) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7641 u116 116),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4788 u102 102)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z5484 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u108 Z2220 108),Z6168,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3472,(R Z4895 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4947 u51 51),Z35,Z35⟩,⟨Z1112,Z5592,Z1112,Z1112⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z6256 u28 28) u92 92),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,Z3563⟩,⟨⟨(R u7 Z342 7),(R (R Z5047 u51 51) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,Z5681,Z1384,Z1384⟩,⟨(R (R Z2582 u54 54) u58 58),Z6592,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z577,(R Z5302 u127 127),Z577,Z577⟩,⟨Z1720,(R (R Z5757 u106 106) u117 117),Z1720,Z1720⟩,⟨(R u121 Z2954 121),(R (R Z7192 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4553 u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R Z5411 u51 51) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u46 Z1935 46),(R Z5858 u117 117),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3323,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3323,Z3323⟩,Z4831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4984,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5611 u106 106),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6362 u28 28) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3615⟩,⟨⟨Z440,Z5209,Z440,Z440⟩,⟨(R u126 Z1544 126),(R Z5706 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2663 u116 116),(R (R Z6738 u28 28) u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3868⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5342 u106 106),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1762 u106 106),(R (R Z5774 u51 51) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z3021 57),(R (R Z7353 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4681⟩,⟨⟨(R u84 Z892 84),(R Z5449 u51 51),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2041,Z5988,Z2041,Z2041⟩,⟨Z3373,(R Z7801 u116 116),Z3373,Z3373⟩,(R (R Z4855 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5002 u102 102) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1219 84),(R Z5639 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2425,Z6464,Z2425,Z2425⟩,Z3663⟩,⟨⟨(R Z488 u106 106),(R Z5257 u127 127),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1614,(R (R Z5724 u102 102) u127 127),Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R Z6861 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4209 u102 102)⟩,⟨⟨(R Z701 u110 110),(R Z5364 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5799,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7532,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4747 u117 117)⟩,⟨⟨(R (R (R Z940 u20 20) u23 23) u51 51),(R Z5466 u106 106),(R (R (R Z940 u20 20) u23 23) u51 51),(R (R (R Z940 u20 20) u23 23) u51 51)⟩,⟨(R u121 Z2125 121),(R Z6084 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3427,Z4873⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5019 u106 106),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1288,(R (R Z5659 u102 102) u117 117),Z1288,Z1288⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6536 u28 28) u92 92),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3754⟩,⟨⟨Z535,(R Z5275 u106 106),Z535,Z535⟩,⟨(R u1 Z1663 1),(R Z5740 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7000 u28 28) u92 92),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4365 u127 127)⟩,⟨⟨Z770,(R Z5380 u106 106),Z770,Z770⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5838 u51 51),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7658 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4794 u51 51)⟩,⟨⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5490 u117 117),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2233,Z6184,Z2233,Z2233⟩,Z3493,Z4901⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26351 ok26351)
