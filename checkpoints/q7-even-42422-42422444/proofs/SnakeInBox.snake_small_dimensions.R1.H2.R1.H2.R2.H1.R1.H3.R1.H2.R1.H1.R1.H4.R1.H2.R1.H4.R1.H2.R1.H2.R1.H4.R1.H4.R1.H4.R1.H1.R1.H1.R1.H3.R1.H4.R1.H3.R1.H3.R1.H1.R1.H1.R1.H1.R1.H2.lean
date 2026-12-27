import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s23948 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486322014807327686684) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 119859653066816) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711868617) (lf 9395404812) (lf 16711868617) (lf 16711868617)) (lf 3440941)) (node (node (lf 3288473613) (lf 8855256905078282829868) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995749) (lf 1117015860944126048) (lf 103915996995749) (lf 103915996995749)) (node (lf 1062977070778040484) (lf 111061815083046) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359083)) (node (node (lf 2214830107) (lf 8855301945472603127860) (lf 2214830107) (lf 2214830107)) (node (lf 15235326147) (lf 1130514567211335702) (lf 15235326147) (lf 15235326147)) (lf 202317723713584) (lf 105560230330379)) (node (node (lf 55528357404677) (lf 8486511180285328752694) (lf 55528357404677) (lf 55528357404677)) (node (lf 12175328519692063694858) (lf 1130507971886301232) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 3187075) (lf 10201022488))) (node (node (node (lf 1089541) (lf 8265006121918684200988) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 131954281152576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1126021967331868874) (lf 792726996127137812) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359035)) (node (node (lf 12013756563) (lf 900814490588217388) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 16643981418) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8781695141208057757862) (lf 130855037943876) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375481)) (node (node (lf 1826977) (lf 8486511179185817124916) (lf 1826977) (lf 1826977)) (node (lf 15369543875) (lf 1130525562596212762) (lf 15369543875) (lf 15369543875)) (lf 2023651) (lf 15435874315)) (node (node (lf 125906229502117) (lf 1035933474257109050) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214727) (lf 138001460625470) (lf 5302214727) (lf 5302214727)) (lf 3178761) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 8486511165991677591580) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446957) (lf 136352864600136) (lf 62126769446957) (lf 62126769446957)) (node (lf 123160269373654) (lf 104463671476246) (lf 123160269373654) (lf 123160269373654)) (lf 3227973)) (node (node (lf 100615582834835) (lf 1026915280154820652) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356211759) (lf 1130525561388253192) (lf 35738356211759) (lf 35738356211759)) (node (lf 16175145161) (lf 127556637032518) (lf 16175145161) (lf 16175145161)) (lf 85769020735499)) (node (node (lf 10625756967207516176400) (lf 1035927976698921014) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 56630687948871) (lf 1130496975964553252) (lf 56630687948871) (lf 56630687948871)) (lf 7986667575) (lf 7379472332187444281368)) (node (node (lf 11879637157) (lf 1080983764853276730) (lf 11879637157) (lf 11879637157)) (node (lf 5839151171) (lf 16846225488) (lf 5839151171) (lf 5839151171)) (lf 3326223) (lf 131951596797976))) (node (node (node (lf 106507) (lf 7084360466799689891884) (lf 106507) (lf 106507)) (node (lf 3557187603) (lf 8412724223781565628506) (lf 3557187603) (lf 3557187603)) (node (lf 15369789635) (lf 91270202834976) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 10805780617) (lf 100067638165556) (lf 10805780617) (lf 10805780617)) (node (lf 141300197744817) (lf 137999849668628) (lf 141300197744817) (lf 141300197744817)) (lf 62129856929871) (lf 864791188308672523)) (node (node (lf 11208532131) (lf 900819988146356278) (lf 11208532131) (lf 11208532131)) (node (lf 1477224663142154308) (lf 1130514568285077542) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 2056411) (lf 819738698957897752)) (node (node (lf 1400875) (lf 16643981370) (lf 1400875) (lf 1400875)) (node (lf 12618104419007622332438) (lf 90169080578056) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391773) (lf 7084360458003596869660)))) (node (node (node (node (lf 548871) (lf 900805692213379100) (lf 548871) (lf 548871)) (node (lf 1351106279510409228) (lf 8855446067257749012544) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1843353) (lf 6272586616372495335436) (lf 1843353) (lf 1843353)) (lf 3211569)) (node (node (lf 5435957257) (lf 1035922479140782124) (lf 5435957257) (lf 5435957257)) (node (lf 103366241173668) (lf 1035953265735155812) (lf 103366241173668) (lf 103366241173668)) (node (lf 1892455) (lf 130853024677926) (lf 1892455) (lf 1892455)) (lf 3539307)) (node (node (lf 18143888187405) (lf 8486403092794760036404) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1130534358420930582) (lf 14161633475) (lf 14161633475)) (lf 9445818464107210014896) (lf 1008923970718318603)) (node (node (lf 12148056227) (lf 8486529194683838267446) (lf 12148056227) (lf 12148056227)) (node (lf 13624713357) (lf 1130525564072607792) (lf 13624713357) (lf 13624713357)) (lf 3252619) (lf 8486367048604578218008))) (node (node (node (lf 4630585349) (lf 8855301932278463594524) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (node (lf 794715) (lf 655380) (lf 794715) (lf 794715)) (lf 3211583)) (node (node (lf 29139004465171) (lf 963864885371519020) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814629402) (lf 1130485978969063432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 132506789404901) (lf 15570878534) (lf 132506789404901) (lf 132506789404901)) (lf 3473785)) (node (node (lf 1564823) (lf 125356405981236) (lf 1564823) (lf 1564823)) (node (lf 15369576645) (lf 1130494776672829472) (lf 15369576645) (lf 15369576645)) (lf 2056403) (lf 6641530511643681980440)) (node (node (lf 56628540137507) (lf 1026930672914726970) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731143) (lf 1130525565414785092) (lf 7449731143) (lf 7449731143)) (lf 3293449) (lf 8486511163792654336024))) (node (node (node (lf 319495) (lf 8486529180390187106332) (lf 319495) (lf 319495)) (node (lf 11216124835161333678124) (lf 8855446079352376918102) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1585320401457250336) (lf 122055857782806) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260743)) (node (node (lf 963870386017198226) (lf 126455380754476) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1432179870104207406) (lf 1130488178260787212) (lf 1432179870104207406) (lf 1432179870104207406)) (lf 1630363545429098570) (lf 864785690750451723)) (node (node (lf 12953329817) (lf 12214288438) (lf 12953329817) (lf 12953329817)) (node (lf 127007083520195) (lf 1130511269615927332) (lf 127007083520195) (lf 127007083520195)) (lf 16577781975) (lf 774702705905336344)) (node (node (lf 15637815463) (lf 15033172026) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 6051162634893771505672) (lf 1728707) (lf 1728707)) (lf 3162391) (lf 7084324429206577840156))) (node (node (node (lf 1155085) (lf 8412526040109193527340) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 125358956118106) (lf 3959840787) (lf 3959840787)) (node (lf 1035953273856082082) (lf 10738073632) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3318163)) (node (node (lf 50031738707987) (lf 981883680853540916) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231151792) (lf 138001460477972) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 61030076833839) (lf 1080963973643681803)) (node (node (lf 11476983971) (lf 8265105215404137693238) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1130534359494672422) (lf 110514274869385) (lf 110514274869385)) (lf 2105581) (lf 8264961083723387158552)) (node (node (lf 90067113590792198824411146) (lf 900825485704495168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14967038151) (lf 96766150443016) (lf 14967038151) (lf 14967038151)) (lf 3277089) (lf 8264952078723155656732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658801180) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 8855464081656258527296) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711950537) (lf 9395896332) (lf 16711950537) (lf 16711950537)) (lf 3391797)) (node (node (lf 1204243) (lf 7379562415175108132908) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1117018059967381604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 13208400238163494748198) (lf 15570698288) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375473)) (node (node (lf 87971467575436) (lf 8412679166894570913844) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530236715013) (lf 1130496975293464602) (lf 55530236715013) (lf 55530236715013)) (lf 1153054011597586608) (lf 14630469639)) (node (node (lf 125906229436579) (lf 1035927976967716918) (lf 125906229436579) (lf 125906229436579)) (node (lf 13557596300) (lf 16845979722) (lf 13557596300) (lf 13557596300)) (lf 3318163) (lf 8486403077401597247512))) (node (node (node (lf 2483200005) (lf 8486466129995403804700) (lf 2483200005) (lf 2483200005)) (node (lf 7449468971) (lf 1026930673317609544) (lf 7449468971) (lf 7449468971)) (node (lf 1826911) (lf 87970996813846) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 10182836931262867980292) (lf 8855419034664868462636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559197) (lf 1130494775062216712) (lf 12953559197) (lf 12953559197)) (node (lf 16175145191) (lf 1900624) (lf 16175145191) (lf 16175145191)) (lf 3219847)) (node (node (lf 1318945) (lf 131953475846196) (lf 1318945) (lf 1318945)) (node (lf 1613957) (lf 1130507970812559392) (lf 1613957) (lf 1613957)) (lf 1728691) (lf 8264843990133075312664)) (node (node (lf 10847144912192639614982) (lf 1008923970718318650) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843385361) (lf 1130525565549002822) (lf 62127843385361) (lf 62127843385361)) (lf 3260685) (lf 8486529178191163850776))) (node (node (node (lf 9739988966106397196292) (lf 1035913683316555804) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16174686381) (lf 1026938369899003990) (lf 16174686381) (lf 16174686381)) (node (lf 140752589668512) (lf 8191246163922941165590) (lf 140752589668512) (lf 140752589668512)) (lf 3195211)) (node (node (lf 18143619768329) (lf 819754092120686644) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 1130496974353940492) (lf 1581121) (lf 1581121)) (lf 16175177957) (lf 819754091852234763)) (node (node (lf 123708011454617) (lf 8412580088802280210486) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035945575462789314) (lf 138004279885860) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 25233924214) (lf 810731499703140376)) (node (node (lf 15637717129) (lf 15301640250) (lf 15637717129) (lf 15637717129)) (node (lf 14698569923) (lf 9126969352) (lf 14698569923) (lf 14698569923)) (lf 3293463) (lf 8264916049926136627228))) (node (node (node (lf 10537246853) (lf 819749694074175532) (lf 10537246853) (lf 10537246853)) (node (lf 12282388643) (lf 131956025983066) (lf 12282388643) (lf 12282388643)) (node (lf 195719848542244) (lf 108862657576996) (lf 195719848542244) (lf 195719848542244)) (lf 3375461)) (node (node (lf 10537361555) (lf 1080962874132086836) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620096835744) (lf 1130493676490096662) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 16108085478) (lf 125351036928011)) (node (node (lf 15235113123) (lf 8855401025763917086774) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 1130511270018580522) (lf 13490495625) (lf 13490495625)) (lf 17249018097) (lf 8855256894083166552088)) (node (node (lf 11544125602) (lf 8486466149786613104704) (lf 11544125602) (lf 11544125602)) (node (lf 16577650839) (lf 111059801817096) (lf 16577650839) (lf 16577650839)) (lf 3227943) (lf 98966515908636)))) (node (node (node (node (lf 1335443) (lf 10469457948) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 126456722931776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376087579) (lf 765702099425329172) (lf 6376087579) (lf 6376087579)) (lf 3522869)) (node (node (lf 1812127763) (lf 8855301941074556616748) (lf 1812127763) (lf 1812127763)) (node (lf 855784546461073558) (lf 136354743648356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 127008828350631) (lf 130854635290686) (lf 127008828350631) (lf 127008828350631)) (lf 3539313)) (node (node (lf 103364831715468) (lf 8265123228703135580212) (lf 103364831715468) (lf 103364831715468)) (node (lf 13490495683) (lf 1130511268944838682) (lf 13490495683) (lf 13490495683)) (lf 811059) (lf 125351439925259)) (node (node (lf 12148056197) (lf 131953610063926) (lf 12148056197) (lf 12148056197)) (node (lf 5436465227) (lf 16846274670) (lf 5436465227) (lf 5436465227)) (lf 3482023) (lf 8265105198911463276568))) (node (node (node (lf 11074084997) (lf 8412697168098940895260) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 1035937872572366920) (lf 1450033) (lf 1450033)) (node (lf 1576312652513886286) (lf 90170020102166) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3522881)) (node (node (lf 10256632912558071889926) (lf 8855446056262632734764) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864795044384964764) (lf 1130507969201946632) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16175145189) (lf 15973810286) (lf 16175145189) (lf 16175145189)) (lf 819740897712504839)) (node (node (lf 35736342700049) (lf 963870381587251254) (lf 35736342700049) (lf 35736342700049)) (node (lf 56629748359235) (lf 1130525562998865952) (lf 56629748359235) (lf 56629748359235)) (lf 8121147479) (lf 8855139800492854706200)) (node (node (lf 15503515811) (lf 1008926169741606970) (lf 15503515811) (lf 15503515811)) (node (lf 12396716473473078771728) (lf 1130525565817438282) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3211535) (lf 1035911484293300248))) (node (node (node (lf 9740205143287027277830) (lf 9150666010240467468316) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 6778806339) (lf 108861986488346) (lf 6778806339) (lf 6778806339)) (lf 3211601)) (node (node (lf 1261025489527685128) (lf 8264961099116549947444) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175926222913568) (lf 1130514566540247052) (lf 175926222913568) (lf 175926222913568)) (lf 15906676909) (lf 981883680853491723)) (node (node (lf 2885984291) (lf 105565330604086) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 16845684774) (lf 44535120453701) (lf 44535120453701)) (lf 17249018103) (lf 8412526029114077249560)) (node (node (lf 1044931881714614408) (lf 136347495776314) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1761367) (lf 87970057289736) (lf 1761367) (lf 1761367)) (lf 3162395) (lf 8855211860285916020764))) (node (node (node (lf 385035) (lf 8264961094718503436332) (lf 385035) (lf 385035)) (node (lf 29140480991253) (lf 8855464099248444571744) (lf 29140480991253) (lf 29140480991253)) (node (lf 125909316706469) (lf 96768163708966) (lf 125909316706469) (lf 125909316706469)) (lf 3539301)) (node (node (lf 119857237680274) (lf 8043645206227906461748) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033746499) (lf 16845553686) (lf 5033746499) (lf 5033746499)) (lf 1958118) (lf 963875879145439243)) (node (node (lf 55528357404707) (lf 981884781439172662) (lf 55528357404707) (lf 55528357404707)) (node (lf 1663051) (lf 1130525563669954602) (lf 1663051) (lf 1663051)) (lf 17248952513) (lf 1008889885857628184)) (node (node (lf 1417261) (lf 8265123235300205346880) (lf 1417261) (lf 1417261)) (node (lf 2040023) (lf 130851011411976) (lf 2040023) (lf 2040023)) (lf 3195179) (lf 7896026204447548293148))))) (node (node (node (node (node (lf 286725) (lf 819740901202378780) (lf 286725) (lf 286725)) (node (lf 1351106279510458404) (lf 8412724209487914467392) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16711868569) (lf 6051207673089068548108) (lf 16711868569) (lf 16711868569)) (lf 3457325)) (node (node (lf 5435957261) (lf 100067101294636) (lf 5435957261) (lf 5435957261)) (node (lf 103366241173668) (lf 15033253984) (lf 103366241173668) (lf 103366241173668)) (node (lf 1044961022799544484) (lf 11140726822) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391851)) (node (node (lf 15944730714125) (lf 9150449850652492824628) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 137998776270870) (lf 13624729795) (lf 13624729795)) (lf 202317723467824) (lf 1080969471201902599)) (node (node (lf 55528894275589) (lf 1008906379203444790) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 1130512369932877872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195139) (lf 7379562404179991855128))) (node (node (node (lf 872488965) (lf 8412580074508629049372) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 136352327729216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1126021967331868826) (lf 11811553300) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3391803)) (node (node (lf 945853788618670227) (lf 109962706092076) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653868811560468630) (lf 136355548954736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076843046387410583718) (lf 111063962566726) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408249)) (node (node (lf 1269911) (lf 123157382692916) (lf 1269911) (lf 1269911)) (node (lf 1646789) (lf 138004279803930) (lf 1646789) (lf 1646789)) (lf 2023635) (lf 868363)) (node (node (lf 125906229436549) (lf 1116998268757737530) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989323) (lf 1130525565012131902) (lf 6375989323) (lf 6375989323)) (lf 3211529) (lf 8265123213309972791320))) (node (node (node (lf 882795696314450053) (lf 1008892085552283676) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 62125695672337) (lf 119861129461846) (lf 62125695672337) (lf 62125695672337)) (node (lf 1843297) (lf 107762206408726) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 12282175639) (lf 8855464070661142249516) (lf 12282175639) (lf 12282175639)) (node (lf 34638576148527) (lf 138004279656456) (lf 34638576148527) (lf 34638576148527)) (node (lf 16712016073) (lf 1071984267951456326) (lf 16712016073) (lf 16712016073)) (lf 810742494416699403)) (node (node (lf 10805813401) (lf 100062672142390) (lf 10805813401) (lf 10805813401)) (node (lf 98530627489893313900199942) (lf 1130500274499485732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712130791) (lf 8264916047727113371672)) (node (node (lf 11208532105) (lf 14630469690) (lf 11208532105) (lf 11208532105)) (node (lf 5839151123) (lf 138004682096720) (lf 5839151123) (lf 5839151123)) (lf 3178773) (lf 136349643374616))) (node (node (node (lf 221195) (lf 7379508371979579588652) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 1008926170412744794) (lf 3959873587) (lf 3959873587)) (node (lf 15369789603) (lf 104464342564896) (lf 15369789603) (lf 15369789603)) (lf 3178845)) (node (node (lf 87971199107208) (lf 864790088797077556) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115557105825) (lf 138000118136852) (lf 106115557105825) (lf 106115557105825)) (lf 62129856929839) (lf 963870381587218443)) (node (node (lf 11476967587) (lf 8855337975369133785142) (lf 11476967587) (lf 11476967587)) (node (lf 1477220814650114056) (lf 137999850012710) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 2105595) (lf 7084369463003828371480)) (node (node (lf 58827831877675) (lf 7896107289032050409536) (lf 58827831877675) (lf 58827831877675)) (node (lf 12618104422856248573974) (lf 91268592222216) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3178785) (lf 7379508363183486566428)))) (node (node (node (node (lf 286731) (lf 963856087936090140) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 123158187999296) (lf 97318390292645) (lf 97318390292645)) (node (lf 2040009) (lf 91268860657676) (lf 2040009) (lf 2040009)) (lf 3244337)) (node (node (lf 3288604689) (lf 94565114003500) (lf 3288604689) (lf 3288604689)) (node (lf 12617949348) (lf 8855473108646722584676) (lf 12617949348) (lf 12617949348)) (node (lf 61029808136231) (lf 15570649130) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 2214830101) (lf 8855337974269622157364) (lf 2214830101) (lf 2214830101)) (node (lf 15235375299) (lf 1130491477735243802) (lf 15235375299) (lf 15235375299)) (lf 1085498367919587504) (lf 1026938369496236043)) (node (node (lf 15369281699) (lf 1026920777712959542) (lf 15369281699) (lf 15369281699)) (node (lf 15906463885) (lf 138004279984176) (lf 15906463885) (lf 15906463885)) (lf 3260675) (lf 864774698452910104))) (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 119860189937736) (lf 7449485359) (lf 7449485359)) (node (lf 745501) (lf 14898937876) (lf 745501) (lf 745501)) (lf 3244351)) (node (node (lf 29139004497941) (lf 8855401020266358947884) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414162721943142426) (lf 1130488177992351752) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904835916005) (lf 130855172161606) (lf 136904835916005) (lf 136904835916005)) (lf 3506553)) (node (node (lf 1826967) (lf 8855473082258443518004) (lf 1826967) (lf 1826967)) (node (lf 13490495621) (lf 1130496975696117792) (lf 13490495621) (lf 13490495621)) (lf 2056371) (lf 6715317487938654404632)) (node (node (lf 56628540203047) (lf 109958276907066) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 1130534361507938372) (lf 7449862223) (lf 7449862223)) (lf 3178765) (lf 1008889886529028120))) (node (node (node (lf 581639) (lf 1026906484061798428) (lf 581639) (lf 581639)) (node (lf 11216124826914795126800) (lf 9150593984532266614870) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 17248821471) (lf 15570485270) (lf 17248821471) (lf 17248821471)) (lf 3293511)) (node (node (lf 1253401) (lf 11543593004) (lf 1253401) (lf 1253401)) (node (lf 1432179320012849198) (lf 1130491476795719692) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1630363545429098538) (lf 94565113888779)) (node (node (lf 15101075617) (lf 7379562420672666271798) (lf 15101075617) (lf 15101075617)) (node (lf 127008023044291) (lf 1130512369127571492) (lf 127008023044291) (lf 127008023044291)) (lf 16577781943) (lf 8855211858086892765208)) (node (node (lf 15637733513) (lf 1035953265466703930) (lf 15637733513) (lf 15637733513)) (node (lf 1728659) (lf 6272523563778688778248) (lf 1728659) (lf 1728659)) (lf 3211543) (lf 7379472334386467536924))) (node (node (node (lf 80999653353768227677749252) (lf 8486313016404165951532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 126458467762266) (lf 12282405043) (lf 12282405043)) (node (lf 1876069) (lf 15570567200) (lf 1876069) (lf 1876069)) (lf 3342687)) (node (node (lf 10404224881745549475850) (lf 1008905279020417076) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1153027620231151776) (lf 16844980244) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 13503521126143398363182) (lf 12214255627)) (node (node (lf 12013854883) (lf 8412679167994082541622) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 1130500274902138922) (lf 15638012103) (lf 15638012103)) (lf 2105533) (lf 8412535036313332006936)) (node (node (lf 90068884478223274941366282) (lf 8855337980866691924032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16577716439) (lf 104462731952136) (lf 16577716439) (lf 16577716439)) (lf 3195173) (lf 8412526031313100505116)))) (node (node (node (node (lf 1204357) (lf 1035913683047759900) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 9150611986836148224064) (lf 103915460059277) (lf 103915460059277)) (node (lf 1117015867253129368) (lf 15570403340) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3424565)) (node (node (lf 1543675923) (lf 8265006130714777223212) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 15301689444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 128108608643239) (lf 108864402407486) (lf 128108608643239) (lf 128108608643239)) (lf 3408241)) (node (node (lf 103364831715482) (lf 8486466143189543338036) (lf 103364831715482) (lf 103364831715482)) (node (lf 1459205866317692932) (lf 1130500273828397082) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 974947) (lf 1117015860944044039)) (node (node (lf 12148121765) (lf 8855473083357955145782) (lf 12148121765) (lf 12148121765)) (node (lf 15839346828) (lf 2056272) (lf 15839346828) (lf 15839346828)) (lf 3326211) (lf 900803495471939608))) (node (node (node (lf 4630683653) (lf 963856089278496796) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 8855464086054305038408) (lf 4228243495) (lf 4228243495)) (node (lf 53332690034775) (lf 1044923084546768918) (lf 53332690034775) (lf 53332690034775)) (lf 3408193)) (node (node (lf 1237015) (lf 119858310889516) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1130496974085505032) (lf 12685058221) (lf 12685058221)) (node (lf 16712016103) (lf 15972810832) (lf 16712016103) (lf 16712016103)) (lf 3416479)) (node (node (lf 35736342732825) (lf 136351522422836) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543813) (lf 1130512368859136032) (lf 15369543813) (lf 15369543813)) (lf 1126035161941164210) (lf 8412417942723020161048)) (node (node (lf 10847144912193109417990) (lf 1026938369496236090) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62128917192721) (lf 138004280164422) (lf 62128917192721) (lf 62128917192721)) (lf 3293453) (lf 1026904285038542872))) (node (node (node (lf 79791760533807327459983364) (lf 126454307012636) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 132504104607917) (lf 8855464093750886432854) (lf 132504104607917) (lf 132504104607917)) (node (lf 1859683) (lf 1044943975268007958) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 18143619751945) (lf 7084369478396991160372) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 1130500272888872972) (lf 35738356162593) (lf 35738356162593)) (lf 1974509) (lf 864790088797028359)) (node (node (lf 1008911880453062808) (lf 8486367065097252634678) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 126458200129735) (lf 1130534359360454692) (lf 126458200129735) (lf 126458200129735)) (lf 25233924214) (lf 7084360455804573614104)) (node (node (lf 15637815433) (lf 126450951569466) (lf 15637815433) (lf 15637815433)) (node (lf 14698569875) (lf 82472499068936) (lf 14698569875) (lf 14698569875)) (lf 3326231) (lf 8412490002516081475612))) (node (node (node (lf 11610988677) (lf 7084369473998944649260) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 136354072559706) (lf 12282388627) (lf 12282388627)) (node (lf 1603336999258325028) (lf 11006509092) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391845)) (node (node (lf 14698127515) (lf 12080070708) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1130494776001740822) (lf 1597507) (lf 1597507)) (lf 16108085478) (lf 7114014731)) (node (node (lf 8338730055520019054755) (lf 117659958689846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595131529) (lf 1130512369530224682) (lf 128106595131529) (lf 128106595131529)) (lf 17249018081) (lf 100065759117336)) (node (node (lf 1409195) (lf 963875880487796800) (lf 1409195) (lf 1409195)) (node (lf 9076798001593970114710) (lf 9127460872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711) (lf 819740897981153308)))) (node (node (node (node (lf 1597587) (lf 7379562406379015110684) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 1080969471202246720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586587) (lf 792723697592205332) (lf 6107586587) (lf 6107586587)) (lf 3359031)) (node (node (lf 5570224147) (lf 105564659515436) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974220161190) (lf 15435907174) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 131407143297191) (lf 108864805060676) (lf 131407143297191) (lf 131407143297191)) (lf 3359091)) (node (node (lf 1319067) (lf 8412697181293080428596) (lf 1319067) (lf 1319067)) (node (lf 125907571876035) (lf 1130512368456482842) (lf 125907571876035) (lf 125907571876035)) (lf 679987) (lf 1080989262411497483)) (node (node (lf 15369412773) (lf 136351656640566) (lf 15369412773) (lf 15369412773)) (node (lf 5436465223) (lf 1130511271360757822) (lf 5436465223) (lf 5436465223)) (lf 3514795) (lf 8412679151501408124952))) (node (node (node (lf 13221568645) (lf 981870487788011548) (lf 13221568645) (lf 13221568645)) (node (lf 62125695688749) (lf 126457259802696) (lf 62125695688749) (lf 62125695688749)) (node (lf 1576312102422495310) (lf 91269531746326) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3547567)) (node (node (lf 10256777027746147745798) (lf 9150593961442522431532) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 1130512367248523272) (lf 1564735) (lf 1564735)) (node (lf 16712016101) (lf 1044943978355015748) (lf 16712016101) (lf 16712016101)) (lf 819740897712504843)) (node (node (lf 53330676293657) (lf 981884780365168694) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151028807) (lf 138004279853088) (lf 56630151028807) (lf 56630151028807)) (lf 8121147447) (lf 85772107743256)) (node (node (lf 15503646887) (lf 1026940568519524410) (lf 15503646887) (lf 15503646887)) (node (lf 101553901350691461298454544) (lf 138004280197194) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244303) (lf 8855473066865280729112))) (node (node (node (lf 10268778629) (lf 136349911810076) (lf 10268778629) (lf 10268778629)) (node (lf 3691421747) (lf 14362165334) (lf 3691421747) (lf 3691421747)) (node (lf 7181492323) (lf 10335420442) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 1261025489527668744) (lf 8412535051706494795828) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115691421873) (lf 137998775795732) (lf 106115691421873) (lf 106115691421873)) (lf 1941677) (lf 1026919677798285323)) (node (node (lf 3422855203) (lf 8265042165009354391606) (lf 3422855203) (lf 3422855203)) (node (lf 40136939708425) (lf 1130507971215212582) (lf 40136939708425) (lf 40136939708425)) (lf 16712130793) (lf 8486313005409049673752)) (node (node (lf 127554490237064) (lf 868410) (lf 127554490237064) (lf 127554490237064)) (node (lf 52232641372183) (lf 720650712538939400) (lf 52232641372183) (lf 52232641372183)) (lf 3195163) (lf 94568469331996))) (node (node (node (lf 9961593105863934033926) (lf 8412535047308448284716) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 169328347856932) (lf 9150612004428334268512) (lf 169328347856932) (lf 169328347856932)) (node (lf 130307766132933) (lf 104464745218086) (lf 130307766132933) (lf 130307766132933)) (lf 3359079)) (node (node (lf 1286173) (lf 8265006135112823734324) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1130507970141470742) (lf 13356277955) (lf 13356277955)) (lf 1974385) (lf 1026926274868150283)) (node (node (lf 55528894275619) (lf 8855419040162426601526) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 138004279935018) (lf 58829979639883) (lf 58829979639883)) (lf 17248821441) (lf 1026904284635545624)) (node (node (lf 26941055131685) (lf 8412697187890150195264) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761433) (lf 1044942874816839688) (lf 1761433) (lf 1761433)) (lf 3244331) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 548869) (lf 8855256896282189807644) (lf 548869) (lf 548869)) (node (lf 1351106279510458380) (lf 8486511185782886891584) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1843401) (lf 6272568601973985820684) (lf 1843401) (lf 1843401)) (lf 3522861)) (node (node (lf 2214731785) (lf 963864884029112364) (lf 2214731785) (lf 2214731785)) (node (lf 12617949362) (lf 131956428636256) (lf 12617949362) (lf 12617949362)) (node (lf 1062975421309026468) (lf 122056931524646) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3441003)) (node (node (lf 1946378261) (lf 105565196386356) (lf 1946378261) (lf 1946378261)) (node (lf 14161600707) (lf 1130525562327777302) (lf 14161600707) (lf 14161600707)) (lf 132507192074417) (lf 12885426183)) (node (node (lf 10773348923200854310916) (lf 8855446061760190873654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698504387) (lf 1130514568956166192) (lf 14698504387) (lf 14698504387)) (lf 3219847) (lf 7896071238244798824472))) (node (node (node (lf 1409359877) (lf 8486367050803601473564) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 8486466154184659615816) (lf 3288719403) (lf 3288719403)) (node (lf 1126020317460381850) (lf 12751192084) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440955)) (node (node (lf 15944596496403) (lf 8265105209906579554348) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638576050203) (lf 1130480481410842632) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870068535266164902) (lf 13288210502) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424633)) (node (node (lf 1564827) (lf 8486529193584326639668) (lf 1564827) (lf 1564827)) (node (lf 15369576645) (lf 1130534358689366042) (lf 15369576645) (lf 15369576645)) (lf 2023603) (lf 16643981323)) (node (node (lf 8412526040113556504708) (lf 12885426234) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731147) (lf 138004280098878) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 119856968712216))) (node (node (node (lf 73735) (lf 8855446047466539712540) (lf 73735) (lf 73735)) (node (lf 62126769446929) (lf 8412724221582542372950) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332689952801) (lf 108861718052886) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 118209782145171) (lf 125355869110316) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732417495893935570990) (lf 1130534357481406472) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 9150666052579048063176) (lf 130857453862992) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 819749693805658119)) (node (node (lf 12953329821) (lf 1080963973643714614) (lf 12953329821) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 16845668388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712130775) (lf 8412490000317058220056)) (node (node (lf 15637733541) (lf 1026943867054456890) (lf 15637733541) (lf 15637733541)) (node (lf 1761491) (lf 1130534363252768862) (lf 1761491) (lf 1761491)) (lf 3195157) (lf 6641602571436743295004))) (node (node (node (lf 352267) (lf 7896017206044386557996) (lf 352267) (lf 352267)) (node (lf 3691405347) (lf 123159932829786) (lf 3691405347) (lf 3691405347)) (node (lf 15504007363) (lf 107762877497376) (lf 15504007363) (lf 15504007363)) (lf 3162463)) (node (node (lf 1269787) (lf 900818886352912436) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 138000520839188) (lf 141300197630113) (lf 141300197630113)) (lf 62129856897071) (lf 1008906378532012039)) (node (node (lf 12013838499) (lf 109963377180726) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1130525563401519142) (lf 13490512069) (lf 13490512069)) (lf 2056429) (lf 7379517368183718068248)) (node (node (lf 58827831894059) (lf 8412616123096857378880) (lf 58827831894059) (lf 58827831894059)) (node (lf 14967038163) (lf 6494019600652427411464) (lf 14967038163) (lf 14967038163)) (lf 3211553) (lf 7896017197248293535772)))) (node (node (node (node (lf 286739) (lf 981870486714007580) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 8486529200181396406336) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646745) (lf 96766418878476) (lf 1646745) (lf 1646745)) (lf 3309873)) (node (node (lf 5436088337) (lf 1080958476085575724) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (node (lf 13208400242012121219142) (lf 8781505956480817807402) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935)) (node (node (lf 10477894764999764770828) (lf 109963242962996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613893) (lf 1130493676758532122) (lf 1613893) (lf 1613893)) (lf 1153054011731837104) (lf 1026940568519524363)) (node (node (lf 99517413499043) (lf 8855464076158700388406) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906414733) (lf 16845881406) (lf 15906414733) (lf 15906414733)) (lf 3285391) (lf 8855301930079440338968))) (node (node (node (lf 2483134469) (lf 109961632350236) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 8412724213885960978504) (lf 3154468903) (lf 3154468903)) (node (lf 794653) (lf 1900564) (lf 794653) (lf 794653)) (lf 3277119)) (node (node (lf 29138736029701) (lf 117659287601196) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953559221) (lf 1130491476527284232) (lf 12953559221) (lf 12953559221)) (node (lf 128108608659657) (lf 13556645962) (lf 128108608659657) (lf 128108608659657)) (lf 3539321)) (node (node (lf 1827007) (lf 126455917625396) (lf 1827007) (lf 1827007)) (node (lf 125907571875973) (lf 1130500274231050272) (lf 125907571875973) (lf 125907571875973)) (lf 1859795) (lf 702645108646051864)) (node (node (lf 10846928735012479320070) (lf 1080973869248479290) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843434569) (lf 1130514570432561222) (lf 62127843434569) (lf 62127843434569)) (lf 3195149) (lf 8855446045267516456984))) (node (node (node (lf 1122313) (lf 8855464061865049227292) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678096) (lf 123159664394326) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101321377) (lf 1044939577221431318) (lf 15101321377) (lf 15101321377)) (lf 3457353)) (node (node (lf 18143619768341) (lf 131952938975276) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575607) (lf 1130493675819008012) (lf 12953575607) (lf 12953575607)) (lf 1630363545428901930) (lf 11543085063)) (node (node (lf 106113677893785) (lf 7896071254737473241142) (lf 106113677893785) (lf 106113677893785)) (node (lf 117661167575234) (lf 1130514568150859812) (lf 117661167575234) (lf 117661167575234)) (lf 16577650871) (lf 94568200896536)) (node (node (lf 11879620745) (lf 125351439925306) (lf 11879620745) (lf 11879620745)) (node (lf 14698602707) (lf 6493884492663606050824) (lf 14698602707) (lf 14698602707)) (lf 3227927) (lf 7895981168451274506268))) (node (node (node (lf 9887580933094851559428) (lf 8855247897879028072492) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170915) (lf 1080983764853407834) (lf 12148170915) (lf 12148170915)) (node (lf 55531981545509) (lf 91270471270436) (lf 55531981545509) (lf 55531981545509)) (lf 3490145)) (node (node (lf 10404368996933625331722) (lf 1026919677798334516) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9445602264933595480224) (lf 1130488178931875862) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13503516619794991923246) (lf 105557411708939)) (node (node (lf 15235080355) (lf 8486466144289054965814) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 16845717546) (lf 13490512009) (lf 13490512009)) (lf 1941693) (lf 8486322012608304431128)) (node (node (lf 90068884532267569981440010) (lf 109964048269376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14967038103) (lf 107761266884616) (lf 14967038103) (lf 14967038103)) (lf 3162407) (lf 8486313007608072929308)))) (node (node (node (node (lf 1335429) (lf 85769020981276) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 125357211287616) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 10066509844) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 1812111379) (lf 8486367059599694495788) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 9150666049822886068324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 131407277777095) (lf 12751339582) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)) (node (node (lf 846764701413228684) (lf 8855401024664405458996) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1459221259681832964) (lf 16845586458) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 974899) (lf 15033171975)) (node (node (lf 11611185285) (lf 126456051843126) (lf 11611185285) (lf 11611185285)) (node (lf 129755929673868) (lf 16846143582) (lf 129755929673868) (lf 129755929673868)) (lf 3350935) (lf 8855337958876459368472))) (node (node (node (lf 4630814725) (lf 8855401011470265925660) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 9150611991234194735176) (lf 7449468967) (lf 7449468967)) (node (lf 53332690034767) (lf 6272631657866327261206) (lf 53332690034767) (lf 53332690034767)) (lf 3440961)) (node (node (lf 47830433718291) (lf 8412724198492798189612) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685058205) (lf 1130500272620437512) (lf 12685058205) (lf 12685058205)) (node (lf 15638257865) (lf 15571075166) (lf 15638257865) (lf 15638257865)) (lf 3383707)) (node (node (lf 53328528777241) (lf 864791188308705334) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 1130514567882424352) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 8486204919017992585240)) (node (node (lf 88859811120685952352403462) (lf 117654858416186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396644407632502259728) (lf 1130534361642156102) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3326221) (lf 8855464059666025971736))) (node (node (node (lf 9740205138888510980100) (lf 1080949679992946716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817457) (lf 125358687682646) (lf 16174817457) (lf 16174817457)) (node (lf 6913040483) (lf 8191264178321450680342) (lf 6913040483) (lf 6913040483)) (lf 3260747)) (node (node (lf 1261025489527685140) (lf 7896026217641687826484) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926223028272) (lf 16845471756) (lf 175926223028272) (lf 175926223028272)) (lf 16175177901) (lf 864790088797028363)) (node (node (lf 1335331) (lf 864791191127326774) (lf 1335331) (lf 1335331)) (node (lf 126458200121538) (lf 1130496976098770982) (lf 126458200121538) (lf 126458200121538)) (lf 25233924214) (lf 7896017195049270280216)) (node (node (lf 96768164659336) (lf 15435874362) (lf 96768164659336) (lf 96768164659336)) (node (lf 1728709) (lf 7305586267904576503816) (lf 1728709) (lf 1728709)) (lf 3408153) (lf 8486276978811053899804))) (node (node (node (lf 11611119757) (lf 7379517379178834346028) (lf 11611119757) (lf 11611119757)) (node (lf 819754100241744018) (lf 8486529217773582450784) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1603336999258325028) (lf 15570599972) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424613)) (node (node (lf 120407060603027) (lf 7379562419573154644020) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 1130496975025029142) (lf 4765294659) (lf 4765294659)) (lf 1966319) (lf 131948912001035)) (node (node (lf 1351717) (lf 8412697182392592056374) (lf 1351717) (lf 1351717)) (node (lf 15638012041) (lf 1130514568553513002) (lf 15638012041) (lf 15638012041)) (lf 17249018049) (lf 900803493190123544)) (node (node (lf 11544125602) (lf 8855401031261475225664) (lf 11544125602) (lf 11544125602)) (node (lf 1843415) (lf 122054918258696) (lf 1843415) (lf 1843415)) (lf 3309863) (lf 7084369465202851627036)))) (node (node (node (node (lf 1597603) (lf 7896071240443822080028) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1116998268758081600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521051) (lf 11006148628) (lf 6107521051) (lf 6107521051)) (lf 3408183)) (node (node (lf 12013723795) (lf 7896107278036934131756) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 136354877866086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076870068535266394310) (lf 13153992772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391859)) (node (node (lf 1319063) (lf 119858847760436) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 1130514567479771162) (lf 1614019) (lf 1614019)) (lf 1666396739890462770) (lf 15301640199)) (node (node (lf 15369281669) (lf 900825483422728250) (lf 15369281669) (lf 15369281669)) (node (lf 6376005711) (lf 1130512370872401982) (lf 6376005711) (lf 6376005711)) (lf 3547567) (lf 8486466127796380549144))) (node (node (node (lf 11074117765) (lf 119857237147676) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446959) (lf 13422641224) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101321435) (lf 6494019608349008805910) (lf 15101321435) (lf 15101321435)) (lf 3178821)) (node (node (lf 10256777044238889312262) (lf 123156845821996) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 35738356244535) (lf 1130514566271811592) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241481) (lf 127556502814788) (lf 15638241481) (lf 15638241481)) (lf 85765799510027)) (node (node (lf 10625612834976674545680) (lf 1008906378532044854) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 56630687899719) (lf 1130534359092019232) (lf 56630687899719) (lf 56630687899719)) (lf 7986798679) (lf 6641602569237720039448)) (node (node (lf 127005875298467) (lf 1035947767908483130) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 1130534361910591562) (lf 1728595) (lf 1728595)) (lf 3260687) (lf 126454038577176))) (node (node (node (lf 13490004101) (lf 6715425585324827770924) (lf 13490004101) (lf 13490004101)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (node (lf 7181459523) (lf 15570518042) (lf 7181459523) (lf 7181459523)) (lf 3260753)) (node (node (lf 88520954929289) (lf 8486322028001467220020) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691421857) (lf 137999446966292) (lf 106115691421857) (lf 106115691421857)) (lf 1957999) (lf 12080021511)) (node (node (lf 2886000675) (lf 8412616117599299239990) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 1130511269750145062) (lf 44535120453641) (lf 44535120453641)) (lf 17249018089) (lf 8855247886883911794712)) (node (node (lf 127555161342088) (lf 1117024657037197370) (lf 127555161342088) (lf 127555161342088)) (node (lf 12618104422856248672326) (lf 6272631650169745866760) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244315) (lf 6715425576528734748700))) (node (node (node (lf 1140957193) (lf 8486322023603420708908) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856916) (lf 125359358771296) (lf 169328347856916) (lf 169328347856916)) (node (lf 128108474179749) (lf 107763280150566) (lf 128108474179749) (lf 128108474179749)) (lf 3408231)) (node (node (lf 18143888236565) (lf 8412580087702768582708) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1130511268676403222) (lf 13624713411) (lf 13624713411)) (lf 62129856716849) (lf 1035933474257108999)) (node (node (lf 29140078338053) (lf 119858981978166) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979607107) (lf 1130534359763107882) (lf 58829979607107) (lf 58829979607107)) (lf 1157561459784024256) (lf 1035911484024504344)) (node (node (lf 26941055131661) (lf 981890278997311552) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101255881) (lf 1044943974328483848) (lf 15101255881) (lf 15101255881)) (lf 3309867) (lf 8264961085922410414108))))) (node (node (node (node (node (lf 286727) (lf 100066027552796) (lf 286727) (lf 286727)) (node (lf 1351104630041640972) (lf 1008911876761583680) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 2040033) (lf 6493929530858903093260) (lf 2040033) (lf 2040033)) (lf 3178801)) (node (node (lf 3288473609) (lf 1026915279751823404) (lf 3288473609) (lf 3288473609)) (node (lf 12148162724) (lf 136354475212896) (lf 12148162724) (lf 12148162724)) (node (lf 1062977070777794724) (lf 15570616358) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3457387)) (node (node (lf 1946378253) (lf 8412616116499787612212) (lf 1946378253) (lf 1946378253)) (node (lf 15235342531) (lf 138004279771158) (lf 15235342531) (lf 15235342531)) (lf 1153054011731837160) (lf 12885426187)) (node (node (lf 11611185315) (lf 123157516910646) (lf 11611185315) (lf 11611185315)) (node (lf 14631395522) (lf 138000521101360) (lf 14631395522) (lf 14631395522)) (lf 3227907) (lf 8412580072309605793816))) (node (node (node (lf 2483101701) (lf 864776897476165660) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 963880278534307912) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956382669815962) (lf 13288128532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473723)) (node (node (lf 29138736029715) (lf 8412679162496524402732) (lf 29138736029715) (lf 29138736029715)) (node (lf 1414164371814629418) (lf 137997836255240) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076870067985174806694) (lf 122059079008326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251)) (node (node (lf 1826971) (lf 8855464075059188760628) (lf 1826971) (lf 1826971)) (node (lf 13490495621) (lf 1130493677161185312) (lf 13490495621) (lf 13490495621)) (lf 2056419) (lf 6346382606463792283672)) (node (node (lf 1368103) (lf 1008916274136809530) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1130534361105285182) (lf 6375989319) (lf 6375989319)) (lf 3260681) (lf 8412724187497681911832))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 1008923971389489238) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510223393) (lf 10066984982) (lf 6510223393) (lf 6510223393)) (lf 3227975)) (node (node (lf 14429905047) (lf 1035922479409578028) (lf 14429905047) (lf 14429905047)) (node (lf 1432179870104240174) (lf 1130485979237498892) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 61030076604459) (lf 819749693805658123)) (node (node (lf 15100813469) (lf 1116992771199549494) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 1130507971080994852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712130743) (lf 8486276976612030644248)) (node (node (lf 11879637129) (lf 123152416636986) (lf 11879637129) (lf 11879637129)) (node (lf 1794259) (lf 138004683096174) (lf 1794259) (lf 1794259)) (lf 3227925) (lf 6715389547731715719196))) (node (node (node (lf 614411) (lf 8264952087519248678956) (lf 614411) (lf 614411)) (node (lf 3691405331) (lf 9150612001129799385178) (lf 3691405331) (lf 3691405331)) (node (lf 15504007331) (lf 108862389141536) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 50031738724379) (lf 963869282075623476) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194305052832) (lf 2056212) (lf 869299194305052832) (lf 869299194305052832)) (lf 61030076833871) (lf 1026920777309929483)) (node (node (lf 15235063971) (lf 8043744286519220420662) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147973) (lf 138004279902246) (lf 128106595147973) (lf 128106595147973)) (lf 2056381) (lf 7896026202248525037592)) (node (node (lf 58827831861283) (lf 8486403099391829803072) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430134423) (lf 93467615510536) (lf 14430134423) (lf 14430134423)) (lf 3244321) (lf 8043591149838238384156)))) (node (node (node (node (lf 548883) (lf 1008892084880883740) (lf 548883) (lf 548883)) (node (lf 103915460059301) (lf 1026926275271098432) (lf 103915460059301) (lf 103915460059301)) (node (lf 2039961) (lf 111060070252556) (lf 2039961) (lf 2039961)) (lf 3375413)) (node (node (lf 5436219409) (lf 11543199788) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 1080989262411546724) (lf 34638307581975) (lf 34638307581975)) (node (lf 13208400242012121219110) (lf 11811815472) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703)) (node (node (lf 103914654638221) (lf 8265105214304626065460) (lf 103914654638221) (lf 103914654638221)) (node (lf 55530236715075) (lf 1130494776270176282) (lf 55530236715075) (lf 55530236715075)) (lf 1153054011731804336) (lf 119853881704459)) (node (node (lf 125905692565667) (lf 125356540198966) (lf 125905692565667) (lf 125905692565667)) (node (lf 15839346884) (lf 16845946950) (lf 15839346884) (lf 15839346884)) (lf 3293443) (lf 105563317338136))) (node (node (node (lf 4630618117) (lf 8412679153700431380508) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 123158724870216) (lf 4228243499) (lf 4228243499)) (node (lf 191321466421276) (lf 127556636950548) (lf 191321466421276) (lf 191321466421276)) (lf 3350935)) (node (node (lf 10182728842672787832836) (lf 8265123224305089069100) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953559213) (lf 1130493675550572552) (lf 12953559213) (lf 12953559213)) (node (lf 15638257893) (lf 14898937936) (lf 15638257893) (lf 15638257893)) (lf 3187075)) (node (node (lf 999903581619568790) (lf 12080463924) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1876165) (lf 16845635616) (lf 1876165) (lf 1876165)) (lf 1859763) (lf 7895909108658213191704)) (node (node (lf 10847144907794593103878) (lf 13422362682) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192777) (lf 138001997496390) (lf 62128917192777) (lf 62128917192777)) (lf 3244301) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 125354795368476) (lf 40133852209157) (lf 40133852209157)) (node (lf 12953460909) (lf 8486529212276024311894) (lf 12953460909) (lf 12953460909)) (node (lf 17248821409) (lf 7453376400973216923670) (lf 17248821409) (lf 17248821409)) (lf 3162443)) (node (node (lf 13745439023113) (lf 136350985551916) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886466742) (lf 1130494775330652172) (lf 12886466742) (lf 12886466742)) (lf 1630361895557480490) (lf 819754091852234759)) (node (node (lf 123708011454621) (lf 8265006136212335362102) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457260597442) (lf 1130525563267301412) (lf 126457260597442) (lf 126457260597442)) (lf 2039929) (lf 6715425574329711493144)) (node (node (lf 15637815461) (lf 1080989262411497530) (lf 15637815461) (lf 15637815461)) (node (lf 14430134419) (lf 76974940848136) (lf 14430134419) (lf 14430134419)) (lf 3277079) (lf 8043555121041219354652))) (node (node (node (lf 9887652990688889487364) (lf 98967589650476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170899) (lf 14630600794) (lf 12148170899) (lf 12148170899)) (node (lf 195719848542276) (lf 104464611000356) (lf 195719848542276) (lf 195719848542276)) (lf 3514795)) (node (node (lf 10404369013426299748362) (lf 1035926877187293236) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1153027620231053472) (lf 1130491477466808342) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16108085478) (lf 119852807700491)) (node (node (lf 12013887651) (lf 963870382929657910) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 1130507971483648042) (lf 15638012101) (lf 15638012101)) (lf 140754267504828) (lf 819738702179123224)) (node (node (lf 11544125602) (lf 8412679173491640680512) (lf 11544125602) (lf 11544125602)) (node (lf 14430036119) (lf 108860778528776) (lf 14430036119) (lf 14430036119)) (lf 3211559) (lf 8855247889082935050268)))) (node (node (node (node (lf 1597573) (lf 1080949679992553500) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 1035933474525855808) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376087635) (lf 10737680404) (lf 6376087635) (lf 6376087635)) (lf 3506485)) (node (node (lf 3422724115) (lf 864785693569187884) (lf 3422724115) (lf 3422724115)) (node (lf 105015642742935) (lf 131956697071716) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407277777063) (lf 15570812990) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)) (node (node (lf 103364630364300) (lf 117659824472116) (lf 103364630364300) (lf 103364630364300)) (node (lf 13490495683) (lf 1130507970409906202) (lf 13490495683) (lf 13490495683)) (lf 811091) (lf 15033171979)) (node (node (lf 15369347237) (lf 12214681654) (lf 15369347237) (lf 15369347237)) (node (lf 15839297676) (lf 2056424) (lf 15839297676) (lf 15839297676)) (lf 3449251) (lf 109961363914776))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (node (lf 52232909938767) (lf 6493992586751244533782) (lf 52232909938767) (lf 52232909938767)) (lf 3473729)) (node (node (lf 47832447000599) (lf 1008900881645305900) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 16845438984) (lf 12684992669) (lf 12684992669)) (node (lf 136905372803301) (lf 130856782774366) (lf 136905372803301) (lf 136905372803301)) (lf 774704900767711243)) (node (node (lf 53330676293661) (lf 900819985864540214) (lf 53330676293661) (lf 53330676293661)) (node (lf 47833655337027) (lf 137999447359520) (lf 47833655337027) (lf 47833655337027)) (lf 8121147495) (lf 702645111867277336)) (node (node (lf 12282290339) (lf 14362001466) (lf 12282290339) (lf 12282290339)) (node (lf 12396716465226540187664) (lf 138002265931850) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3162383) (lf 125354526933016))) (node (node (node (lf 9740205143286557491204) (lf 10469851164) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131954281685164) (lf 1035945569153761366) (lf 131954281685164) (lf 131954281685164)) (node (lf 7181475939) (lf 91269800181786) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 1261021641035644936) (lf 8043600170231632674868) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175926223028256) (lf 1130507969470382092) (lf 175926223028256) (lf 175926223028256)) (lf 1941733) (lf 963869282075574279)) (node (node (lf 2617548835) (lf 8855301946572114755638) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1130500274633703462) (lf 1646665) (lf 1646665)) (lf 3080313) (lf 8264952076524132401176)) (node (node (lf 127555161342116) (lf 131948912394298) (lf 127555161342116) (lf 127555161342116)) (node (lf 1720516) (lf 84671522357256) (lf 1720516) (lf 1720516)) (lf 3490073) (lf 774704904928591900))) (node (node (node (lf 94568470126724) (lf 7896026213243641315372) (lf 94568470126724) (lf 94568470126724)) (node (lf 1482805) (lf 1026943867457142880) (lf 1482805) (lf 1482805)) (node (lf 195719848296484) (lf 93469628776486) (lf 195719848296484) (lf 195719848296484)) (lf 3457381)) (node (node (lf 14698111123) (lf 7896071253637961613364) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 1130500273559961622) (lf 5033730115) (lf 5033730115)) (lf 16108085478) (lf 475147)) (node (node (lf 29140078338083) (lf 8486484158687564480566) (lf 29140078338083) (lf 29140078338083)) (node (lf 1044945627757707400) (lf 138000118448170) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17248952545) (lf 963853888912834584)) (node (node (lf 1400994) (lf 117660629778496) (lf 1400994) (lf 1400994)) (node (lf 1761481) (lf 15570370568) (lf 1761481) (lf 1761481)) (lf 3162411) (lf 7379517370382741323804)))) (node (node (node (node (lf 106663500726404) (lf 8043645193033766928412) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709976289488486540) (lf 12885770304) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909840411) (lf 11140382740) (lf 52232909840411) (lf 52232909840411)) (lf 3522871)) (node (node (lf 14161207443) (lf 8412616112101741101100) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 16107044970) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076870068535266394278) (lf 15570862148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619)) (node (node (lf 1564833) (lf 8412724202890844700724) (lf 1564833) (lf 1564833)) (node (lf 15369543875) (lf 137999044706330) (lf 15369543875) (lf 15369543875)) (lf 2056439) (lf 15301640203)) (node (node (lf 99517413499013) (lf 963875879145439290) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747535) (lf 1130514569895690302) (lf 7449747535) (lf 7449747535)) (lf 3383707) (lf 963853890255241240))) (node (node (node (lf 13221601413) (lf 8412724189696705167388) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605713) (lf 131954818023496) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967070935) (lf 96767089967126) (lf 14967070935) (lf 14967070935)) (lf 3195205)) (node (node (lf 10256777044238822162438) (lf 8486529189186280128556) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356244527) (lf 137997836746760) (lf 35738356244527) (lf 35738356244527)) (node (lf 16712081641) (lf 1071984267817238596) (lf 16712081641) (lf 16712081641)) (lf 1026906483658555403)) (node (node (lf 10625756950164750401552) (lf 1026920777309962294) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687883331) (lf 1130494776941264932) (lf 56630687883331) (lf 56630687883331)) (lf 7986798647) (lf 6715389545532692463640)) (node (node (lf 126456052375714) (lf 119853881704506) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107619411) (lf 138003608223824) (lf 6107619411) (lf 6107619411)) (lf 3293455) (lf 10201415704))) (node (node (node (lf 109961364447364) (lf 810742494819418156) (lf 109961364447364) (lf 109961364447364)) (node (lf 3557187619) (lf 136353804124246) (lf 3557187619) (lf 3557187619)) (node (lf 15504023779) (lf 90170691190816) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 10268893321) (lf 8855256909476329340980) (lf 10268893321) (lf 10268893321)) (node (lf 106115691323553) (lf 137999715434516) (lf 106115691323553) (lf 106115691323553)) (lf 62129856929895) (lf 12080021515)) (node (node (lf 3422871587) (lf 8486403093894271664182) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 1130512369261789222) (lf 44535120437257) (lf 44535120437257)) (lf 140754200477928) (lf 98966247473176)) (node (node (lf 127555161325704) (lf 16107044922) (lf 127555161325704) (lf 127555161325704)) (node (lf 12618104422856248672278) (lf 6493992579054663139336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277083) (lf 810733698726395932))) (node (node (node (lf 2214731789) (lf 819749697295401004) (lf 2214731789) (lf 2214731789)) (node (lf 169328347742228) (lf 126458870415456) (lf 169328347742228) (lf 169328347742228)) (node (lf 1062977070778040516) (lf 108862791794726) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457383)) (node (node (lf 18143888236557) (lf 8486367063997741006900) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1130512368188047382) (lf 14161584323) (lf 14161584323)) (lf 202317723713616) (lf 105560230330375)) (node (node (lf 55528894341157) (lf 8412724203990356328502) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 16845766704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3162371) (lf 83569997725720)) (node (node (lf 24741897609229) (lf 8855419045659984740416) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101255833) (lf 127552476282888) (lf 15101255833) (lf 15101255833)) (lf 3391789) (lf 8412535038512355262492))))))
set_option maxRecDepth 524288 in
private def p23948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ae07d813e9bd301ec16485bd1bcf1a2c3164adb9656082c593407980f203946d6811b024a048c02285670ac62bbc57d808504662b6c1768ddd05a61c1c6f2c12302362bbc0928afb05a6049c5828ae91a3a07e40f98af503c62692699cd330b6d2b6e0918127160a2ba40928afb0466046c5778085008a378c03d85b70d5e168456d802501a601426f1c06500c22bd46f0cdd5158d2ba62b083a3074e2c046778afe80f3046c09280450ac20a3c6d48b31010a034402885a10b461abc35885b70b9216b45748079044e08b45c08b6f03e637540fb81f915ae006403580fb01f12ba6092811b166203440428127174601142b08ae9012602ec1ed8b9d19de2e7c03383a300f5377e1d1839d074e2ebc5cf4ddd97020a3c57b4585802201ec2c285828bfb19a42fe4ddb968634dc5b54dd99bb22c92105c163041537661528b7c8c831a7c3204dd782c6087a6eac20d03e5374e6c98b691ba3141427a4d739ae601ea6e7c5b900f51636152807b0b1a03aa6e6c08502362ca26e5c09501262c3c0918af29b9318d416c4ad581f603fc10a8ad48417082c0fa4d7f819e35fa6e3c099017107a615281e89b8b01940f446238d66188a6e1c045010a04f405c8d430bcd35fe0698aee842b08546bf46358d4a18d22cac5950cbd37061ad8b189b7f19a42c746a58d4e1a926dec5bf00f536ee58b812315f536e612e827c9b6f07dc5b7463185a218c44ed49d789fa275a6dac0491a3e06b46b28b109b6717c40d64631932e0af450f46218c6218826d6cdad13b536c6683827a9b5b36b40928b149b5b36b45c64daf84ba09ea6d6cb15057636b415e8a1f0ace158c08d82ea9b5b048c15d852b0a3e0a744cb4dab811a01ea6d4c02515d1167e12e82a90b3e18826d3cb11098e2c7266fccdf155536962b185651b47144427a4da182520a7a6ccc225044e2d526c8c3a70746364256fcadf019a2bc26c2cd991b0a2b426cfc0d100a136762b08b7519de2dca6cdc69f0be1366610081fd1681365e2f38d958d3e16926c9c561074a0ea46c8cb6119de2d7a306c04700f6183405f4d8f8d6a18825d9c48b17653636030820100dd2ebe2b08cef175d362e04580871559362613d8d879a0e154a6b0c5910252047c6b04d8583f62b325d6cb6109162eb26c1c6b10b59346e68d824a9b0315845878b1d091633bc58d4d258a3a34943384d7f807a01da6bec065009205746b181eb0bde35ee35885f88bef17dc2f84d79829e0bc26bbc0491ac535d603d806d1ae716dc35785aa9ae300dc03b4d6f8faa1fb40bf88489adb0e941d48bac8b2b01ec2ca85c09ad716ec03d4d698d3e191a325c5f50cd2192a6b3c04900962d7a6b2c15503ed358e0ae81ae8703131c20f83809ac3159c2b1852b0a3e0a7c17882ce868f0be41ed83469abf122c1a24d5d99de2ec26adc5cd017135661cf8b769aaf2c6c6778b1c9aab014400080b89aa701ac12385ad1a831ac430445919a8234f45cc85670ac604b40948125023e0bc4167828d03862be42c88b7e9aa3183403d45919a9e16426a1c69f0b9918362e685f78d3e16ea2c8cab7008e08ac0438b2f162a350c06880990b7a339c05c45818b221832003c22b0ac2091c68e8607000e011c025858115ea2bfc2fb8cef03d6131c5804d4f80c60194588431f863e11fa6a6cb4503f62db26a5c6af0b9135066a08b449a9303f456f4d419a822dfa6a3c047004e02140688d4580a2345e03d8d170b4135065cc8d3d16da047c094812d03f63504045808f166d350611880651a82181c2c085b71a872be45ca8047075601ea6a0c231049613f45c945df8d16177a69fc11f05e12d265a48aaf06b62d2a69ec16903ed2f0e24483468d2b1a545e14d3b8d62176a69cc2231a6f058c0fb46558d5e190a2c6c5db0b0b1ac42dc400981da176c2ef85850b1a16e432a807b00120dfa69ac5e3027d162604c80470b1134ce2c085a100a116262db85b90b7616042c285890bc6176c2e6813f01da10cc05d4d31835a34be2e78d2d8d1617ca695c0b900a234a62e486af0b41349e35885c49a4b1ad434d4d238b2217d2341c6b30d0534862fa807b0b2216fa68fc15d035934761238d1b80f634663038d178d5e16da34ac561011e091c30385810b6e01ec1cc839b0d2934562b083a707461a565da8cef177916662cc86949a270cbc23f4d118376127a30fc2550a2116762ce861e99f733ec310416b82d605b42994d0f861a0e5a686c5370aa133de67b86209a170974684c55504fa341e35186118d6618422cbc6a50b2e18d416a46618cc2167e2cf86a10aa9341613582849a0715c4680c4bf0abd18c62cf863099ff04ec16b4cfd8c62186e35a861a99f71ad43074cf984b609f23e9c0b70525175e21687d28b37166c2eb4cf78d6a1a8267ac6b50cc133ce67985328c271a9c3094cf38032006c2344cf18a8202dc1ef420f848a04e416c41ef82c6083c0f74cef86060e1a676c2ad050517b62f686af0c0d33ae157856e99d31924673c68b0b9d33960b281670a65338e1cc83b899c303841b8805e8ccb1abc3324cdf957a107c5604cdd856e15ba66dc2b10add33662a9847119af1a8c339c6b30ce5335626d856e99a714c429181bb053d334629d8554999f0f241e5801e999b1384271807a999709042814cc984c60af41534cc782d206fa1b0c33d06c1) (q (ReplayFast.packedGroup 6 0xbcc1ec8387173e0bdc17c8b9b173a2d761b2834c96a705540ae8db68e1304c40598079025e2e841ae8b5307d22e722f2c079051a0b3c1478b1701320344042804501f61c2409f85e70d3e16942e685e501760f645d08b5386ae0d741af8b9d17362d3617d834c8e1304c403c828d059e0a3c58b8099016604bc06880450ac2110c22083d90176172435785a10bca0fa45ce835d174117960688085068f011402c42118ac217742ed869f0d6217342f280bb027e0f642218440817b034404280b300f2011405e8003161e018c6e385c90b9e1abc34585a10b7a0d1c03d8211167e16a601380508423021402280510042008c567821500ee2d5c1088d988937008c5a643478ac214ac293851f1b262d2c5b48b6509f204b41518b5b1bde0b4c318837b16ae2d846e98cef0945000e068808500f216c40018b13068e2c34105849b16210d1e068808500f201140ab8ccd0b5208d43348b250bea2d4a001c5b1068e034404280451b8e172435785a100062b4c01180508b63034404282271999000e02280d11b8e173c34585f30b921abc2d080850b62333402882350006009c3848b538362122427c4b4d81fe01aa384cb7d04162d4a2d8c0d1010a126e1168ccc817b02f42b3813100f204541a3c04501a20d1c6e385c90d5e16842e7868b0be603440428045199a0144113822d046a000c0138ddb0362375424484f916f90d1e068808500f23334113822d1626375458840bd8ace04c403c811501f6034404280b3008a158458780630132371c2e485cf0b9a1abc345869f0b4216f42ee80eb01da02f45b08cef07122d7c5b18b5d06ba00a402940bd80c614ac28f841f16ca04b41518b5b0c620afc1bd807a80f31584295851f02460494093811b00f235541a3849b054637345ad8b6516522d346a38b5503e607dc0fc8019003a03e41c380fb16c2019c38482d31bde2d5c05e8dd50d162b3c2d8806a8e1303446e18dcb15c1126e6aa811b024e048c69e8d910e12127424d47098ac2147c2b1852900ca019c5958b751b3a33bc1ed83f308a22ddc22287088937364469e83471aaa046c0938125024601146a88b6f16560214068849b00f616ec699869f0002356a24dcd3d1656147c2b18529046e2df427c849b08a22ddc1f98b73088a0f6c5264d339aaa046c69e8b2b01a202146994d519aaa046c6a880d1165d35466f183471aaa04940228df1000236a405c822f1aa135160228d449be708bc1128b809be336446aa80e51b5a046c09381250246011428f85630a52378c699807b045e08c40f28b31174e13e424d845117420fcc5ce844507b626c2699c0451a65378e08d8da3810a367e0448b369b23049c5ca4347824e0d1c5ca45ad893613e21a3cd5500f2046c09280450ac20d1c6e68b5b165203445a58b4d1a8e2d540f981f703f2006400e80f9070e03ec5b080671b221ac42d6806b159e37545ab82d3045234726c8c5b90bca01ec160813c9a8f01e45a68b4b1aaa046c59480d1024a2d6c6e6804500ca08bc6a24b4d804a2b825a5c5611b210d1e1a3849d87560e9c68a8df309f10d1e6aa811b024a01141a386430d5e168424e802716962d345984b4b893a009c1a386430d5e168469e8d55023601145a58b2b169b02146cf4b4b868e191c34f85bb023601945a5449d868e191c34f85bb1a7a046c0928b6d093a01945a58b46893b34f45b6828d01ca36b42b1856502c206fc0e081c5093a2e442638da317312d2e022822f165e021403d4b4985a6093224ec5610a4e147c6778da509390d1e6aa83471a8e2d240e28b96969301140268561169a33bc1c38b4b05e60bf41ed8b490685351e6aa8045024a0a341a38bc31a7a351c5b64bc38ac22e7c6778387173a007417983db178606fa6a3c0651aaa046c1178d47165d0d1e69e80e51b5a0d1c2638b6c868f0a346aa80451bc637c42448347173237ce24d8b8e9be306fc27c816116a5378e0338d3d1aaa046c0928df109f2019c69e804509120d1c24d8b9d1666378c5b94df1974e2cf45be8de3845e351a6bfc0450ac233bc1c38aff003a0bcc17e81bf15fa12246b2c35b068935560918af895972c1c24bc49709f101e608d8127024a048c022807915962bbc57d8b05010a08cc5748d551bc601ec2dd869f0be2347c0d68d6515e93556091812515962bec119811b15de021403c852b0a3e069c15180e51b5a01142b3856305da2bdc16986e11bc92b2e08d804d159635540428d8b1659355603c811b024637c41198ccd1afe034456e4d2b9a3e06b46b28b2a999b01142d486690bea06b400680031a552b2e03c811b024e01146f882331596333459c80d10b5219a42fa8d1f035a34be6b28b788b5301142d485d11aa92b2e6f8823300f2046c022808500fa2b2c6ea8add1656033c0498d1f1a5e02e2666cdf1046601e40228ccd0d1616f42f981ad0366002c244807b09f20eac68a4ccd9be208cc03c8123024a14ac28f81a7054603946d6811b008a37cc05e86eb1bea094427a8999167a137c66685f78bee06ca6fac94903e6220c0f18b2a9be701e409181250a56147c0d382a31bdd37c603c8123024a14ac28f81a70546046c09380450ac236a45988ba3010a034402885a70d1602f44be4b3b9676141459e4def8ac225f26f6cb3519de2cca05ec5e90b9e01142b080d1017202f4048843301f2) (ReplayFast.packedGroup 6 0x740aa8163070e2d3c5dc8027074a17b403d8489091616dc5d886af0b9d0e0e2f2800d023a04a402285670ac2158c1d5849b05da0e0c321806300f616ec34f8647083210ec5948b5b16c21bac5ab443b8876158c2b38129023a0bb42b0815502ae2d4c0fb8ddb16562dd4375c2d3083e280221dc3ab008a018c03d85bd0d16199c2dd869f0be2158c2b38129023a0bb42f681ad09160a3421d87070dd62cd420f80bc887712241d58b9f173a2dbc20f81f7003a0d541ec843a8e0f1bac169870701791bae03183ab0ac228043758707883e2e12321c5630ace0034094811d05da0eac03c8b0f162e2c2c5898b1105a607dc38381550dd50e0e2b18567001a04a408e849b05da0eac03c806507062c3c58b8b0b1626057416986ea89370eac2f28079008a158424d8dad161e190c6a78b111b4e01ec2638cef070e16ec6c08b1b05e60bf434f8b190c8e3592321c079008a07dc6ea801d02aa2b24030802300f617b42db848909161abc58d85cf8b42173a24dc3ab0bca003408e804500c601ec2db85bb0b7a1abc34f868b0b42191c2f886670706106424d8b29166a2cac56d841f03ee16a421d80191a56032c1ec828d0191126e1d585e5008a018c03d85bb0d3e191c1c184190b7a1a2c33385b70d5e16842d58643083e2dd40f98dd503f2126c56c46438bca003408e8439088a2ddc03c85670ac237541058115107a04d407f85a9159910de2b08b75083e29aa20cc0450ac20de41c3801d05e60bf40fb8b7116aa10dc6ce438387561794022806300f616e435886510bb6003408e81290ac2149c28f838319de129c20c44378916359220cc561001a04a408e83ab008a018c03d85b90d62176c3288383070e0bcc67785bb0d3e191c20c8b29166e2ccc1ae8d5e88330b24006811d0ac611442b0812907560114031807b0b721ac42ed8651070633bc2db86af0cae106415289d5139211145d7848b16c510665d08b9d088a0d741da438380c60eac21b8419173e107c2638382883315841528419138510de2b0843716611796006811d1b4510de59a82a5098e107c4df400d8592000c03c804515da2bcc5828063001a2ba421b8af503ee00742f28b09046a190c2f6808700fa378457b46438912122c57f8b0706d60d3a2f2c00300f22bb41648b05086e2bd457981f315d20034031804509f213d424485e50bda089c1288af68bdb34840d7443780060b245828ae915e6003403c8aed00c601141168437161213e424481af0bea19a42df807b0bcb0224581443780062bcc1648b0515d201e45768561086e2c0420f84c714dd0e0e1c1800f020203b221bc0450ac233bc1c38aff05e60bf42458afd00520d6c1a286430d5e18f418942c9800604ac57c400d82aa05740fb8af4800714ac28f80b316b200342f282bb0546000c1478ad5046601143848157059206b20d9c561074a0ea46f6400380062d6400685e5051e02cc295851f05760a8c56a8233008a08e404381b30bda10dc4a48bc4886f0a3c56a82bb0ace158c09082ed00b210dc4aa494980c608cc56b8b79054a252256bc56103ee07cc00e81f9070e34741d28bb88bdb0114119828f010e06cc56a806300f225242f683ab1bd117b634a8dd903f207ca0d9c4f909ea122427d85ed03652b5611980791b6a0b262f8869f0c560b22384c949054a376c5b6820b168917962f28b8c8dd708d4022808700f616dc2dd86af0d3e181c2f8824d035e137c50f469d844e13e427a848909f606bc2f6c5ed04991796001811f165d16260fb8b2a801b000c03c800d0b62162458b811f161516c6090812d16611626001800d0b620b442c48b8c8b9f0d3c1ab80548b931acc34e851c8b132d64001811f059e0a342c48227045a08d45968b2b167a07cc12884f48b13011404c85c9166a0e8c03185888b9315846778387166600741ed81f7017e2cac2e7822d1a5a347a2d8cba3023e2ce2006cb59000602cc03c852b0a3e0aec14782a31bde18c40068435172a10de14782330242018c2d88b33166e04840228089073610da2d8c12100c601142b08cef166a0dec2c4cb37011210de03d85bb0d3e17c4695443596420484585400d851e37bc119843500f20114375800d086e162403d85bb0d3e17c46da400d8dd610c40598079008a158428f852912e60fcc6778b1d0746162403d860d0b76003434f8db28b1301e40448b1e886b0aec0598079086204bc6f785610a3e14a40318099083e25240738807028e261c219843512e618341f9808919de2eda05ec5611bde0af44e140598ac22802001c059017a2d642b18003051a0b3c2b3813105e204b40688085172a16245a285a90b4a1a7c2f38141088a2e4a2c4c079162a018c0688085008a082c56a8b6d0b1208b403d839d07460e9c5d78b908b5301142d440bd80b203440428079008a02f42f285b115c22c5c5c080991b8e370c2e480fb01fe1abc3848ad70b42014c10a8027168d2b8605e85e501a202141198ccc8bcb02f403c805901a22c3c04c8dc301fa2b82162c2a5058902f605e8b5884230264031821101d502f61478b8c80b3034404280b300f2011416880bd051a0b3c5ac828f162e018c2f2870916a62e846998023004e00a456b8b47173608541c48ddd173e089c1cc8d1700b134ce03c8b170132018c0688085008a158402985a10d5e15fc2e480110176))) (q (ReplayFast.packedGroup 6 0x18ec31c82d8817b159c2b180bd159714ac28f829a817b0ba402cc0bd00b11c2603d87090b7128862228a648bef17dc03d49df845a347a328c6b10ca125265aa8dd5159d206e2458a6a8e131ac4328837e801b158c2b2800c8e0f131c4ed46eb851e1a7626389428c8f149c28f86468d2b0d7c1da466789fa0eda323c4f509f21414251463185a6206a316c22904662d5a2f2c5630aca13f428689de8b83122c4e945b1804601ba0b1cbbd0a4e147c2538bad13a901e60fb801d000f15841c3400380f2001c0448b1f02c615844e185b1023e001c0448003054a2e82001c003000e022469e8b7682c7058c0038089175e2edc2d8841f000e02240908bbe8b7b2f141ed8b0882c714a42d881210a3e047419a83f3023e001c04480031a7a2ddc5818ba1054a058c5df45b19b46001a2d2cd3d16d916262e0807a8a132c1420f8b00893b1a7c2c344979b3a107c5bc44358ac2159403b8017007e0e1c1c7441980f616dc35785a100a90eee02280d10175001e0018007070307245cb42c79b5a369c59241b39b2a196a003c00716fd058e1ed89b6800f000c2b18565000e003627a84970a21001e0068079000634f46a780450b220b240b18381000634f42c8800d00f2159c2b18b990366001c5858b2b05da0a944d241b3874a06ca003c079000634f46a785910592011403d85bd0d1618b41c082c7023a2e645b68079000634f46a782a51b5a078c0034381800634f42c882c9001a01e46a780450ac20e041dd8b25167a376408e812116122f1404c8d1500f616e42dd86b10d3e176c32380ef083e2ef46778387176a0bcc17e83db06860d6c5d543bb808a01e4001800d0b2234f416483811a9e158420c849d098e06cc03d85bb0d3e191c2848b0b086a2c7408e8cef070e2bb458d82f305fa0f6c6e08342836715840d983ab0775142615285611386003403c80031a7a353c022807b0b7216ec2de86b10d3e1a2c2ed86470c5a0b2c1468b2f023a142404c842b01d514260018d7f160112766a785610a3e14a45958b111ab20474090807b15ea2de42dc85bb0b7a0264358869f0d16176c2e68667093a2dd46ce8cef07b60fcc05f82bd136d127604c841f01da10b421c44199a9e15846d68631051a10645958d59023a048457a8b79013218341ed8a6f083e367220cc2a513b50eee1d4812108310e0669e8d4f02c716c45988b17174e2dbc5d1811d1bbe2bec03d80990b721ac432883811bbe01ec2dd869f0c8e15845cf8bc319de0a345ce83db0c190036001800d09ea16440b1800d000613d42c885630ace04c417683bb093a34f416480791a9e011434a8079000634f46a780451a3a138450f449d8482287c12089a5000634f40f18b6c8777158c2b381310006003427a859105da28840b1c2d3171900360018d3d0ac6159400683bb0b2214241648162842335b45da83a11779058e0b184fb000634f41088045004e01442d2869f0c16092c5a481fb16dd08460018d3d00f2011424e812b0b122bc45a38b0d1a922d0415282108b130714001449d838a2d3a21dc5b700f5058e0b1812b17290eee0018497172d058e0688af8801b000c24e84fb00f2000c69e8d4f008a158c2b2800d0b2214241648d3d038a058a006c079000634f46a78045001a0b2403d85b70d5e181c5a48b8c859337cc1148b6e82c701ec68d85b70d5e181c5a48b6f03f62d1a006c003025204c469e85670ac60bc4167828d001a08945b6400d80f2000c69e8d4f008a01ec2dd869f0b9a2b2c0688dc71629000e03c804505920034094811d02c613d427d843b00062c3c5948b5b16ca2d2c031808500f616dc357860707762d245ab43bb8006058c6e88b66800710ec0b184f90912003408e82c900f2011400183bb16422ce403180850bca190c5c482d30d3a05540ae85888c8713e42b085270a3e37442518bbf19de0e645dc45e580f616ec34f85f10bda358c697458983ee2de21ddc43b02c613e4244800d023a01e4022856107762c2c04285890b9e07dc00e8155070e17b40338b1c8b9f353c588815d0bd916262b083a3074e355a1ddc43b02c613e4244800d023a01142b080630776126c6cf85ed07460e9c6f6449b82aa05742c443bb810a018c001843b02c613e424480450776055c2f6839d0b9e37445e043bb810a018c001843b02c613d427d800d023a0b24022849b0b9e0eec03d82d31a3209322e7c4f907460e9c2e782d30d3a05540ae81f71b39173e5c5849517050eee03c81630bca018c006811d09ba13d42e7843b008a16541dd45e59626374459145cf96762cb21ddc16309ea13ec27c800d023a0b2424d8b8b092a2e0c5c3844506ba0eea24dc4f90ac2149c28f85631ba2128c5a88451178233bc105844517762dec20f82a51371000e21d816309f21224006811d02520b2400180451b762cc45a98ba300c602146ef85ec8877058c27a800d025210ec1198227045a2dbc1c18b808877058c27a800d02522d6c117822916aa2d5c1c1c25103e5058e006812902c607b60f68235046e2d6a0f6cb6904662e9a0b1cb990bca003409482c900f215841c18b6517462c840b18b79054a07b41d283a9083335745dc41ed82c62de40ae80791642018c022856100f616e42dd86b10d3e17e432381ed098e2ee4677838717620bcc17e848b1aca2ea20b1c0791642018c022856103ee) (q (ReplayFast.packedGroup 6 0xc0c1a642c780763382162c003157503ae031809501fa03aa152c57d0add0a8e2d186b10b8a02ba108c6970c05082e2bd8cea836b136c10d41639a8217e209ec57b055e335207fc4db071d02f61198049058a347c2f8869f0c5501ee177856b05cd01be35785d8801b2e44006811b171a003405e815d00ce0394295851f02460a746d685630ace0ba402c837b00de34f40e182c900f60b245bf8b2f008e022c1698d4d1a3901ee033812315de2bdc19a82d3062d01be00680e50a56147c091829d1b5a158c05e856705d201641bd806701fe06d4316806f027a2dfc5978d3701160b4c68e807b126a16ec0f1869f15c61734152413d82462bbc57b808b1bc901be2b1856705da048c07f852b0a3e0a8c163806701ca36b4316805906f60df419a806f16522c9c147849b1a5617d4334858f15ba024c105406f8c5a048c07f806f06d2022c169807b1a3a16dc0fc86af03e635c42f180fb027901be108816300de0b4c6c28d1c80df2b4c5a18b6b03fe01ba1fec1ad070700446df85f4827b04f40668adf03f62b8a1b4c0ff16ae2b945a18ddd02ae34c4152433582462bbc57b8af101160b4c68e81f903f607cc57a42c78006159c2b18ab9156a046c11482ed058d0c5e69e804b0dfe2bfc2d68ada858f019c0918003156a362c5548aad008e0b4c5538093019a049c56083a300f616dc2dd86af0d3e178c2e68141017202ec146843300b10a9604980cd017102f600180bd038e2ada105c031002102f6006811b017906d60da8af882bb000c55b40bd80062ba4589800d017a07342b3856305d60034091852b0a3e0a8c5678b910a4e14ac0b98059024603fc0728dad0aca019c1bd837d16da2be40da8393071e00dc5ac815d1a3e17d433485bf0b1e082c065805f062e007c0488011054a2b740188b26854b36ac5c9420b8b7e174403d80b901262b740468aea836b0a3c5ac40ff808e012457940bd81ca36b4091800315622af45568aa9009208cc033828f017a2b141d284c7156607cc1058dd503f22abc552807f00df00b403740bd80ce01240018abf15da0e6403d85bb0d3e17c405e81b502aa05740fb8ab2817b000c24484f10a0a2b0a006cb15171a02f41638335054a00340e58da517162e642f28b92801b0b1c05e8d3d001a000c55a8abd0ac61594562850d01fd0cd62d280bc858f0e0405e42538182028a108c08b00fe2b4a0f6c003158502f658a8b8d017a2e4207fc00315662afc15284c713ad02f607f841d017906be02481ae82c7159c2b28d3903e504be1ff83fd00bd03fe07f8b17163a2c3c0338049046604bc1638b25041637540f983a5161a2b240fc802d00de020c58f412f961e08cc0248b1d00ce13e458f84890732058c6ea81f7159205540974163963a2c7c1cc84f90912191c5878003155614ac293852902c6020c0468ac9161600dc0f6811d0421058e11980490b9d03fe07f81628423050c02f81cd01460d240b9801e83db0cd427a412f810617b207fcb91162614ac28f8967054603fc2de81d316f60a943838bc681ff37445dd84f5070614ac28f81ed054613e424484f501fe018c567812f02422c1410882a504a62bcc5b18b29008e02641cc808d00f616e435885db01d603ec19ac2510869094e0908253051e2be2129c15d009213e424485610aca250c49d81b5071e0dec2fa82fb007e19a42df807b15da0da402f83fb06990846090806316ee2cac5aa8af507320234024828f0bed04be295851f03da0a8c0018565025e2c1410880591606337a108c4f5028a094c21a41ed89ea0e0c095811d01fe0cd40318acf159607b421b8b6502ba084221bc11d0ace158c20f82eb00b10846024812b023a13e4244864316722c045df41ed8ac611442b08b771656125c5108b7881ff03fc0b1c00315d103fe28f86470a4e129c29580ff16c22ef45d686eb0c8e2ef45d6851f0a4e129c2b38561023a058c53582a501ce2dd44298dd5022903fe32381ed0a3e149c25382111ace018c2b3852b12ce0a8c21b8121173214240f0820b1baa07cc0fb811503f205542e0869d16be2bcc5948949167e0be404c80ff005a01fc008849d00d51a761478aff15de2b1c245807f0bd9170600185c11562074c5b345c18d3a17040e98bb28d3b15844a0897701ce20022e0c00315762a94556848b01fe2002284c51f0a4e129c2de869d03a617045b344378a56147c4b382a30c8e2bf440d843703a614240f949678a3e159c2958563023a04ac14d82eb15c20162375c2a315a9170614785c1054a2bd234ecad7054a1a722dec00315660a943754437886e2de2284c5bd0a122c222dec51f0a4e129c5b385290a3e0fcc2b0841d12ee259c5d985bd1769206e28f8527094e000c2b08ab1158a2aec66f881a962737545824b09849e016224ec49d0b5d2c162b2839280df35cc0374509883e14241478b648b830a3c57f8b0915b61702375c00315622aa43758ac495af1584293851f16e6129c56b841d12ed2c0e1c7803719c12bf6152870715fa2f12580c08d0bd92bf61528561083e270a576c003155a023455f44378a4e147c5b984a715ae10da567cacf045e08b45ad4acf959e2dba574cab903a62e92570c41f17292b6e56d8b08859337cc1648b6a95b7131c57a4ad595aa2c0256bcb7d09162d5256ac28f13292b3e1198b54959b19542d046998d32) (ReplayFast.packedGroup 6 0x36ba5b9c33d09192dc6257848096df01041cb4327864e0e5a5b6c197090d2dae09a878696d304ec3944b498a76238210ec089043901ae045806a800b022400246b5811e1ad2016c02d1b192c76041806c9623134c28841e9845e07a22dfc08b0b7d1b061cc8b4880ff00ac03f45b180fa16c235fc06300ce2c74032807916211ade2b080f900360e1c092800c8c77018403286c10d6e18ec35f4b67807a0692378cb630de12d96260837696c7018c032863896c30fa4301468982fe081a31dc62f02fe18ec3444b5f8a0625dc2ab4b5d8a620a7a5adc54d0a960d42330c35d0cc12d5e51d84df14792d560ab823303592d4e1e3833496a314cc17f8b4f88ce007a5a5c5790a192d2617b837e869f12541a7416982d207c25a3c2b7163715dc58d4b4582c206fa5a1c4270bdd2d0601f80768cc70c4c33183b486e700ec1b9805e959314dc22a8ac90aa52b5e2458ad680d704240354b3f866a0e1a59ec5ef03592cee085813e9673348c0d74b3787b602ea31ac6350aad01ae100806a966b090416c466199760d7c66043dd8a7219841ee4051810a014203fc10900fe01b2599c30d0d152cc6197847f165f14b41eb4b2d882617a61e283d680a303442f480509657117c23f4b298d52155a2cac59507712c9e0ab81ac964b078c6644b1397a22c4c6134b2382fe09fc590cab108ed2c7e1168d76963713542b74b198a762c5e6c38cf8962b31a41ae8c668b5317a42d44b1386ba30a2587c551084a1a82586c45f09011296308827e8943129429084a096170d6c64e4b0988ae2b22582c45716072b242ab4b01878a19fa57fc4db00ea0e5a57ec2f906fd2be615f82a695ef11542374ab5956a155a57ac17f08ed16b62d6806c95e72bbc5f74af189a211fa577c35d06be326a576c5a10caa0d0a560c54715812bae26c856e95d31a3434e4ae5819a2f4a571cae301a2034c60a4ae3982e033c6184ae197ea31240678c2a8d3f0adc34f4adf8c2209f2324c45f094500162d3864906ba0d0c002805295bb33f416b4adb82ae2b5e11a81ae843b0ed410e865a95ab00dc02f4ad3846e0b2a287c0471b790c2e18585328a17142c2b4850e959f04ec321c6430aad2b36278860e95970de42644ac98d4619cc2374ac7878a15342994ac588ae11ba256c45f09590cb61378288843f0adc26d8075043d0c6e18d832d003d2b0e2a18ac18aea157a55fc45708e21a363468678957b064c14544ad895a11fa55dc5430abd2ae617c858482a305441784ab78336120255ac6a30c2236e2559c4711563142430a4aaf84b602ac13e44eb874a13ac21b8dbc8c27184c6d74aad8d4618446d747d388ae11c234bc5410fa5167629d82930aaa16743564513855e1a5a0b8c5130a2e0f720b7c16f02e214ca555c04902ae0dea2f8c2fb0be12aa603383a308752a9e01c805e954b115c66c4a2188ee277e66b855293af115c23a49778b321aa24b3c64319a1252622a845b131517e62fc83428b5b16b42d7481b86fa168a383c041003d091e070805e82c7089412381631b891bae112815903f607aa35ac4fd04991ace1f483528d6309ac357c2b505091a9e22683348d3f01d408c469d88aa11c234dc4c70ce11a5e12782f08d2b15d42b7468f879a0cd2346c58f04f51a2e1e383d68d0f0184032863e8d030f1c33fc32f07ad19ee2a683f28cef15dc2b74675855a0a12337c32f090919b60a782ea8cd715b42b585068cd315e412a82f08cc710bc32c465f8d461552327c5790add1936186846e8c97118c230801e8c8f0f1c17744cd80ce019426646438c6a0b5a31fc241040918ee2c582068c730974155462f80ce0194302462d8d4a1a12315c24f05d1186635285548c0b115c267460385f62d722ffcd4b0b5517e65668052872b136c1ca45f78b4201522c6c4690a65085e10b856e860f0c1c182853285cb0194117858c85070ad414142e385ca0b8c2b745f584d60a0a2f8c367069d0a8615080528bdb134c2b745eb85ea0d0a2f4cd97027d179603780ec8bc3097415345db887634d22ecc42901d9174667281a4843b365402a4219843a15b410c410f821e01da2e7cd95068d0a8e15180508b5b16b405743019a52014217fc30105fe14ca2e3c081005a08042e342a18b46360c03642998532149415045cd8c960d12004c0670011171e0308d528b8b01242f6459f8a76167a0f4c06503d1170604486948b7f08a45a445b180c216c22dec22d1af90156022805480a301140284057808a015a029c04500a506b602481ac83d701940f540ed80c603b2077c06301dd0d16025834480d70184035434380960d0a0d8c049036102fe02380be8177011c05d437f80ce0dfa036c06100d916ee35386748b731acc2ff45b78d6617821ffc69f07fd16b634f85c688771abc21d437b8d5e0dea2d2c6af0c9d164e31d86388b1f18ec30c458b8c7618122c3c66f0cd9160e34b86868aff1a5c33f451d8d2e1932284c6970ced109635a842489e31ad434044c78d6a19ea24ec62f0d1d126e317866a892f18bc32f44378cd21a3221ac68b0bd10df6358837c885f1ac431f44278d6217aa212c69b0a39108e331842e8023164c00844218b1e004220ec58b00210ffe2c3801086fb160c008437b8afe00421b4c04913bd02e602380b8866b158421143178ac21092177c56108410b9e2b084268593)))) (q (q (ReplayFast.packedGroup 6 0x146e28d83e087770ea41dd4e01813202ea6ffc02300a50aa613182a8981321b46dc888c88f301940318c0882c711e4020415982b207ec0b1484190821cd409d8824842b08541068172903b047408947858192004c02f430386060d52397c785027604dc39747858f0a04d440e4dfd9bfa282c3c78135105537f66fe884702661eba6fec13b026e1cea5b8c45f16e137ee0238049052937e656a81d49bef350c1ff83c11b4937d63db840914f919a60a682b10cd10ede1cc83b6808301040d244658a4a14bc2af856909010d2e232834b094517d615685f49be7331c0eb417d82fa36ba6eec4570a12160c6ee8470828715ac1fd81428917122c6544667811e199a20cc045083136ee012809501fa02140768dbb00a537c61d082f9068537a66f486329bdf0c8c67d42bf857e0b526f6c3c70bed379615e8de4835706ac2474de98c46379612e82a88bef0c8c1eb43b3876617da65ec35b197917b62bc85ec92ef14044bb85529bc709742124de184ba33ec2124aab97c6122c5f745f7804e2aac2fb4ddf86de0f5a40dc81b00a90a4613182bd0521377633c817503c2086a6edc4d9165e12126ecc16f03ed0e0e0ab838316a901ae015806a800b0e6c00246b584561ad26eac0cd1b490e5603a839495af0ad4145466f855a19a22fcc4c10c3d173626b866e805b020401644eb80ce13aa2d4c0850b510eee24585cd15ad03461af802900a50006068800506ba339c1dd800f000217e26e9c2b319a93746159856e9b9b05d423b4dcb84ba34060558d08956f13e4283434988be2ada18dc27304e2117c1a4831b1a02363223fc32f09a215dc283847f09f1372626884b91661371e062829e9b8b030414f4ceb8a9606ec675431f88c20c7a6e1c2b1029e19a26e0c1b702e536fe16381da9b7734ec2d14db78562053c08c4d938666364a6dac11f024a0452572c11f0221080e0f1820295c72b8c5ec8ae517a12b3656684ca9b670cf452f4db183f60b526d5c56b023136a615e88e087a703d41e94b1d805e2c726d3c2fd003d369604980ba800f001c006416187ae148c2988ccf02c2368e14f8129053503c60788113023a028a58acb1517b10cd607983349b3f152c6c685329b3b0af44ed4d99804a014a04fc29f013e14ca1f2c3e507d633926cbc26d04de007a6c9c2b50642362a6c6c2711b1936461f883e70a653636139801e8287050c2204d8b865a0a24136801e828703cc0a181129b0f14c414d4d85857a1e026c0c7a51aff10cc3d04d7d8a8e35de139829a87a70f4c19a4bbd82fe2ef2590cb2104f535ce4f1894b016e1e0a6b6c9550f1602dc4f94d678a7626626b2c1e11ac9165627e85949acb0de42674d63871a045a6afc2fb06a1357622b84c89ab7077455381d69ab31a9428c8b2896e70c34564458b89be2dca104c58b0411355e29c8a54969f15242998465169d35562698323071d34ae2338d2a97570f246a84b29965211c230fc4d30c3d275e2bc8baa8d1b1a344eb4d53999e354618e83d69a9f06240cc801e8693152c0dd84650692128a6a6c4d3072d2ca62848b2899af335c2ab4b0f8a762c3a66bccd70fa535261bc86049a8f01c408c4d3782fe34da68fc2411a3d19e622b84ca8b17162c33c4d4184b634e60bf8abe8d331a6428145d5885223e224dc6110ba90c2618483868023126c0084d3784b62ba269ac30706a918de2cc86369a67027c0644d3186f20e3a697c379061a0e3a696c3bf086633c2348c2410a01131e26386909a5706e42514d2982b20ffc2fd8dc49a43117c2414d1f82760b6268ec45b09be132a68dc53b0a72235268cc91d0866245a68bc53b0a72253268ac3af1995341e12082d49a0306742414cfd8a7214ec4b4449f8a9606ec22f84af093d33ee1de83d699d70d3425144ad89ae12b2670c4d7065e2caa66fc4b3158533666b88376999b2b244634cbb815609fa5c5c53b132d298e5c5827e9077298c216883a94c7298c2158842993721fc55787489893262c55787b2986310b44014c2b90ae305e2168a82982b10b43f84bc78a96119c2994a6794ce10a453d4bc5923a10a4491497580e2246e19883969233246c214891e8fcf1f9c3f4842b12311f9e214842d0fcd20864bf842912e9207e214883c8b77207c2148820895316ec23acbbf08e911fe268845f095211fa5e1c45b17612f062a48532977f0c341eb4bbd956609fa5ddc7e1085a23ea5dcc04107ad187e2bc861e8b2f165c2a949df93be2b125d2c23917492ede0a68118907710a441d4b0f84b62c3a5dac883115a02dc3a64bb38a8e0a6a5d8c33d0aaa1aa42bf848c975f115429b8cd88a7f096c29f8424975b13745c0850c975709541744511897214425d4c54b053d2e9e0bf8b9b973633425d1c57117452d2e12a8b4a974b04c416c4757826e04cc3ab4ba38a8e34025d0c4dd0a192e7e0bf830b84b609ea184c30906152e7611c821a9737096c6d84b999b7209f412d893e972304dc09987a6971b155c35186111b7209f412d8942894b12942aa4b8b9a0e155a5b5cb6b10452e2609b8736970f0cc41eb4b85857a259a5c1c0e50c712e0611c82d896ff37242aa4b7d89e21a425bcc57716f12dee22d8537161d12b619284ac8d4b36c42ab46858d0a1a942ab4b2b89562caa5bcc2510a1918d631a82d8894b12943514b778aee11425bac63919f6) (q (ReplayFast.packedGroup 6 0x3032757c0810106323a609cc13021231aa750c0df0f0934961fd805e98ab14e46924c51999e0f5a627cc55189e0e8c6284c55874e0e8462a41598a6e137c686862d175e25dc35481590b32023c27f4bcb97962faa55ec2b31579396e1c6811898cb319440c4de9886628a2556caad0aa118b6686862d1a39227644e874110ea218c73d87ca9a1732e42458c86979b2f346004b418a620f241e58d4f05050e4e1c98b41071d1e8e07287a2960b2e8473f4adf836e076a129c27304a51446128856b0a211cc639883f51d41207e15e8cfe8e632c14398881f1d5e2b7c2168d0b0856396a56fc3f5056e211c1fa8b05056e10a47124843907e10ac530451585b22dfc319851515bd207e1fa8b05056e0acc3f3473187ea2c1415982b70fce0fec39847a39bd20b5a398cb05056e1cc440f842d0e630fd458282b710861e8c215873090870fd415b80ab078a0f5c421832f107d210e15b83f501560f141eb830d0aae1a8c3398ac510851dd640480ab0ee93abe58282b707ea2032756c2510a213a9675287f0818b03140514eab938610ac40c4ea98856201a753c187032a007a632cc6510553a96215891c960b0fd45824e9f885a1fd26d4cda911e52c161fc82b705663a7c1fd8b051d4610b44e487af01562ad2582c3cd10ae0f5c580830d160a213a751c42d12453a8615b83f91d3f216c2168a86923701cc48d4e9d857a0aa274dcc151245319615e880698bf08cc1178c7695db31946338bd918be31a458a82f5006a2bb25c4c56d15aa0e5a3d5cb89140e210c09987aa9d331eb43c681370e711a3e1f681230d1d03e605080f89d2f2efc2374d258a7625ca4cdc4571a4915062a0899a9d2b0fec206834c9ce314e4521451189a2144271ec2331c790f461c283d083ff14dc0ff4afd87422bf2722c5791ce117ae1cd85ea9bff136c722416789a60e3a0b1c16702c501f603e8dfe88f3018423c409f84e6027a749c53917612f1e1388bc699ef0bec67b4b45968a077216dc2db05c215ba5aec52316b92bce5798ca48a5f148429785271cdd2e265c481350276209a5c4cb890f153a4626e849e9d1f135466e4e8d857a3a22578c32f165e2bc2745c0b71cb90fce1e283f2837b06f40b94e8984c61a5a743c2c901fd3a1622f85cc9d070d6473f4b6d897a2db26bcc2b11af102d605a85849d030af415480fd12cd39fe22a848c9cfb14dc564830d1a1a37843504c0582fe2ba228bca9d1546137c55041fd887e0cd2034c06903fa3012183c517060d39ee05b849a9cf312ec5604e77837e075270dc2630b9136ee0bf86730c22386c2384d89808e011406c4c6f98da31bc1478c3880030e6c0004c3d81a636ea590c25d16410c961928486986b14dc6c441718a7a05c4248406980d207f461a82011879268625989a09ceb0af44f64aed9c7e0e6c5764ab980ce2ae2739c1e31a3939c615784d51c15068615981a11b15126e05580d5093633e2737c30706a139b65d189869cd710a448e443d887a0cd2104c20908e139a626986769ccf0af409989669ccb0f141e48cea9cc70ab41454e618266190a72fc2b7022539762ab80d50b361aaa72dca651cb314e41fa8a429caf0bf41c34e558ad215b41744e539c9617da728cc471852033c5f94e4f885210ac4234e4d8656010a725c5230a620a72724c1c900f519b62bd82b10cd9391e12d8d009c8b15846e84e4389be13fa6a9cd53003d0a6e297852105352dc626c819716e1193e158864e9c8304242e34ae581260a3c1c142ed85620bb2092c12515c934161568d0487e30f9c1f8816a80ab00a41af80549c7f0d7402a44f3892a13ca02bcce70b4e015a71ec28f035938ee1cf82371ad517ae1ac85ea9c730a3c5aa4e378112106227ec4fd049538d6114843a9c6701941178d6a8e0f0bfc383405581120152718c84f085629a2717c4d504a23882716ca1913aa0af44ca4e2b931e285415e89d09b0b226c61bc883057a223a603c7731b0a1e3a5a2cb4503bd300e668898e83ff115424841fd83fa07fc0fd8c0683fb300c0fe8c3699ef0c141eb4c1b801e0d0a5fdc8d910f205fc4bf49b7936e25cc15e89f697cb0d741ac8bfa97830f145e0434989ae0d225efccd119ee33225eec17516e12f360ff81fd18352f2e0678c2495730e8455c4bc997962f745e481fb17992f760fe81ff17bd18ae157862a97972f2c5ee820117c9145e00e801b04e911d61de851708e938a60dd82510962075a713c32f165e17324dcc53913bd0f461e8880f862e049c177480d901e26e4216880c901f10ac214880e9c4b20f44fcc42d14c916ee2dd842d085627e2711c14d0d3d063e231818f0b9938861598193043502a613080a904f9387e1068d709c3b0de46ae427b834e07520afc15702be09ea70dc51904f53496692846e9c33089c0d740d1811203426c0cd810f5d385e12e81e305552e7615e8cc905aa07845ce4e1188ae38442a94e1587d20b22709c30d19f5384635089df061a3782707c17f1ab13836257845f1a27135c6894481832e136424049a18a8e157a44ac895142e078c4d04bd5808a2f525edc0870116023c5ed4bd5808e012c5ea45c785a608a42e34e0b8ac215ba704c00705fa0032703c1590cf1199e1cf86669b0f17bc6c1802c890f135c2434d2b8a46361a1a5c5491a560d2c00f4e05811a1622701c1bb03ad) (ReplayFast.packedGroup 6 0x1d3474688ac9b3b09046ce82d48bef281c5238e8d138d146e05b851b0d2d09b6142826d0bee2ffe1568bfe84db1034202826d04d7152c1358f1d8376368a136c32304da15b434583f70aae1a8430d86a30c4619cc2dd883b101a3a2441087d306ef05d475b426d86461a2c19183f70aae1a8430d86a30c4619cc2dd883b101a3a2441087d302ea0ddc1368f1b88ce06e40f9817286ef12d4628805d06ee33bc1c94e898cde3a7415e8b8502021f3474487269e3337b44104f17814e1172784c42d14f91e9e3d3842d0e652986530883f08523c22530c42d08561a2c5304f15902210b44e2445d8c3602dc34b829502ae08cc0d785ef06fa11741e084249e2715a42b5821a83472e6c0ba848683230a0c1eb81a303210c960cd83249e2304a408e82ea9e1f10b43d64f0d930a10b44024855900a21543ec8829164a205a0a8c2af049e0542785c32307ee3c2c48f897f107e33f4723840d0f4d3c2e214842d1e131a2c41c4d8b831a0cac18c81931b153c1e21687ae8b1f3c142c786ad0aaa14ec29b89889e0b36bc185893e9d5f075c663821a83b33abc0ec4885936622145cf893891cf24bc47b88e710ca2c9446a4eed8a6e3bb266cc4d307ee0c8c6aa839706063362781cdff131d3c0612a8b44850b0ad465e82851dff0cac18c8d969dfb2e6c47d4ad795ae06643574efb925e05fc5cd8daf12850c9e03883269df3365c1424ef19de2238269fc2550af234fc4eb4ef79aba287a77ac1330ed13bce439817f12a13bc6441817f131d3bbe19784869be738bc0c982511be53bb629c853b12d92606400842d13010aa66e482a8832306446674ee78a9e0aa26f2cb8501fa3792478c92f11e221b2604cb19181224bc478c9010cde23c2461ca8f131a230c4e7866f14212ff65fe8e2f00f2003221fcad503b10bbe1e2843f05dd39d62168a029cbf1ffc216897e9c8b29dc216884a9bff285454988c513a219be0f18bde82930b3c0a4866e853f070c14f4dc58796062a5b6c4d916d9370e2bd8cda9af3093c6bc4bb789b2082a0c5c19d0316007a061c2cd01860a6209bc841026604dc3d44acb92ce134c5658392974f04cc5bf4acb89ba2b2a5b2c32b00ba2d921e6c2b1176d07f61e681fc963f05141754a298ac20f1c29949678aee134c28349378aee2c42472c42d109d227e501842d1045202649487b71b96274232fc2731b8918761b883d68b3f10a46f689fa88eb2904154c9650b3e202423a882d113e0aa415d882d0a7610243cb865f0c222abc472890c855326bc416826308120fd43cb8a290d2e18743088623155e0aa448680e501ce28ac5a9844d0cdd239615689d6901311d44ce8965101226ba44fc42d145d20264f6882d19a2259c351862302020aa23bacd9b163d11d63ba859f101226bc51b8965145e28f429d84570aaa1a8c3398e1b08ea24345d388a308523914515447585623b9c23a48098eea370c2cf4775933a25944d78a3713da33445c286a30262188c15480e50226397c15a88a3174e24322cfca410b3e37fc3ba896504c614ec416890d1a1210b40558a2f08121e5a3bac93711ca14ec12d8d09101210243ba459f9bfe167c51b890d1c1e356444f88a28b3f37fc4ce859f1cea1a8c31189af12ca0aa4072890d13da383c4b388a31dd704c472f4dff9dd226bc7758a37105a39d4216842b0d4628bc51586830af60f1c6ff88a3147a078c3028379101d3bae4ce89650a763ba44d785510d46188c154882d13da04044b34ee997ca25944d782b5133a14ec2a886a30c460aa4072811302622e144f64ee782ea0a2a0a8c57b02a139d62a9853b12c92676772899d129501460138050933b3b9473a899c9dcb26bc15e896483eb05bc0fa449b8266126a73ec4551cf93b8e0f186789cf704d473d4e139c2617225a7c3c5169d269e0998b3492b71fdc216895a9013202421689a69dc30de476fc1e30c09067e0518b87003d063615983d71d6e0f2c1e4819f031a007a76ec25d1a713b6e185817513513b661868b0f99f62c3a76bc6ad02ea2e962c989a896fb05fc5904add83c6137c68e8b7d0d2128d615e813b15ba3a22519cb871aa51abe6cb86ae93531a7c5d28cc092bb335c497490782d60752110c2b70441167e4d48a35146627944ae859f120d3b5602f81da9da7076c768c03b00bd2076091881c9ccb14b47324ecf858e2b5408c41cf839e1432766c30d15fd38760ba87d2843f078411c821e913f05d4087489d84c63a7415e859d05ae026408080ed00de108a448c4dd1c39167e15e853b0b3e165c4b380e5048204c472f889e821f093c660403f807e043a110c4db00ea08823e5c6930d211d064488741113a04cc3e54637966a18dc3484ecb89ae0e5a764c0750d3e3b1e08d81168b17116c2c54c4197963102762c2f506253b0e12e8c349d8305d46604ebf96ba0f5a6bcc57b1af13ade75b82889d7b2f645fa844517e53aee26f86909d730e6c1a1428385063ade29883d69b630af46d88cc892ef14dc26f89769cc713743484dd18472330615b807509b6088a65ec2b507ae2ffe298828497fb13546e84be58cea398c1378d4f0cea14c46a846618cc22ffc65e8cc08cc319845f28bfc9d6b04e45bf808701b52cc626b8b309d6713841d684fe9d6329dc0f189c481ff03fc6b84eaf9a7a086a68ccd19124530367578c11011e))) (q (ReplayFast.packedGroup 6 0x21a4186817504f233ec21285391a2e26a443b415b816202b40ec8b19131e155c351861104fa14645318175156a2c643418673158a383c186887101af08846b283948163041c056854f08ea155c0ec8d1b01ae24a404bc6a119ea1a8c341867301f6115c56287d30c5e0464186803507ae0ef4212815b012e02c42e1837b008e012c1f086d681af041c482854f08ea02b42ab86a30ce6051c06b87d2828f041c49440d7815a041c2ab86ad0b261aac2cd86a90b321a8c34186230ce62b143178119006a051c47380d711be1b3c42e874f1d661a446658179041e138c1af8f2081af155c35186111812035c3a8866f0e79035e355859b0d42186c35485991d1a02dc42f80d706be332a0a3c5570d4619cc0568ac5061a2bfc0ec40ad9c1a153c23a8107125e155c35685930d42186c35485990d4618442448349028e283c528871913161ecc547853904b62e6c05b820f015a1a5c14a82c102be06bc2e285ef075a109c6658184828f041c0ec854f08ea0d2449785570d5a164c350861b0d4619cc2448e0f1ab2060c0ba817b04f204640a389a908b31d2443f88a91d1a222a0a3c5570d42186c68b8d6d0f16255438086ff0b3a0a54053842104662ce208cc30f08b211ba028c107125e155c350861b1c1e356413c8051112e1d2443f88a90d2e0af444540518a9e104c22181d9056e01440a38c6a80a303ec098811902262b540918bf700a2312a3f4c8230e6604ec41f41d9820e076425a840502a631ac25687ab0c761d5e78588690d8b1a3c3b187f5026a253a347c68f085a3bd2347c7fd02761caa31dcbbb095f1d5c5b487e883b3153c2098e0d095e0764244868f0962249c2ab86a30d0618ec362876b12d61ffc29c8d010a322b2a31dc86917362c6429d85570d5a164c35085770c7602ac085878717022c42493c10703b212bc68d85510d461a0c34784b112521b1622b8aca8d1f12bc0ec854f08ea041c24485570d5a164c34788b107a2263443d876b12a2269c3ff43d18aae1ab42c986a90b321a8c34186731c1e1f4c562862f02f62204439873f0f8e1b1443b8183061e3acc1078e61026602ac1e848b18aae1ab42c986a30c221a8429d8b19061621a431d80ab02161ed43c38b350e8918ee018861b04b637ec399882f0c763c5a434c5570d4619cc22b8ed915891a3e2ab86ad0b261a3c43487590fd6249c4d388fc8d1f155c3518673158a19d6186868b1d49145646988df10ba1d3c4d387dc842b155c3518611042912be083892f03b2155c35186111c1a085610a8e0f1892212a10acc9b0fad07660ec8b7118aa085471581e6842b155c351867309b62a945628175061a0f5c2968531072e01cc56a8c51037208540ea43d18a2a397411480b486932e3449742ef993e32a41ac8cb0855b24bc58c89550ede2e9c401426f895e3482135c1f7044107663df8857132e287c73389da820f2af4083414983b22b541114107820e12bc1a4410784d6041c13782ef055a05244eb42ef84de102413783fb15ae0bba1e4c53107960f246a7828685df31542a886a30ce63c0c71283c707a21a2c6cb830d1b9a0a1a137c10704de0ab469f426f84de041c25883f5080a0bbc15a8b4107ae3b3c0f68e6885df12c462a85510d5a164c35186830aee134c4b38393162213741bc823905de3bdc78142ef85b20bbc16a426f8d1e041c258854f04de19d42dd87059bda104a347c3c51e46041c25883c50a9219d42dd868f07a2365c2b08a2908ce0a1c0cf868b01ee1c1a33ac153059e325c63582ef8e0a301a083c26b17ca041c6b385530d4619cc46182ef16820f5c1868ac5153d0bbe6b385530d46188c42a842b05de2a7c1bbcb3313bd0bbe53689ff12f6270433788b084df0a14209410784d6041a136c54b1e39079e3db8a151cc2213a083c26d0912153c23a81e7020e2f9462a8f0308121544354859904de261c4418d1512b109be2a886ad0b263ca4345830d13be09ba083c1e704da12240838674840b16141e183e0820f153c23a8c5505de2ffc0838997131e277c552830d02ea32f467688071b2e0f44215897c820f15ec15685510d42186c08389db0f7e296c13186970576052c1754107855a154435186230b72041c4ef8aa5061a0dda083c57b14aa1edc46289d1016e098c0f1859d05560aec33682e9109e08e4083820485df31542a886ad0b263c0c17789970ee6220c4ac89df154a0904186817505aa2cd4141870582663192177c5510d5a164c350861b0d461a0c78f82ef13be2a9422b862f061a0c440ba82831b3a1e3c38289a51e4e27da6cec66f166a206409987808ceb09b42a781e708250e162168a0685df287c35685930d42186c6ce8f1e83cf0fd40f3426f9196367450f41e7878a3c8c136854f08ea079c1568e250cea09bc17783851e4938967278e2497833c2442741e7878a12240f38f030aae1a8c3398e970ac22f041e88d9683cf16ec0f3887904822d7c1d789869d2f114c74b4839885210b441c4d51850e14c46a88d969e5710b43eb4f299e522b5c2dd4f2983ce2b5e56b831d1979079e29d85510d5a164c350861b0d521664406883b17be0af41488eb300ca07940f382d5048a1712793c2631c360f0c22e4f259a9e0a2a791cd5115ad21e63e3842d10f126ee4e284291375365e5c38d96986330c44c14f21816a035a78fc89b111e) (q (ReplayFast.packedGroup 6 0x1c2611f81fb0c0a19e41d2870888eb3bb42a886a10c361a8c3118e8908561ab42c986730efa04cc23a88bf166a2a2a23acac5061a1a2c4de41599dda1544351868308ea1f244118825105239cc0ac44759dda1544354885308ea163e2cc857f09be014434887cc88eb1544351862310a9113e10c800b1dda15443508cf5089e27a44f98a17141e35b419e858f1591113e7768551089e1ab42c986a30c4611d43dc87490f662ebc6d8877e88eb3bb42a886a119ea153c733847513a627344da8ac9067a02dc2c7c30d0a2333ec1f0444f8d42186c413873710663a3440a4219889e135412882190a22065c25c81488433153c20988a9089e094426a800b1dda153c23a82190b1e1ccc42887510ec21dac73e876c8ea315dc7768dcb1a02250449c85190ea121462bb88db11ba235422b875197423a4a399c7dd10021ffc73e87f28b1f24bc401876f1b96250a10cc54f089e135423a88a904a2002c77685510d42186c4288729043205d4552858f11da244447e8e8d0eb108662a886a30c46086458c81d910d21dec6f2878684331544351825109aa1aac2cd86a90afe19cc399845b091e069c0ea804d15aa08640f0896d17be03643a8496d91fa343c56240d98266398414780d8891f15dc5d0848e8fbf1354111867715aa0572399c8ff0eb6399c47747298e5221a4399882f10463a3440847298fca1f843948e8d0fbd259e3f68869109121462bb85510d5215fc3518611125e249c58c873d10a20cf458248a9889e153c422c4130aee0b3c5fe47bf905204ec422444f889e1c6e0cb8e268643116c31684df12ee078424782390432069c6fc41a1832e1c6c19083330341113e0058eed0aa21aa42bf86a30c223b9c22788a90fd21efc493c84b0f662abc49748a98a9e002c262844f1dce3bb42a886a90afe1a8c34186110ce622a44cb81190fa62b143178311124e255c46f880512e2264c3b880a9067a39841c181fe924f3bb42a886a30ce62b1418886830c5e1f4c08c86ad0b261aac2cd86a90b3215fc759870b11ba1db4400895312da05ec099820f1cc202ac16c80d5045202d2454c5510d5215fc351867311521f4c5628175124e259c4d2833d03fe32a40d38351002e3b524d2c79f1229259e3cf892a924f15443518673158a1aa42cc857f0e1621a449648a9925e2c6439e879f193e357c428885f867a32a2428c85101561ee23cfcb9b061a11b4587473d906602ac3cf444f9dce002c77685510d5215fc227873d0fd326344c4898b00a225aa39eceed0aa21a8c339873d132d113e2a7844f08251e6e3f48b9116d6280a227cee70016113c3df879a907f283440dca1100a227ba3dfceed0aa21aa42bf8a55152e0144546479b90961ecc5078e671399113e0c9800b1dda15443518673089e1cf6562830d03191c6e1598eb68e17137c7418e42889f0acc19680c91dce153c262844f13e6285c6b6833d06a6314a227c7bf14b602dc5838dd3089e30cc09988568dff14c46cb46d7856e3b222a0c5390a81000604280008da7364c0c8458b8aea18aa05ac0470169026e04d8df689c70124572438380920e0a256c04510350c6e0258ab883b314ec723408b811638d20adc4b50635014629e858a80170144256810703b201440058147080a155c35086a302b6138c78c850b8ce6383c22b8ac510ee21c418685391bc1138e20284271e31056e08381d900a2002c0a385570d5a164c4c5815b1ab205d42714147880a24bc68d88d90852235c1e383d7061a0ca44ef88da801701442568051020e155c35186230ce61aa40ec8147001612d4497850b11ce0b3c64b8c071c5602dc5628c4b061a1a5e06483cb07ad142e15b881d18960d243ac80b712210d2612884d51bba13742854147828e002e29d8051080a155c35685930d46188c35081d909122c645cd81750d2e21a41a4832313521a2c0058b2513751a5e5cd817500a2155c35685930d46188c0ec84e308b2230450786879b62273222cc5570d42186c7078459112d138e25a82b7103a312c4d48d6c828f041c497853b00a210142ab86ad0b261a8430d86a30d06188c33981d90912051c22b8ac50fa618bc271803511ce23c42e286d30ea63c9c47145c58b3a3a3442f8d1f11d5167639e8b250ea1138e49784278aae06be35186830ce6115c0c2cac50fa602c618680ad82ea035a028c1d90a9e02b42098dc900a212c45cb8b471b92155c3518673020e02c40ad81851b92263a0c2cb471c1e21c40d78ab482b7262c707887e816312c45cb8b47125e236c77887d280a302c4056854f0962104c0ec8b97168e2c6402888691bfd01460288a92816302b42a784130aae076408384b1172e2d1c350861b0d46188c47388f30ebe3a3448240ad9c1a02b40ec80b102b606bc0c2898e84fb26a40ba8f04830b0764056854f08ea02c40ad81af0aae1a84244853b1736061413e83498df61e1c1ca89ee84fb1224005817704b61ab42c986a10c361aa42cc86a30b7209f41a487b7072b00c430d825b1bf63c5a1a4c6870e3509f63cd870b14a63acc1078691166a138c06685c50529002e3a2800b114d06165cd853b035e155c0fc81850f0e002c4f74185973605d42ab8ba50d59002e01886a10c36096c6fd86a30d06029c05b845d052a002c2668adb168606120d7c5570d5a164c35186730d42115c56287d31c1e) (ReplayFast.packedGroup 6 0x3bb4390855107a211fe4898869149d0cee19d800b0022085455e845b1dda1544354857f0a9e087c23f833d1d26124421184c504d7065c0c7826a88ff116c48a88690e060cbc529421f8c5a087c4bb44238916105e67b83508677002c77685510d46004455e86ad0b26184419d8edb0eb50cee19d800b0e423bb42a88215157a0f4649683958d461844350830b072a33e219dc00b1dda15443518011157a1ab42c986111db6244a156c7b1149e3a344e542198436088c6638df8842b00440acc00b1dda154435685930d46184455e80f19db624ba06cc0c9013a03c2027ca570f723a344e9401180163bb42a886a90afe1a8c30882190022013c06c8159042a252c469876310e6254c4a680ab1c1e014413f895112ae05d4197827b8972121a10ac04f12ca002c0088219009e3bb42a886a90afe153c06c8159042a09ec25c847f082509ee216827b0ed61cfc707874e84f73bb42a886a30d5a164c355859b0d5215fc30881331cc20b6411c822904f602a40558d0104fe3ad406d80d50a3205d402681d5034e0ab4248833d06761b8c30642ad90fa383c4c4427b91b2134c428421580163bb42a886a90afe0864008804f01b2056435685930d421454211845b042a0cbc67d8de304f61d9c028877084f70cbc77685510d56166c35485990d46184409980ab04fe036c0ba85cd0a5e2bbc4a28ccb10e1085677685510d5215fc1e887e882b33bb42a886ab0b361aa42bf86a30c2224bc4c8876f12aa25bc4b080ab1a0204cc19e827f055a036c28c849102ea08e4026827a81b33bb43e387dd0ff2200440187f702b2383c19e845b0ffe124424684d10972122c18f8350809f0864008800b1dda1544354857f09d6085402780d90cf223d418d842d097211fc47d431b91ee23fc028890081b3153c209804f00163bb42a88219002213ac10a80d90e821c24354859906361e4475d879486371ab42c986a30c222abc0998b351215036602784eb043200440058eed042a1c242a886ad0b261aa42bf80d90636116c385875d00a21d5218dc75b0f761d1c58c810b166903662a886ad0b261a8467a86a90afe1a8c3088aaf02660cbc06c82ef166a245419e80b70a210bbe432805110d903664958b3510d5013e275821900220854027890503b221a43c3404f843200440278a370e82383c486404f8a9e104c27582190022002c77685510d46184410a86ad0b261aac2cd86830ce6105c17784d3009e1d7c43487b6809f15dc22d85510d461ab42c986ab0b361aa42bf86830266398416c82c10472123c28681a901b20a3c26e8087009e0354264848d014a0c6a177c54f1dda15443568593098a0bbc0858c2c85df0b646358239168a0d4c16382ee882f1ca427d84170e5b1d6c43487b0882f2abc4358925082e1f4a394c8b110d624ac4d3875a842b24bc10a86799736163e0ba8e2689d7004410c885709d61f843e48b9b04b634e40ba8e27104513ae2a7841309d6002c77685510d42004442b867908b6163c3f1870b865e1c0a2c7c4eb00163bb42a886a10022215c10c867908b61aa42c7832f0e061fbc384c4b908fd1c0e3508cfb0a7d19e639087ed10621cd4332cb9b072a2c62275c00b1dda1544350801110ae186c39440118022113e0cd8e268023153c00884128873032400c81f0802308640058eed0aa21a8c3398011132e113c275894b12a2254c4a68ac5067a0c346a6843902cd13ae7768551132e13ac35685930d461a0c33986651dce116c2bb86790ed625ac2698133175a3a4a33ccac5061a19e439f81671dc21d8233cc57702660b6411c84d302ce224428646658eda38b473044eb9dda154435186830f8e20043ff8ac909a60c343f98ee1071d113e77685510d5216642bf86a30ce63b9c3f48ac502b2113c4a9870b12ad113e77685510d5215fc2cc86a30ce62b1418686ad0b2610ac211870b0d1625ea211c87d0eda269c4c94159900a1fe4028880080230864005844f00223b9c0ac8a151dda154435186830ce62b1418684230aa21a8c3398ac5061a115c2758cfb1c3513ae4cf8d4d02ce0cf421ccad505922bca211c167112a35220accee71dda154435181590c46108c21c84758e8a2c943bd44399cce2742211ceed0aa21a8c350861b0d56166c356859302b2108c34186230ce61f4c5628119061a10ac74484390eee353419e835315aa2bca21cc62f0266398416c8d8905821c246c244238c46108c45f8b251395108e27d86830c4619cc3e98e8911121df420bc1331cc20b646c482c1047e07ec30284eb0cf105664158eed0aa21a8c0ac8ee70aa21a8c31184170e4e2c9439644178aa21a8467a861b0d46116c22186231d12202c19e80b71d260f8c1f084e7082e10e4332842282b3188c3ea8b25102500462218eed0aa21aa42cc857f0d4619cc773815908ea286440d8ac500221c2c3c6401188b615443508cf50d5216642bf86a30d0619cc3e98ac50c5e0464188870b0e0627d444c842b067a02dc5d8817907c60f8427384390786004223acee71dda1544350861b0d52166435186231d1211d439987370e8a3aec3da47378aa21aa42cc857f0d4619cc562870b0f811cce77685510d4610ac77386ad0b261aac2cd86a90b3215fc34186730266398416c8d8905821ccc54b86ad0b261aa42bf8051166a229a399c7d3158a18bc08c870b111a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c1598eed0aa21a8467a861b00b21eac5c282890efe17dc6968eff0d1626fa02cc4050021013e419842d080a291a024c01100163bb42a886a10c360124052804f030a20942168058830b1544350861b055a1544350861b0d46188c3398ac5061a3a2420281398d162032052ceed0aa21a8405282c512ce21a4216840512410296418891303b21e72027c00b1dda154435186730d42186c024872100220acc0c98a59009e20943c486fd141a1f4c562803502720294144825908b904e6745813500b31014502404f80163bb42a886a30ce61a8430d804903260acc156804d958a0c3475b4049809e285a008c00b1dda154435485990afe0134008894b12be2584773804910ea3aec6e489628093065c6e4832112c50046026801100163bb42a886a90afe01640c681a9009204e44a68051067a06144ab413980163bb42a886a90afe00440268059031a06a402481390b32097c19e8185009a06340d4845b00163bb42a886a90afe16640088059009204e412f833d09223a4c274824b0d4618440af81ad0be6379c69184e700a22204374832f047d097e43b8ebb1b9225c2125c8d500a20cf446f818589a212e418f8351195104e677681971b920c844cc40499dda154409c8185009221cc70789508093116c77685510d5215fc125833d0922012428e86a30c221a8474984e709d2057c0d685f31b36348c6f3850b0dce21ec11f830d06c20d8c0448d6a847f3a4c19e85510d4233d467d8de107c2143c569823f0b2d092e4b58e0f10ed061622d86a90afe1a8c33988d50da21b3c46d885d067a3a4c3e9811902f2060424884e911a206b42f7837d078609a42e4413988b6153c77685510d5215fc35186830ce60aa427d8185049604e44ac424b861a357c562896b067a2e3c5a38412827307e422d86a119ea1aa42bf86a319f617246f1826104be0c6c19e8e9309220f8427481ad0be6366c6738de70c1602e456985970c8604e4125431b8d0619cc4b582ef815a1f4a0c2c6830ce6061446d42a9830a1fa210ac30d01ad06a60268996831b01340058994812f065c6ed40598022002c77685510d5215fc35186730a9e2d0415a819b07ae0c346af84131d9e01644cb8ac512d60aa43f4405993122b144c8404d80220134774805911ea27a45cd886902ea389c4f240598016004402c804d1dd23bb42a88097031a3b9c6e4845b0d52166438588631d76242a0c6c8a1125e383c5cd858f1461025e1ca8a38809b0164008800b1dda1544350804d143e025c19d818d0352372422d85510d5215fc385831a8353287c482845b1dda1544350853f077e0ef42a7886913f610f4209418d88b61a8c31188f7090e1c0c19789ee812f154435186731682066c1eb830d158a2852026c04d1b9201341e8818d042a116c02c800b1dda154404b870b0d5215fc0288930812f116c77685510d521c2c2cc857f122a3aec177404d8a9e0f440c6821508b6016400880fb00163bb42a886ad0b261a8430d86a90afe1474351861109160cf4749849109ce13a402481a70352025c102830b19f21c0c0ba830d06c6104c026844303aa08e416c80d30b5108163ac8e8d11d9025e2a886a119ea1a8c34186230ce62b14317811910d2025c2ce83111d1602dc09c820489171a8c3118611090e229c4888b251109121e43488e687a3063410a80590022002c77685510d46188c33986a90a9e2d0415a819b07ae0c346af8413158a3b3c1e882a90847229c59289b287a316642bf83d100a22a5a1e8c8a71d76294a10ac18d00b200440058eed0aa208541dd85510d461844496858f06150eee2a886a10c361a8c311847f058a21a42ce8e8d11dd0b1639087b10cca249210ac6a10c361a8c3398b4103360f5c1868ac50559063602c801100163bb42a886ad0b261a8430d86a90a3a153c0c6892f173611640ba8215058a3724350861b0f66294474689cc858b096c71386a10c361aa42cc87b314a223042628a8f016e1a442118294842b389c544418d8a9e2d0415a83d7061a357c2098ecf009e066c0c6821505530cf41628e68842b2b24528419b83361b4a0c6c54f098a2b243d98a51151e230419e8b3506c6034c61740598022002c77685510d42186c354857f056e063410a89e913ce278c6b9878308b60aa447a825b0a7e0a541e081a907a213541288dc900b227941dd8ddc87a33b9c4f5819706410aa60c986d31dcd08560c6801100163bb42a886a10a9e085415482b70d5a164c354857f0d46188c7768ee7032e13643698b9d072a0c844d643958e4224243c883951449085630d8a270f263a344d5418d80220adc0058eed0aa21a8c33986a10a9e085450f818d07a213541288dc9090e122c19e80590f1d122e24589ee890f3bb42a886a106771c8419d88fe87a3153c0058eed0aa2004410a8a1f031a1a8467a86a90afe0c6c12d83d116f60ef42438051067a0efc3c689ff016e0f8c2188334890f087c4fa43d180163bb42a886a90afe004410a8a1f0a9e063418d86a10e420cee3c4866513e10636354857f0d4619cc0c98845031a1b4c1868ac5107d085600882b700163bb42a886a10d4619cc2a78215157a0cec26a82511b920f44243848f067a1d7c02cccf50c36153c05b83e10a360efc02c86770825123e488848b9d821f4a243c6a30c220c2c0ba87df08250f466e4872d1b92) (q (ReplayFast.packedGroup 6 0x2c1fa8a07085207f44fe4215902a081621689c6835f209c1fa8384835b0fd40d68b9f1b622c044e641ad916e1d2440f888a835732f418689cd1592274a0d4c1531bfa31aa0c6c3af1c8500460088b01001505660e9815c829323ec5cf8892809f13041a4404d84a21354027804c815b04ec6e882d88023002c1fa800b002202b40a48bc0815b33443518673157a32f41868ac51e050046008800b015a14ec2a886ad0b261a8c311815907ea11d40c689c51c5633fa0c6c66f057a33fc45a41598a761544351862310d216741fa815910ce2c9447541599b522b3a056c14914290046005853b0aa21ab42c986a30c2200440568159029224a426d83c50e62153c1858175170e0fd402f81530f36057463582d9031a08e42a48dd90435052629d85510d4619cc0a441a386be31a20c6c04d09890566008800b0a76154435685930d4618440ac83f5031a09f43ac418d84fa247c09d8b8511d9056629d80a4815b0fdc00540118a76154435186730016004405687530f0e096c22b8e13158902b629d85510d46184433980ad02932b1418685e8815b23f45578822802314ec2a886a30d06004450a405984a213542588148809b094426a8218809312e46f94011954a115c05889de8017002c0088035897a2cc2005c049002200d40058803085a10144c1400b809200d44c5800b132201640088eed0aa21ab42c986a30ce602b44978405009902b65b98cbc809b260c3b7813b1316116416c82391d821a7201ac049002202b401a84051cbd00d6056803500b20124008800b080a3bb42a886a30ce61f4c35685930d5216643418981009a21e43478ebb05b207ec30283791aaa3c32056c035050a004201ac059009200441ab800b1dda154435685930d56166c354857f0d461844056803511b61ffc373876b12d626240998e6101563ad40c682d901b609fc1148027083100d605680590092004400584051dda051c01a8980828f1f7421688d8806b054c2a886a30ce62b1418687d3006a05d4341862f08ae0d5c356859302f61d5c16c8c6b19f60dac1ba85c918ce2f6c5768bd904c20cfc25640ad809200440058eed0aa21a8c3508159015a142c0a341599dda236c4c489491bde378c49f40ad80163bb4052c1af0aa10166024801100163bb42a886a30ce61d8c4a9895512a225245628059014a10144a740a5861a32f474f40598aa21a8c33989510fa605d4562868311a63bcc10a87f51b9624d2027c4c11d5d0126008800b1dda154435685930d42186c35186230092013c25e8329033610145b681a3125e239c02c85c515e223c202cc92f0ea6218447180b703c6312c21c8c8a809f01240088285014a013c0088059015a167c50140ad90d22412027c0a500b20124008800b1dda154435086a30c22283c50b804f112e0c8c65e8efa809f115438089f31ada281c1ab861b056e013c40e892f1896096c29f84c106ea30d414a83c30782286c62383b317a5029602c80490022002c77685510d46188c33980a5015a056414283bb0646116c350861b0d461a0c31186730e0616741028e8d0fa62b1431788eb006a06a421480c902560f4c474415988462b14243830d197902b60528059009200440058eed009e0c8c0568158835302dc625836b06ea0f5c5ea8c451ca22f4c1de833f1c7e2dec2d0826704ca0dea056c5510d461a0c33980ad08b61c0c177868b123102b62a886a30d0619cc35082c50fa6115c05641598646154435186830ce611fc22d870305de2442052c0490022002c77685510d5a164c35186230c2202941918cbd125e116418581398d0e2302052c1590091013e15b8d8a809300440058049080a029409c8329009d04e67768551097a101409c845b02a60ca425e8703035212bc63541a9897a0c9209cc153026e31aa052c011009212f420281530f5631aa024c01100163bb40528049027210140d441398aa21a8c3398ac5061a1014027c68b0b750126052804f009200440058eed035604e402c81a98646298209cceed0aa21aa4350861b0b321a8c3398ac5061a101409c873b085a1d0c75d81a90f5906ae2a886a90b3210140d5842d114a3aec0d48a4883571f3475d88350353130466c40a5802202944258405085a29da052c04900b22b24186868b1075013e052804e830b1a2c47c404f801600440278185080a3c2a052c00b0022012402781851dda1544354857f014a0d5c35186830ce61f4c562862f006a1e7c0d4818d080a054c31d8c6b06ea31a471b8bd88353002c77685510d4619cc562879f00b21f94216890e830b06140268823080a39d2026c19305663bb42a886a30ce601320c2c193056606140d481ab080a1e9a0d5c32d019202dc20281530f3630cc1b78a6083533bb42a886ad0b261a8430d86a30c4619cc562830d080a04e439d842d085622743bc41399d1a04e20c6c45b09ce0d0424641859dda10142a886ad0b261a8c3118837085a10ac44e89b0814b116c27481aa809f013c49780a5104e07643c540a5809e24bc58c873d00163bb42a886a30c22249c5cd81830092115400883570d5a164c350840502a61eac63582d70a7e0dbc1b5837505820efc3458c6718d22f6438783411c6d013e008800b1dda15443508cf50566064c19680c9009e02943c58d6d00b2054c3d58a07186634b41b7868b13f9029600580110326) (ReplayFast.packedGroup 6 0x98e787873884c31d0c216872684bf10b44034219885a216a034c069019e2f2207bc82f067a2122051c0f70145067e3238d808333148c1eb418984320ad41598d510312066414083c9033e15b41c9419f98a20bf46d38e5704b203dc0cf4259824604ac5a9424b88aa123434d8470847f272450582bd130d08c60df81da839f073c283422d94d208962148a7c84330a2c0cc8bab1df1085609b8788840b15ec336814f025a11420fec4c3158107ee26f8a8c83f32a1c539843314bd07961ac8cbe835f0ebc22441a383462f8a0d6c0cf188906ae16480a4834731fc1ae8c82834331c41ae8c72832708b411a82331919063e5158de9145d051e0128023180104e65ab8a3e820f32c45fb835f193d029657980a516162fca080c1571b0e3862078cbf719620d7465440b1898a32e2052caef06b22fb204dc64b1b1a2b1a01ece27065e135c1cb803d18a2063c03b40598ce61a0c5628d2f1ab9013e29c8bc2809b079457c400b81e2013c0268c3101e2002c1fd804f009a260c4b785390aa21a8c339842912f22eac1e3868b170e0c34197898b08ee1b5c43f817f0d5e24ba026c0f1009a113c026804f0aae1a8c308832f1c4e1a2c0ba8059085223646d7893c80b3235c6d7893a809b013c0268bab15ae397c22b8b290dfe05d4143404d8136013c00585570d461a8402680a501f6032c1fd8058814b1054214882117f6335a02cc6230c22029446d887b127e2e6470b817d012a016405740a58ce6142c5628b3311ad026e027800b03f2155c35186a10ce61844341809b1cbe051c22b8b29158a18bc058817b03060c3437287fd07f633ec21580a912d233f46f1840d12b604641ff81070ca62bf41bf83a307b9026e04d85570d5a164c351861102020292058c42d0136155c3568593016214e408083fb0ff1040629c83fb1352346c4b581751ab102c6214842d0136155c35685930d461a0c30886730d4207e40528e5f028e1ae435d87fb08ae2ca4562817b081a060c186895b07f633ec6f081190ff21094130810707fe0de4329864715fa10c41ee40a5814a06aa04dc5570d461a0c339894f12a210b422b8b29158a02c43fa404f8136113c027892f0a76154c3518611061605d4713809b81e206840c9804f0136391429d85530d5a164c350861b0d46188c41d8415042a098c15e8e9d19920a4416b8293020202643eb80ed1b6217745d7877481372b5c00580cb009e064c0d0892f173614ec2a986ad0b261a8c31181390a76154c35186230d42186c12d8d09173600c46fd8e0f02f61b2c44582bd19920a442cb8293044a07ac2de85fb08aa026c6f141a1801610240278a07034210b441341a1809e283c56b804f0326225c0cdce0f125d064e55e804f0dae002c0c98857081224bc12d853b0aa61a8c3118d091d0208120c9c82708120e120c8c08d0769041e3178d5d0c0a08c4694404f80161024083844f009e041c0c88193157a3c5433785d71169064e29d85530d46115c4ef830d0d160f5c40683bd1c35064656b8107820e061619783d71c4e2eac6e241498d06035a083c00b0812041c0278bc110d21f9c20a853b0aa61ab42c986a30c46305444e88ea820f002c20486d71e0614ec2a986a308ae277c434830d07ae1a2c1de8e1b11d610a4474404f809e03c6204800a809f013c07886810b7503c629d804f0b761a2c18689df113d013e0058409009d01662f285c2809f013c02c832f1c4e06440ba8efc80b30cbc71381910d1605d45cd85d4809f14ec2a886a30d061844339804f1406115c56287d3061a05d414180d70291013e50a853b10d22a944ef8175061a10a41418184809304cc3df401182ba0dd45cb400b8022265c0d6800b089e00440788049009e155c35685930d8a016443c8b351e190166024801101e2013c2ab86a30d5a19cc34186c50b26397c43c84d3158a1f4c16c830d03f634c4302400b80920044078800b1602013672f88791c1e051a024c04d034201240268193020e002c398801101e2153c02785570d5a164c34784db05b208e47108223198e0fdc262843e8093155c00880f1009a041c02486a30d0619cc71781e109aa397c5628d2f0c0901360058731002203c40a985570d461ab433986110b26066c0268b71009e397c34784db07ee2b1416c8ee70472068c1118ad517b10136078800b0e6200442ab86a90d4619cc308819b009a1ab42c9805912b21364398868f07ee0b6411c821880b300442a780f102a6002c027868f07ee1314635404f9d3e253a026c153009a01645b884b1009e1e6c635419b82ea065c3e987ff11b632ec3b540f1802203c40cd8cbd061a155c584898e81e306b40fe80f10022002c1e281af047e0fdc2ab86ad0b261aa42cc8999130e092c3b28d150e7d092e09d8acf166a30da11fc5570d461a0c4398957126a39cc7068952835f155c3568593047e06bc461876b12fe347c43d423f835e25420fecdc900160f14008898f035f155c3518673177e2b120d6c3f5001503c638d801101e2155c35685930d46184421381ab84fa236a02cc059009903c64ac801180160fd40088c2b15ae03c40d780110a76154435685930d46188c308800b125e06b418540f1835e004429d85510d46188c0788107033606ac74e8b8501ca3baa078c1af002214ec2a886ad0b261a8c30880f0835f004400581af0022))) (q (ReplayFast.packedGroup 6 0x14a428f85270a56159c5b88ead032e1204277826f050200341c4815982b2088a140c52b0a3e0a44167831b1b4109fe03a82b70d3e045c09887a284e7163c6d7426f890a1594299425984de13ba034c069068209fa0f2ccc303ca3312129ccb317f20d746554143829a0ac4096866d02860baa117c4150881089e2628c2c83fb078c5668db883df36ec3e54147828e014a09bc0cb108204dc09a8a0480931efc09a804914110706102854b0381076e6ac895c838308140e0852d07ae0c3410281c108a62c0a0e0c4b103820c8c198831d19d639941fd8d9f0ace07b47048ad51b69070625883d70a5214c41e38e65061235520d4cbf117ea107c5eb40598aee134c02c850c831f12a43124169892a0d4a0b0c3990b81056e6a5865507b60e9c60d8b3682731cbc3cc4045808a012c5f74107844e041a021ced107ad010602084130656151c1388bab170e007c6c68da11af901060208ba30825010602084130a8e010c2af813900ea15ac7638daa8273010c01481a8808707140e581b702720b04021413983762eac2098547036e0582020c13900822b5420985470abe15a41cb81bb08262eac0208547036e00ec0ad40418826151c2af8569005206dc0b48b6700820e5a0b4c25703bd0586198815b87aa058400f413982b606dc66783c7066206ec26285470a6239bc0e580a5027105861398cf282b706dc0dd84c50a8e2eac2348533170e3632014c02702d2058425e835708d60b44146832902b62db42fc84ef03e63bbc6438c9f1972322c1b485ef1b3610bc3058029039a324435a8cb080532fdc014831482c3009c0b481c1154e05a401381c102c2077426b818f1a2507060e0819d865e2b547654161833a11f40b041c183aa135c2e6818f85b60a6a0b4c0271c4e0714598404380863142083cd87164d009e0518405004d028e01380a300ba03e40db81070c3903e61b88c508147028c0138107059a0a6412c811d1bbe063a051c2cd01f207040e4802703fa05a40c7825905020f1c13980a2831f11046358bf7196a30b40698d8082d3047472941078a460c6207cc2cd004e394c08e807a804f0b3401340bd97563632009c01900260692013c18f01f2041c03d8255067e01ec12a857b05d618ac2628169004e2a9c0e38d2b04a5009e64b82d1051a009c14c81db190e048c0f78c5d017a322a0b4c35309ee32a41d48cb8820f052c0c7402797ee0114658808902d207046458c7500ca08bc71980271b2a38fc71b8ca91abe041a0c7c41301f3101c16680f8827311042778139031e32da1c0c37307ad0ad62a682b486ef28b419e8a74818b09cc06243038a8e15cc2af418b8606357c1c7415b8a96056c78e409f8a8e12ac2af856916562c342b1845f0376192404f82fb03150d2602083d6868f10b42ec434198022f341008c20856b09cc6e340c7818e0484725867a81f30fe45608bab01f2096414c82b51c9103e6196858b0aea2b04220834100f60bac0e4856d17660cac07c8b3f07250d061c3811d07260a640e48e54865b15d419642b582420ad219fc1bb0a9634ac14d84f5094e180c1eb432d85620b3458f424b82fe092a195c547063314c46d1418d914605fc4864051831a131c028407780ee2a72171c1bb17510a06345828108260cac18c837115be007a062c3cf01890b060398c5084a73b4c1eb405b80b60b02060c0c104a6046c07142c180e60cc4021427184e206dc6d142b3843634f40ea428983660d1a038c07116dd09e60d5838e840b002c073c1890aae1a8c1448279061a19cc56280e7040a136c03a82b11716045c0728dad05c633040ba8a208513039c34f820484f3039c57f8205867e039c102814f0a9e155c3508cf50d4605342f483d70e0a0ef462a867305660b0422b87d30b9209e468c8289122e33c43af42b38d160cb2102c2b3040a039a159c2b3067f155c18686a30ce62b1416042b38bd2039c15885570d4619cc1598d4705821f4c5628175061a0f5c62885311e350b061a4892e8567155c35186730d42315415982c1061a11b43458bc51b763784447432d85120cb458c8e6a85671f4c4978e0f05650cb6196892285130cfc470425f8d46155a105c4551d25039e00581890416039c29d825e81cf082c073834108ae277c18685530d4633ec2e4825b04bf097c4c3420b81ce082c26d82af05123a947558e110a763aa472c420b8682039c1058e0f110610ac29d837711650d060738b490cea277a105c7db1a82201a02cc4dd00b1039e1a084db10ae276c60b82af04160a246d680e714dd0d061c08341125d0e064978e0f11061f6c29d8b1706c702ac1b0c4090e990d2670788ca8683383c45e842d0fb50cfe707888286770cec214842b0fa10cee457842d0f9d0cb670788bc864b12d4701432184aa12c470142678ada099a0dec46703790c6e16781bb09f20e042c842fd83121742177c3711d9d0b1601884e2826f0b4409b42c1958a2bdc54d42b582362d4a159c88b1d86231a156cab115e90aa61158594852b0ac47054293877e378a0dec2710379037603d80dd05310a461278d60851715dc70542898af6382a143c2ff19ca1632142c839108501de6d98a40802b005403b428383860a62125c33d04950a06345836f082509fe5e68c18809f2a4c546804f14a909f6229864c84cf15ac28681c90cd5099629c8537149d) (q (ReplayFast.packedGroup 6 0x2cea029cc1f0126011c63e803b000a00e46ea8b3707b22d3463f404780760054605800519061114046800119020e8c033803902c22f8c56a805306b2321c63f80df03a630ec63c8047055232240b4800f0ba6125c18a84f280a70c3404683b50cba10d405d403b800a320c222808d000232041d18c1f06ae00ec63e803305ee198a01dc357002a302c0028c83088a02341b8822b0cb60c6201bc00506120f6c0d9821c800b32140008c81006e31fc02583a1000a320c0d1835918fa321c0e981d118f231b401d812d18f500ee04680011902019c16983af0b7e022c30340058072307c642800517c6009404280530b4201bc6a58001190200dc63f83a10096019c01d8c3b012602e421d8127025a315c63d82c301d500ee0958c84800b307c00280fd00f9001600a8c0b19060234002803b006e31fc098805500fb049c62b4055870a037c60f8c3b0126000464083a1009601540968c7b067e0b9470f8c7680ab039408982b1025a31ec14c899c802b005460f403b8002320401b8c7f07420be401d80d100aa196403e83450096019c641808d076e373c27d848909ca13dc64440d198fa0004640803718fe0e8460f80390886320c0468161076a2f8c32c865d1b0610d403f8c0b017737ac07f407d80760004640803718fe0be41d086451ad2196c02a84430322320a02ac65100023204117837e807700dc63f8001190201f460f4005806e31fc0008c81183e0d5c0028055007601f61ec83ed1be20a8461d4055800a31f40008c810072110c641816100a900ee63e8001190200e46418c8706ea2f8c06885a10b4a08bc360403784020fa41a6830516c20f5a000cc1f007631840008c0b002b042403e4001990600ec630820d190a11141ce815b011a0e2c0008c7d00722d640f880fb02820b4400a80bb0b42195c06883b507722f8c1ab84fb006e35c456a812f0e62100c1524015990600ec630820d190a11141ce801518fe02340a382c9076a0db41448be2841b005463f803b18c2307c70a812706ae0db462b8be3187a105467741f1807631840468039190a056c222813e802b00ec6308c83183e00e41958c5700c603f41a1834f05d604b463d8c5f045231e4106801503e10d3e60f803b18c20cac62b80fd00c60bac641800100722bfc1a1812d18f607cc62f43438736012c04684470bb50cae09382eb9906000463e8359073600ec630808d183e00e4642815b088a04fc1da80fd0cb6315c6b483090bd50a866748dd482b7000463e80390bce178c6ca80bb01a22f8c0ad8c7f06da0b220adc5e30176051c01c800118fa179c6ca80d117c635a4642803b18c217ac18481b302b608761c98c3a828f000463e835706b20b2463f403b9906051c01d8c7f04020b2201dc3bb043a00e40008c7d00762f8c06885a11a962cdc194421d983e024c1dd4147800231f401c80bb0b4203445f1803b81c200ea05dc3d9000231f432a8d4b0bd6003c63f403b80760874605403b983e046c62b810300f9000660f80390712302c000803b18fe320c03e8083021231841638be30346051c2d0811d1876056c194407d983e01f46418083183e00ac01c85ac80fb024c04a8c3b00db048c62b403b86ca0b22011c2fb1d2a104a007cc1f00720f641f78da518750006000800586de321a000c3d9183e00e4000806d07de30ec6d285cb19ce360c2d3807d17c60b1c15040019906000401d8be280030bac002800118c1001660f8109004500061ec8c7f05d6020c01c8c1f0056014c1cd85a10caa0d0c00783bb007200146738001166e0ca4630403b8712302c1758c7f07360f6401d805f183e00e416380df18c230ec03f80bb0b550bae1ec8c1f03460e2416383851816318406f807f187616bc6a18dd480db0d5c16482eb00da00ec69242eb86ae0b241ec838918160bac1f78c3a85d7307c01c8da50b96046c6c182a180fe3182036cbe306ae0b241ec8c1f004a00e462b838919060a8460580831876040c175806c863715c42588aba86130f6c0918c3a85a7307c01c8e4105a6302c0a083890656178a0d9c3db0611058606881b302c10c661c4831b07690a861f781a2817719546a58343001e02ea011c08d0072008c1504289811a00e414442eb8bfe3802115cbe30072173a02ac31917c500e664182eb18c2307c01c805517c500e601c80cb043b0c6456a420186d6321a01cc03918fa0bac63082c717c60bac6308c1f00ab033c1dd40399816020c065803906ae0d641af8c7f17c6321c0e8805f03a631b400b8c79040200b41a785b31912160411584fc8073302c01c8be3005e0bac630839500aa08742d18d83085a2c7201ccc0b06d2005c01c8c6d0766321a1ddc11d18750ece017837503a631e401685af0b6a190424b866719120d3c7628c7e86d3032c1b44395873a0ca60908c8485d70bac1948c3a85d7048c1758be301960e4e18c8c1f18ae03f45538ad518da302c64381d318f2171c0948c7a870b0dcc1b8803b1daa07346ad43698632017a1a0c35f19050cfe63c8c6118f601ec318432b9902019c0454329819a307a18dc39919010c661ba8c86862b13ec671430981be30ea175c0d3183d0b6e10186130c010b3608b81e117050b0612e85571dae1a9215ecb5f088e18d213fc2bd04fd0a466598cab06b2328210ac389062d01260248e98826f04dc10a426f89b2) (ReplayFast.packedGroup 6 0x34ec6c1802c8103014453981891cb215543518611123a02045348e2702ea021e6d789c2810301445398e590aaa1a8c0c4891d1b7622cc16089c280a301440408a0080a3101c53283f9148606243d28cdf002a29ac0288a708103101c1fc8a430f4a0b440438a71174625f40408a64810f0fe4521840714ca021c04589a114d601460288a6e8117101c1fc8a4306ae15a42b1855d01760c7c04f8a6b06a2217a043c40714ca28043d28a4312fa020651a89c280f30814539406992fa103c5398e0f1166010c52189b914dd019e0c4891c80cb0f9c699405d8826017407c403380c200ca031c56d1cb5018603080810e461a1431740618e460204342808100c20b4400580630e421334748871e80c7019c032845b099d0186030855701010186031806100d21a8c0c486830c46022c317808680d31a8c31180790dea15e42688709139210a4377829500d101e60c4815480c3018c063808101ce1c7c030816100f22edc0ac416183121b7a0acc6a30c462d8c4e4826b00d1018604080e70d46058438f868300ca347439084d717ca2f7430885b900c20564363406180c2019410341618102039c35185b900c2019438c86cb0b1e081a0acc30b0d85031e03186a3018e3414341862f02b1056e021802682b3188c043c15b125d01e603c8086818f062435180c702b224bc351862302b72d8c37941598d060204032862d099a3a4439040c78c460624045c6f10db5018e04586c90dda0624031408b82b6020404585530a72010c37c408b811609dc3708081018e18940ac415b8d46188c0c481598daa2d8c37640638daa018c0328b7502fe05d471386fa82ab2d8c36f414b87b626da08ac2b701d704540908b528117062436a407980ce0184032807515a201e456c40818102101c39240878d6e1afa040c7170102062421486d900c601943778b6316ea189c0ba85831c4e1c3c317870c8103062437b86df16c6189c2c183c70e4618bc33f871e80d310b435e401d840a00743588e0f12460204186842900d1020670785570d4619cc03dcac5125d01a6345891c803b007470781890fe100fe0c48e0f12450076707842d01d5005600a81590c3e01ec260801d007e0f141eb84b10be2022a01fc0cb08250076065815b002a05741fa8028802b01ec0a580cb00f6056430f815b02ba12c426084b904aa0b4427d8413078a058415782dd07ae07cc01f85f1008a00540ea81bf003a05541f8816b0236310403483eb167e2b840b48229049218243038d7b1b0602045f381e917ad020604385b11552303a00ac3c507ae17c40f9815d038a00541a48163000205540b283e50236364459f847909f231040c9808102d3308c61f80cf17d1020602281690102021c5e74169849a182c3038d9b087638f4627416182ba17b203dc15b04aa01ec0948ae282b7187c26080cb15aa0dcc6a64159897e187a077c0ef124505263988ec8828f0b1c72840899bae088a021c3f7001b010c1fd800d0112051c2a683c5028a0a1c1eb409b8a26047c3154043801a06540dd82b50086051c5a74043801a0f145dc80430136006c0ae81d103860d2a0a2caa702b9026e293854d000e04b41f9829702ba07442514043801a051c2a683ef053e0572006c3fb07ee0f141eb800d008606ec769400d80861cc41e2809b0aca0f5c0ac8389001a0a0471484f48137010c0a38ac7092615341e285e9170e0ad45a840438e62051c04483f90086131426a82510436088c56a815d0a9a0f14563816f08d20bfc1eb404387ea02241fc81470a9a1cc41e284db1756010c5638cd508d205bc0b6821b028a0b8414d4043878a010c0f64089878a022419983d68113051c0448ac708c21cc40cb809b056a2bac0a481c91ddd05260cb846303ee3c4a0a3c0bd078a2e1a0a2c2510af905060a282ec827f150452f412f855a2e7a093c42b105d043625d8a44821327441498928820714e445640ff831224c207ec175029103be6dc89c881d7062449140e1878e085434540d99b5e2722068c7d3125d031e29d8618817706241fc840b008102e613d82588143028413a408b823e031a023c537008d02262b1826e80fb28dc03e84bb166101f6520806d8aae1a8c3088273135d015e0d08be0806705fc22b825d03c636bc5ba868d0c2a183c01982110b06363c34482030996133c2f08081020608dc1d28d74805b00b4077810c80ab08fc1678c4c80a7062415c40478a7a297a01dcd3301b100e60c488de806f1484689402384aa24da00bc2b700ea0b341104015803a005c0d2400f95562fe2002c3671abd00060008201002900060008be3000a31f41a08023183e00045f18025002a00e402b800e804700541a6830507ae0016002800117c6320c0448c1f004a005401c8301001d00160028015190e357c2598022800b005417d83f50699000600a800518c200041b680e1058e2b541c84015800a318408e8c7f000a318461d801507b60ca200ac001190231fc01b85cb0ca22bf400a8c85083e315c002811b18c100de61d8c1f0072369200ac00502423182002c04718fa00ec0298c3b000a015401d8015181631fc01b81a301be2b5201bc00119020be46ca8d691906023460f80391d7200dc6cc8be280ab0bec1f7834c800b00146418445011a307c01c85e7027e03f40364053800a320c222808d183e00e40298d430bce)))) (q (q (ReplayFast.packedGroup 6 0x6963398b3302db2b14666416982d201ee2ab807b034a05fc3ed888f0d4618441b18db880f706242ab86a30ce601ec0c4846b061a1a2c016842b02da1f120d2c18903b5068e1cb8d710149045e008800a82230bc408f82e8807b388c01e40e18022104a039c3c70d4e01ca062c453145101ce070811080bb155c35186830c46153402189d1085200b446283c70ac239cc0c481f5170e050c5468929037a385c07280c51aa500fe078806c807b00440d84035905e1fe469b87cc8023102c0084033926609744f04011880a00d40088ded005a00cc1028224804f27844998a99119e3b745504011881a0c8c1eb83cb0a6214b429481a31756009c3458397005a0fdc08b8011080a00f403985570d461844205857d0ade10a401f805d1d4e084c6e0407386463554345807319de2d920d1c323004e0c9c039c3d718a2148c1384011802200a202ec18906460fdc06c817518a201740398e4c807f00b42148285007e0cea0a2c0290ac211040fc8b94822f0c8c3458405081600b4019c429150d009e0c484db0816101408b802709ae134c191868b07ae148c2968a67006613746888516806700b42148a8111761c4c4918457139200cc0fe4027804e045e26b84db080a05ac19181a4804f12d426984d70816062454e81a3004e051408b81c3125e2b7449841c384ba070c6028a908387097456e8d391529045e26989d913ba137c08b41459426051450e402789ae0fdc20680268347136c20588ce828b240c69c825d1345045e26b84051d7618dc3498117027610343e1411794f636ec491400b801600f408b400b822e135c0d181750312002c0e18409028a370a0e1c1b312462e6c4c341b3865e069621481948347389c08b414397720bf208bc00b0286045c0d281a301ce27444628c0303661a8c158814f0c46044c0728e171525045e073822d01ce300c35181a3034a039c0a1862303660ac446289d11526385c07280e1022d050e07381430196213c2168df48287039c204822d079a1a2c1c481430c8d06ce4c7884f03b21eda0d2c0e7034a29f40d980e711c906ce0d1824f198205d40738b9b131d06c60a48412834b35e40d180e7131e213c12d853b1a1202ac20487b683472f94073892883270294036418d808215940c58b8e802f36bc0ba801682c710140364115831224a207ec08502c503ce54984df152d01f654481fb151501b60368407032603f4036807d08d603cc20789a10ac602ea07ec06d01e6337c4f68189121a2594517806d01fa0c2c3088633081e1e5c7728cfe81fb28bc486842d105a03f451b8965031a09fc4d740fd81e6338403640f3947601b40d180f3005a10a407e40f380da101c517842d105a01d40798114834726bc4518189121a0974602807c81fb101c517406d83122434520806d146e155c3518673147a2b1418680fd105a068621581958d1600b207eca370aae1a8c3398a3d158a0c3422b81891ab203f40c6406d948201b40c9c189121906461ed808680e301c40d24037896e15c401b855e81b30364491416f85b627220b6cea51c1e38c20b5ca7d02d3007445e40b5829a2cf2030c0610169059603082c482c701846a2416180c238ea0afc0611c090566030838282ab01842c2415180c210720a6c06106f9043e030837a81f301842c440e380c2373a063c0611ad502b60308dbc81530184210408b80c20ffa043c0610c19020657180e30f8501e6021841280d314f4125406782fe2acc1854051802e18844d4402d80a229cc016840b14550146033805114d200b45158e2707ee05d4738808080a3014470788b280a301a4534802d14561014532826b00a101a60168a2b080a29946ac8069140205d47128cc10472094415e8a7080d335640ba802d1456039c1278325138629ac68686a30c46101400b8e2480a310b441e402d80a229cc207802c80a3155c351867300f201445388087116609440348a6b096206ec5b88a6f03ae3874534408780a229c40c4891d1c1e3724534406980c201e41468189123a155c354857f0d4618440168711010e20f405483fb0e36290c534833d041601a40ff823506220c3c0af83fc810f0144538802d00f20a340c4891d1b9229a4766806880a3155c354859900a22804537808b14d63aec459821f010d022e03c85570d5216640288a01011629a45b8849f1cc622ca045c0610912062448e85570d4618440168079037600040af828d036217bc53786830ce61c443e98dbb00d2046422b8175030622cc186837d01ae02a441e4087907a00b420489f880f3062448e854f12fa01e45cd858f14d101460168189123a155c35186110d0601440a6866914e2021c0ba89c3011629a40bf869f1165022e1358e85116629ac7398a6e810f0624043891c80a3155c3518611031224740438189123a05d47138a6902fe22cc0a88e24805b062448e87a500a229cc016883d0156155c35186111b72270a040caad138500b60168a0100a229cc0c4891d010205d47138a691c1e043c459408180a229cc0c4891d0aae1a8c3088086805b014453981890f4a24741ab802d14ca389404081750aae1a9435185190ce62cb41868473065e29a2040ce2714d2383c2ab88b30d5a164c056402d831224740288a730f4a39642aa86a30d5a16dc3088593010220f45578133015602a46e58b7f05ae129411482cb0c52) (q (ReplayFast.packedGroup 6 0x136c2a7818b002e00c420980a503960232018c11700220034036854f0826016c33080df07ae31440db8b5c802f004426d8117001a062c2b5856300da00742a78b1b09de01f426281e48017005c2048011001601ec198831d1b1a00c40568271199e013c0228532809f01ec2b382ef02b9011600b808f0022002c2ab83f5003a061403d8331063a363401886a108a611a402280a7005901162b083c716a203d40394017830a00744e88031009e005c008800b0aae0114214802d00f60cc418e8d8d1452114c1e386a30d06188c0f184cf06f20c5c0728639015901160c2801d14f9005e02e8185003a062400b8a03124622d416089c8802f01140c2801d118a061400b4045830a007444380450862061400885570d56161c036801d00ae273c0d781310d3d015e03a84db056e0524008800b00f60cc418e8d8d008a00c41288441198202242b080eb01ea1c1a027c185003a2a4a022c185003a08b41e383348063004400585350a9a152c0228031030a004400e8431025a2a3400585570d4233d4354857f00da0cf40b883e3034e02cc14c4045830a007452a40318062148c0c2801d066a08b2018c0a309a60044005854d00f60c745ad85350a42149428f8331030a0a3403680fb00ba00742048b470cee15dc02f804f04ce14340e78253008a000411c81f300ae08d40b98157164e2c4c00f85ef0062024469380b5015e031c5bb813116fe2852063c01100da06142ab86a119ea0074218844d162a033452a83c107bd013e00e81850022002c2a5854d00da1374027407d81e601f2051c0110016152c277854f030a131400e8cb901e6028a053c1b114a901ee2f4807b07ae0f1c0168185003a089203dcaff08120044036807b1a9a059c56a81aa80f701ec0538185003a2312053c409030a007402e8a15030a0044036801d0aae1ab42c986a119ea1aa42cc86a30c2206246658d070d222cd41d683b114aa08dc29c808f0e3a24a43db8cfb1b5e2ad40be8177014e03340aa833707c1023e0c2808e818b0f1c016407b830a01ea056c1850189028e00e8a8c80f7007454b405d80ba035c0638189003a005433487b680bb007403d80d7022e02b42ab86a30d06023c06e854b037605ac214802d0ac20f1c5e38a93003a035c54b8117015a007406b8429005a0f1c02e80a30cbe28ca06ec01d152600744628a8d1ce62a5a06bc0ad0aae1a8c30881891c4e05d40d980d881a306243118611003a10b449189c901de09cc0828e451c2e22d2063c0ad01a2031c4e4842d1031034605681891d35031e03d85570d4602b43118611003a09cc12e8db9018e10b408288b51d620aaa063c01d109d02b608b840907ea00a4054c529172e0e040ae407b822e0abc12785570d46188c03d80ad02ea031c26d81b50566078469e80dd0576178405440c78e36031600e8114815b1c6c2ab86a30c2200740548daf022902a638d808f803a274203dc71b02b5010e00e8126802f155c35186230c22062400e80171251007602185570d4619cc562830d0d160072021c2050aae1a8c03d89db0ce6007473e80c50a962a6a00ec07b0aae1a8c308808f0c46007400b802d0d4210ac05481b1040a155c351807b0c46184400e8017008620da054c02d0856115c42b408f803a1b5c755408d81be3afa03dc5570d4619cc0c480d102ea1a0c497801d08ae2b1418680d71d4a06242ab86a30ce624bc5998ac4803b01ec046801d011e02a40c480150e9222dc3348f2a8153062400a84090e91023e0c4819b003b023403d80e70aae1a8c33986a108ae2b143e9830d02ea17d4190808f003a21bc44788c90a6e3782047c08d00f609542ab80590d45023604688cb011a155c04786a30ce61a8422b8ac5061a223c6f085e90205023e0c4886f011b01ec07385570d461a0c31186731b7602340478189125e034456284e109be06040bc86dd125a06ec00088f315b63b7c0f185ef05ee19440a6837f04d203a4155408f8aae1a8c6dd80fe811b155c3518dbb01fe01ec0c485570d52166428084ff011e1a8c6dd86830ce60b4449780d11dc6381a03dc18901da02a400e807b01f605b4102828d0aae383c35186a90d5a24c433985b90afe16642c98ccb0d22341c59a808d046e0e7c707801d088623cc36e80c701c602b407c8d9b1b0610dc24b83b5021e13b429b845515921a741ac8b550921043e56281e3163a18fa076c0ed03122412076ce0f0153226c0c4886f0aae1ab42c986a90b3205b446680a9048a0b640468502815305b42ab86a30c461ab42c9888f034a18446dc81bd0ce6058c6ac818302f61b3446681c101161aa42cc868302aa043c0b080a909fe0e646ae88ca815305b422181690aae1a8c308888f1b7206f43668d59030605ec3398163015217f40a885df119a188c07d83ab09c20ea4375863901da106c1ee83f51159058628081610a05043e0e086cd04ba055405485fd021e18f415381eb158a3acc18941c1847a0afa0b1c11902c506f60538360836314e414940c5878e1a2c5d58b87061a3634062846e834b223c10285570d4619cc0c488bd10de10a473e802d119215841e38bab0d162e1c13e8d9e82db05b40b48443003a1f6c0b6842d02d105b612f867309a60044036818902da00746dd8409125e25d4562830d00be0fd413c416d8382097c339816d034a0c340b38bab070d) (ReplayFast.packedGroup 6 0x2400e832f000a103c5f2875f19be0c3420387a700461cd469b872a804710b40978768802700640098230803f002466f84bf1e010076004801d0816007c2078b88803b002400e801f03a615d4088401f80120074259840b00f6105c0c9401d803e0022002c009003a001400fc5750332157a00ec0090aea102c207801d15aa074c048401d8012007c03d840b000a12cc2ad801d17ca064c1838350803f0cb4004401d800a14a41eb400580120ac4205840f000a1a54768815c800b002420580051586103c768807b1abe00fa002c00908f612cc03d855b0aca0ac41ea840b17ca103c2ba80291da23c44002875f003a009c12781c900c60b7c00f87b702fe1d3200fcc6f0ee500760048565056211ec2ad83d50aea33540a14005801201ec20782b10aea15940148f1108163b4423d84b3000a156c1ea8be5003e2b8c00e8e51071a008c5e78bd117de020c1cd80310172050c0c380a1050d00c600480930ab605d401382df03922f2c000816504660a3c03b8086804f241c73b4023801215d40ae8d6319b5007e004840b17a6007c6218061188d007e5e98c4b003b0024205807b096600140348e50802f35fc3d7400f89660022006c4bf0013061400f80090145002e04982a28013002413b80268013013c004800b04ba01440ba80728013017404080b30022007c0c4803d001e013400e800d00b603141eb832f00160c3407d800900b2010a004c07b00fa00c44cd845708de19c402283c30ce61a4c27880c50a0613fc00b804f048608ec270802300123b7a01ec03d003d01e61178cae801f003c0dd807b0186023a026c4d30086007c214804d0c9d003e0078089002a003e04080bd09de01e420680b100f60cbc5988e2709ae02d40e8800e817b01ec0704089811219a400f40b997c230e40678c1c80d301a40d68c26816b0b241c740a7814e06a40348ca718b2107c651408d811a2fda03dc18907f2007c58083f90292009a039cabf0039003e03d84ef00f20714039800e816710a402140a7814e32b2039cca100e632aa040c407080a007c2038db7029e0ac42048ad50226048c04040ad988e033463440a7995e107c62d40a5946a2752046c069196101b619c806c80ef0cdc0364075875a01b2039c35b00d901a61ae806c80c30d7c0364059875e01b2029c33d00d900b6173802c809b15840164047874e0642019c10d00e900560c480148047115c0bf818f1c2d007e00f804700b20624215802d011a00cc269828b008e12c4011893704a20ae2019c05b011a10ac016856100d20224008806d00a601140c4804f08d60074019800d015636e455f80270c2a183c30b8611030605ec09e85090b32363c2cd863300ba04647598133009a083c03080d480d3102404640599c1a002a029c3f50119011e04683f5002201b4023807b011a01cc005807709a601641458017008a014c26e80690147062400640539696014a03bc01100e60d4c03b807909de0292039c08d0e12028c19781a100e50166016842b003d011e03d808d07ea011c008835300ee016402d807909de028c052c4c51985016600e84db00f61c242bb8b7900162adc26e85051cfe016433e40a389ae0234008832f07ea383403d818b0146007426f806d01720a42051c32f09ae00440368197034500c612e825b006102360468042812304940a0400b80162a62013c00b004d00ce0058032811f002c0a2408d80160862040c00b0101022600587c280fb002c09f407b80162a7203bc00b00ed01e6005851680eb002c52540738016216202ec00b1445016e0058aa2809f002c4f040458016297a021c00b150d00c60058946803f002c42d401d80162a8200bc00b119d0036499800b801a0cbc345800d0aae1a8c00581891d4a184400582731d55003600b801d0aae1a8c005800d01a2213a00bc01d07ea10246ab801e801b00c40278017022e0044006806d09b6010c0c58aa701e100c60228011022e003400b8197009e00c2022c117002e013c5d581971d4e07142a580451aed013e204800b002e065c0ba85570d4618440c4801d009e1fac6d78810809f06242ab86a30c2210b406c401789b6246c00b8011022e1c6c021800d00630074132801f803a002c0c4804e802f004426d8117001a010c0c58031002e071c0e48056802f045c018871b003a004426d800b001a010c0c5806d0a9e005c262822703be32a412380f7021631aa00bc01716222eac08b81b7199e072c00f40318086005c38d801109b6153c01881d7098a13e428640318812045c00884db00160034021818b002e1c6c036801d0a9e09442628b97006232a46df821701ee304c1134043822e010c05e84db1235013e404884e808b0aec005805d003a079a021c26d022d005e08b8563002e0cc418e8d8d008a152c0dd83d516a2197c0228563002e0c74198811700221c6c1ea8d9f08a600342a780790896013c0918b53005a002c02185570d42062400e85390211013e08b801706620c746c682e3008b004426d8117001a062c00b871b0a9e0114262804f007d015e008803e809f153c008833100ba017c204857c808b005c38d83d50ad6136c1288223071215ac2b18b1b001600744078284803f07540db80c1003d005e08b8011001a3a1c00b84db008a00440c94045822e00441eb839715aa037c66940178e36045c008800d00da))) (q (q (ReplayFast.packedGroup 6 0x2c0218129000e027408e8005037e13dc69a80008017000c064801b003204740948005005600ec0df84f706aa00060008d0b008a32645f58c251926318c1d48235004a034c07e400580f6000c0088ea0800700440028e0d0062001400f800b007e000c1ec8352801706740024003800a3724014807b0022000c0058a5c800b004401080050052007400b83d900a6003c017800d002900be001800b1331005e00b807b14a9005e01480110066008400b801d005e01ec22a8003027625cc52e825b00ce016457488ad085a1a640ba8dd1106d00ce00b80290022000c00e813b019600bc0108039001a011c28f803d12e6295422a8067189631ac5da8e8f0065007600e803100f61e8200ec0290022000c01083d900a600c400e87c100170164005401d801a0072017c011004200140c488e1005e0624007807b122d003e1ec8053016e003a010c011004100be018875e8043008400280310f79008600b800500522654010807b14b100860528002802f005c03d8036802f005c018802e802f008400280b707b2005c0088053001f0d4c6224005802200ec007802b0ad6001476480310076003c0158569001225d402f80350076003c0158569031207740ef81b900e10016025800f001200a40058059006200cc0028c6a809700a4008800280130c6c0044049813e0022023cd03001100160028048808b001471640438ab2002201ec545001100ee2a18008807315c40044037800a27da01ac00504ad00ce0028152805f00143c7402b8abe0022010c00512b1005e0028a18801700242058009081e002403d8407002e00240028033005e32942038c29004200ac5f980250016054c07d803500a61ea408d8c5b012a02bc2e1806f068d00d6002815301f630a401280210236316c04a80af0b86352c700811d188d002e0048005006600bc652840700f60084634800b01f604e40298136801700ac5f98c69010a30a401280210016316c04a82a280170084634802b17e6021461480250246002c623402b801200d4019802f194a012c203807b18522e4c56a81d103a60b1c60884bb039631cc6478c69005602ec000806b0f0a055c08085af188e01b4049808a806b00cc0178ca51da20232019c00f1961005e0ca8021002e01e2017c00900f60b2420380210d66067c657402180423944017811d18d100be0108bf301a630a2010c021005e02b4614402f80120fe400480cb1726101c2058785017612ec6584021801200842a380cb172600bc08e811f05320a7414181cb08ca02ea017c00900420a34065841106062a9c56a81cb03a631cc6088001020e323a010c009000a032c08e8121023e311c6578c9500422b54200836d02963292010c0cb182200cc010802f00be0dc464e4033806600040e58cb08067047462380cb023e325414782330236316c04c8121195e0b1c64e803318e607345538c0d06da011c6524033851e056471c82f305ea17cc6528ce706da0d341ec80be804f06cc001c009081e00240028003004e0c3403d8a4d0f5e2e8c25f89870d2e02dc02a4027801206244918003006239b400480050f5e01ec526803714fa15c4505828d025e02dc45e849b09aa211c66e82b7047e0b3c01d8afa800706244918003004e29f40198005061a282c01a817502fe22f402889c8806b2c844e44033800a0024542802714fa282c4918715081e1ebc01988bd02fe07bc1208dbb0c661a4c1078b3505aa332c11b807502be038c24e8d83006a2ef403f8208806b115422b84ec80672bfc00140278006248c542832f165e009c13588bd003e120c541817502dd009e0028a0b0482025c45e4003800a211c5058031000a054c002802700f637f40198f07015610b45268a7f150a00d430b86110b3618cc06d80d5166a000c05b88bd130e2dc40204035815603ba019c0051bfa01ec24480350066319a01ac07b082d00ce029842d149900c620780088053101c00440278012101c75140238986002200fc4bb00110076004831b002b0d4c6544005801215d404d8009000a2f942078023004e00545d180290e9621b405587d8802b002400e840b081e00543a58ed1003d0056004800517ca101c03d8015110222ac45c886d1cf61f62013c023004e0024002840f080e0984004801d0816103c203807b117a01646148035023a04ac3c28c6901a63af2013c0090046001420784070052098401c80ab0fb5008e004801d061a00145f2840f080e008c73c8ba30052009c018875f0f022df43d340278066009c1314029801201ec2078ae7005100ce42687ef16fa205a018c0091cf22b0403d840b003a337c6af830d000a2f9420380330062016442340318012103c03d8030807300242058be5081e101c03d892300b200c65c98028804700741978009004600542058be500f6007466f8d5f061a00142038031007a010c3f780391256245409a8053016e319c08e8c448087010c4c6884d1cf6294a021c12f164602ac402403d924626140978a78806b30a40a380ac8063002401180310ab6102c5f2807b003a337c6af83d5061a00142038033108e01645c98ca5028631cc6b78053006a1f92019cea3015630a46138b2300b20ddc0194031801200542058be5003a0c340028407185a00c402180ab007a248a021c847007b01646584031804e2134402812f0fdd009e0558ea28047) (ReplayFast.packedGroup 2 0x246e4800303120034023803d1d42032400982511689000603d80310006032400d800100460d34032812b0246001459f80a70059000600180c9003604ac0328123001615a400084f5167e001c2508603071d001e00180c90036002c04e8129000e019402185330002001424c80568003000c064801b0032)) (q (ReplayFast.packedGroup 1 0x1ec000818901520124020400380f600c400880a9000611ac00081890081000e0018011004d000e0088a8d0002062452a80530319000600880310002) (ReplayFast.packedGroup 0 0xa400880030062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23948 : (runProg 6 (evenMask 217) (s23948,get4 s23948 0) p23948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h79 h84 h92 h93 h102 h104 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s23948 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4961,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R (R Z5631 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u108 Z2276 108),(R (R (R Z6891 u28 28) u74 74) u92 92),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3530⟩,⟨⟨(R u7 Z337 7),Z5219,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1319,(R Z5848 u117 117),Z1319,Z1319⟩,⟨(R Z2608 u122 122),(R (R Z7591 u28 28) u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3801⟩,⟨⟨(R u46 Z656 46),Z5349,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1695 65),Z6212,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4455 u117 117)⟩,⟨⟨Z883,Z5489,Z883,Z883⟩,⟨(R Z1895 u38 38),Z6500,(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z3318,(R (R (R Z4825 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨Z35,Z4984,Z35,Z35⟩,⟨Z1127,(R (R Z5651 u63 63) u127 127),Z1127,Z1127⟩,⟨(R Z2342 u110 110),(R Z7107 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3589⟩,⟨⟨(R u65 Z430 65),(R Z5254 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u92 92),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2662,(R (R Z7747 u28 28) u92 92),Z2662,Z2662⟩,Z3858⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5398,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u106 Z1746 106),Z6284,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z2955 121),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z908,(R Z5516 u93 93),Z908,Z908⟩,⟨(R u7 Z1990 7),(R Z6584 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3351,(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5037,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R (R Z5707 u63 63) u127 127),Z1197,Z1197⟩,⟨(R (R Z2448 u103 103) u127 127),(R (R Z7248 u28 28) u92 92),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3635⟩,⟨⟨Z522,(R Z5299 u117 117),Z522,Z522⟩,⟨Z1558,Z6020,Z1558,Z1558⟩,⟨(R u84 Z2711 84),(R (R Z7825 u52 52) u104 104),(R u84 Z2711 84),(R u84 Z2711 84)⟩,(R Z4107 u117 117)⟩,⟨⟨(R Z783 u15 15),(R Z5426 u93 93),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1782,Z6356,Z1782,Z1782⟩,(R u57 Z3034 57),Z4772⟩,⟨⟨(R u84 Z997 84),(R Z5563 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2097 57),(R (R Z6684 u52 52) u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3390,(R (R Z4902 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5195,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1245 57),Z5817,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2541 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨(R u108 Z590 108),(R (R Z5326 u63 63) u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1641,(R Z6120 u74 74),Z1641,Z1641⟩,Z2828,Z4319⟩,⟨⟨(R u65 Z840 65),(R Z5450 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6428,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4799 u93 93)⟩,⟨⟨Z1023,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1023,Z1023⟩,⟨(R Z2213 u44 44),(R (R Z6796 u28 28) u92 92),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3452,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4967 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5635,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6920,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3546⟩,⟨⟨(R u7 Z341 7),(R Z5230 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5853 u117 117),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2613,(R (R Z7596 u28 28) u92 92),Z2613,Z2613⟩,Z3809⟩,⟨⟨Z663,Z5358,Z663,Z663⟩,⟨(R u65 Z1703 65),Z6232,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2926,Z4595⟩,⟨⟨(R u84 Z892 84),Z5494,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1957 102),Z6524,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3322,Z4833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4988,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R (R Z7132 u28 28) u74 74) u92 92) u104 104),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3608⟩,⟨⟨Z446,(R Z5281 u117 117),Z446,Z446⟩,⟨(R (R Z1470 u30 30) u61 61),Z5964,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2693,(R (R (R Z7752 u28 28) u52 52) u92 92),Z2693,Z2693⟩,Z3862⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5407 u63 63) u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u106 Z1752 106),Z6300,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u121 Z2959 121),Z4735⟩,⟨⟨Z932,(R Z5526 u93 93),Z932,Z932⟩,⟨(R u7 Z1996 7),Z6620,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3357,Z4884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1204 u20 20),Z5799,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7254 u28 28) u92 92),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3647⟩,⟨⟨(R Z543 u67 67),(R (R Z5306 u63 63) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1578 u15 15) u63 63),Z6040,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,(R (R Z2740 u54 54) u61 61),Z4203⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1794,Z6372,Z1794,Z1794⟩,(R u121 Z3058 121),(R Z4780 u117 117)⟩,⟨⟨(R u84 Z1003 84),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6717,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3422,Z4924⟩⟩,⟨⟨⟨Z247,Z5202,Z247,Z247⟩,⟨(R u57 Z1254 57),(R (R Z5827 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2556 u117 117),(R (R (R Z7448 u28 28) u92 92) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3756⟩,⟨⟨Z618,(R Z5332 u93 93),Z618,Z618⟩,⟨(R Z1654 u92 92),(R Z6136 u74 74),(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2838,Z4359⟩,⟨⟨(R u65 Z849 65),Z5474,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,Z6448,Z1848,Z1848⟩,(R u126 Z3201 126),Z4806⟩,⟨⟨Z1044,(R Z5594 u117 117),Z1044,Z1044⟩,⟨(R u108 Z2220 108),(R (R Z6829 u28 28) u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3472,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4973 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5640,Z1108,Z1108⟩,⟨(R u108 Z2285 108),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3564⟩,⟨⟨Z387,Z5235,Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z5858 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2637 u52 52),(R (R (R Z7695 u28 28) u52 52) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3826⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z5384,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1728,Z6248,Z1728,Z1728⟩,(R Z2930 u104 104),(R (R Z4645 u63 63) u127 127)⟩,⟨⟨Z899,(R Z5499 u117 117),Z899,Z899⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z6548 u28 28) u92 92),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,Z3326,Z4844⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5024,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),(R Z5694 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2401,(R (R Z7192 u28 28) u92 92),Z2401,Z2401⟩,Z3614⟩,⟨⟨(R Z465 u42 42),Z5289,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u126 Z1542 126),Z5980,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u84 Z2699 84),(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3868⟩,⟨⟨Z758,(R (R Z5416 u63 63) u127 127),Z758,Z758⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6316,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u121 Z2963 121),Z4744⟩,⟨⟨(R Z941 u20 20),(R Z5552 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2049,Z6644,Z2049,Z2049⟩,Z3376,Z4889⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5047 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1221 84),(R Z5803 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2504 u104 104) u110 110),Z7275,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3663⟩,⟨⟨Z551,(R Z5313 u93 93),Z551,Z551⟩,⟨Z1606,Z6056,Z1606,Z1606⟩,(R u126 Z2809 126),Z4255⟩,⟨⟨Z803,Z5437,Z803,Z803⟩,⟨(R Z1815 u67 67),(R Z6396 u52 52),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4785 u93 93)⟩,⟨⟨(R u84 Z1012 84),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2126 121),(R (R (R Z6738 u28 28) u74 74) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3428,Z4930⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5208 u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u121 Z1276 121),(R (R Z5836 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7524 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u79 Z626 79),(R Z5337 u93 93),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R Z1658 u92 92),Z6180,(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4399 u93 93)⟩,⟨⟨(R u65 Z856 65),Z5478,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1859 108),Z6464,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u126 Z3301 126),Z4810⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5620,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u108 Z2225 108),(R (R Z6842 u28 28) u92 92),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3501,(R (R Z4951 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R (R Z5646 u63 63) u127 127),Z1123,Z1123⟩,⟨(R u46 Z2299 46),(R Z7083 u74 74),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3570⟩,⟨⟨(R u1 Z398 1),Z5244,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1388 u92 92),(R (R Z5862 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2655,(R (R Z7740 u28 28) u92 92),Z2655,Z2655⟩,Z3832⟩,⟨⟨(R (R Z704 u74 74) u110 110),Z5390,(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R u106 Z1740 106),Z6264,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u57 Z2946 57),(R Z4679 u117 117)⟩,⟨⟨(R u84 Z904 84),(R (R Z5507 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1981 7),(R (R Z6568 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3335,Z4869⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5030,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,(R Z5698 u117 117),Z1182,Z1182⟩,⟨(R (R Z2425 u15 15) u63 63),(R (R Z7205 u28 28) u92 92),(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3619⟩,⟨⟨(R Z514 u15 15),Z5295,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1547 u93 93),Z5996,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u84 Z2705 84),(R (R (R Z7768 u28 28) u52 52) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4061⟩,⟨⟨Z775,(R Z5422 u93 93),Z775,Z775⟩,⟨Z1768,Z6340,Z1768,Z1768⟩,(R u57 Z3021 57),Z4748⟩,⟨⟨(R u84 Z947 84),(R Z5559 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2054 u38 38),Z6664,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3384,(R Z4894 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5054,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1235,(R (R Z5810 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2515 57),(R (R Z7355 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3690⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5320,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6080,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z2816 126),Z4283⟩,⟨⟨(R u1 Z817 1),(R (R Z5442 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R (R Z6412 u28 28) u92 92),Z1819,Z1819⟩,(R u108 Z3103 108),Z4793⟩,⟨⟨(R u84 Z1019 84),(R (R Z5582 u93 93) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2189,(R (R Z6783 u28 28) u92 92),Z2189,Z2189⟩,Z3441,Z4934⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5215,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1296,Z5840,Z1296,Z1296⟩,⟨Z2596,(R (R Z7578 u28 28) u92 92),Z2596,Z2596⟩,Z3783⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5344,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z6196 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z4435⟩,⟨⟨Z871,(R Z5484 u117 117),Z871,Z871⟩,⟨Z1871,Z6484,Z1871,Z1871⟩,(R u126 Z3305 126),(R Z4819 u93 93)⟩,⟨⟨Z1076,Z5625,Z1076,Z1076⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6847 u28 28) u92 92),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3519,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4962 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5632,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2278 108),Z6903,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3531⟩,⟨⟨(R u7 Z338 7),(R (R Z5221 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R Z2610 u122 122),(R (R (R Z7592 u28 28) u92 92) u104 104),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3803⟩,⟨⟨Z657,Z5350,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z6216 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4457⟩,⟨⟨Z884,(R Z5490 u117 117),Z884,Z884⟩,⟨Z1897,Z6508,Z1897,Z1897⟩,Z3319,Z4826⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4985,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R (R Z5652 u63 63) u127 127),Z1128,Z1128⟩,⟨(R Z2344 u110 110),(R (R (R Z7118 u28 28) u74 74) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3591⟩,⟨⟨(R Z436 u74 74),(R (R Z5257 u63 63) u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1393,(R (R Z5872 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2663,(R (R Z7748 u28 28) u92 92),Z2663,Z2663⟩,Z3859⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5402 u63 63) u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6288 u52 52),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u121 Z2956 121),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z910,(R Z5519 u93 93),Z910,Z910⟩,⟨(R u7 Z1992 7),Z6592,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352,Z4876⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z5038 u117 117),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1198,(R (R Z5795 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2454,(R (R Z7249 u28 28) u92 92),Z2454,Z2454⟩,Z3642⟩,⟨⟨(R u79 Z525 79),Z5300,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1564,(R Z6024 u52 52),Z1564,Z1564⟩,⟨(R u84 Z2712 84),(R Z7832 u52 52),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4191⟩,⟨⟨(R u79 Z785 79),(R (R Z5427 u93 93) u117 117),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1787,Z6360,Z1787,Z1787⟩,(R u121 Z3046 121),Z4777⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2099 57),(R Z6688 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3412,(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5196,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5819 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2542 121),(R (R Z7444 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3742⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R Z5327 u93 93),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨Z1646,(R Z6124 u74 74),Z1646,Z1646⟩,Z2829,Z4335⟩,⟨⟨(R u65 Z843 65),Z5451,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6432 u104 104),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u126 Z3195 126),Z4800⟩,⟨⟨Z1032,Z5589,Z1032,Z1032⟩,⟨(R Z2214 u44 44),(R (R Z6808 u28 28) u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3469,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4970 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R (R Z5637 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6961 u28 28) u92 92),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3547⟩,⟨⟨(R u7 Z342 7),(R (R Z5231 u93 93) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),Z5854,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨Z2632,(R (R (R Z7650 u28 28) u52 52) u92 92),Z2632,Z2632⟩,Z3823⟩,⟨⟨(R u46 Z665 46),Z5360,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1704 65),Z6236,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2927 u104 104),Z4599⟩,⟨⟨(R u84 Z894 84),(R Z5495 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1960 102),(R Z6528 u52 52),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3323,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4990 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R (R Z7134 u28 28) u74 74) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3609⟩,⟨⟨Z452,Z5282,Z452,Z452⟩,⟨(R (R Z1472 u30 30) u61 61),Z5968,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2694,(R (R Z7753 u28 28) u92 92),Z2694,Z2694⟩,Z3863⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5409,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u106 Z1753 106),Z6304,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u121 Z2960 121),Z4736⟩,⟨⟨Z935,(R (R Z5528 u93 93) u117 117),Z935,Z935⟩,⟨(R u7 Z1997 7),Z6628,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1205 u20 20),Z5800,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2486 108),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3649⟩,⟨⟨Z546,(R (R (R Z5309 u63 63) u117 117) u127 127),Z546,Z546⟩,⟨(R (R Z1579 u15 15) u63 63),Z6044,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,(R (R Z2741 u54 54) u61 61),(R Z4239 u117 117)⟩,⟨⟨(R u79 Z794 79),Z5431,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1805,Z6376,Z1805,Z1805⟩,(R u121 Z3059 121),Z4781⟩,⟨⟨(R u84 Z1006 84),(R Z5572 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6719,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3424,Z4925⟩⟩,⟨⟨⟨Z268,Z5203,Z268,Z268⟩,⟨(R u121 Z1265 121),(R (R Z5831 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2560,(R (R (R Z7451 u28 28) u52 52) u92 92),Z2560,Z2560⟩,Z3757⟩,⟨⟨(R Z620 u15 15),(R Z5333 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1655 u92 92),(R (R Z6152 u74 74) u104 104),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R Z2850 u63 63),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z5475,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1852 108),Z6452,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u126 Z3203 126),Z4807⟩,⟨⟨Z1046,Z5595,Z1046,Z1046⟩,⟨(R u108 Z2221 108),(R (R Z6839 u28 28) u92 92),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3489,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4974 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z5641,Z1110,Z1110⟩,⟨(R u108 Z2293 108),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3566⟩,⟨⟨(R u1 Z389 1),Z5240,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2643,(R (R Z7734 u28 28) u92 92),Z2643,Z2643⟩,Z3827⟩,⟨⟨(R (R Z701 u74 74) u110 110),Z5385,(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6252,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u57 Z2939 57),Z4665⟩,⟨⟨(R u84 Z901 84),Z5500,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R Z6552 u28 28) u92 92) u104 104),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,Z3327,(R Z4845 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5025 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),Z5695,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2402,(R Z7200 u52 52),Z2402,Z2402⟩,Z3615⟩,⟨⟨Z493,(R (R Z5291 u63 63) u127 127),Z493,Z493⟩,⟨(R u126 Z1544 126),Z5984,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u84 Z2701 84),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3875⟩,⟨⟨Z770,(R (R Z5417 u63 63) u127 127),Z770,Z770⟩,⟨(R u106 Z1758 106),Z6324,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R u121 Z2964 121) u122 122),Z4745⟩,⟨⟨(R Z942 u20 20),(R Z5553 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2050,(R Z6648 u52 52),Z2050,Z2050⟩,Z3378,(R Z4890 u117 117)⟩⟩,⟨⟨⟨Z163,(R (R Z5050 u63 63) u127 127),Z163,Z163⟩,⟨Z1223,Z5804,Z1223,Z1223⟩,⟨Z2507,(R Z7276 u52 52),Z2507,Z2507⟩,Z3665⟩,⟨⟨Z557,Z5314,Z557,Z557⟩,⟨Z1614,Z6060,Z1614,Z1614⟩,(R u126 (R u102 Z2812 102) 126),Z4261⟩,⟨⟨(R Z810 u72 72),Z5438,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6400,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4786⟩,⟨⟨(R u84 Z1015 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2128 121),(R (R Z6754 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430,Z4931⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5209,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u121 Z1277 121),(R (R Z5837 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R (R Z7526 u28 28) u92 92) u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3776⟩,⟨⟨(R u79 Z629 79),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1659,Z6184,Z1659,Z1659⟩,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z859,(R (R Z5480 u63 63) u127 127),Z859,Z859⟩,⟨Z1860,Z6468,Z1860,Z1860⟩,(R u126 Z3302 126),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5621 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2241,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2241,Z2241⟩,Z3503,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4979,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R Z5647 u117 117),Z1124,Z1124⟩,⟨(R u46 Z2302 46),(R Z7084 u74 74),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3572⟩,⟨⟨(R u1 Z402 1),(R (R Z5246 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1389 u92 92),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2658,(R (R Z7741 u28 28) u92 92),Z2658,Z2658⟩,Z3833⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5391,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1741,Z6268,Z1741,Z1741⟩,(R u57 Z2947 57),Z4683⟩,⟨⟨(R u84 Z905 84),(R (R Z5508 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1984 7),Z6572,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3337,Z4870⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5032 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,(R (R Z5701 u63 63) u127 127),Z1186,Z1186⟩,⟨(R (R Z2427 u15 15) u63 63),(R (R Z7217 u28 28) u92 92),(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3620⟩,⟨⟨(R Z515 u15 15),Z5296,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1553,Z6004,Z1553,Z1553⟩,⟨(R u84 Z2707 84),(R Z7801 u52 52),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4063⟩,⟨⟨Z777,(R Z5423 u93 93),Z777,Z777⟩,⟨Z1771,(R Z6344 u52 52),Z1771,Z1771⟩,(R u57 Z3022 57),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z5560 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2055,(R Z6668 u52 52),Z2055,Z2055⟩,Z3385,Z4895⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5056 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1239 57),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2518 57),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5321,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1634,(R Z6104 u74 74),Z1634,Z1634⟩,(R u126 (R u102 Z2818 102) 126),Z4291⟩,⟨⟨(R u1 Z819 1),Z5447,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1822,Z6416,Z1822,Z1822⟩,(R u108 Z3105 108),Z4794⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2207,(R Z6788 u104 104),Z2207,Z2207⟩,Z3443,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5216,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5841,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2598,(R (R Z7588 u28 28) u92 92),Z2598,Z2598⟩,Z3784⟩,⟨⟨Z652,Z5345,Z652,Z652⟩,⟨(R u65 Z1689 65),Z6200,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2878,Z4447⟩,⟨⟨Z873,Z5485,Z873,Z873⟩,⟨Z1885,(R Z6488 u52 52),Z1885,Z1885⟩,(R u126 Z3306 126),(R Z4820 u93 93)⟩,⟨⟨Z1077,Z5626,Z1077,Z1077⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6861 u52 52),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3521,Z4958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4963,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5633,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6905,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3534⟩,⟨⟨(R u7 Z339 7),(R Z5226 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R Z5851 u63 63) u127 127),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨(R Z2611 u122 122),(R (R Z7594 u28 28) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3805⟩,⟨⟨(R u46 Z659 46),(R (R Z5351 u63 63) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1700 65),Z6224,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2911,(R (R Z4465 u63 63) u127 127)⟩,⟨⟨(R Z887 u20 20),Z5491,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1902 102),Z6512,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3320,Z4829⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4986,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),Z5675,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2346 u110 110),(R (R (R Z7128 u28 28) u74 74) u92 92),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3593⟩,⟨⟨Z441,Z5278,Z441,Z441⟩,⟨Z1461,Z5956,Z1461,Z1461⟩,⟨Z2664,(R (R (R Z7749 u28 28) u92 92) u104 104),Z2664,Z2664⟩,Z3860⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5403,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u102 Z1750 102),Z6292,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u121 Z2957 121),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z915,(R (R (R Z5520 u63 63) u93 93) u127 127),Z915,Z915⟩,⟨(R u7 Z1993 7),(R Z6596 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5039,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1202,Z5796,Z1202,Z1202⟩,⟨Z2463,(R (R Z7250 u28 28) u92 92),Z2463,Z2463⟩,Z3644⟩,⟨⟨Z535,(R (R Z5302 u63 63) u127 127),Z535,Z535⟩,⟨(R Z1574 u15 15),Z6028,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2713,(R (R Z7848 u52 52) u104 104),Z2713,Z2713⟩,Z4193⟩,⟨⟨(R u79 Z787 79),(R Z5428 u93 93),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1788,(R (R Z6364 u28 28) u92 92),Z1788,Z1788⟩,(R u121 Z3047 121),Z4778⟩,⟨⟨(R u84 Z1000 84),(R Z5566 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6708,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3413,Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5199,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1250 57),(R (R Z5822 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2547 121),(R (R Z7445 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3750⟩,⟨⟨Z599,(R Z5328 u93 93),Z599,Z599⟩,⟨Z1652,(R Z6128 u74 74),Z1652,Z1652⟩,Z2832,Z4341⟩,⟨⟨(R u65 Z845 65),(R (R Z5453 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1846 108),Z6440,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u126 Z3197 126),Z4801⟩,⟨⟨Z1038,Z5592,Z1038,Z1038⟩,⟨(R u108 Z2216 108),Z6818,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3470,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4971 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z5638,Z1105,Z1105⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6982 u28 28) u92 92),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3550⟩,⟨⟨(R u7 Z343 7),(R Z5232 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R (R Z5856 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2634 u52 52),Z7659,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩,⟨⟨(R Z673 u30 30),(R (R Z5362 u63 63) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1712,Z6240,Z1712,Z1712⟩,(R Z2928 u104 104),Z4627⟩,⟨⟨Z895,Z5496,Z895,Z895⟩,⟨(R u102 Z1969 102),(R (R Z6536 u28 28) u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3324,Z4835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5001 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),Z5687,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R (R (R Z7135 u28 28) u52 52) u74 74) u92 92),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3610⟩,⟨⟨Z454,(R (R Z5284 u63 63) u127 127),Z454,Z454⟩,⟨(R u126 Z1539 126),Z5972,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2695,(R (R (R Z7754 u28 28) u92 92) u104 104),Z2695,Z2695⟩,Z3864⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5411 u63 63) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1754,Z6308,Z1754,Z1754⟩,(R u121 Z2961 121),(R Z4737 u93 93)⟩,⟨⟨(R Z938 u20 20),(R Z5529 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2036,Z6632,Z2036,Z2036⟩,Z3373,Z4886⟩⟩,⟨⟨⟨Z141,Z5044,Z141,Z141⟩,⟨(R Z1207 u20 20),(R (R Z5801 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2487 108),(R Z7263 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3656⟩,⟨⟨Z547,(R (R Z5311 u63 63) u127 127),Z547,Z547⟩,⟨(R u79 Z1585 79),Z6048,(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z796,Z5434,Z796,Z796⟩,⟨(R (R Z1813 u67 67) u103 103),Z6380,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u121 Z3060 121),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5573 u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2121 121),Z6720,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3425,Z4928⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5205,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 Z1270 121),(R Z5832 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2570,(R (R Z7491 u28 28) u92 92),Z2570,Z2570⟩,Z3762⟩,⟨⟨(R Z621 u15 15),(R Z5334 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1656,Z6172,Z1656,Z1656⟩,(R Z2851 u63 63),(R Z4371 u93 93)⟩,⟨⟨(R u65 Z853 65),Z5476,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1853 108),(R (R Z6456 u28 28) u92 92),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u126 Z3208 126),Z4808⟩,⟨⟨Z1049,(R (R Z5597 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u108 Z2222 108),(R (R Z6840 u28 28) u92 92),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3498,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4975 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5642 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2295,(R (R (R Z7043 u28 28) u74 74) u92 92),Z2295,Z2295⟩,Z3568⟩,⟨⟨(R u1 Z392 1),Z5242,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),Z5860,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2645,(R (R (R Z7736 u28 28) u92 92) u104 104),Z2645,Z2645⟩,Z3829⟩,⟨⟨(R Z702 u110 110),Z5387,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z6256 u28 28) u92 92),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,(R u57 Z2941 57),(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u84 Z902 84),(R (R Z5502 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z6560 u28 28) u92 92),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3328,Z4846⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5026,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),Z5696,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2403,Z7203,Z2403,Z2403⟩,Z3616⟩,⟨⟨Z497,Z5292,Z497,Z497⟩,⟨(R u126 Z1545 126),Z5988,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u84 Z2702 84),(R (R (R Z7766 u28 28) u52 52) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3881⟩,⟨⟨Z771,(R Z5418 u93 93),Z771,Z771⟩,⟨Z1765,Z6328,Z1765,Z1765⟩,Z3018,Z4746⟩,⟨⟨Z943,(R (R Z5555 u93 93) u117 117),Z943,Z943⟩,⟨(R Z2052 u38 38),Z6652,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3380,Z4891⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5051 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1226 84),(R (R Z5806 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2509 57),Z7280,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3666⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5318,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6064 u28 28) u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z2813 126),Z4263⟩,⟨⟨Z811,(R Z5439 u117 117),Z811,Z811⟩,⟨(R (R Z1817 u67 67) u103 103),Z6404,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4790⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6757,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3433,Z4932⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5210,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1282 u93 93),Z5838,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z7529 u28 28) u52 52) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z632,Z5340,Z632,Z632⟩,⟨(R u1 Z1663 1),Z6188,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z4411 u93 93)⟩,⟨⟨Z864,Z5482,Z864,Z864⟩,⟨(R u108 Z1864 108),Z6472,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u126 Z3303 126),(R Z4814 u93 93)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5622,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6845 u28 28) u92 92),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3505,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4982,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R Z5648 u117 117),Z1125,Z1125⟩,⟨(R u46 Z2304 46),(R (R (R Z7085 u28 28) u74 74) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3574⟩,⟨⟨(R u65 Z427 65),Z5249,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),(R (R Z5868 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2660,(R (R (R Z7743 u28 28) u92 92) u104 104),Z2660,Z2660⟩,Z3835⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5396 u63 63) u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6272,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4689 u63 63) u127 127)⟩,⟨⟨(R u84 Z906 84),(R Z5509 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1986 7),Z6576,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3339,Z4871⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5035 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1191,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1191,Z1191⟩,⟨(R u79 Z2431 79),Z7227,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3632⟩,⟨⟨(R Z518 u15 15),(R (R Z5297 u63 63) u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1554,Z6008,Z1554,Z1554⟩,⟨(R u84 Z2708 84),(R (R Z7810 u52 52) u104 104),(R u84 Z2708 84),(R u84 Z2708 84)⟩,(R Z4067 u93 93)⟩,⟨⟨(R Z779 u15 15),(R Z5424 u93 93),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1773,Z6348,Z1773,Z1773⟩,(R u57 Z3032 57),Z4768⟩,⟨⟨Z958,(R Z5561 u93 93),Z958,Z958⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,Z3386,(R (R Z4897 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5193,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u57 Z1242 57),(R (R Z5815 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2524 57),(R (R (R Z7360 u28 28) u52 52) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3692⟩,⟨⟨Z577,Z5322,Z577,Z577⟩,⟨Z1635,(R Z6112 u74 74),Z1635,Z1635⟩,Z2825,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z5448,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z6420,Z1825,Z1825⟩,(R u108 Z3114 108),Z4796⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z5584 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z2210 u44 44),Z6794,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3445,Z4937⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5217,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5842 u63 63) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2602,(R (R Z7589 u28 28) u92 92),Z2602,Z2602⟩,Z3786⟩,⟨⟨Z653,Z5346,Z653,Z653⟩,⟨(R u65 Z1692 65),Z6204,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2888,Z4449⟩,⟨⟨Z881,(R (R Z5487 u63 63) u127 127),Z881,Z881⟩,⟨Z1888,Z6492,Z1888,Z1888⟩,(R Z3315 u127 127),(R Z4821 u93 93)⟩,⟨⟨Z1079,(R Z5628 u117 117),Z1079,Z1079⟩,⟨(R u108 Z2273 108),(R Z6867 u52 52),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3524,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4965 u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5634 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6906,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R Z5229 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R Z5852 u63 63) u127 127),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨(R Z2612 u122 122),(R (R (R Z7595 u28 28) u52 52) u92 92),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3806⟩,⟨⟨(R u46 Z661 46),Z5357,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1701 65),(R Z6228 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2925 u104 104),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u84 Z891 84),(R (R Z5493 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6516 u104 104),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3321,Z4832⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4987 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R Z5676 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2347,(R (R (R Z7130 u28 28) u74 74) u92 92),Z2347,Z2347⟩,Z3594⟩,⟨⟨Z443,Z5279,Z443,Z443⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5960 u74 74),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2665,(R (R Z7751 u28 28) u92 92),Z2665,Z2665⟩,Z3861⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5405,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u102 Z1751 102),Z6296,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u121 Z2958 121),Z4734⟩,⟨⟨Z917,(R Z5525 u93 93),Z917,Z917⟩,⟨(R u7 Z1995 7),Z6600,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355,Z4883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5041 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5798 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2469 46),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3645⟩,⟨⟨(R u79 Z538 79),(R Z5303 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1577 u15 15) u63 63),Z6036,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,Z2735,Z4195⟩,⟨⟨(R u79 Z788 79),(R Z5429 u93 93),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1791,Z6368,Z1791,Z1791⟩,(R u121 Z3048 121),Z4779⟩,⟨⟨(R u84 Z1002 84),(R (R Z5568 u93 93) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6712 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3415,Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5201,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1251 57),Z5826,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2548 121),(R (R Z7446 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨Z609,(R Z5331 u93 93),Z609,Z609⟩,⟨(R Z1653 u92 92),(R (R (R Z6132 u28 28) u74 74) u92 92),(R Z1653 u92 92),(R Z1653 u92 92)⟩,Z2837,Z4347⟩,⟨⟨(R u65 Z847 65),Z5473,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1847,(R Z6444 u52 52),Z1847,Z1847⟩,(R u126 Z3199 126),Z4804⟩,⟨⟨Z1041,Z5593,Z1041,Z1041⟩,⟨(R u108 Z2219 108),(R (R Z6819 u28 28) u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3471,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4972 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1107,(R Z5639 u117 117),Z1107,Z1107⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6995 u28 28) u92 92),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3563⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z5857 u117 117),Z1358,Z1358⟩,⟨(R Z2635 u52 52),(R (R (R Z7692 u28 28) u92 92) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩,⟨⟨Z692,Z5383,Z692,Z692⟩,⟨Z1715,Z6244,Z1715,Z1715⟩,(R Z2929 u104 104),(R Z4635 u117 117)⟩,⟨⟨Z897,(R (R Z5498 u63 63) u127 127),Z897,Z897⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z6544 u28 28) u92 92),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,Z3325,(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5023,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z7156 u52 52) u74 74),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3613⟩,⟨⟨(R Z462 u42 42),Z5285,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u126 Z1541 126),Z5976,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u84 Z2696 84),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3866⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6312 u28 28) u92 92),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u121 Z2962 121),Z4742⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2047,(R Z6636 u104 104),Z2047,Z2047⟩,Z3375,(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨Z156,(R (R Z5046 u63 63) u127 127),Z156,Z156⟩,⟨(R u84 Z1219 84),Z5802,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2499 108),Z7272,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3661⟩,⟨⟨Z548,(R (R Z5312 u63 63) u127 127),Z548,Z548⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6052,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R (R Z2744 u54 54) u61 61),Z4253⟩,⟨⟨Z800,Z5436,Z800,Z800⟩,⟨(R (R Z1814 u67 67) u103 103),Z6392,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z3071,Z4784⟩,⟨⟨(R u84 Z1009 84),(R Z5574 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u121 Z2125 121),(R (R Z6721 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3427,Z4929⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5207 u63 63) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 Z1271 121),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7522 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R Z625 u15 15),(R Z5335 u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1657 u92 92),Z6176,(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z4391 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5477 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1858 108),Z6460,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z4809 u117 117)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5619,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u108 Z2224 108),(R (R Z6841 u28 28) u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3500,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4976 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R Z5643 u117 117),Z1116,Z1116⟩,⟨(R u46 Z2296 46),(R (R (R Z7072 u28 28) u74 74) u92 92),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3569⟩,⟨⟨(R u1 Z395 1),(R Z5243 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1384,(R (R Z5861 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2646,(R (R (R Z7739 u28 28) u52 52) u92 92),Z2646,Z2646⟩,Z3830⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R (R Z5389 u63 63) u127 127),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨(R u102 Z1739 102),Z6260,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u57 Z2945 57),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R Z6564 u28 28) u52 52) u92 92),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,Z3333,(R (R Z4848 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5028 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2412,Z7204,Z2412,Z2412⟩,Z3617⟩,⟨⟨Z503,(R Z5294 u117 117),Z503,Z503⟩,⟨(R u126 Z1546 126),(R (R Z5992 u28 28) u92 92),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2703,(R (R Z7767 u28 28) u92 92),Z2703,Z2703⟩,Z4055⟩,⟨⟨Z774,(R Z5419 u93 93),Z774,Z774⟩,⟨Z1767,(R Z6332 u104 104),Z1767,Z1767⟩,(R u57 Z3020 57),(R Z4747 u117 117)⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2053 u38 38),(R Z6656 u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3382,(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5807 u117 117),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u57 Z2512 57),(R (R Z7322 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5319,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6068,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 (R u102 Z2815 102) 126),Z4277⟩,⟨⟨(R u1 Z814 1),Z5440,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6408,Z1818,Z1818⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4792⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R (R Z5581 u93 93) u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R Z6769 u28 28) u92 92),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,Z3437,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5213,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1288,(R Z5839 u117 117),Z1288,Z1288⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7568 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u79 Z638 79),Z5343,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1666 1),Z6192,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨Z869,Z5483,Z869,Z869⟩,⟨(R Z1867 u104 104),(R Z6476 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u126 Z3304 126),(R Z4817 u93 93)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5624 u63 63) u127 127),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3517,Z4954⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4983,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1126,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1126,Z1126⟩,⟨Z2310,(R (R (R Z7097 u28 28) u74 74) u92 92),Z2310,Z2310⟩,Z3579⟩,⟨⟨(R u65 Z428 65),Z5252,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2661,(R (R (R Z7746 u28 28) u52 52) u92 92),Z2661,Z2661⟩,Z3854⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5397,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u102 Z1744 102),(R Z6276 u104 104),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z2954 121),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z907,(R Z5512 u93 93),Z907,Z907⟩,⟨(R u7 Z1987 7),Z6580,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3341,(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1196,(R (R Z5706 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u79 Z2440 79),(R (R Z7238 u28 28) u92 92),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3633⟩,⟨⟨(R Z519 u15 15),Z5298,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1555,(R Z6012 u104 104),Z1555,Z1555⟩,⟨(R u84 Z2710 84),(R Z7817 u52 52),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z4099⟩,⟨⟨(R Z780 u15 15),(R Z5425 u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1779,Z6352,Z1779,Z1779⟩,(R u57 Z3033 57),Z4769⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5562 u93 93) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u57 Z2095 57),(R Z6680 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388,(R (R (R Z4900 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z5194 u93 93),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u57 Z1244 57),(R (R Z5816 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2535 121),(R (R Z7401 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨(R u108 Z581 108),Z5324,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1640,(R Z6116 u74 74),Z1640,Z1640⟩,Z2826,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u1 Z825 1),Z5449,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,Z6424,Z1831,Z1831⟩,(R (R Z3119 u92 92) u122 122),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z2212 u44 44),Z6795,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3446,(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5218 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5846 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2607 u122 122),(R (R Z7590 u28 28) u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3789⟩,⟨⟨Z654,Z5347,Z654,Z654⟩,⟨(R u65 Z1694 65),Z6208,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4453 u117 117)⟩,⟨⟨Z882,Z5488,Z882,Z882⟩,⟨(R Z1893 u38 38),(R (R Z6496 u28 28) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3317,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z1082,Z5629,Z1082,Z1082⟩,⟨(R u108 Z2275 108),(R (R Z6876 u52 52) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3528,Z4960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23948 ok23948)
