import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s20218 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 7896161321232462676012) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 6272568599774962565128) (lf 4228243499) (lf 4228243499)) (lf 135804250415255) (lf 3457393)) (node (node (lf 1302667) (lf 123157382692916) (lf 1302667) (lf 1302667)) (node (lf 1107989974220161190) (lf 7453160222693544607756) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123709890961617) (lf 100062403674119)) (node (node (lf 729097) (lf 100062672486454) (lf 729097) (lf 729097)) (node (lf 954875284410613892) (lf 7674737337554715590692) (lf 954875284410613892) (lf 954875284410613892)) (lf 13651122103079349665842) (lf 810733701947621404)) (node (node (lf 88859811084653856798556166) (lf 131955623329876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16040730831) (lf 3522845) (lf 7896026211044618059816))) (node (node (node (lf 7158066364012550996100) (lf 94564845912108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215841098488869093392) (lf 999873890375434248) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510288983) (lf 3219847)) (node (node (lf 14026940557) (lf 1080962874132447284) (lf 14026940557) (lf 14026940557)) (node (lf 12819259563) (lf 8781587009179482718228) (lf 12819259563) (lf 12819259563)) (lf 13208400238163494748198) (lf 1117009264881107028)) (node (node (lf 1302559) (lf 116561118265428) (lf 1302559) (lf 1302559)) (node (lf 5973352517) (lf 1044943977952362558) (lf 5973352517) (lf 5973352517)) (lf 958517) (lf 1008911880117026844)) (node (node (lf 2751766537) (lf 131955757547606) (lf 2751766537) (lf 2751766537)) (lf 132506252353741) (lf 3227961) (lf 7896125290236420390952))) (node (node (node (lf 1368199) (lf 9150404814656219037748) (lf 1368199) (lf 1368199)) (node (lf 8855234388183685070992) (lf 7969876220142187741192) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 123709622509781) (lf 918820090991050759)) (node (node (lf 5704687637) (lf 8265060179407863906358) (lf 5704687637) (lf 5704687637)) (node (lf 106115691372719) (lf 1044926383081701398) (lf 106115691372719) (lf 106115691372719)) (lf 1957999) (lf 136348502524004)) (node (node (lf 6509830173) (lf 16644571256) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921869) (lf 1044953874094030918) (lf 44535388921869) (lf 44535388921869)) (lf 16712130743) (lf 10469802012)) (node (node (lf 1400875) (lf 16643981412) (lf 1400875) (lf 1400875)) (lf 963886882651390098) (lf 3375445) (lf 92365822656552))) (node (node (node (lf 1155085) (lf 918833287144243252) (lf 1155085) (lf 1155085)) (node (lf 4094074917) (lf 5682263784414951669772) (lf 4094074917) (lf 4094074917)) (lf 1826911) (lf 918833285130780679)) (node (node (lf 118209782145171) (lf 963870382527004726) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161600707) (lf 1044949472826228758) (lf 14161600707) (lf 14161600707)) (lf 202317723467824) (lf 7822194192156302082076)) (node (node (lf 55528357437477) (lf 9150539935839179931724) (lf 55528357437477) (lf 55528357437477)) (lf 8707854109071898132620) (lf 210014640521278) (lf 94569274638376)) (node (node (lf 130304007577771) (lf 1103463281961631756) (lf 130304007577771) (lf 130304007577771)) (lf 1761367) (lf 3424613) (lf 8264961094718503436332)))) (node (node (node (node (lf 1204357) (lf 954857685848326188) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 7453160220494521352200) (lf 11879702699) (lf 11879702699)) (lf 135804653068439) (lf 3391859)) (node (node (lf 1695879) (lf 131953475846196) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 7674521155976508391444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709958062288) (lf 1116992772206690358)) (node (node (lf 10537361555) (lf 1080963973644075062) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151171) (lf 1044953871812329508) (lf 118211393151171) (lf 118211393151171)) (lf 2007219) (lf 7822239228152575868956)) (node (node (lf 6715398561535624495238) (lf 1008922871877861460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14966972615) (lf 3309863) (lf 819747498003709992))) (node (node (node (lf 11074084997) (lf 1080958476085968940) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849705) (lf 7674584199774221926408) (lf 132503030849705) (lf 132503030849705)) (lf 729175) (lf 3441021)) (node (node (lf 1204243) (lf 954868686333313078) (lf 1204243) (lf 1204243)) (node (lf 12752142490) (lf 765694402843901974) (lf 12752142490) (lf 12752142490)) (lf 16644907176) (lf 117656804704342)) (node (node (lf 6375612447) (lf 1117009268706312276) (lf 6375612447) (lf 6375612447)) (node (lf 1477229061658427460) (lf 8191246189211708604484) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 2023543) (lf 1080969474155085852)) (node (node (lf 128104447402149) (lf 117654590095446) (lf 128104447402149) (lf 128104447402149)) (lf 1080987069898670284) (lf 3547567) (lf 116559507521576))) (node (node (node (lf 79174032212100) (lf 12886376500) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421747) (lf 7674737322161552801800) (lf 3691421747) (lf 3691421747)) (lf 1117015867454570708) (lf 810740300963545128)) (node (node (lf 117110136283283) (lf 8855355989767643299894) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953567408) (lf 7674728322658879438870) (lf 12953567408) (lf 12953567408)) (lf 7449960551) (lf 1117024658043895920)) (node (node (lf 2886000675) (lf 1080987068757049440) (lf 2886000675) (lf 2886000675)) (node (lf 1495237412451287052) (lf 8781650092559614853200) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1693419988264583256) (lf 136349911810076)) (node (node (lf 11745468587) (lf 16643981418) (lf 11745468587) (lf 11745468587)) (lf 12544308434414017740820) (lf 3490133) (lf 6715425585324827770924))) (node (node (node (lf 6346382602072256233604) (lf 116560312827956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134152566751396) (lf 6272559594774731063308) (lf 134152566751396) (lf 134152566751396)) (lf 123710025162959) (lf 98962757812231)) (node (node (lf 963870386419851398) (lf 9150548930943806783542) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8338874188302428700867) (lf 1044953871141240858) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507057856689) (lf 774704904525938716)) (node (node (lf 99517413499043) (lf 13691076684) (lf 99517413499043) (lf 99517413499043)) (lf 5436465227) (lf 3416479) (lf 7527082322370501181480)) (node (node (lf 130304007577741) (lf 7674476113383164837896) (lf 130304007577741) (lf 130304007577741)) (lf 103367511432038939215151174) (lf 3359079) (lf 9150404810258172526636)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 1044917586049024008) (lf 11745452199) (lf 11745452199)) (lf 9076770979996205891734) (lf 3252619)) (node (node (lf 7600842271574581133446) (lf 1008905279691817012) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 450601) (lf 7305793440084505690132) (lf 450601) (lf 450601)) (lf 7181492323) (lf 1572875)) (node (node (lf 10478020867438799912972) (lf 9150666024534118629430) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117661570228358) (lf 7305793449980110340134) (lf 117661570228358) (lf 117661570228358)) (lf 1859795) (lf 819740900933943324)) (node (node (lf 1384489) (lf 1080980466318475348) (lf 1384489) (lf 1384489)) (lf 62128917192783) (lf 3178801) (lf 963875884648546344))) (node (node (node (lf 13221601413) (lf 7527091336166825705524) (lf 13221601413) (lf 13221601413)) (node (lf 106114751766673) (lf 7305658325498614562824) (lf 106114751766673) (lf 106114751766673)) (lf 6510288981) (lf 3359103)) (node (node (lf 14161191059) (lf 105565330898998) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 909809593067241494) (lf 4094074925) (lf 4094074925)) (lf 1630363545429098570) (lf 15033491552)) (node (node (lf 10671579287) (lf 117660629942358) (lf 10671579287) (lf 10671579287)) (node (lf 12175202411205714526218) (lf 1044949475913236548) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8121147447) (lf 8855355975473992138780)) (node (node (lf 128104984289445) (lf 15033204832) (lf 128104984289445) (lf 128104984289445)) (lf 1080987069898653840) (lf 3408201) (lf 8265105207707556298792))) (node (node (node (lf 92368641532036) (lf 105565196730420) (lf 92368641532036) (lf 92368641532036)) (node (lf 12148170915) (lf 7674755336560062316552) (lf 12148170915) (lf 12148170915)) (lf 136354476007636) (lf 954855489039663144)) (node (node (lf 117110136283269) (lf 8265096208204882935862) (lf 117110136283269) (lf 117110136283269)) (node (lf 4765294659) (lf 7674737329858134196246) (lf 4765294659) (lf 4765294659)) (lf 131957436039342) (lf 864783497901178908)) (node (node (lf 15235063971) (lf 136352327729252) (lf 15235063971) (lf 15235063971)) (lf 121509793849485) (lf 1121531563521933528) (lf 8855446047466539712540)) (node (node (lf 33538393350187) (lf 1117015860944126048) (lf 33538393350187) (lf 33538393350187)) (lf 121510599237829) (lf 3490135) (lf 7896017206044386557996))) (node (node (node (lf 385035) (lf 8855392017465150701620) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 7305577262904345001996) (lf 1499191) (lf 1499191)) (lf 123160269275294) (lf 105565330522123)) (node (node (lf 270359) (lf 12214681654) (lf 270359) (lf 270359)) (node (lf 6778691653) (lf 936857579513495584) (lf 6778691653) (lf 6778691653)) (lf 1085498367919390896) (lf 864790094971043868)) (node (node (lf 810742502202319010) (lf 8265105231896812109908) (lf 810742502202319010) (lf 810742502202319010)) (lf 5302214727) (lf 3211535) (lf 8264952085320225423400)) (node (node (lf 1062944631225090188) (lf 7231790284410349322248) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 122610110882003) (lf 3359083) (lf 1008911881190768684)))) (node (node (node (node (lf 1597579) (lf 131952938975276) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 882780298318970888) (lf 16040452263) (lf 16040452263)) (lf 53332287348821) (lf 3449251)) (node (node (lf 5436088337) (lf 98963160858676) (lf 5436088337) (lf 5436088337)) (node (lf 8120606761) (lf 8781532965983954173972) (lf 8120606761) (lf 8120606761)) (lf 1603345245796859940) (lf 1008922873824018516)) (node (node (lf 120956816408724) (lf 1117004870659801164) (lf 120956816408724) (lf 120956816408724)) (node (lf 4765294601) (lf 8191291208715307974694) (lf 4765294601) (lf 4765294601)) (lf 2007157) (lf 918839887569453084)) (node (node (lf 3288670247) (lf 9150666041026793046100) (lf 3288670247) (lf 3288670247)) (lf 7584096337) (lf 3391797) (lf 105564391391272))) (node (node (node (lf 319495) (lf 8264961099116549947444) (lf 319495) (lf 319495)) (node (lf 132504104607913) (lf 1044931879700398088) (lf 132504104607913) (lf 132504104607913)) (lf 8120967257) (lf 3473791)) (node (node (lf 7748434236364146507923) (lf 1116998272918945846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1432179319744348190) (lf 127553415413782) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 16175177933) (lf 123154362843232)) (node (node (lf 14966579351) (lf 1572964) (lf 14966579351) (lf 14966579351)) (node (lf 113263389532298) (lf 7969930297422576746566) (lf 113263389532298) (lf 113263389532298)) (lf 7986798679) (lf 117658213859356)) (node (node (lf 1044931881915957412) (lf 136354475212896) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14295916739) (lf 3195211) (lf 11275157544))) (node (node (node (lf 1155211) (lf 7896125296833490157620) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 8191327221019652587528) (lf 1466531) (lf 1466531)) (lf 14832804045) (lf 1116985075625295912)) (node (node (lf 954862087049461892) (lf 8855392018564662329398) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13624713411) (lf 8781541974282720559126) (lf 13624713411) (lf 13624713411)) (lf 62129856716849) (lf 756690506016423964)) (node (node (lf 12013887651) (lf 131954281152618) (lf 12013887651) (lf 12013887651)) (lf 130305886822541) (lf 16376496348) (lf 1116978477548781596)) (node (node (lf 11068316686594672508964) (lf 136347495776358) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 9003002018649834406084) (lf 3490145) (lf 864791195556429868))) (node (node (node (lf 1187975) (lf 963869283015376948) (lf 1187975) (lf 1187975)) (node (lf 4228309015) (lf 8191020978444014092300) (lf 4228309015) (lf 4228309015)) (lf 1585320401457315920) (lf 963870384875814966)) (node (node (lf 172041) (lf 1008906378935009334) (lf 172041) (lf 172041)) (node (lf 116561924366530) (lf 7231871364596804927524) (lf 116561924366530) (lf 116561924366530)) (lf 974899) (lf 98966515908636)) (node (node (lf 810742502202318980) (lf 9150548947436481200212) (lf 810742502202318980) (lf 810742502202318980)) (lf 7449862223) (lf 3195163) (lf 9150395800859894513704)) (node (node (lf 3288719399) (lf 8191020976244990836744) (lf 3288719399) (lf 3288719399)) (lf 135804653084887) (lf 3285391) (lf 1080969475228827692))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116559775957036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 7010438362724686807048) (lf 7449468971) (lf 7449468971)) (lf 122609976631495) (lf 3482023)) (node (node (lf 1695883) (lf 12080414772) (lf 1695883) (lf 1695883)) (node (lf 1107989974220161174) (lf 7674521151578461880332) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1013431976714764496) (lf 100064618659894)) (node (node (lf 1269787) (lf 1080963973644058678) (lf 1269787) (lf 1269787)) (node (lf 116561924366468) (lf 7969885242734605287460) (lf 116561924366468) (lf 116561924366468)) (lf 2023669) (lf 9150395794262824747036)) (node (node (lf 88859811120685952419553286) (lf 136353669906516) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 13893198023) (lf 3211559) (lf 100066832859176))) (node (node (node (lf 2483101701) (lf 1116987273641754668) (lf 2483101701) (lf 2483101701)) (node (lf 11216124826914795094032) (lf 127552475889672) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 66526963769431) (lf 3375485)) (node (node (lf 11879456905) (lf 1116991671688282164) (lf 11879456905) (lf 11879456905)) (node (lf 12819259547) (lf 8191327227616722354196) (lf 12819259547) (lf 12819259547)) (lf 136905372803241) (lf 14362402902)) (node (node (lf 2214846491) (lf 116561118281812) (lf 2214846491) (lf 2214846491)) (node (lf 5436383241) (lf 1044953873557159998) (lf 5436383241) (lf 5436383241)) (lf 2040053) (lf 105563586068508)) (node (node (lf 3288670217) (lf 136353804124246) (lf 3288670217) (lf 3288670217)) (lf 123709085556881) (lf 3277113) (lf 112161460944936))) (node (node (node (lf 1630343) (lf 918839889180065844) (lf 1630343) (lf 1630343)) (node (lf 8855301943827497320592) (lf 8191237149027105013768) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 136903762043093) (lf 918820090991050763)) (node (node (lf 46732801187861) (lf 918834386253217846) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691372703) (lf 1044939577221431318) (lf 106115691372703) (lf 106115691372703)) (lf 62129856929895) (lf 131950455947366)) (node (node (lf 6509830161) (lf 123158188032096) (lf 6509830161) (lf 6509830161)) (node (lf 42336231399437) (lf 8781623065464292442182) (lf 42336231399437) (lf 42336231399437)) (lf 16577650871) (lf 10469818396)) (node (node (lf 58827026571307) (lf 868454) (lf 58827026571307) (lf 58827026571307)) (lf 12544308436063486623812) (lf 3391829) (lf 1116985074618499112))) (node (node (node (lf 42334217805837) (lf 8855355988668131672116) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074901) (lf 666609712812425228) (lf 4094074901) (lf 4094074901)) (lf 6510338135) (lf 918833285130780683)) (node (node (lf 819742003734659206) (lf 963870382661222454) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235342531) (lf 8191327228716233981974) (lf 15235342531) (lf 15235342531)) (lf 132507192107185) (lf 7895981168451274506268)) (node (node (lf 55528894308389) (lf 117661435084876) (lf 55528894308389) (lf 55528894308389)) (lf 8707854107422429315212) (lf 210014103650366) (lf 774711501729923112)) (node (node (lf 130303739125925) (lf 5460866824533992112136) (lf 130303739125925) (lf 130303739125925)) (lf 52232775721031) (lf 3457381) (lf 819749696892747820)))) (node (node (node (node (lf 1335429) (lf 9150539918246993887276) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 7674521149379438624776) (lf 11879702695) (lf 11879702695)) (lf 9076798002144061571270) (lf 3424627)) (node (node (lf 1433759) (lf 136351522422836) (lf 1433759) (lf 1433759)) (node (lf 3691421737) (lf 8191029990041315360788) (lf 3691421737) (lf 3691421737)) (lf 123709823844560) (lf 1116992771199516683)) (node (node (lf 711654513434574986) (lf 1116992771199909942) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 963883583311200390) (lf 8191147093527231856678) (lf 963883583311200390) (lf 963883583311200390)) (lf 2023651) (lf 7896026204447548293148)) (node (node (lf 783718705347707014) (lf 8855446078252865290324) (lf 783718705347707014) (lf 783718705347707014)) (lf 16040714439) (lf 3522857) (lf 8855256902879259574312))) (node (node (node (lf 13221568645) (lf 1116987273641803820) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607919) (lf 7969732104954111623176) (lf 132504104607919) (lf 132504104607919)) (lf 8120901719) (lf 3473789)) (node (node (lf 10134659219) (lf 963875885588070454) (lf 10134659219) (lf 10134659219)) (node (lf 12752076954) (lf 855766396733489174) (lf 12752076954) (lf 12752076954)) (lf 136355549880488) (lf 1080981567373705302)) (node (node (lf 4228112411) (lf 14362869846) (lf 4228112411) (lf 4228112411)) (node (lf 1477229060987322376) (lf 1044943978355015748) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 991351) (lf 112160655638556)) (node (node (lf 128104984289447) (lf 1080981565830103126) (lf 128104984289447) (lf 128104984289447)) (lf 1008921229322190992) (lf 3211591) (lf 8265096200508301541416))) (node (node (node (lf 756683911430455428) (lf 1008911881727639604) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3557187619) (lf 7969885227341442498568) (lf 3557187619) (lf 3557187619)) (lf 123159866687700) (lf 819747500218302504)) (node (node (lf 99516339626117) (lf 9150503894947532996662) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581246) (lf 7969876227838769135638) (lf 1581246) (lf 1581246)) (lf 7449927727) (lf 6346436651858344083484)) (node (node (lf 11208532131) (lf 12885737572) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 1071984269562069086) (lf 114912724082885) (lf 114912724082885)) (lf 136905775456473) (lf 1008892085149630492)) (node (node (lf 783720904639398026) (lf 136355548954736) (lf 783720904639398026) (lf 783720904639398026)) (lf 12544308436063486509076) (lf 3359063) (lf 864790096044785708))) (node (node (node (lf 7526974222789667537028) (lf 8265096207105371308084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152566751380) (lf 6493920523659648335884) (lf 134152566751380) (lf 134152566751380)) (lf 123710025162911) (lf 98962757812235)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 891820483057057824) (lf 1613893) (lf 1613893)) (lf 132507057660081) (lf 774704904660156444)) (node (node (lf 99517413531813) (lf 136353133035596) (lf 99517413531813) (lf 99517413531813)) (lf 5436465223) (lf 3482023) (lf 7822230227550390878248)) (node (node (lf 130303739076749) (lf 5534689829625983565832) (lf 130303739076749) (lf 130303739076749)) (lf 103367511432038939215151126) (lf 3408231) (lf 954868685662224428)))) (node (node (node (node (lf 1597575) (lf 11543543852) (lf 1597575) (lf 1597575)) (node (lf 12819226795) (lf 8781325793804024987656) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061472918) (lf 3375481)) (node (node (lf 1187857) (lf 8855446060660679245876) (lf 1187857) (lf 1187857)) (node (lf 8120623145) (lf 7674728321559367811092) (lf 8120623145) (lf 8120623145)) (lf 1603345245797105732) (lf 954875280248963148)) (node (node (lf 86322065875085) (lf 963882483328925772) (lf 86322065875085) (lf 86322065875085)) (node (lf 963883583311200390) (lf 7674728331454972461094) (lf 963883583311200390) (lf 963883583311200390)) (lf 1859763) (lf 819740901202378780)) (node (node (lf 26940786663461) (lf 1117009263874310228) (lf 26940786663461) (lf 26940786663461)) (lf 6510223437) (lf 3211569) (lf 12886278184))) (node (node (node (lf 11074183301) (lf 7822239241346715402292) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607917) (lf 7674593206973476683784) (lf 132504104607917) (lf 132504104607917)) (lf 8120901717) (lf 3383707)) (node (node (lf 10403111059) (lf 105565330915382) (lf 10403111059) (lf 10403111059)) (node (lf 4094074909) (lf 936831191234117654) (lf 4094074909) (lf 4094074909)) (lf 1630363545429098538) (lf 835595)) (node (node (lf 12819095707) (lf 1080981571198910550) (lf 12819095707) (lf 12819095707)) (node (lf 12175328513094792527882) (lf 8781587035567761784900) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 974951) (lf 116558702215196)) (node (node (lf 128104447385737) (lf 15033221216) (lf 128104447385737) (lf 128104447385737)) (lf 1728595) (lf 3424585) (lf 963862686079828008))) (node (node (node (lf 221195) (lf 1080969475765698612) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 7969930263337716285448) (lf 12148170899) (lf 12148170899)) (lf 15101305045) (lf 963862688294420520)) (node (node (lf 810733704834072708) (lf 954863183272247350) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5033730115) (lf 7969885235038023893014) (lf 5033730115) (lf 5033730115)) (lf 131957436039342) (lf 7822176177757792567324)) (node (node (lf 11476983971) (lf 12885770342) (lf 11476983971) (lf 11476983971)) (lf 130306155323589) (lf 136905574121688) (lf 85769021325340)) (node (node (lf 33538124898341) (lf 7114375268) (lf 33538124898341) (lf 33538124898341)) (lf 121510599237781) (lf 3318163) (lf 98967589650476))) (node (node (node (lf 385031) (lf 9150539922645040398388) (lf 385031) (lf 385031)) (node (lf 4228309043) (lf 7453151215494289850380) (lf 4228309043) (lf 4228309043)) (lf 1008928926440472734) (lf 918834388602028086)) (node (node (lf 188425) (lf 131953610063926) (lf 188425) (lf 188425)) (node (lf 55531042086981) (lf 1071965570347876384) (lf 55531042086981) (lf 55531042086981)) (lf 1085498367650955440) (lf 7527082315773431414812)) (node (node (lf 774711505958748292) (lf 963886875201421396) (lf 774711505958748292) (lf 774711505958748292)) (lf 6375989323) (lf 3244303) (lf 810740298614734888)) (node (node (lf 1062946280693858444) (lf 7305577260705321746440) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 119311441748167) (lf 3391851) (lf 105564659810348)))) (node (node (node (node (lf 1335443) (lf 136350985551916) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 891787497707929608) (lf 16040583343) (lf 16040583343)) (lf 5973401685) (lf 3473785)) (node (node (lf 5436219409) (lf 1080962874132430900) (lf 5436219409) (lf 5436219409)) (node (lf 991285) (lf 7674737328758622568468) (lf 991285) (lf 991285)) (lf 61029808136231) (lf 116557293060180)) (node (node (lf 120956816408716) (lf 963886881375436884) (lf 120956816408716) (lf 120956816408716)) (node (lf 5973352519) (lf 1044953871946547238) (lf 5973352519) (lf 5973352519)) (lf 991349) (lf 954868684588482588)) (node (node (lf 26940786663433) (lf 123159664394326) (lf 26940786663433) (lf 26940786663433)) (lf 123709085573325) (lf 3424565) (lf 1080969474960392232))) (node (node (node (lf 581639) (lf 819754094939258932) (lf 581639) (lf 581639)) (node (lf 132503030800529) (lf 7305793433487435923464) (lf 132503030800529) (lf 132503030800529)) (lf 794713) (lf 3506559)) (node (node (lf 1220629) (lf 7822338321638029361206) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 1071939182068498454) (lf 12953575607) (lf 12953575607)) (lf 16175177901) (lf 9060532324)) (node (node (lf 14966841503) (lf 1572966) (lf 14966841503) (lf 14966841503)) (node (lf 112163810721930) (lf 8191291226307494019142) (lf 112163810721930) (lf 112163810721930)) (lf 7986798647) (lf 8265105201110486532124)) (node (node (lf 1044928033423917192) (lf 835684) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14295916691) (lf 3244363) (lf 136350717116456))) (node (node (node (lf 1269899) (lf 112162266251316) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 1044953869933281288) (lf 1466515) (lf 1466515)) (lf 14832803997) (lf 819749699241558060)) (node (node (lf 7822230220957683957892) (lf 9150539923744552026166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161584323) (lf 7674755344256643710998) (lf 14161584323) (lf 14161584323)) (lf 202317723713616) (lf 9150341751067296202780)) (node (node (lf 15235113123) (lf 136352327729258) (lf 15235113123) (lf 15235113123)) (lf 8707854109071898132676) (lf 7449862207) (lf 6715389554328785485864)) (node (node (lf 11068316684945203691532) (lf 1117024657037197414) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9003002018649834406036) (lf 3514795) (lf 7822239236948668891180))) (node (node (node (lf 1302673) (lf 963869283149594676) (lf 1302673) (lf 1302673)) (node (lf 3691307031) (lf 1044916486805815308) (lf 3691307031) (lf 3691307031)) (lf 1585320401457315872) (lf 963870381587218443)) (node (node (lf 729109) (lf 1008906379203444790) (lf 729109) (lf 729109)) (node (lf 954875284410613892) (lf 1044926384021225508) (lf 954875284410613892) (lf 954875284410613892)) (lf 811091) (lf 8264952078723155656732)) (node (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (lf 14027448523) (lf 3244315) (lf 864791195287994408)) (node (node (lf 4228259887) (lf 1044916486537379848) (lf 4228259887) (lf 4228259887)) (lf 122610110881943) (lf 3375473) (lf 1116998272247857196))))) (node (node (node (node (node (lf 1106053) (lf 8265096202707324796972) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 7231799291609604079624) (lf 4228243495) (lf 4228243495)) (lf 118211661586583) (lf 3506545)) (node (node (lf 1302663) (lf 12080431156) (lf 1302663) (lf 1302663)) (node (lf 1107986125593821334) (lf 675621310113693716) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709958095064) (lf 1080963975187660854)) (node (node (lf 1270031589404983306) (lf 1116992771199893558) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 6912925767) (lf 8191264186018032074788) (lf 6912925767) (lf 6912925767)) (lf 2007267) (lf 864791194482688028)) (node (node (lf 88859811120685952352403462) (lf 1008922871475208276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14966972619) (lf 3227943) (lf 8264961092519480180776))) (node (node (node (lf 9463472261) (lf 94565114363948) (lf 9463472261) (lf 9463472261)) (node (lf 132503030849709) (lf 1071931485487104008) (lf 132503030849709) (lf 132503030849709)) (lf 6510288983) (lf 3391869)) (node (node (lf 14026940553) (lf 1116991671688314932) (lf 14026940553) (lf 14026940553)) (node (lf 12819194011) (lf 1071984264596013076) (lf 12819194011) (lf 12819194011)) (lf 16644964585) (lf 1008923973335646294)) (node (node (lf 2214846487) (lf 116561118314580) (lf 2214846487) (lf 2214846487)) (node (lf 5973254153) (lf 7674737355146901635140) (lf 5973254153) (lf 5973254153)) (lf 2007253) (lf 105563586084892)) (node (node (lf 10920688686960707141640) (lf 1008923971389489238) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 132505178579089) (lf 3244351) (lf 918826689671823400))) (node (node (node (lf 335881) (lf 954868686199095348) (lf 335881) (lf 335881)) (node (lf 8855301943827497287824) (lf 1044942874816839688) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 136904298930391) (lf 954848891969896476)) (node (node (lf 99516339626131) (lf 918834386387435574) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292335) (lf 7305793441184017317910) (lf 12819292335) (lf 12819292335)) (lf 7584211051) (lf 136348502524006)) (node (node (lf 2617548835) (lf 123158188048480) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 1044957172628963398) (lf 44535388872717) (lf 44535388872717)) (lf 2039929) (lf 10469851164)) (node (node (lf 10994466657705893576714) (lf 16643981414) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 12544308436063486623764) (lf 3424597) (lf 92366091108392))) (node (node (node (lf 112711552868493) (lf 9150503893848021368884) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025196665124454420) (lf 6051198665889813790732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6510338127) (lf 954862086109429812)) (node (node (lf 963857191810515078) (lf 963870382929657910) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161633475) (lf 1044953870872805398) (lf 14161633475) (lf 14161633475)) (lf 132507192074449) (lf 94568469331996)) (node (node (lf 55528894341157) (lf 123158993305676) (lf 55528894341157) (lf 55528894341157)) (lf 8707854109071898083468) (lf 3227907) (lf 6715425583125804515368)) (node (node (lf 97318390243469) (lf 7231754255613330292744) (lf 97318390243469) (lf 97318390243469)) (lf 48934106488855) (lf 3506533) (lf 819749697026965548)))) (node (node (node (node (lf 1597573) (lf 117659287601196) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 7969669054559328321544) (lf 12819243183) (lf 12819243183)) (lf 8191327264458147414166) (lf 3473779)) (node (node (lf 1695903) (lf 1008905279289163828) (lf 1695903) (lf 1695903)) (node (lf 450613) (lf 999880487445200916) (lf 450613) (lf 450613)) (lf 6913040483) (lf 1572871)) (node (node (lf 1286173) (lf 1080963973644107830) (lf 1286173) (lf 1286173)) (node (lf 113263053914246) (lf 1044931881713664038) (lf 113263053914246) (lf 113263053914246)) (lf 2023635) (lf 8264961085922410414108)) (node (node (lf 819750800968704134) (lf 9150593983432754987092) (lf 819750800968704134) (lf 819750800968704134)) (lf 16040845519) (lf 3195179) (lf 9150404808059149271080))) (node (node (node (lf 10000375941) (lf 9150666019036560490540) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766697) (lf 1044925282630533128) (lf 106114751766697) (lf 106114751766697)) (lf 6510288981) (lf 3506557)) (node (node (lf 10403094675) (lf 12886392886) (lf 10403094675) (lf 10403094675)) (node (lf 11946770586) (lf 882787994900365334) (lf 11946770586) (lf 11946770586)) (lf 136355549880488) (lf 1117010364392734806)) (node (node (lf 6375596059) (lf 117660629893206) (lf 6375596059) (lf 6375596059)) (node (lf 1477229061658411016) (lf 7969930296323065118788) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 8121147495) (lf 918820092602056732)) (node (node (lf 128104447402121) (lf 117654858547286) (lf 128104447402121) (lf 128104447402121)) (lf 1080978823360118928) (lf 3227975) (lf 954855486690852904))) (node (node (node (lf 92368171745412) (lf 105565196681268) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282405043) (lf 8191246156226359771144) (lf 12282405043) (lf 12282405043)) (lf 136354006221012) (lf 105564391661608)) (node (node (lf 117108525670533) (lf 7896161326730020814902) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953567408) (lf 1044942875756363798) (lf 12953567408) (lf 12953567408)) (lf 16108085454) (lf 6641584557038233780252)) (node (node (lf 11476967587) (lf 12885770340) (lf 11476967587) (lf 11476967587)) (lf 121510062301387) (lf 136905708437736) (lf 1008892085283848220)) (node (node (lf 1417261) (lf 1080987063388242016) (lf 1417261) (lf 1417261)) (lf 119311307530437) (lf 3408215) (lf 7527082324569524437036))) (node (node (node (lf 7527046280383705464964) (lf 954862083760619572) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098977826827436180) (lf 7010429357724455305228) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 123160269340878) (lf 1116991672695062580)) (node (node (lf 2214780949) (lf 12214632502) (lf 2214780949) (lf 2214780949)) (node (lf 5704884293) (lf 936856480001851424) (lf 5704884293) (lf 5704884293)) (lf 132506789224625) (lf 774704904928591900)) (node (node (lf 99517145063557) (lf 1117004865827799116) (lf 99517145063557) (lf 99517145063557)) (lf 6376005711) (lf 3383707) (lf 7896017203845363302440)) (node (node (lf 1062946280693907620) (lf 666607513789169672) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 103367511405016791359471638) (lf 3424615) (lf 963875884916981804)))) (node (node (node (node (lf 1204363) (lf 11543560236) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 747672307484590088) (lf 16040452267) (lf 16040452267)) (lf 9076798001593970114710) (lf 3408249)) (node (node (lf 3288473613) (lf 9150593965840568942644) (lf 3288473613) (lf 3288473613)) (node (lf 991287) (lf 7969876226739257507860) (lf 991287) (lf 991287)) (lf 1603345245797105700) (lf 112159246549068)) (node (node (lf 121506572230805) (lf 13691781196) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436399685) (lf 7674737338654227218470) (lf 5436399685) (lf 5436399685)) (lf 1728691) (lf 8855256896282189807644)) (node (node (lf 2751782949) (lf 1117009263874326612) (lf 2751782949) (lf 2751782949)) (lf 7583965261) (lf 3244337) (lf 1008911880922333224))) (node (node (node (lf 13221666949) (lf 7896026217641687826484) (lf 13221666949) (lf 13221666949)) (node (lf 132503030833297) (lf 8191102041038283653128) (lf 132503030833297) (lf 132503030833297)) (lf 729173) (lf 3408255)) (node (node (lf 12013723795) (lf 105565330948150) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 972859988789952534) (lf 4094009373) (lf 4094009373)) (lf 1630363545428901930) (lf 16644104312)) (node (node (lf 14966579355) (lf 1117010368217940054) (lf 14966579355) (lf 14966579355)) (node (lf 113813212455107) (lf 1044953873959813188) (lf 113813212455107) (lf 113813212455107)) (lf 974935) (lf 954848889621086236)) (node (node (lf 128104984289417) (lf 15033253984) (lf 128104984289417) (lf 128104984289417)) (lf 5839167571) (lf 3457353) (lf 9150548923247225389096))) (node (node (node (lf 352267) (lf 1116998272784728116) (lf 352267) (lf 352267)) (node (lf 1499315) (lf 8191291192222633558024) (lf 1499315) (lf 1499315)) (lf 15101305037) (lf 92368037249064)) (node (node (lf 954848892909928580) (lf 954863183406465078) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 8191246163922941165590) (lf 5033746499) (lf 5033746499)) (lf 16040706222) (lf 92369446043676)) (node (node (lf 12013854883) (lf 131954281152614) (lf 12013854883) (lf 12013854883)) (lf 121510062301325) (lf 25502318652) (lf 1080949679992897564)) (node (node (lf 24741897609229) (lf 136347495743588) (lf 24741897609229) (lf 24741897609229)) (lf 119311307415701) (lf 3408225) (lf 810742497637990444))) (node (node (node (lf 81605370723245044590002182) (lf 117659824472116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405351) (lf 7674512144379207122956) (lf 3691405351) (lf 3691405351)) (lf 122609909481630) (lf 954863185621057590)) (node (node (lf 729111) (lf 136351656640566) (lf 729111) (lf 729111)) (node (lf 117111747289283) (lf 127557845057568) (lf 117111747289283) (lf 117111747289283)) (lf 1085497268139327664) (lf 7822230220953321111580)) (node (node (lf 810740302977712260) (lf 963886875335639124) (lf 810740302977712260) (lf 810740302977712260)) (lf 6375989319) (lf 3260687) (lf 810740298748952616)) (node (node (lf 1433647) (lf 7674512142180183867400) (lf 1433647) (lf 1433647)) (lf 119311441748119) (lf 3441003) (lf 105564659826732)))) (node (node (node (node (lf 1597587) (lf 1008900881376870444) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 936823494652723208) (lf 1450033) (lf 1450033)) (lf 66526426882133) (lf 3506553)) (node (node (lf 9731940489) (lf 1116991671688265780) (lf 9731940489) (lf 9731940489)) (node (lf 991273) (lf 7969885233938512265236) (lf 991273) (lf 991273)) (lf 13208400242012121219142) (lf 116557293076564)) (node (node (lf 990878240020267148) (lf 14228652116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436399625) (lf 1044957170481479718) (lf 5436399625) (lf 5436399625)) (lf 958565) (lf 963875883843239964)) (node (node (lf 2751782921) (lf 14362116182) (lf 2751782921) (lf 2751782921)) (lf 132505178595533) (lf 3473717) (lf 1116998271979421736))) (node (node (node (lf 1122439) (lf 819754095073476660) (lf 1122439) (lf 1122439)) (node (lf 132504104607889) (lf 7453367386077380771848) (lf 132504104607889) (lf 132504104607889)) (lf 8120967257) (lf 810733703893778460)) (node (node (lf 3557007381) (lf 7896125297933001785398) (lf 3557007381) (lf 3557007381)) (node (lf 12953575599) (lf 7231871356900223533078) (lf 12953575599) (lf 12953575599)) (lf 15906480301) (lf 9060565092)) (node (node (lf 6509830175) (lf 1572970) (lf 6509830175) (lf 6509830175)) (node (lf 113263322349706) (lf 1044949476047454278) (lf 113263322349706) (lf 113263322349706)) (lf 7986667575) (lf 963856089278496796)) (node (node (lf 1044931881915957384) (lf 868452) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14430134467) (lf 3391821) (lf 1008898682353614888))) (node (node (node (lf 1400971) (lf 918833286741590068) (lf 1400971) (lf 1400971)) (node (lf 1482805) (lf 1044957168468213768) (lf 1482805) (lf 1482805)) (lf 14832738461) (lf 1116987274648551468)) (node (node (lf 954862087519248516) (lf 117659958689846) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 15235326147) (lf 7969930271034297679894) (lf 15235326147) (lf 15235326147)) (lf 202317723713584) (lf 6641602571436743295004)) (node (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (lf 8117504253868195217548) (lf 210014640652382) (lf 864785697729773608)) (node (node (lf 97318390292645) (lf 1117024657037197418) (lf 97318390292645) (lf 97318390292645)) (lf 9002984002601856041108) (lf 3375461) (lf 7896026213243641315372))) (node (node (node (lf 1433745) (lf 8855401024664405458996) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 8781316788803793485836) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401054597152) (lf 1008906381149601846)) (node (node (lf 270345) (lf 8855446061760190873654) (lf 270345) (lf 270345)) (node (lf 112163408068740) (lf 7305793448880598712356) (lf 112163408068740) (lf 112163408068740)) (lf 811059) (lf 810733701544968220)) (node (node (lf 56628540153895) (lf 14227914836) (lf 56628540153895) (lf 56628540153895)) (lf 14027448519) (lf 3277083) (lf 7527091329569755938856)) (node (node (lf 7449485359) (lf 675614713043927048) (lf 7449485359) (lf 7449485359)) (lf 135804250415303) (lf 3408241) (lf 112161729380396))))) (node (node (node (node (node (lf 1138821) (lf 954857685714108460) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 7305586267904576503816) (lf 7449468967) (lf 7449468967)) (lf 122609976533143) (lf 3359091)) (node (node (lf 1433735) (lf 12080463924) (lf 1433735) (lf 1433735)) (node (lf 1107989974220062870) (lf 7305586274501646270484) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123709958095056) (lf 1116992771199516679)) (node (node (lf 10671595675) (lf 100062672502838) (lf 10671595675) (lf 10671595675)) (node (lf 98531217821735768159698950) (lf 7969930278730879074340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007251) (lf 7527091322972686172188)) (node (node (lf 96218610196643) (lf 1008922871609426004) (lf 96218610196643) (lf 96218610196643)) (lf 16040714443) (lf 3260711) (lf 819747497869492264))) (node (node (node (lf 10000343173) (lf 1080958476085936172) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783081) (lf 7305649318299359805448) (lf 106114751783081) (lf 106114751783081)) (lf 8120901719) (lf 3416479)) (node (node (lf 14027202705) (lf 918839889314283574) (lf 14027202705) (lf 14027202705)) (node (lf 12752142506) (lf 747680004065984534) (lf 12752142506) (lf 12752142506)) (lf 16108036264) (lf 117656804687958)) (node (node (lf 4228128799) (lf 1080980471687282772) (lf 4228128799) (lf 4228128799)) (node (lf 5973352457) (lf 7969885260326791331908) (lf 5973352457) (lf 5973352457)) (lf 2007221) (lf 105563586117660)) (node (node (lf 97318121824421) (lf 9150593984532266614870) (lf 97318121824421) (lf 97318121824421)) (lf 132506252353681) (lf 3309887) (lf 9150503887250951602216))) (node (node (node (lf 756683911430455428) (lf 963875885453852724) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 8781532959386884407304) (lf 1466419) (lf 1466419)) (lf 136904298930389) (lf 1116978478555529244)) (node (node (lf 117108525670547) (lf 918834386655871030) (lf 117108525670547) (lf 117108525670547)) (node (lf 864796144030826654) (lf 7453367393773962166294) (lf 864796144030826654) (lf 864796144030826654)) (lf 7584211047) (lf 136348502524010)) (node (node (lf 2885984291) (lf 123158188081248) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104516) (lf 1044953874765119568) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121147481) (lf 131951865233436)) (node (node (lf 10994736874783047434250) (lf 16107044970) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 102762974708232082422267924) (lf 3473749) (lf 9150666016837537234984))) (node (node (node (lf 112711552966797) (lf 7896161325630509187124) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 6124985642184786214924) (lf 99517816152213) (lf 99517816152213)) (lf 6510338079) (lf 963869285364187188)) (node (node (lf 963870385950048390) (lf 8855401025763917086774) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235375299) (lf 1071984264730230806) (lf 15235375299) (lf 15235375299)) (lf 132507057856721) (lf 8264916049926136627228)) (node (node (lf 99517145063587) (lf 13691027532) (lf 99517145063587) (lf 99517145063587)) (lf 1695823) (lf 3318163) (lf 864790095776350248)) (node (node (lf 130304007577765) (lf 7453115184498247565320) (lf 130304007577765) (lf 130304007577765)) (lf 52232641470535) (lf 3539301) (lf 8855256905078282829868)))) (node (node (node (node (lf 1204359) (lf 8265105209906579554348) (lf 1204359) (lf 1204359)) (node (lf 16040468655) (lf 8191029983444245594120) (lf 16040468655) (lf 16040468655)) (lf 9076798002144061571222) (lf 3506547)) (node (node (lf 1695919) (lf 1008905279423381556) (lf 1695919) (lf 1695919)) (node (lf 8120623157) (lf 7231979442191768993812) (lf 8120623157) (lf 8120623157)) (lf 7181475939) (lf 1572999)) (node (node (lf 10478020865789331144716) (lf 1116992771199942710) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117661100425350) (lf 1044939578295173158) (lf 117661100425350) (lf 117661100425350)) (lf 2023603) (lf 819740900799725596)) (node (node (lf 819750800901554310) (lf 116555078467668) (lf 819750800901554310) (lf 819750800901554310)) (lf 1712209) (lf 3522861) (lf 954868685393788968))) (node (node (node (lf 11074117765) (lf 864791196093300788) (lf 11074117765) (lf 11074117765)) (node (lf 132503030833321) (lf 7231871349203642138632) (lf 132503030833321) (lf 132503030833321)) (lf 66526963769429) (lf 3539325)) (node (node (lf 12013707411) (lf 1008911881861857334) (lf 12013707411) (lf 12013707411)) (node (lf 104465551409306) (lf 891795194289324054) (lf 104465551409306) (lf 104465551409306)) (lf 61030076604459) (lf 1117010364661170262)) (node (node (lf 6375858207) (lf 117660629909590) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 8191291225207982391364) (lf 1663051) (lf 1663051)) (lf 8121147479) (lf 918820093004709916)) (node (node (lf 97318121808009) (lf 1080981565830152278) (lf 97318121808009) (lf 97318121808009)) (lf 1080987069898670224) (lf 3293511) (lf 117659019165736))) (node (node (node (lf 92368641532038) (lf 105565196697652) (lf 92368641532038) (lf 92368641532038)) (node (lf 1482931) (lf 1044943974328483848) (lf 1482931) (lf 1482931)) (lf 136354476007638) (lf 918826692020633640)) (node (node (lf 117110136348821) (lf 116560447045686) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581232) (lf 8781532967083465801750) (lf 1581232) (lf 1581232)) (lf 16108085422) (lf 6715371533333206204444)) (node (node (lf 12013838499) (lf 131954281152612) (lf 12013838499) (lf 12013838499)) (lf 130306155323595) (lf 136905708437720) (lf 1008892085552283676)) (node (node (lf 26941055131685) (lf 1117015860944076896) (lf 26941055131685) (lf 26941055131685)) (lf 119311307530389) (lf 3424599) (lf 7822230229749414133804))) (node (node (node (lf 139271) (lf 954862083894837300) (lf 139271) (lf 139271)) (node (lf 134152566636692) (lf 7231790286609372577804) (lf 134152566636692) (lf 134152566636692)) (lf 123160269340830) (lf 105565330522119)) (node (node (lf 188437) (lf 12214648886) (lf 188437) (lf 188437)) (node (lf 6778626117) (lf 1071964470836232224) (lf 6778626117) (lf 6778626117)) (lf 1085498367919587536) (lf 6715425576528734748700)) (node (node (lf 99517413499013) (lf 117661971955796) (lf 99517413499013) (lf 99517413499013)) (lf 7449747535) (lf 3162383) (lf 98967321215016)) (node (node (lf 1062946280693907596) (lf 6124985639985762959368) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 103367511432038939215052822) (lf 3457383) (lf 12886310956)))) (node (node (node (node (lf 1335435) (lf 11543593004) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 855758700152094728) (lf 12819226791) (lf 12819226791)) (lf 1777753) (lf 3424633)) (node (node (lf 3288604689) (lf 98962892423220) (lf 3288604689) (lf 3288604689)) (node (lf 434217) (lf 8191237155624174780436) (lf 434217) (lf 434217)) (lf 13134604253569890156580) (lf 1117004866834595916)) (node (node (lf 86321998758028) (lf 112163071803468) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973270597) (lf 8191246172719034187814) (lf 5973270597) (lf 5973270597)) (lf 1108019663920054450) (lf 9150404801462079504412)) (node (node (lf 22542605918217) (lf 1117009263874359380) (lf 22542605918217) (lf 22542605918217)) (lf 62128917192781) (lf 3260721) (lf 105564391374888))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (node (lf 106114751733905) (lf 1044926382142177288) (lf 106114751733905) (lf 106114751733905)) (lf 8120901717) (lf 3441023)) (node (node (lf 14161207443) (lf 1080969475899916342) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 999881586956828694) (lf 1564735) (lf 1564735)) (lf 1630361895557480490) (lf 123154362826848)) (node (node (lf 12819095703) (lf 15033958496) (lf 12819095703) (lf 12819095703)) (node (lf 927853687049044106) (lf 1071984267817238596) (lf 927853687049044106) (lf 927853687049044106)) (lf 974903) (lf 9150539909450900865052)) (node (node (lf 792726454291169416) (lf 131956428636256) (lf 792726454291169416) (lf 792726454291169416)) (lf 14430150867) (lf 3490121) (lf 11275108392))) (node (node (node (lf 614411) (lf 7822338320538517733428) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 1044949471886704648) (lf 12282388627) (lf 12282388627)) (lf 15101304989) (lf 92368037265448)) (node (node (lf 954862087519248530) (lf 954863183674900534) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 13356277955) (lf 1044943975268007958) (lf 13356277955) (lf 13356277955)) (lf 1974385) (lf 8264898035527627112476)) (node (node (lf 15235080355) (lf 136352327729254) (lf 15235080355) (lf 15235080355)) (lf 130306155323533) (lf 1941725) (lf 85769021341724)) (node (node (lf 33538393350181) (lf 1117024657037197412) (lf 33538393350181) (lf 33538393350181)) (lf 121510330671253) (lf 3440993) (lf 810742497772208172))) (node (node (node (lf 1187979) (lf 8265105214304626065460) (lf 1187979) (lf 1187979)) (node (lf 4228309031) (lf 7969660049559096819724) (lf 4228309031) (lf 4228309031)) (lf 53332689952801) (lf 963870381587218439)) (node (node (lf 270357) (lf 1008906378800791606) (lf 270357) (lf 270357)) (node (lf 117111747289221) (lf 130857453862944) (lf 117111747289221) (lf 117111747289221)) (lf 974947) (lf 7896017197248293535772)) (node (node (lf 810742502000967812) (lf 8855401042256591503444) (lf 810742502000967812) (lf 810742502000967812)) (lf 7449731143) (lf 3293455) (lf 8855247895680004816936)) (node (node (lf 3288719403) (lf 7969660047360073564168) (lf 3288719403) (lf 3288719403)) (lf 122610110881991) (lf 3457387) (lf 105564659859500)))) (node (node (node (node (lf 1597603) (lf 1008900881645305900) (lf 1597603) (lf 1597603)) (node (lf 62125695672361) (lf 972852292208558088) (lf 62125695672361) (lf 62125695672361)) (lf 5973401685) (lf 3187075)) (node (node (lf 11879456909) (lf 98963160875060) (lf 11879456909) (lf 11879456909)) (node (lf 1405189058061565992) (lf 1044943975133790228) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 13208400242012121219110) (lf 1080980467862077524)) (node (node (lf 120956816359564) (lf 1008922877649223764) (lf 120956816359564) (lf 120956816359564)) (node (lf 5973270537) (lf 1044953872214982698) (lf 5973270537) (lf 5973270537)) (lf 958549) (lf 12886179868)) (node (node (lf 3288670245) (lf 14362165334) (lf 3288670245) (lf 3288670245)) (lf 132506252353743) (lf 3522869) (lf 7822338313941447966760))) (node (node (node (lf 1237127) (lf 8855256909476329340980) (lf 1237127) (lf 1237127)) (node (lf 7084346957107568115856) (lf 7674728314962298044424) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 991321) (lf 819740903148535836)) (node (node (lf 5704491029) (lf 112162400469046) (lf 5704491029) (lf 5704491029)) (node (lf 12953575583) (lf 8191102048734865047574) (lf 12953575583) (lf 12953575583)) (lf 131957301805228) (lf 131950455947364)) (node (node (lf 2214830097) (lf 16107700336) (lf 2214830097) (lf 2214830097)) (node (lf 44535388921925) (lf 8191327255104513048646) (lf 44535388921925) (lf 44535388921925)) (lf 16712130775) (lf 123155772080156)) (node (node (lf 1044931881915941000) (lf 16107044964) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14430134419) (lf 3490125) (lf 9150593959243499175976))) (node (node (node (lf 1663115) (lf 918833286875807796) (lf 1663115) (lf 1663115)) (node (lf 3557187621) (lf 5534689831825006821388) (lf 3557187621) (lf 3557187621)) (lf 1008927826794610844) (lf 819754097288069172)) (node (node (lf 5838921751) (lf 8265105215404137693238) (lf 5838921751) (lf 5838921751)) (node (lf 13624729795) (lf 8191291199919214952470) (lf 13624729795) (lf 13624729795)) (lf 1657386792661942320) (lf 6715389547731715719196)) (node (node (lf 29140078370853) (lf 8265096220299510841420) (lf 29140078370853) (lf 29140078370853)) (lf 8707800064226900869260) (lf 210014640652350) (lf 7822194198753371848744)) (node (node (lf 97318390292621) (lf 675614718748180488) (lf 97318390292621) (lf 97318390292621)) (lf 9003002017000365523092) (lf 3391845) (lf 100067101294636))) (node (node (node (lf 1695889) (lf 9150548929844295155764) (lf 1695889) (lf 1695889)) (node (lf 855784546461073558) (lf 7231799293808627335180) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025179345) (lf 100064618643510)) (node (node (lf 729121) (lf 100062404050998) (lf 729121) (lf 729121)) (node (lf 116561454579844) (lf 8781532974780047196196) (lf 116561454579844) (lf 116561454579844)) (lf 679987) (lf 810733701679185948)) (node (node (lf 88858040197222780681601030) (lf 14227947604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14966989007) (lf 3490077) (lf 7822239234749645635624)) (node (node (lf 3154468903) (lf 6124994647185017716744) (lf 3154468903) (lf 3154468903)) (lf 119311441649815) (lf 3441009) (lf 918828888829296684))))))
set_option maxRecDepth 524288 in
private def p20218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c400f80cf06012f9e0d88be680a3028c0284c0d82e205cc128826a976b11645da4c0b88b61562604c2e305c2145a603c0a30c1530161be8b809807036422d811a98030e2c5c04bff849a09a25fec13901c52fee13b809c97f313ac2ac4bf783ce15625fac4ed075d2fb622c855897b70b1c12a82ac97930afc0484bc3841a04ec5f84b9d81aa03740578268971f0b6c17f4b83801201225aac38d0c3d168e1c483128b0f168c2c3463388b20f6a317c407062518b61be83aa89cf139c2ac42fb85ae0bea315cb7702e5189e29185588c3f086c2694619826e164a16ec2d705fd0b6e16e82db0a2d07ae0f585588c23176423c402980520122143cb63013909fe13f850f050d060e01c81828c17009c024460380762f6a2fcc3271705125e28e849682ff00e40bf410580a60412183c03b060d060601c81808663015c19842658a4209921e3c51f078d0f2e28f83ca8793147c1e443c58a3e0f120e3c055038d0cce02b83328787147c1e145ed96aa1ca224cc51d0931124e28e8492892b147424a45e18c32182a2edc6190bd9173e30c85ce8b6718642d945bd8c3217822d4c6270b79000e30880028b4318442d0456f8c3e15ba2cfc5a90b3d163e2d4858e8b1716a42c545818b5216022ecc5db0bb117262ed85c88b7f176c2df45b78bb616da2bfc5db0afd17de30185f68bdf180c2f745b58c0616d22f1c6030bc517c631985f08bd318cc2f445a38bf2168a2aac62f0aa9183e31685548c1b18ac2aa45018c1e14022b2c60d0a01000e2b28002813b00e45f64025813a00940234189808206225bfc45b1739153e29f854e96cf01745c74b5180862d9a036c05900d909b6293826c866f017c19b433b80be0cea0c7c041031d0636020818c839701740e543db8a4a0f6a071c03f01c503a601f80e881d700fc075404f807a013a035c05900d501a602c806881cf00fc07340e5807e03921eec52507b90f6629283d887bf14941ef426b8a4e09aa137c52704dd1536291854c8aa3148c2a8410b80b6042a187c043061d0c4602183108ba7149c5bf430b85be0c2a237c0a508dd169e0208b508b2700fc5e4458584ee16122c6c5930b190c36007801d06190c4e02183128b4b174c2d34585840a00e409582b91786161430885a497e7118c406404b8052012a5b4c14b02e515d60158b68830b00e40c240758aea01d25f8c0a706fe02425f7c1b509da129a028c02b036a01420c1c18300e92fb60ff8bc28c43029c5f545ab8b5616e631085b897d7017410480908673017c19c418584ee061211ac23501210cf602f833c97d3086c26a4bcd842a13522b7c56f00e9182631386090a01060e5e6818297cf13b41204be5807e04e41fd80e48ae315c403a4bbb80822eea0e2c055038900be02c809f03ca00ba0c4c20b03112f8e15b82ca9777082c5dd46178c32185a2bbc57700e917462e885db0c75170e31385c297c314d42318560975b009404e80488c6318cc3188bac97bf00a40264bdd804e01325c2c02917092f6e0a4849b03092d8e30885848c0f14042aa8b630c0d2f662b08bd78aaa2d8c318456d8bba15b4318856097ab2d5c2ee4b758a022dd42ee4b7996f21252314c6290aa900be017806897a718842c64bcd979a1612414c4c5105115ce2b980748b5b18442d64829904e1324414446f805211ba2c9c6210b252f4602f837b01212f3e0a5818b8082062a5e6c6110ae52f2e26487d68afb17e42be4047807a011a2bcc0750af218842b84bc98156038a5bac6330c0d162602f8b748acf159c2c44bc786f6121a5e2c4b10be718d40bcc6270be505c60b8800b02f12f0e0a4817e9783088403a85910c3e15ba5dfc1b1059d2ef602082171777052c0c4404d807a01325dcc041042e052c0c546018c7213742b5c56b0c012ede295855f16b32d642a4454f8a4a110c2a7415782aa055c28b4bb58a4a15625d9c239059d2ec60a0847a975f14b42a44bad8a5615825d5c5490a3615a430a45998c4e16625d3c527174d188e3118554847f128c11f4ba98c4a11e25d3c24d04d52e962a08b9a974711ec312c5d50ad315a4312855497432ddc0104b9f88f6147c1da85d70b8a0f125cec523076e110c06783da968710841828b429737148c2a7460b8c1614022e2c6190b892e662e085cb8c66172a5cbc2a9055609640e5459b8c32166a5cac23d045602425c9c2b70ac52e4629e842501be0faa5c7c21103952e362ae84db076318c431985fa87530ea403f83b09717147c20d83b507852e26004801d05f5053e0a7814d05592e1e15482ad080701740a68213039502e6203840301712e1601e81b300990e0e02f838305be0cf2134c52704d12e0e18d8a4e9703010c1864b7f849e09a25bec083011200825bdc51d09322de62aa85e10c3218a25bbc14f02a2145a185c04307060c2a5bac38506792dce22a836096e3142c288840e809300f40244b6f815603525b6c45506c92dae25e85588aa7148c2a941af86fe0eba025c03d014606bc025446f807a06cc0254413841e134a206c4130a1a1032236c46f011a11b25b4c03d014a01225b3c37d06152d9622e855896c718cc3114b618c2a177e31385de96bf141c5aec4bd16b711542ac4b598c262d5e319863096ab0ad43fc4b5387720eec0104b5182a608440c74b4f88420e4c5a645498a3615225a6c3050651) (ReplayFast.packedGroup 6 0x193418e832301f203cc54383d51589193620686510346010c020803f007a193451889ff01de27bc1ea8bf48c9b103432884430c9a068c32b83930732194c34c86850ce6128c25c8459186a33ba34cc0df0d31194e35584a30ca51a6620684430112021401f803d08e6283a32bc043007e00f433e86a501be281c18286b88ca3193401f803d0026001455e8cff05fe194433e86991a0a1ada328c013000a068c17f8657007e00f41cc8d070946192c3288d050ca9341e01f803d0d3e1a1435f8d0585e209ec5024b4987321a1232bc1910026001417f8657169200fc01e82f11a072814680c0f11431195e32b865099ff068c1918013000a0bfc0798043007e33a618e8ac4957b068c020803f19d20c8c0798a5d157933a6020803d008628c452e8bf5862a28ba52ec013000a0bfa326c1a3007a15343268ad5063a297256ac043007e00f452680f315a9296629f854c881b10340d18043007a33fc52c831d167d2c5e1da83c2881b068c67f8b9b007e010c2068541162e0c9c1f24b178cf20c6c58b4b198a8233b251aca350a7e2c62585c53f16152d2633f817d0d7528d658c8b0b14692c66214843b0d492c2e021803f076e104251ac43508761a6232bc69d02fa19d2329c6530cf205f4354464d8112021429f847287cb010c01f803d14b2283c1f28a4c834719340218041007e00f467f840d034629645078a35149a09ec1f28ba50cf1068e3268b9b0c9a33fc01f8043081a022403c85410aa6068c32b84a3075e2d2467486828caf194c3258657060a2c5a0d1c08900f201040ce81a316322fd45854cff81120214622847295bf03d44fe464d95be193267dca8519f603dc67ec0f113d533ee01f8a85007a27b64fe80ef13d92a1607e80f901e62a1256fc089010a11c2326c64d0a46022403c8adf07562fb467cc08900f20ebc25c83aa95bf00fc01e8ade8c9b112c29f854d19f2022403c8ab3075e13b425182cf0c9a067401f803d141e03c45104cf9808200fc01e8a3501e62afa5a5cb4509362d2a56fcadf01e629525a4c089010e01e40218041075e134c58c8b3b09362d22674c041007e33a258bc043008200fc56a827b162d33de2b086110c7533d62a0854c99e7001400884bd02ed33c65cc83c299df33bc14682910c9133be32582970cbd33b6020803f049a0a12675c67505e219fa559c03f007a2acc50580f114392ace07e80f3156533a658c827b15bd339e0da804e9823049c6084ce5828a0606103818099c7116c1ec4ce18056013266fcb7d170133761de82e70a2d19962938b6a8c8b18342fb84b08c7b199431e80c10c89199605f80bd0cc9336e1788cd9891e124a66bc457090d33561778492885b10b4669c2f1187d33462ab806d82360464016806c999f123424983470b7e1792666c4c5091e314e62984b0999703f4080847c999312f403381ee998f0b2410e84dc998b132424f4cc3894e1532660c5bd0bfd32fe2e085cb07d532f605f8ca89977058424c4cb989da0b3a541c48d0a3a181a53fccb915060cfc53f4cb986820d0c5644cb781be2adc07e8a0e996b09041674cb3888a3112658cb570abd32be17984928a030bcc2808cab8b920f0a1b0c45d06c116762f1859c994b016402e8233194930de02c805b195516062298441186d043e2aa8581021d32b624784949957115c08d4ca9876a107c1e24c0380b20054003805b1806045a653c60d0ad6136a652c4bb03dd328e30685e3092532860b08c6a993f2f5c2af4c9d80960b3a64dc3af06c132662ab811a992f020c03b83ae992b30cc3144c47988e0f0a649c1a716d11eb6105814b034e062a018c03100d91e7e3d682ef0f3d056e26485690c6a32320acc15902b6145a648c51702b60ab22d5c5d508f50cce1b882d5060e16ac1994c8f840a04bc2b941df813e077c0364c8d8a66157a586c38b062128e66468a39033a2c32646c199034628da318c6310c25304e22b8441076e304a645c48f092d2826504809100b60ab2644c2ed05e21a52643c4dd190b15ac30d4acb864e0c8c5654c8380660362504c05d042602422c6ca13095e28220e2c1f7044216340e240eb826202cc0754c8187ee31fe1c4831098fb12cc63dc2b703820a9a63cc1e918ef027c0364c75857609541534c6f98de0b3a639cb570ab931c61cb8b8c98df2f0c2454b9f88322e7a636cbe318c131ae246849498d30ed420c83c498cf12342638495093e31962f485dc98c30ed46304c638bb218ea630c41917c20f142e2863698bf114c2ac40dd88a60f6206bc0dd0012035a62ec4c50abd316e15b8be098b302b40854c578bee12d262ac213058d314e2498c518b7a17d2627cc47079531360ae8268860712f417cc2f9001a0c0a625c60d0ad61382624c0a100d9311e2e4860e988b14fc5cd4c438a561522620c24f055930fe2e185df092613ec1e14c3d849e09aa61dc543082930e630685f7096d30de1db83da986b149c2ac44b5898a12d2619c5c5078930c60b58bfe985f03341ef4c2d8be2188a615c38f08f908d611282349853140c2ac4c27819e09b2612c233059d308e11982cc984308cc2784c1f829a072a60ec05700aa305260dc0cf04dd306630b85f4982f08b41644c15891e12da609c0cf07b515962f7856496db0ce419e82d916d930460fd82b8981f115c08f4363897a0d8a180c03702e6)) (q (ReplayFast.packedGroup 6 0x107620e81c108ba189c19789c1096a272a61cc28d11e9273600989cc96bf08c461981c916be0a6c61c434b96be08cc1a58d3300260cf261cc45d0c4e1ad41a58940883b1174313841d186707041978c33110e220c44484b5896a30e42f885fa9873131466684db05d60e3c34c4c338382221c434845d0c4e0cbc61983a10d32120c17584171a36185462184b7113930ce22e8627065e354a5afc06708ba017c1c3833d00260b6434c83a50122041c08d49d1803a003406c49cd81120cf21a5c06708ba017c1198c211a660d2c1d28d39020e02424dfc4550c4d264622287498a7e102a3a3c28f11e11cf60ca849e8e6b1154399c3a1090d14662e485e4883b0a6c4e44231846234d41c1832f03821ccc22a8b5f0ab2146428189cd0e7a1d1c20e899105661cd425a848f0bea16f4684441d8a0614643a4841d0866356a20ec2b3018610744d5cc39186618a23a4c5191a5a0acc3a44747838226fc3a3441d882e107420589aa8e7b1cf414d89968e7b2d7c4e489d10ea61cf46a18c428e7b105c20e840b0e7927465af82b31a4e105c20e840b133d2736399888710d22d7c4458883199e105c20e840b10e91cce6aa852113a21ccc2908d57139a0acc39f4d579aae1d242178d5b999e1d026abc5210566030c6968c390c5210bc619c4fb186526fe1598d17137d27464bf85211aae27443a782b31ab310dc6934d578e8a148415989c9085e349a6aac88710d2354e6a9888d112a10dc6674d53911610bc66788828c2f185c6214d5199ba0cf2690c48d194508c669a832f0462348236ac3990c4908c6118838706f634d436a4d4f82f234f62fe84da985b0e6426d49a58a66131c2ae46d583820cbc4d28c2d1a9a1b52616cd3d10d11b562908d4f096a30b42fa82b30b7a1d0436a874302c631aa6a7c9bf0a42345c1598746934b148c2ac84551a9e221c4da897f01ae14843a28d51056618a42e28a591349354606187449a9f129c6a6c22d059d08c669a8231065e34860e0893d10923534690871a9a9b148468b8c2d137d2fae2918517055215041634231867a004c167823117d60afc1654d4b8a9a154c29f844a8e67264415987329a93118c4b74d4785ca0074291853f082a337412a80e29a8b131468c49a598d226925dbc0ab05092d0e2188bb710fe2d0c4514bb7976e132444243bf877e038461d4d4385e230fc30a4d41806e0bfa69ec883096f123c25b85f51a7716f466d4d35979a34ec69e81c1065e34d269fc4a30c4e0d3427a4d3d979a24f269dcbcd109134d669a8d3785661c7a69ac5211a2e24e25e6c1c900be08cc699833d00260b6469a8d371a720d345e684f09a7315641b28509074a2f241544d37846634cc02f806506a202442ac82bf0a120aa269ac2a5059934ce1ce8b8b870e13c2550c305093926be1788b8a934b1cf44d789a5135a030c2638399154134c620b8b9a9a5f13145db4d2d9a2e30b44eb49919a2e30b44c849ab9a2e30b44d54c61924a251c39380c318c224c2695c5f70c72157a694c51b0a3e21ca62bc4c71919273668b860d18ae2732693c5691a4b18546214d2398322eba628cc510929348615987290e460bc46664d1f85661c9a68ec6150a91346e2e18179078613ec25b471b908a0acc38d49f78a3a345a07ac0f513ed2d0e2648b429a3313244504d17891e30e2087c51f0566030c0874c2d985a12d2667cc43091e306425b49ef8a6627ba647c2ef199d2f9e01c8c8e94a3029430546c3871e294235fc6bf0d8504b609681048c07029c5f342038406180a595c3691655345609a810a8d33117434c4b0b88862c2a689c4911871344610e82cc9a1f09541404d0d818232a2685c21d059d342613084949a0f131426e4d058bfa137267fc01b001205d25ddc5150509069e0d38bba99f705140ca817e99cf0bcc64549f7950a283407789f693d7114c1ed40f5950a03d407d89ea94a30c7452846b9855a07745c345f989f2295c2fc8a5a89f31ae427c4c8989322fd666084dc96cf0514102817e96b305340b94b498a562d642ae4b41885e2eaa595c2d3067e0cc236ec15316cd1b66102827703051b2e36586d90dba058c37446d982be058437e46cb8d961b640b286cc8a0b115c34d44cf8296063a266c4cd011e133a0abc50b0a0a14440d581570416062a576c02b00912bae0518ce68303126c0c04abd88ba047a4f9c03f13e60c6418e8ac8952311641ef4a87862a2952312c62508f91206240855894a32cac1918b3c943b11442278a1988b20edc1ef49f99432287418a8a1a93e700fc01e8a0513e30c5450549ef898e12724f4c5150a1e1052361cb2b064a2d0235fc319063e2cd235cc31f063a2d1a35bca4f062e291234dc4bb0ab10d0e528834313d11a4e644869305de1a6a352caeb063a2bb227ccb3d064e2d021f4c4ff09f20fa234fc52b0ab91a6625e806706c919f60b284988ce7004c00282ff0086010401f869f0d7e1b0c35582f1060a2b1413d8b108caf2d2433e464d8a7a0ed465f83c6881b123424941a38346010c01f803d001e00143268b19081a036452e865301f2195c18a80ef140d195e01f803d01de2812329c0430ca60c741918a908ca7010c01e89f3062a27c2328c03f007a33ea206c40d03460224042844308e62b5401f803d063a0c545078a4301de0f544fc464d881a068c021803f0ca2) (ReplayFast.packedGroup 6 0x14ac5a041d5821e07bc547823303a907be19c837b070e308449e41d5927a043e0ea80db07060cbc087823105ce0a8439a8cd706720cec047808d0e66007c00e82e50472072c08589910d960ab42878b9b082e1d0424784950bca172439581ee8463148c1188b65096d16fe1a68626896f1be428f86e48463147c197833906760dec1c382d904620d2c24787b70ffa0bcc24985dd0bca17c42df885f068e0e4c40e410f83aa148c06d832f0ab2259c19c833b011e02341bd8387003a308438f8457021e070425b872292cf1174030471f865e0ce419d837b070e0b64610834b091e245417984930bba17942f885bf10be0d1c1c989448697259c4d8834b137508c644182310bba336a118c5f11ad507560ea82e701b608c44d5871e85cf0dec17349ab9a6a26aa372c6e50f6e1d024d5c32f19ae1cae39586e5137e1d0238fc1d50e6a075406d833906f6335c37c423183aa036c118871e922f123c0b184948e3f0ce41bd83871842250448b84170906115c38f4231874208c4030869900ce0b646a081f08e7f1324299855c8697132417683931665075606d832f06962fac66481d51382147c40d82b11531075619789ab065e345c408873f056207544b2845d0ab2140c6af828f11d5345e68b8d3f1a8f0ac46aa4d3f8dca11742ac85031abe346e14787de9a2f10bc28f8c430f6e18543fe8d1385e630fa4d5c51f10260ac44d54cc991160cbc4418d1711021f4c2178c15891e310c30a85df02f212540e98c148f6f0ac43db4beb869621243f7893916bf0ac468b4a998c8a13244e24a9781ee11ea4dfc2b103a90d2e4df82330e662a3c19c41c9999207241a54a8f80c208c466449bf909226fc4a08061046233241178b5e937f250449b842f122f24e4247891502b70bcc5ed40db81b6056c44382b3018626f428f881702ca13f6314859b0b7a0d4613284fd09290b9e1d08338854308fc4df833881b70434030833b003a0ce4047808d06f60e1c610810f02b6003406d810b05b20b9c172888701860d444ad8beb0542253448b82f315322a5c2ad8a8e86a30cbc0ad810d00c20ce41bd83871842346c443833b003a023c046810f0382253421b83508fff08e469f411180c6044214cc4f1047234e40b1876282b7043414c806102b60acc28f832f1a26191426487ff1029344e28f832f1357188c2f8885f13751ffe0b282f11ad11ede0b28d388533056c15980c3021a147c19c833b011e02341bd8387003e00740858299039618a42cd89ab09e20ab411c824704ca1ffc0b2815f0f6d26ae046808f021a043a14cc33b003a0ce41c3837b011a023c0ad82b30186043428f8383065e308408781c113ee0a646b68d471a2626ac20d89a89adb27dc4a84299865e0acc086833906f60e1c610833b003a0234047810f038227dc399822f05321e5a0adc10d02b601844418d6d1a2d056e086805f065e0ce419d808f011a0dec1c3801d021621246108cff172e0adc0ad4d6d856a1f4a6a9c4551aa5043e085810e9ad7217c442410f821e0aaa6b4c0c318c2322a27fc4ff04c92e2e5c585e498a7095463a82bb0a821b741404bcb89761f542478bcb18a5359e231855c9acb15041404d63892213245504d61857608e41644c478a3e311a6aec51f1aba183a6afcc75057634ea6aec5c91a19356e11c84f09ab32e541674d578a822f126aac51f1ab1354e1d08482847708ec11480909a771b746874d178a3e34ec31443498b7a12520eac2f30a3e183c3148d170b7e16f41a481d519cd350e30685f710bd08fe03f823e978b128c2a647ff8a3e18342fb832f0ffe2f1442f8820978b147c5e247ff8c1a17dc197885f0ffd2f161798ca290bf124426484b082b7147c0ad848f10be0bcc65182b50f9214dc5e58bc49947123c651415b8faa0ad40ad8896978b2f142af485f8a3e1f3415a885e9a4b16f46734cff84aa0aec1544ccf82ca339a64ac0bb171508fe047837b070e1ccc11f84ee8b3b16741324c618bca179c2cf85c918c20992647c4c9109d318627f83c8989f02840354bdb89262d846214b8b8b920f2a5a1cc3f1a49217e42e885f162f1324322473386f62e2a224c393191d10761478706877f0adc164435193ee245c179835101861c9a1a8c521189d08961da8c9483df1bcc37b814f85e62c5a081c463174501861188d3300c20d440f781f1044a08bc67f8103021e0234099833d029e1072087c10b17b5040e15382ab04b2333c0ba40618e6608c4699891d0462043c046833d001a0b9400f8d3307060efc22489371a6e018408182ab055a0adc09b850f082a147c3118b5717c224aa224c2311a6624f21dfc2311a662122087c231021e0ab42848558821f189c1188d330706040c667810b003a096c19e82a7011e0adc16383bf123a08c41c1801d067a0e1c224801b18c234dc030c51f168608bc0ba81f100c2043c38f4b4383da057469c8938889322044438449168534ce11981ed03de34cc1a881eb067a142400e82ad054e04cc0854d39891e2de2322c48f0c8934d622a848696a7017c5a983d907b60b6406380209a5b26844798463196d347e04682c69a37347c4284d0988c62672667c009001a042c046833c985f116417b8c2e999b17d42de8cd89867146c28e889c96bf0a643c9441d801a05d2118c23116be107225ac28f1159107620e829b1865))) (q (q (ReplayFast.packedGroup 6 0xbbc64581650fdd32ae6928628993716c41964c8587260bbc62a87930876125c0228c7d8bca16dc1964c7382ba174a16dc2db05f931563f781610f250f0639a82ad00360f02610cc0906250f0600f83c102b1305628e8d3897db146424c4beb85e6339c2f285c907862f361da892a88e3103c208838908e12f2e08c811b005a03625e3c3b5197d2ec603f8472972f17fc26e40ed81da11ea5a9c32f05d60d6a59dc5fb09b52cce05d8ba6965f093c5c385d2962f17241e580bb04d52bfe46e828b0f5d2bf6467828b0f511e8e45f828b0f4518162ec86048ec31f7c145876095f30ab462a82a8953317a42fd4a8f843e1e5252ac5fd0bf605e45ab855d0ac613dc63e47fb898a14dc2ae473b8e7632145d7410998ea1b7467f8109020e0aec687827f0a860392372c7fb10a9020604086e493ef016402f80770106326a4e6c899054d26fe02d80170e6926f667f82bb020e039413f49ab9116108c43a4995852a20da4c8c491098612ca4c7c5310a5e20d24b4c24f12cf033c135491788c621d244fc1090e69226612c825b0041047602d80590239218614682970ef5217e298852f1155209614d828d1171207614688ae901f0a34344469f898a1a7a404c491099231f4646480788c624aa3a4c3b708860f6239dc4c709b51bb61c583128dcb022c09d8b968c8b095440345f5898a14d42af43a5857631d42a18d3a86f710e4693434d84aa1504403433b8282040a173c46317610aae18289ee85330aec165423f82822e8a118c28d11e101ae3118533098e118c639406180c20aac03541d5965e2cec18c8a5480d717d40358230821f12e431340db85621bb2035c06101b601ac229844705ce120a035c0db00c20e0c2df8339067601fc1bd8387003e0034172834d0dca155c22d84ef00d6128c0ba832f101e043c1bd8387065e1cec0ea873303e207044fb82b30e4a0e9438e41d586f60e1c28e87b7065e08fc32281d505311cee39d8749056607c40e089f68dcb018406d85bf06760b94292855909760e0c1a6832f101e043c40486450a3a1edc40a46458a3a1324372864508c60ac440648098a3a20243db881c90131474264864505622022407c80f1361207e15887f08b370ac40b2859a901f342437289ba90130e9440747498a3a1cec15987b70c8a132440e473b8e760e943a6434d88861d22155c45305ce121a06dc0db111617d419c838706f60aac39980db12810aae06d832f05560d3416542ab8a421fec155434d856e0d32403cd3b054d1fee15887fa869b0d344e247ff805a0a8604f806881b717d419d82e5001a007c19c838706f6023c14d89cd00c2149419787590e66072c63a87ff08b62d4c2ac84170542146c3ab80da8fff0ce4047833b070e0dec399801d011a017c197810b172e0adc1a688848eb30a6c4244745853621323a0c11307bd1cd615682a90426072a374c2b305621ba2395c39308f11c7e21c84950e372d842a4470182ca1d822fac0610b7f149425c8bec8b3718a40e4c59b0b7a09940e48496874b14d424784c910be0c142fa85db0939036e25d8bcb0fae0bac06d871e8557350c4ab422b852a20ba0e4c2eb01760f7a06dc41707b1018606d897f055608ac0e480db00c216fc25c87ff065e0e922dfc061055608ac25c81c90a462d9406d871b065e16fc26085210c8a24822dfc4b90b7e0cbc38084ee855708ac25c81c90a46259c2ac406181b6072411584b90a462d9437a80610f9e0ad4436886f0a3a0cbc58b422b8392036c19782ab04560ce41c3837b0e660cbc39584f304720e92395c339070e0dec399832f0e03128c1d2c521074a217c2fa85f70b7a18341588758874b14844c787b710110d36264885f0be63232155c0db123908ae436885710de217c1778ccc83931c0406d872b0e6a260c25c81c9070e0cf400e84d501160af410a82a7055614245b2810a839312e40e489cd00be1d041bd83a5069a0cf42ac801f0a121d1415e822b05911d1604881cb057e0a9a3a0c4b90392036c278822b0e8a1d023acc807122e1d7a3a2c25518ea33fc15d81cb0dba006c00f833d011a042c5b285030501072625c81c9179a34ca0e4c2330972072239ac72b0e02036c1978d2910e621b43a287350f9e21ac21c8757982a349a3a2c4b904662a3a395c70101b60cbc19c833b011e0dec1c3801f0e66072c434874513261ccc40582b10a421caa3a2c37b070e1ccc63a88690e830a3c29088d30f6e1f6a399c4bb18411c0606d8701053624a2395c6450992265238fcd2310bd1c0606d88688dcb217c2f9873e8a03092428046cb85e212de66d8449995617921a5c16502c61d720eac2b30dd5036e06d8557097207545e3833885430a5441d41d581b612ec25c832f03aa12dc4de896905e607bc40f8449104907be158816516f5075606d84b906760ce41c384bb05b20dec19781d5069607bc4df8811089220520f7c51f0f6e1ff20eac883021f216c44084491109036e36582e703de043c06d838303aa0a8439a8c5319ae0ce419d87010dda1d4c39783870e66007c00682d902ca0bcc11c818902ee2bf457f8af909361d5a365c10f03de148c06d874516ca08c61978230896f226444888610892227a118c9bd136a25a422489c283df036c08781ef05ce08c466b875884630b9c14d8cd70e0107be08781d5102e221c4e489b50562) (ReplayFast.packedGroup 6 0x108c217896e896710f442441c980c210f425b81c911160a341d288f4839312dc2718061087a206c4e489a3091e222c0b282b108c6072447a8c750382271426484b30e7d0726247845b0a3a072431444b780c2250221ec96709c610f43b0868d096e1ebe14a88f085131b7414447a382ce05b40104761927a12de21784b68c9b14ac326443d92fe138c21e84b78a5612da326cc4d0885138e03089c109c6018440d44e389c6193403089c916be1c06030888a8c9b018432689b886cb12e41b2464d80c2193440d468d849e17d4303464d80c2272403084e3049e09ac21885d302ba149c05d864d12d60e4431189ca8c9b0bcc5c58ce68c4713140e8460798ea0aec36e86450a8626f22f9c4c50ff612ce2f984b289c701844c144b5896a212225bcc730885074628e81d10ad2188c69c85fd0be213740e78d3283a71f6c14787ce83a307442fe85df02f232b40e98d3288e3333469944498a3a32aa221c54916c232b21c8c4b916c90d262e783ea860324544958c5505e60ed4063c44919cd018603080c71361045665885fa818f031c03089b4818f018418083490602031c08a80610bc22e4c408851d0bc218342f183911102333c4b2439192be0e4443540c780c20c04063834998a6220414688ea818f01843f8830108ba045429f806106920edc2218c0307b6031c346810708e22e9407143498bc2147430685e3182a059466d886a865f110c2a84301822a01845bf893684930bc421a84b6822b01841978c53022a123c28e88811022266c475864d02ca14d4124876108b61c04303411586920cbc62980610a46093c5978be104d209ac06781150ab20b3c25f823909c60c044cd88eb12ca25ec4d980df05e61324567434980c20cbc629845d0692193424788811022266c47581650a6a1d86124851d0c52181c0e48701876a25ea326c881056220421a4c45d021e0cbc030824f04d602ec06782cb056e266c1a4897b0c6a170c65445f58036227a2f0c81f10950d264cd85f5136d0cbe03089368463178431441d78b7a31aa0e1c0df0c99018611881c300c22dfc62981d684631d840e18c53065e0d246298230869314741a48628869b0a3446c4349869205945eb4349891e0d22197c1c300c22dfc443851d038601845bf8761172618342f18cdb10d101860e18c5300c226740ebc883051a23b2030c76103860cbc23680608393092428e85e107660722030cc530462314c030828d11b9018628e860d0bc615a431a85d504ba314c231834d0f5e2c5c0308bb30f4605c43808c8b160a0cfc0eb470182c61c023d7c28d11e51786124853d0bc10cbe3b0832f122e221c28e85690c6a1cfc442476183861ebc5bf881303861ebc29f8c53185a31444148bc50ec120a61588b7f0a4612fc2ac845b10511d86158876098a330b415881c30f5e2dfc22e810f0a9e20a640b895d100620a468b4c2d83861ebc5bf8c510a7e30b43e9885b07260bbc21d8c85178a1dba642c04518fa32ea636c5b70bc931460e187af16fe11740878c2d910e2574262854f1a2e21a25bfc53f0a46093c5bf8b2f04d209ac2a681130196045416782cb0ab208340d8860309d205cc25f8241003e01fc17f8d5106b91ebe3d7899d1027220c1588812933b070c629824f17c209a423682cf009623b44ce8d09196d2f8607580e70036096c39a4b2b898a157452acbd519591ebe0e18c53065e1ebc40b8a5512ba2cac1588bd7851a1f7a595c7d3110a1cfc31a85df19422ecc3b74b1788ba043a40bc8870562205a52ac7af098a0d3431c856b18590d363fd834c92bb222415888188f5f2fcc1588916865f11b40e18c530a46093c597826904d6044c075815d01760454067855905960b3c15b821d0096295419784bf176613a42a685290f5e158431a85df12ba339c46782910f5125764b18c6d12b91ebe23188dd05221eba197c10f065e34b252ac99f18da25fa197c48f098a2c5c2b18a550c6a137c2ef8179071e0cba58bc4c51a2e3522197cc8b09620bac197835c8387070c49c439182ca2caa0e1c1c307222c5a5c9c51d08b61d241758ca2962f147458b4b2b85de322a58bc849122a24f43f782b10c1a178c66448078bc631346734571835215320e1c3910386245449f893d091e2cac456857116fe2474179880718e6322a403c43105e6093c58b85e48ae3201c2b84b2b9aae32122b8c92b084a25a448e83b505e633c45c841c3838624f4687884883af108423c41c383ae201c28e87ef0ae2070c5eb4691934a252a1c8c93908ba043c49f845d072224f426286911a2e2472348c74905d630b46608cd883af2dfc34841d1891e13740e881d718a234ca348c93d123a131468b468d8a7e117429183b70e922c2c0668d2319210e461c88938869b1a344cf88dd098a2e4c1a6468d8a6a2f842ae82b7098a0d34478439187221fba2dcc46313410e4622e810f127e201c28e83910ad218d42b8c92b127a14d4262855c87231174087893f0387201c346892b127a1a4429a8425091e13142ae86350c76177c0bc85d91a6612c423d847903a6070c09e81430722322c2b885b9165534ee2628d329a6b123c3034d2b9a5634ce24784b29a530ac43f94c9199221cd20edc2b102ca19f40ed858f0bcd349614689029a470bd444c4d17873210b469e4d0f8a421fbc3db893887930f2428c8cd89993)) (q (ReplayFast.packedGroup 6 0x17d425f84110e03018422b868d89162fe4167441180c2031c0ad84108beb17d4308c06108ae14942ac848b090a0d4c30183d9076e1c022fac0610823111c445440b88222ff420542db891e3352066c0cd02b62122066c29b0c22033428785f4819b031c292868d00c20e443a48581019a115c30883b707b2250429f82da8e931a34308806108ae12142458603073e11d23a3c4570ab11c7e083870188ae0f242cd468d928218442718611174a018422b8627097e1844063868d0e921b961a9848a8d1b018406384570c4e184425f85250102166c08383c88c23031c03084471281077e1ac8c0e8103018422b8af90102077a2facb9b1281166e22b848489c7143c5cd44b385ae0c3a1d3c39f074e2822149c48f0961074e0de80290371056e4b480c78b3604240ad87af018d056e2cd80c702b6074c08484b309c5074e2cd815b018e17d408481d30526188c6a3883e852714c438f854883a7074c149881310650a4e147862310e1056e247859b018e149c346861107220a4c259815b0ff912ce5d9829509661e0a149cbb30d1a1b943ed82930ebd1b965d9868d052a1dfc259c52b096518462cd8611018d17d62fa88188c231a3414a88f30beb34bc16685d1856e34422cdc93d018e1d5c48e45098e8e221a271cd1b0fa511262958baa87831e8c13442cd898a321c62141df859a046a063c0c7049e09540ef83c10892222c238c8f505162ecc3dd44498a120e4412786e51252222c4ad881b089225aa1e0c0c703be09544c189c906020182166c4570ab20d5c66b41df80c232cc0ef4289808a28aa0efc25b051224f412d81df05130f0415182ca83bf09541278247123a077c3f782f10182138a0efc48f0a3a21d441b83b50a7a2dd466d41c389862a82063c0c701d6272423881df018e03ac0308941137e115c35a82890b360e7c1d381c3020e2e5404882bd0599166e25f8c350b350a2606381df01d6018435a8941137e115c66b828908d2180c61a8d59097d166e40d896b11160ac4224c165089115b625f855888e3031c075898283bf031c07589c903be2504030856d05120e8418089cb18ea0bc426281c108e10a2603085f508ae335c24583f917ca0a2461c888a8adb147440587b710e50a2663a82bb0511077e4e489410a4e0e440ef80610d1a149c1c88301939623d42628301071e336c280c5df1a790c0666b84610ff6184431a41df83be202a118c2f11911077e311899881d732cc03040c7846203ac0ef89c9060225ac179881b1346031c445430192d60bcc2e889a283bf08c407589828387018422b8735055a046c00581df059d03ae03084570c4e12fc1808c53176603ac0e185010f7223c414588868a03166c57f887483872bf443440eb8602314c03084570c4e12fc28080eb0a460b3c135826905962fe427480bb02ba0adc66b854d08c231fc294870105e215b44cf81c311e115b62b68c8a8e0325bc467897d01be1b2e1828ad68a03018422b8627137e0aa439a8cd1057e004403f8d58860324f4365830112de20344b1887502ca2faa180c48f00c2115c31384bf123a14046ab83008a030ed429a851d122a22b42808848818f0ed40b280c68d97247448a8c4d17d517461da83c3100e171a118c2310ba1180e08380808ba327244c1859b1345157629a85d10ab912de29a853711d110f668584dc879311d41cd848a8783018422b8b2f179507464bb81d112e908c60308457021e12dc11885290782267c4bf89c713860bc4182848d098e30fc2f5849c87830f041e4859b13410f26311859b10190f0621e88028463314c29180610782041c118899f12fe0f2440b8d5d110d0f2613482cb059e153415e81b10c06090466b807f08e908c61188803101a09261da82488463123c28e843d0c4623cc4d083b5079225741188888879309ac05d82f1079110f621e89808b370ed436544b780c2115c087893f127a188c3f7443d92fa074626181d0874b0e8c1cd80908393116c1ed406183920e940308255049e19321d2c4b7087a0e942cd464d852a181e14d883a887b17d425b843d0b370724030829511d912de0e4893880c3072403089c08393166c14d859b096e072412a80610b3b0a34487459b896e0724127888689c70594158859d191512de27184b703920954127899489c70a6c25bc59b09c60724123851500c212dc40d45e1898a0e645c644b788b612da2cdc1c9049e1c0225bc48f0a3a166a0e4c4b7039201844dc44b7853617840e484b70c0d178625b81c9109512de4b384b703921784448864d0d1a0a5447d464d8392251c2f0c64d0bc20724303c4b70bea0a5430388388bc319340e485e110d6355425b464d8c9a12dc0e4826902ba32b42ee8b570be2202421b89868c9b193425b482985ea0f7a25bc1c900c212dc44a481f806e0bf4408c01f02e517462e883ea896f259c27144b382c2110a21ecc750dba26f20e4c43d0536072221ec4b3096e0e9421e899503911d860fd809b17811d5e621871f8c2a18462ef8cda896f072421e8061096e0a6c4d58917110e123c3e9851d0c2e1a7c44485bf10b61d5c6218bdb0c3a0cfc30846178c2e18da25bc1c9087a147425b87610e3e205c693471f896e14ac4088bf30e3e2052409c52b102305942214761896e245c44388850e3f13245a444b38fde12cc0b281c90a5624f4247871e896f) (q (ReplayFast.packedGroup 6 0x2642c8804d170a06440d6809b14ca299c53e882503f2088c53684d70c3d0b4618a8aed14dd064e0c982d1093616bc2b38ce4938f2bac535409b8136271618e89e285cb0e14172465f862a29ba26cc193033629ec53289e309b211bc53a44d994f60c745c289e2836704940918a5f14c22af432f409b83fa13640c8809b035a06cc5338a65093633945b1859504450b4624d82d106ee0c1a4e1c407137f156c53c49b99372290418e8b2c93730c5418c8a52908700cc06a451790860a6c48c41ed897608bc0f643f387fa0fcc28b418d937206324dec9bd143e03cc55a49bd82022b7a4dcc4cf037d26d607e80f3155911c61c58471003e0c4a4d8c00d1701068657d81a1146d26ae1568133054d268e3ca81410da126863b3834b0f2d071654281c513d9267e18e83151489267611c81be823b033c22d811c93370e5c23e49998136051a4cbc4bd16c915462a085508b1b1634500405d80ba016c620499581e2286a4c7c4bb0c4d263638d8cd883db05ac0f64983856a15a24c0cb7509251cde39b80c10e0525fe52a8c5c92fb08742fb497b8a4a302a4bcc16119590b96172833c92eb30fc68e496f94520c7c58047b785da2d0a09ac1350f6d25ae22b810a8867336c219871a92cf16042298441006a0f624b2c45b07bd258e1be83108fc7128c2a9415f92c620ec0af87e292c7058c0b087c892bf03c407e80ff141925762ac835317f2029c1d6493d80f602341d64935801224d20e2c0f7150a33f20a3c147039e071249ac01d05f924ae02a81f7039e2f0248dc0a5009d1ebe05987ae922b009c06c490f81d2039c03d8b8291eb05c45b488f1849a00cc135489f88c61d460a0871c8e9f02ac073474d826e03a2390c0cf174d1bee2628501195910f6263843c8dcf0adc2fe8cc6872b0e5417786d789b63304249458784ee20942c3829e8acb1b5c390856517661d443a684c7113e087411686e70e961d3c37d8d04913f0b2415b8c570c72227c3a547618ba2317237dc5df195a05942e986fa8acb1c84167874b02ba087411c87510e9a131c5fa8c6a887b31ac2ef85fd08790db62b2849c825f0db4097876091bb0adc0bd8280917317bc31c489f898e12342f185ef112315ac24989ef062a136a42dcc5717aa31aa0dcc5a7037120b604d836d178117de24785e30bee20b424a46a3898a14ac16582b718ba18e42b5843c8cdb353c258465f81663452318c28d0cf111ce35181a2810b1a8c04243e587322aca042c0850346113a042c6a3034618c43518089010a11cc358803f07ca10940798ae28c63199c14d86ac8847108c14d866c88471ac442d866708c6022404284730cda108c020803f0c620adc448827f0cbd19b642d86b1113e19b433384630345229618c8b308d471ac423186a2913f216c044808508e61ac444f86ad114a0c1436248a588c62b5244fc6b10346150414684630cf12246020803f04f209dc55f485b8a8614fc42d880f901e19b242dc54305360a5432f48518a8633b2416cd3302ba07040f6482b8a66319a222c53f08890d7e2908c3286bb0d7c2ab835c904b09dc5b3481b8a3a15a240cc03517120352222c4450aa1205e0b582689027094c135480d82d6174a318c6311885202e14d829d0ed5202635f8a5a84572504412822a900f047c08d80ad1905200e01a80d8875701e404483aa8ffb0ef417446179612296c0cb8b1a8603185c18047fb88c62ea23f7c29d0f730a543bd42d980be0b623dbc13b05511ebe09880e48f3b0a443bfc29710811d7e09880b301c50b6616c80208eaf08cc0f9474987be1c7e28a826a8e030a14140813701c91a3610b818a8c2f0a6c14e87668c230e245c0460385ae162205bc285016e145a2fac0c500411626128825300411586200850987ea145a208c43f082112de26a84f288e308640c54427872611f2208c435087626320adcc8f10a10426084815a86c3019c1b043c9872a2d32180c855052e1e7215ec8b905221e7212dca3910c21d9a058c4570c4d02be05780b10a2d07be056811a83a30af45e4415b84b624a2084c43703a102060408109018e10fc0638417010218441e4830102b603ac4cb882b114a0bc40f7415b96fe056a180c06108ae031c20b83c909160e8430880eb0602260a1e4c06108ae105c242860307910206063843f018e105c0408ba512810e4621a839084b309645b9425b883e24d2040c0c7082e018422b80810742122a12ccb6d066a1622040c081087e031a0e8c427123502064a080c7082e018422b8627010234c422b850d0dca0f62040c081018e10d4401408180c2115c31380c7082e0744659825900c232cc04042598a2a096412d8c2f07b20bd41a98b7d0906180c23a40818a461c7c04041d180c232cc0638435124a10a40e84391885225e20adc435132d033622b848a818f018422b80c70a4a056c066855908220e4425f82990536018429284570e0211044c782cf05962fe415b8cd708c2185c2b04391819a0a6406380cd0a4a10440ad829b07221424167821d059a2222208c0cd053203340308457018e14942ac8411096e12fc3468061088e11c22cecac919d2281225bc29900c21844223859d088e203c2208525072230dc16782cb043a083415b82bf074a335c23084b70ac218e42b585f51a0e20b22fac16514a910460308457018e1494066855902b6) (ReplayFast.packedGroup 6 0x11e4af89bc807705bc068826c807312f41b04023875a008c5b540018cbe000453d402b8146013a000c56f00020f840158a7508de00e45328a7d0c3e29dc1ff8aeb123615d45388a6b035a29bc0c98a668057000453189e1005604a4093812314f229b45308407081229c402b8a73070a06cc19b82a319b900ae01589c68003000404b80e4805700ac5388a630002025c07283ff01fe29da015ca6300ae29cc000831514de00f401582d906d600ec04c809713c20c6c53b8b8519c20394532819108020fd4495815914d100e60238a7b0072029432f403994d613941c0803914ee134c41281f50436085410c8a6d14d2299c13b8199013a2d8c2ca8221039e29942378100807313941c083af14d6209423f8a7914c6272c094804b14ce00e40cc84d1043608545368a6904ee0a1c02a404b84321342023ca7b17de197a011c3ad08aa0eba001c447094900065318121000602a400e80b314c2014c011804d000229f4107821914d6299c4128039008e29c40398a79027229cc09683730af1011e011800114fa083c535821914ce066410d8a6d042a29a45fd8023000229f410c8a67007202cc530820f14d62094026808f00a6000c00e8b630ae60dc40384001808e160c011800114d6082c533820d14da0824534807514e209dc101404780460004535820914d2082c5338149011e000c00e8bd3038e12bc03840018166008c0008a67042e084405a82ae8003008c03e8009000206440cd8046800320940258a7906f2013401c80b314c2014c00185730b5a15dc2b3809700ea29c424d818103060004138830707c203a203ac023011e0c32025c01d00ea0dbc1bb8a75009629c203ac039104a013401180b314c2014c001801d0aee159c03a8a6d009a02cc53080530046023c00e862f14e2126c36c4075811e084c5348149030218bc538404d8166026c530404b880e2d42011c04d00460c345384023809629f400a800f012e013404880930046299c01c80b314c2014c00180a906ee298c09180750afa0412025c04d00962fa45364071867a29ca026c071004602cc0268a7d022e298c533809914ea0df4538849b027e1d0a038c0b314c201c404dc12314c501c60598a6100a6000c1b3802314ce00e403a857d00fe02a4004812d14f20e241bf8a7114ea0c74100404b81662984054804b00e215f405c838d013502e626a804a813704b453c4073880e1bb2038c04b009a02cc530812b0046299c01c80530006007403a807114f201cc1b5836914e229cc203830a80e7007402580b314c204ac02980030046299c01c804d00ea0054007809706ce02440388a790b2e29d45f880a514d6278c0cd822309ae134a038c375180229c2026c00f002a025c049809901220e0453a404b801e005404b8a7d0096024c04c80730121012e53e80b314c204ac0118a670072014c001804d0aee15cc2b385ad00960f844e18a7109360c1c0008184809726fc0118a67007202cc5308053000604ac02685770ace00742d18a71093609dc36c8cfb09b206745328a6b0096278a026c0b5016600741bc836f06ee29e453a8a7101722d42011c07104fa29b40078015012e008c0498099012229d41c0837f137e29f2011c02314e200ec0598a6100e209f4536812b04e2014c001804d14ea0dac2bb85a50256000c15c404d81662984038827104fa29b40118a710036062c0268a7d001e005404b838114c6024405280fd13c5013601d812b00a6000c0078015012e0ddc2bb85a5009a29d40398091014e298c6088a6a80e729d41bf89be809b16444e2402380e209f453680e1003a1bb41898a7d071226fa001c01b03ea000c0c7800303ea006c0c5804d14d607ec01140718036063a026c1ab14f5008e536812514c5000e0fa800f002a006c04b8a67040e07e40ff8a7d14d629a400181cb046a1342001ca67040e29f41c38a73071629c416a838d14f2003c04d8a7503fe29a40fc8a6b040a29b4039807101520074004801511320a94530812d0af61ae453281450006008c02689e28137081c53e80970702026a09cc3870679040608089e2812f16bc4f1809714e2023403d89b10091026604c8a62826305340ee81ca812f025c53a89c5012e29d403d82d0812f29ec2d789e314c6188453389e1027229ac0fc8097026104e6046807b011606d42768241075e2d7449e41318b5e278c2378a6514c6188453380f114be04dc098813913da29b45308a7916c6014c5f389cb86ea272c53849ed8c42299c09b8a6d04ee33ea4e5c37906e629f453982df18011886531862101fa16444f149c9811a01ec1d74825812e298a310c6210cbf16bc4f1462180f6013a30fc0ff14c5011e02389e28adf15bc52f45af81fa298a2c8c1ad14f515be0788a6287f7003402442018092278a0fbc13b08e9054e01e80a30121049613e812181e2297a02ac055040215ca04dc1f903fe29ac3108a6880af00ec1b4805701320c5418d804d14de29dc53c805114d6054c09085730ade2d8c04d4121824204940918a5f14c20fec05980e4813732045388b8514ca164404d8ce10cbd026e0a98191035a026c5338a7d104a088c53684d716a9013602b8a7b062a29bc0288a6b02a6298c04c836b007604a42bb856f0ace013403f8aec82a707d40fb81f914d2299c0a981ad03150136531831514de29ec0288a6b0056))))) (q (q (q (ReplayFast.packedGroup 6 0x148c0448079002218f428481750812008c0bb447386322c4a1f2c47300e90e161c28417146a01d21c2c4170709070e24881c2870b1a3c03a8b9b0a1e154c5d28385177e33ba1c2c68f00ea09ac16781b109ee155c229838686e7284407e8ab8835b010401f81ad01fa03cc553427581e2284a0d6c041007e00f44ff80f1142901d61c282750d1e0b2c0d6852508b601d42b18373045a08e40448079075a25741ef82bb010219321c8cc79023d0e160d68381807e00f4023865107aa04b20d6c075007e00f400780050ca2011c06c844d10a229741c0829519d501d613a803f007a01d40d68651019e08562268046835b01d435685630d1e0dcc11c86c9043a00fc01e800f000a0b2c3288047056e03641ea8535025a0e3c27181ac825b0e04021803d1566125c18a8323132901d62b1868f06e608e4364821d008200fc03a880f04fe085415b846109c604b203ac0750d4229741c082f10d8101d613a85630d1e0dcc11c80891826033c18b807484eb158c34783730472022401f803d001e001413a83850d92194406a804708821ac418b83e4870b0dcc347838504ea21442b18239011200fc01e800f000a194406a804708820c5c14a8390870b0014007838487cf0a6c443438581a6194213ac65104ea1a3c020803f057609fa1b5c0f301e2288a13ac27506d60dcc3478563045a0a5431f865b0cf210ac15a8baa84eb003c00280d506e61a3c2b1822d0cba191c3568689056a15bc29e80df0086010401f803d008e0f541c08497070a11fc07e807113fe281c4ef86c70d820f9c13a8d3486e7140c32c85750af600fc01e857310a20dca2bdc5030cb200fc01e8573052a192c5ff8851008e13dc229844c8af319cc34245738a0615cc32c457799f22ed41d54575852a192a24bc043007e00f44f9859d092e2b422b9c29b0c9101d6358803f007a01d41cc83930d9216fc34b456f807e00f41b9456788c208522b1c2cf0d1d1426021803d0ca62a6c549831913e9140e14e86b48a03033c613851507b513de3478005002230d416781e702e513d6021803f13d1139625c8c3482eb0014008817489c7131c36244df86322bc226cc1a308c2108c0428bc509ab085467744078a46101c05982910c9e004c00282fd0caa0bbc1c044d1880e1a3c0028011096330940b9438d871a1a0a24bc323140d11be021803f0d761af418284c315b106de178848d036d10265d9868e880f1a3c03c80410472128c0e94401819e259204dc067013508560218041007e085461d43df819e1c7c4b242258a3e08921d8c48d060a124c63289ee871b0c141c643918cae2aca1c6c67f008600fc01e8013000a0bfc33a82f1147603cc562438b888e2c2c0424387801e001405880d4870b010c01f803d13fa0c645574381807e00f41bcc9b51a0509e613c827715810dde229848286630cc45874375891a2e2c24b4373889e011a1b8c51d1a410dbe37487d5056a1bf21b5c52f0a6219e21b3c36714ae229459e4369806e30321b3c6c3133e293a0cbc48d032d0d86261833d867a136a031c91711010006031800086ab10bc384412594fe0494540834515b5065e2f185b50bde125c195819709410d4614d889a868312340b18496867b0cfc2584337975e30644c8433184f62b0a197cb4b16390c7e18f841f086e23a218fc8cd0856236a18bc0a7075d0c3628a83b907761e8c613430785e62e2c65742f7891a3352169c2d306610b861db80dc85ab1cdc05f80bd10e50b465ab8c8c85730e8427a42af909a0a5c3cb42a585362232151c52b1319062e299818a850f14d46b341cf88a6073a087c455021d09f622c882884af12ec3ab4235876e259a05bc257016d088621f839084370b5c17083de843300cc5d042158a1a2eea02ac05513720c7c18d8317147d015602a8215064a0c845244215964a0c9c51d405580aa2c9a109c2f3085e25d2108c51b0c522eac2de84f719a9083e6368b4e8413118c67b42078a7e0cba101c0ef156d08064cb806083ff08dc16741f9872607e20fdc52d175507e666a82ef18f907d657582ce839f111c1ed41b7834226ba0d9c45718de0b2a0d6c55f0762137a0d5cb9907d9068628c8492833b0ad4314405580aa2ce20cdc14d0b4e0a9a0c9c19313b613244ee4193898a131c4ec418b89223312070c21f01c1061624689a5117227ba0c1c4c50a02336208ac11509b5012e263804a830310ec21a842912e1056622c83d8824f0f54093405384aa0aec0298cfe82af06dc0a6c217031d052609982c6828b138c134413f888e154a09cc1650bbe16641a8412d8c02158a095c0430c0504a651f83411479049653f8ac68247048c09287a4824f00d44e882fe8037002c00d80d4824b0bb43cf412385e21e7a016c11b005a0462090c02d189d045e0d0819d032a28b2087c50316d5041638d849882030d542734009803600240b940e1898e2fd465040b9872e136a05ac459021d02ce25c8b5a8153220c3b787d319422212051c2f7152102764788bfe813712f40f94099849a2ffc5d382c9050200cc6494097803a00340694093817e030437c407580ea2a2407c8a0a80eb03bc07989f480e716e44db407180e22adc0798a2080e303f40788a0e80af022c0c5405593720c8c52540538a46150467a8ba51aca0a0c16481570a121eba026c4bb097a0eb2025c48d0dad) (ReplayFast.packedGroup 6 0x84e2ef817919b22d4c14941fb874209646a941f3898a132448441c18af620ba034c0690746122a0dccd37109106b65e6891c82ef123c4c04121804209aa033c43f00cd04060bb826a80cf0a54033829d0ef502ce2878451081500e634c803902d206b204dcc1b019e0da41ef4075869626840b087ca80cf0a5445a829500ea019c0594075852a026c45888b3116e123c2968baf0986263430a861b00ea05e42b584bd06c2229a059c57703f5026e14a84b5097605ac11781f30a4e22cc4588baf0c2a186c2ef81b90242336c0804067852a02cc25a8067182622a4459852d086622c2033c06101360a8c14a84b502d622dc459852d066e0b640e080668137026c03041fb83f622ca04dc2a3052a12d40b5822f013614ac46788eb11da084c45f42d9915e22a44588213114d0a8e14a84b505b20bac15188b0825f13141668d2f0d3e04bc26d412182d609bc30a85df19b20bac16c861b045e12ec2fb81f30b7e130409084f0816702cc14a88b4820312ec46982db0bee22ec260810109e1091e105818e8167217c05985490c2a177c42f851b096a0a5445488ab11660ed42488609048e09a40ae8c6b11610b6616c8400816712d414a858708b6134c2a486150bbe14942a282d9019e25941ed82eb089e16440598cd9116102ce30d85ef0c2a177c480858105ee02cc463459191fe162666c89068b0f134c2a486150a360a542c385770ad1161e40684b48b03241c48688e50557123415540218a2a0082044c45d011104e615881388a03116c28042d9823a0b622bec51d0c510dee28d837a832b06542c341c38a72070a2bdc2b10fb115e63a7881301cd15de38282b50fb115d63f682b50e3915ce17888ba84fb10fc22441778a2a09f4010c2510042028c0bb456f898a17f431a876109b90eee28a83bb0772010a2b3c76705621d720f7c45703de303a2b1cd29109914c625f8c3483cb079463b452f81ce1d3c1dd89ea8a331d34165442f91fa10bc46c4509907210bc41941ed83da1f22281c2b30e2913de0c681bc89a714b42694427884e1c8a211c4230da1133e39282b50fe9085e11c81bf037a133c10b82c889eb138c0b6816709b1102e28a82530815138e134826f019605da26cc177007a09aa0a4c24f0ba613640a48b8689b3093c2e98c1f054d1356134826b0012210a10cc251043107b615882b50ddd06e60f6816b045e06e2269c52f0a62238a204c407081108d62c080970469134625e8bb489630a5414d883e88df0a54237449782ee0084135446f85361d92213c2b50fe5108e15a875c815f02bc06a44098fae0ad403086fe880f0ac415980610dd504a616584850252122a1f2c29b053a1da21e0c7ad05910ece00f800d02e509fe3d7827e87570edc20a40ab91ea02aa170c07b1761004e2a2829d002502ae142824d01ca02ac135402181a2008211ac23505fa0b821d3c47519ad00860648020816f02dc38043a5849e09a40b68b87187a02b406a438b898a02e20e8c1a303a10ae625c82b8870f11041704385898a01d20d9cc370366166a1a2c4550cc90d0e1e9826a867f17742f88d32824b03cc07789fa801f0494079800f06860cfc1a289e68703296c0798ae4866b0cd418b430d99ae02440508c0e810f04cc0438cd706ae326210cc01b04d90016002821885b3001418641b3800a06ca11dc005047507c60028bd083a300144e641ad800a0b620d1c00503a105de002858882eb00141d2414f800a0e9a096c0050f4504a60028bc281b300145ca4091800a0242010c0050041031e28280c681132dac0404087927a335a042cd131a3901e629380b280cf12f403381f080eb15ac4be84dc808700141e04041995e14640a7403f8c0a02e201ec005019617d2009c7c305361dca008c0ab01c9003e09489e4800b00442e9801300ea003c0028041007e00f40234041888e138a009c0130022174a009c0750846153403a808900f2004c00780050082128c1d780851616036417f8386808301d40d1846109aa0212008c15d0d1e01d40968175002232cc33c84070d561aa421e86a6802305dc1c28075008600fc00780050d62068c23081ad14ba0f9429f841509ea0ecc13580bb01aa0e2c24b804100221a4c34e83c501e20e140ae85c70b86178c2ea8499084e1a52008c68f02ee003c0d6800500ea068c230838107ca13d413580d50a4600444cb8bbf02e501060078177035a001403a81a308c20f9427a826b01aa148c100817700ea003c0d680050346118452e83e509ea09ac06a83ab0716125c3498089010e010c020803d09a603cc5238a2f093628ea1d5c0050d1e01d41f2853f00222f14258438b80ea022403c83af162e0eaa1c0c075035a352a0bbc12d02ea05dc03a8cb31616001400780d914ba022403c84d9075e0e1a0bbc6310ccd05d603a8ba516320e2c1c0817702e90e0603a8b190346159c042412d807e00f4023812d00ea111c0d6c577070104b609683e107c904b603a84d1035a01d452e84090a46022403c8005002205cc011812c881301d4347838d977e15321c3c50901de125a0d6c0750a062c641f08089010e01e400780050a1e09ac06a83870ac6115c52e81e709ee10242bc84d3025a06b41c683ad04f602042374503801e0014271c0d90ca105de03a868f000a02c422b82cf100e33cc63c417580ea2974002800f01b2)) (q (ReplayFast.packedGroup 6 0x2aa10ac3b7080107ee1ea88188313023c03f8240828b122c244846b12d50366235846901b104ce2fc82fb007104762c88808816b02d450840ab87520be427c40998952188201cc4f900720c941908a56807329141938b30806f02342c94003800600dc64e826e800700dc00180cb17ba07fc0244037987a000c04c8145006e047422580cb0ba6031416582cf041a30dc099854119ea0b0c0d88175007202aa099c0030ba6099c167813302261ae2043c13b010d04ce0018099028a00dc08e844b0196174c167857908ba0b2c1068267186e149c08d813302ea0d14243818906d507464e9806911fd06262a581b1171e0dcc172835c823b047427883de806f000c0c482cf08ae00dc29385d30ab2079c25f418980060264225845b019e30d41ef859707220b3a0a2c0990006149c2278c3708ae0b3c22680cf07be047c2cb874709e231e204cc099028a154c01b836883032b745658a0c8133000c0d984d30132048a090c11d019e0482091ca5b01fa2bd205bc37d05b102662528037816e000c01b81230132045e58b82f88133045c08e8099183613c4251898f103d048e001844d089e048c08e84f082472ecc2938c1b0a0a207a01bc0b70006048c0c080cf0a0200dc1ed4181816e139417c4123816e000c08bc45b08ba0be205bc003022e02dc1ef8c7f12c6335c22540b7822e149c05b800307be112c1678481186a13a41b3411783a2309408b812312c6060411c8b0d09e506061d9830e82470744001855307be08844044117816e000c0e8855307be088461a84b917fe09a4128880912c62cd44ce82210246045c0c0818909e506062388616816f000c22d845708962ecc0e88c25016e000c22d84570302155c1d984ee83a32ecc05b82cf184a13b41d98602816f2ffc2bc8046806f0ee401b85bf05f902d657083231599000e10a80030af607fc24940998a9a154c28783d504d5003e1ae800e80d3163407980fd15622aa42578aba8007174c0018bb30686000c10a80b5013218f401b8453103e01a405b4099816a02642fa8003042a114c29381d101ba14341dc8b9b09520c3c2d783670b0e2fe451c414b84f616742cc83ce8133000c10a80b506862e9c2cd809907aa02dc5d9881e816f12e40fd4099816a0d0c5d382150192093404e8527073603745d2850d0a22026405b80ab029606a41dd85b90b010e6e0018bb303a3085405a844700060d0c29383b309520c3c1b38481059d000e10a8003068602d40e88453186a1b9425f41d188a6017427885308007085405a83430b36000c06e805d077603741dc850d1736114c61a85a30e9203440b98b590c0212fc00b83a3073607422d1c4ad097e01740214581901210fc2c040038b4615e4001836a8c132ee41e0460186ce0c2c1ae85308b47000c10a80b508a61d2406482cb058603941b54003842a000c05a459b805e0b3a05ac0b50ba5003e00788ca89f32cd452d8323168d12ee2d189f90976166a150c2a1059d12ee07883cf93e2281a05ac4bb176612ec10a85bf0686207c1e780b5089e18ba277c4f90c1213ba27ccb5110110f3e25480b5897602d42518d57042d02d625d8343042a0f3c2a98b9b0a1e0ecc05a826b061e034417e8cb900a90f3e25d8343042a149c1e7854d0a1e09ac1ea83d30ab20ecc30084eb059d0f3e1a182150a96149c27c800b16ee0f3c60644f982e6034461e44bb842a18c431f84d30c8e12ec252862b14b612cc27c46478c6218fc1a184ab0c5e12cc25584d3001217e44e480e5070118fe31883690aa518c61a182150a4e113c31f816d02ce0b3c0d8854d0a1a143c285805d04d6125c1e98559097e0f5432386310541191e4b1834f05d118fe10a844f06860d8416c84a70c7a1534287826b01a205cc00f86008c7b00dc1ea8c0c8687174c10a83430a4e317c0f382ce8c630c2c1b34587887e161a1a1cc2506860b3a317c5530c550d0e10a8d4d094e05bc0b481e70686154c31584b30c5e0ea42fc462f88b20bd44fb84968c57134c2d74343889e1534313850f0685134e21f84d28c430ea41b3461f94862a1c52645738ae6230a2f8ca2b160e0c7458142158ba608542f88bb317bd182637685f88c070c3c02a45f18c0617c40e24603842a2ecc1338c2509a9120627584808b5b09a4128815686e700cc315436b86d60dca239c4730b591806187836685ff204417f45f5834e2ef416445af966a296c404832312c62d1a2d2c48102ea12fa10ac5af0b4a08541378b9d089a08842f880270701085664e85af042a17c62bc824d054517be1be83168b7330245be8c208b5f16942a6850f04d209ac01980d5015a1ae416745a58b4a129a2d6ca33145e0c54518447388e60c8c18e8b1088e711cc58a414d837a053416445a59a9a0e922c6c58d01e209ec50a45a381e616642ce459b9a0216722ccc32306322b420abc1570591165e01a803704dd164635f86b68b0f10a43da458188521aba150c4bf05420d722bdc029009203441374115898a0452278c3d502430bd409044d3887610a44d344bb8752325c021c459077605641ed82f501920084021449397ba2f7c1374369977e129a1b0c08f00fe32d2055cbff049a0b0c055434b85e22e2c66d43378a6a358a16cc317059d0a8e134826b00662dba149c2f117da26ba12cc51f0c1a178c178849309f6311a117c48d060d) (q (ReplayFast.packedGroup 6 0x1274632849480bf07cc4834059829611ca023c4a50326133459b40438086011c4c94055837e091c0dd404785da0bc44b6404385de0bc44b04039833606f201bc0e701e9005e40683a50006093c61e81490192022c00b4027804e03f40788a02804f2aac0798a168047112c228853f1789008628e8b78803312941b5401782162be2003c75f0c320aa2002c0290092009c1374003800a32740014005859e000c603826e8007000c0028007002e0b2c16082c3059e06cc61b8bff0a4e1d1c06c81e7008607fc04884690b4a335a00bc017184a005c0038ba70006150c126809d17fe149c00c8c45178a2da41b983f50509006600380050e421044228812309522ecc00bc0070006150c0028721049a0274293801718622e3c00c80770106008c01084a719e90066003809d049a000c2a180050e42149c00b8b8f186200e460484a719ea00da00bc00700060014390824d013a2ffc2938059002e05cc0238543171e01dc04183af0032114402a4059800e027412680030a8600143908527171e2e9c5ff805906e62da428882850ac210145d2803680b3001c04e824d0006150c00287210a4e2e3c5ff84f5181200dc023cbbf19e900de22884a50239001e0028003000e0b2c1678c370a4e1d1c06c8087006e010c0f385d28087149c61b82cf01b20b2c10681b30482029c04f8cd7181e0fc41fc83730ba500de0028007059e0b2c1068003182630dc27a81ff003a0ef404880e308d20c2466b841502ea07c428582f90ff900be61284a6800f001c612805d000600dc0038a59005e129a01bc05d006e0b3a01cc4e302d205bc26c4037800e00bc0028527132e02ac60d81e712f500be00284f502d608b400f8156801b0e644644007859e001400185d3000e003411c823d049e09ac06582ff005e29642288527042a0474316845d17f100be2e9805d001a08e41d98005049e09ac01e8151000e032c17f800309da0b2c30c80470a4e0fcc25d400d8ba6001c0028003049e09ac065800d05fe02bc04c8021895a0852006c26b0006064411381b114b2069c208845102622c6c1c08b1f0ebe186457485851645001e002845b019e0f7c2cb812103ca047a002c2cf000a174c003816f0a4e07740f38c5f187a099c06a80ad0559001e1678c3d0ba60174002800304ce001c26a844108a604a2003c00500ba174c0038267054606c41b540078006149c22080430882114c1104005800a0b9400180050a7e153425380030a7e15345df85d2800b00145ff80030a86093415d8124800b0b3c0038021006e08e4119805d07060014137826b005e04ac02c835c800b001c1198239006e008400287ff001a00cc01c80598766301201cc38305fe0d72006c0210006001400640078042001400380b7187a00e425580b300660b7413d4039864216b2003c021000a00dc2f7800700b209bc135802f04a604ac1ae82df025a00e202cc037000a00842f78383016600bc01980d0800f001c02c805f01a30b741ae40b38006003613485150a1e003201cc4ad04f500861678005000602cc0028021176608cc01c826709a902ce059826a815f062418b4039800602cc1344021800a0084252845108220a8c1c040218166000a002c037000611642728039000a01741c18021015e09ac0958a18815f000c1c1845909ca149c06880c9015e2e0466f816906c102be22c82f507660c24057836300ca008a010c45900ba000c137826901a204ac010830905b202be1ad84bd0541001601c803708b2139400183b70a4e017402184f107fa287406480af000a099c60440af84d20944252814d044e063a01cc03700ba040402e803708b2139401c80c9095602bc4e480e309560daa057c5f909e20d9a01cc03708b21394001805d008613c450e80c90072059c09684a5029a089c11b8367139206bc07181f10756142c3fe403980ba010c2788003076e09a4289825100421294174814d066a0d9a01bc003006e2ffc12685430072153c67a82a3050a06a43044039800600dc2a1824d013a2e9c5ff852700723024099861108a202bc1518b70826709342a1852718120edc0648b7719bd04961e08280807304942528125075200dc0fd8ba6806f00dc001853f0a9a049401c84a6813314fc6614039807200dc001853f071900e601b80030a7e153409284a70a9e08640ab822d097e117c3134037824a0ea41678099044e00e417e816d03621144099400d88a22e740068611170200dc2074039859e026402e82fb00060c940b3816d092e0b8c16b812503620ea4293803907e60ffc13380b4864b0b3c04c8227024a0bf6252818e85f704941d482fd05f6049425242fd824a0ea425282fd04d607ee1b381fb0bf10bf604c82cf024a1294001822d0752149c287840b06ce0f442b6418f84d206ec128818e85f70be41b34099864a30f41278125059e034406484ab0752000c293826901320bec0b48cdf18120b5c1fe803885f7062417d4099824a0b3c293809905fa0f5c5fb4325824a02ae228841101550c860b384a502990bf640f809885cb000c29f8bc50a9e0b3c119824f09a9049616782e50ba6093c61e808d18b21ae205ac125016904ae2cb812a85cb0b9416542fb87662e02172c2cf047a01740d140559702015210ac21504f7114401c40d988ae2fe406c8cd68443122c24280a717f20dfc1d640ab895a) (ReplayFast.packedGroup 6 0x4c403280050245019607d8065010a0a3c03740659886185430d80050a56019c07a828f110e110c224815d00ca03ca07acc2501e903ee621861b000a019c07d811d097a12c41c283e681f7019c22a8c430c2a001425c83a11ab6130410983e681eb147407f40db833220aa037c005110e06442958c430886185430d861302f215ac5ab8c1d01b6188c1668d3b025e01bc0a340db800a221c295843310e102160028085085e142406d80f505660d5438640db8a56036c07d87db16821f82042c0050a56019c28e8c4301fe2eac30d84bd010a0e1444382b30e2503fe002852b18862eac30a80db0dde260c3e440f580ce12f4295851d08921834217838501e903ee295862301eb23ec5a088d681ab2c8424d8b0e80cb12f4652823304ae17dc03284c10e660e740d18c22810b140c41f4067810a019a068c4630e7102160018084816f31ac16885dc810b0a6c042829510610216295808502ba0bbc21f8104810b03440428745016e2ffc04281b901a202142a280d50a2d038e12f802081ab10fc10840d197fe02de04287ef010a1514002822a810b0a6404240ab891a16f42ed873d18d5021604280ab024102be0b28020810b02bc002827d010a02dc42e82b30e5902160428005015e10e43a582b3111902de057800504fa0dbc0e68191010a310c30d86130ad62d5c05b80d10cd6226c33480e281a30acc08040b7815e001413e8c2506dd02be14d80af010a001406840af889206440428c430c36184c2b58b57015e0acc158856501aa02dc39886430c8204bc39740d5889202bc15980d51ac2107206ac0850322112405782b30aca02de621861d0bb2186c2da86150b52177c07a40af9886184c5ab861b0ad611240028191016e035405786610cc6218c0e680e3825e221a06acc430c2a001408540b7984a11240028d610249021614d80b717fe0354042801301c614ac14e814b0eee1da462186150c36221c0bc856b091e04244c640e3816e2ffc06a80130266202c14e84370f6e1da206ac0b7026e0a6c06a40d9934a0f8c4f740d5816e2ffc07180b717fe035428d860f089215fc21580ff01f6216437b81110fa1035605b8bff026603541b7829b1aaa21b206ac0b717fe04cc13e80d501b21edc0a44085816e30945ff8145010a02ca0a5c29d08561db20a4c29b015d02160998084828b358405b4085901614ac009814501b202141f241459aaa202a09bc2bb182d04ce22082348263000c090412d8fa20ad437b40b78006048405b8005025a1934258829b0246151c443856f0bbe33641758387026104b60968005016e305c258829b056e34bc443412d887e04b2098c295053610ac41a412d800a04ae2248125852a0a6c0f64123852a0a6c21b8832816f309405580b702410476621811d0c29048614e846e816f0014326843f000a310c30a85df016e112208ec0f30891033e29a8208816f033c16d80b68217177c16d88868213131419e41018e961d541c5875281eb0bdc21c872b07260bbc16d8463068e0ccc19440f399a60352049c093079503ae1df8c9e80db115c03640b384aa0aec63a86dd0165038e3e982b50df1036e15982b10dbd036621b80d581aa0acc15886e081ab1f3c15a86f4815f02bc37940cf910e0acc06740d188722202067c0db110d02de057841d0de502be15a82b30f9902ae0018058813b1094173409b8fde0af2040c33f19590186002809a80b30a7400287b8807f123c24887c0807700ec1348169092d009e01f899a800b009c0028cb3013a0162023c447174900160138061000a09345d38bff018a011a030c005015e02ac04080608157009c2a080aa8103009c0028ba5088e033a030c0270a82112c06880b70aa1009e0028c31004e0184001805901022542034c41f0449010e0eb8628804f016412785d3187a205c0628027000a03ac023402780b2093c40b896900c200140348027008501a60308059187a02ec4b4800300d1011e2a0854d03521c02021c2f90086011a02ccc3d049e205c2e9816700b101de182807681a3001412682a30509033e0678bfe8157093406487010ae202aa067c541049a0a8c2b8828480d325440848957123208bc4944061901a01a2013c5430c8a0b1412685d302ce009c61e8b87015a0174030814f028a335c5f28469050a08ec0d484b6816f06a45ff40b384fe0aa2057cba7000902ae5ff800480d310fc034407990b623744154069800a01e4390800300d101e6002824d04d205745d380bb000614ac2a486151272177c24a8c6b09f6170c1e2892280d3174c0ae80690a5a133c2244071891a127a034c5490c2a177c5d5842718d6133a02cc735004e316201cc9f90d4a0c8c26f40278116072c4d540199332137200bc75f15f204dc154400f854e26ac16340058006149c00b80ab08ae006434d814908ae149c34d824f0ba62e1c03c808f067208a403e8c3d0226059c00389690006019c17c80050072128c27381a9001e122c243844d07ee016200cc24f0ba6059c0cd8c3d002e001c00180ab102e115c2938b870292041c03e808f000a006465980b1062211d425f848701120d4c1a780710166009c20184cd03a201a448184c7015d01a6034894c816713342ad80af815e03f413a40af95de2bcc18c8a248133026457b40ab802e0276127881700c102660788ae6810f023c68f4077891a)))) (q (q (ReplayFast.packedGroup 6 0x358a029c00900a602cc02980090f86031402980c980122542062c05300f200245d989d6816f0a5c43240b3852e227203cc0790166002415240b380f2014c00489ce8157002400940a980121d12049c399023901e61cc8053001201e444e84390e76225a03cc05306be002421d839900f20ac41bd811d13a901e6410873b104501d623c8c631349014e004805300f2253c4a185630126019c03a884d015211dc08e894a80eb01d44a140938a9e024a054c5210ad218d434840938012014c03c894f1286158c4268521129601ac49640798012355c157407580ce01d4218892080eb1b544a740678a3e14844364009801204d4001806700120a64180405d8562040200fc3b50a6a118c03a4011856608fa004c00900ba019c04e800900f2329462940098a82007c5cd84471966019c03c8009012600440548c25013902a665980670a822e6c2238009082e02cc17883c30b8e178c65d80a906822052008c0670a82007c6598b9b088e00240558092801309340048ba7002205a45ff4093803e019c03c80b7013a15042a68b9b184a105c0498457059e13a4313409385e2024c2e385e3081a1dd433e8762816f15045cd844700ce1ea2059c3b5052e21d2055c29710d1027605b8792807b0bc40d0401f803e00f45d38bff0006057405d85411736105c48e834b05e20dd44a9407580ea03dc0788cbf18d101d61da847b173e175c077834880af14cc26380ab0bfe13740cf80da8077098409840258a66131c02b843c803f0094033803d049a2e9c01d801f049a15042a7801080af02ac0cf8b96807b009403c803d184a02da01ecc2500ce1e4a01cc4630a6a2f8c5ec401b935e065c2e34009849a00e400d826d00121c045dc8bcf0506022c0724039849a2ffc5d380cb018a2da4380402598a624dc03a8067004a15045cd844b049a135412685410a462ffc5d383b3019600f45b481510ac20a12012c0fb0a9e01d43908c5300ae02cc2a08b9b00ce011420b851d004a133c392833b125d009620b80ff05de0bac63585dd0bca172c2ec8039004a1d4444f80f10a660322012c4171856009201cc719013a244a012c4b908b20d941ad8025061600e207fc4990bca16dc2ec832b01fe0c1404e872481ff15d45bd40c9860a0fba059c5411736105c03380b30f7a123463585dd0bca17a42e480c90f560bc459983ca81931ef412685410a9e1ec429c8305094205ec38080c9001209b2059c5411736105c03380b30f1e1e64178811118d502ce03387210846268c2a785411736105c0338b7b05de0bac28e881b0166175425c845908fa0e3c18a832306ca0d6c012830b143503ee03a805718a6019c07f810901f61fc44a4891f151e011421a82f1093217942f385b70b160cac0d282310936251207dc0fb124e10ec17884990223179464a8ba681f710ec1cc804501f6321417880e1124503ee3f580fb05e2326a084c0ff18a6019c3ca878f0f36040e178842d0b6217540a440ff98a6015c03a80ff0fe22524311894681ff019c07f87210a3a10ec08481110bda1ca40a081030a9e24ca088c51d0732087c27085fd0bbe25e44c1872682131fe408487f681ff1c84211851d13461e543cd807788761b5203ac05718a6019c03a8077016f0a5c42440778ace1d9c3c7879901820bc46308c6a80eb153c03a8297108e213c29a815b00ed01d6033854f0a822e6c20b80750ace1d9c3c887990a6a118c63583050bba179c2e5859f07de0fa4077826480eb1e5414b884a80af05745ff8c5300ce01d200dc01b002300443468bb70e010046141828100ae0042059c1030f41020604b821a80f333d4253806781fe019c5d98d571281019e033800501fe0a6403c825512b6255c040826110a901e614c80670a8202cc6598b9b082e111c0a5800504aa01e405b884480f3001413080790222051a05bc14704920d2c13188468167001405988890532019c059826112b2255412a8081899202dc63d808081670a640a6800501650536033826104aa15040a68079128905362a0826100f204244a940b3910e212c0c880ff04e202cc2dd85a1053d04c663584c710b620ac2ee85df040a2d5c2fe89a509b61374233882c8167123c262843b07320e5409881830cda1194169406780ce35340338d5f0a8602ca0a2c14501ee080a0a2ca8b01e22a32091c16500ed019e09a80671966048a033c1350a82355c00280ff0a3a05145cd8417088e052c2b485eb0c6a06b40a38c15098a0444299818b191a019c0ca4111924624bc42782f10182336c1da8110828f24944a98931110e0bc40608146829724cc4938955026e25620a4c43501eb0e6407a4147876a04442064145826a048e49b8d571276048c49f41378a72336c6328d62826b03fc4a0413385de083c17b411182221792091c3990245033e1cc80ce82630e6423c860509b504be0b2843c82570bc41b8412588c60612033c48d00cd048e28e811d898e329a088c5c9078d042e5ea840c82130e6437d41058732012a07fc0ff05760b2c07f410182ca147427e40ff8eb2001414e879281f7334c3f540f599960cb206cc5eb0c6a0362079c2c7026a335a071c00301c62ecc09040e389621a8c1f3408586262d441c48cd680df11741ac874080cb07ac403405980ca016403284b480cf038c5414065887e000c033806508b214945b5812a80cb) (ReplayFast.packedGroup 6 0x1de2019c28d052a0004002887f01be02e4005800908520c14019845300a6012402380f915ae243c52740498016002400280b910fe0c14019845300a61d3c56b40478172001443f8305153d00ce22682d501ae007454e403180620a3414a82910e06001436d403180121c5c14d829d0dde001436740018026002c004813f0006035c00080310e221c2c38486ef060a030402340318002002c09f80130006035c2a984170012003c0188bb300660acc02488cd04b22382024c0090026000c005813f01ae0004007855300622ecc01982b3082e012446a825911fd012600480130006002c09f80d70002003c1828047953e011600484b30102258c188808d01d202d2019c83d106a20fc18284c7153e2c345524031801204fc00980030002003c00580d7006220f441a8765060a011454f808113f500c600482970f05003e05f80bd10650006146800b027e004c00180d70a9a14a42a98417001e00c443d86f710ce02fc28f800110fa131c5528033161a35341e58a9f025a0c5465340338b8217145ab855f033a0adc60b87d08003000c00586f7027e035c0048239184a085c15c87d1175a000442c4031827e004c001828d10d20a34009800300620c144424031876a037c00580130006154c20b854d0a520a341f685cd0b8632f437c400f85220a34366877501f6003c3b540138016002404d8553027e153420b85290026001401482910da21e443cc878f015232f418283b50355004e0098029801222b2009c28d0de22114423884f001f0ed465e80df060a06aa005c0130136003c03e800b00521114004808b01d20daa016c84900120a34456400b8026026c2228009001e022c074807d0016013c1b5400b8026026c2a6850f04d204fc22b800b015a06fa005c01301361114004800f011603a400583110aa6028c23f820d0452104c10580ed0132017c197855b01a9003e004800b0026026c2a980a30a9a143c23f8457185200b402d803100f6029c052830d09ee0324065800f04d100c600484570016004c04d80a30a9a30a4016875f0a1e00c408f8a5106d500c65d6811306ae09ac1d684eb019100b608d802d01420132009c00b08ae0b2c16781b3186e08340098cd7027602440a9809f023e07bc0fb800307ee039c1b3401385960b3c61b800b014e068a005c4570012020c047807f011a002c1bf8175073e0df401981b300263534036875f0062153402385070ad9011e0ba8415089a12fc4bd40318066023c041808d001605d40098d4d073e115c25f8c28802700cc004808d00160b3c0478083000604840d98417043a0e7c0ba838f0062011c084801305de13842ff85b3065a01143dd4031806600241658031088a1d341b540338062002c1cf808f00fe002404d854d0a1e012412280c9016209a41358033001f033400740498016115c04d8009027e148c018839f00fe023c00284f704860194313805503760784077403180fe01ba005c07f011e115c0048031010e1534165850f001e189c2d380c70092013c00581d303c2072a063c0c7006211141b38c7f19ad031e00480310a9a021c165808f0a1e003c2d384570c4e04fc03f80c703a603241348597019b078c5ac40c98012063427b825a818f01fc04781170606090a018c0310137026c064403180fe033466b8003082e0e24234844d0a4a25ec06380e11a9a00c41b3806f975a182c607403188ae0f541e68c0f023201bc01840e1859e0334085804f03d20d9c1ea8c0e818f0b3c11c80c70025021e22b80090a4611142a9813f010e156466b800318fe0384056cbad0159038600180ff06cd028e070854d0a1e111405182bf074d028e22b800901e6022c05140e188ae153428784450552041c051c475090d008e5e287e30946085c28680230092182c05140438e2a131c3884025923e010c4028c25004a2612021c00911a2010c158886b000a0442021c0e110d614844c380431309045662b85d109b9044614887aa81c3000c48f4025930e262c07080251009038628e80e10f56001443582b1008705940214025930e044401287aa8223131c2998191182e0adc00c898882170b3c165820d0481042648882910f8d01361ab804d189103f636980bd0ed502e605c89568033317431c856b1a5625fc00c8114800f093c61e85d3193a001c1b540b98006228c004828d1215009e1cc80b9004e17fc07e85b3065904060fc80f9060d03fe09381df05f1026e002809a81f70a44146876c81cf0f54401401d810212cc1878963003a039c0c040ef830e055400740678a3a019a076c279066101c6263853716ae17a462b827700e103962f8896f064e0c6c51340db88520a22068c78d051a1de204dc009013502b608f811b015a2452064c009045502de08589a48167106423183b5050e157431a863b0b8617640768ca8815705940b08841000a1e32054c77b01be1e42040c311061e01fc1fd405381020c3a017c2b301a100260178009000624e2023c0b70f4d00be0298009055e014c0238009002600bc67a407983aa187c18e83231651004e009807880a7014c004893880eb118c1cc807480a73534023c04700120a643a240478532014c0238cb30191011e14c8047001224b449080090ac63574426404780a6002402389c080f302cc3e1405380a602ac02980a91766014c03c800906a1031629a873f1172)) (q (ReplayFast.packedGroup 6 0x1d8c62287b3184a01042318ba50f12143c3e2803f004231ec2f94035802a006c5cd8529188a2e9401a88e311fe23e43f2846302c6241c6568b2b0bba24245ab8c5b184500d6145801a805f0054203801a804301043e280170f8100565cd850d0042073c00d825d0366037401a80d3002a114c022402b8aa6128c01582ce8043006c5d28021051a2352010c01b188a2e940d98021051a1c42010c5210566183c2e48d0d003f0a34471401b80062212007cb9b0a1e02ec135800f00422212007c553001e128c00f400f988a00bc00d800f1736143c05d826b0aa6143402f81cf07ba0bac146803680a30144167405f90ce25dc253897300760adc60b812f100100de43e887900c602da017c01b0176007c3f180211736143c135850d188a0c1401781cf07ba220423680630966108459f402f860a21c443684c700a612340c28023072a2204230838f10ae009622a848280430a34007401f80362e6c28780bb04d6007c0868025004203f2012c0bb006d007e00f800f1736143c05d826b00420a3436640218522003a00fc01b001e2e6c28780bb04d614340e4828d05221daa00dc0c1003e006c0d98b9b0a1e02ec13580bf036e1bf200fc0c1003606cc5cd850f017609ac62280bf0ded006e0078b9b0a1e02ec1358c450036030444080210eda05f448b801f110d008662287e310fa21e41788104803703041da800f1736143c05d826b110210642318b910b9e175c54b400f988a2e94007801b00ca009401780c30e161c5401080610e1900860078ba5004a006c01780c30e2a3114385804300ca2e6c28780bb04d6017c29480210e0e043c09186de805f0094017801b174a02f4384402580ca00bc0078c45174a06cc03588cd11b2014c012406b8182006a032c02f00362e9406088d4805f2e944778b9b0a1a02ec5d28633039e072400d800f0a52311447588f3005e014c45e402f898e14841cb811d005e2e3200dc00f1736143c05d826b0a5214346228ba5107a20fc263801b039e18cc440883100c631c200dcba51736143c05d826b10662e945cd850f04d620f46228835036e20ea007cb9b0a1e02ec13585290aa631145d284a3001e20d441e876510760c14032801b106501962a984a3006f2e6c2868c45174a00da007c553094602ec5cd850d188a2e9400780378c660f7449a8ce1006d003e5d280c100ca2c5c0074065974a030446988d5188a233445d8133004a06cc007c00f0e11006e20d82f10035018626380b2801f2e6c28780bb04d62e94007405f9076030c387405b825a0ac415986e280b3242418288e680af15cc17782ed11a5015621087fa80a7108403a404f891a02ba01dc03b18ad013628e81768093002440e404780122182022c129059d01063cd804100121e2a020c28d00061dda01dc48d098e18d431b86390bbe176c448403984b20092019cd4509b900c617583b08047131c1558a9909b50086179848d081a01042ef80d8803f1cfc45c818a8033057c3b2875b02ca1e1a005c09b0016000c018400b8032129400540199766026a00bc4c50031002e0028007051a0a544454001800e0004005828d052a0a4444a80050f7d002e003828d0015004662b88b90385002e0058001000e212c00482910ee2004410b854d0a7e21dc06f888f121e020436540118002002c003884b111e224c263854d0a7e21dc06f8009060a146456b8b0d15cd002e002800700020a440018794800f000400488eb00120044005851d002e001c212853508c6007c454802100c21c142bb823e804300243ec84250a3a20bc0e0816510362e8c2aa85cd01e203dc2cf84ff07d5005e00b800680271e2c002883e800f00440098006802f0044003800100120f8421284630042154c2a6850f003e263c45483d308da005c0a24021839a004428e8009004600843378671116e22cc01d806a8043008c0108005001220ba011c009116e015c459402180121dea008c003000e011428e854d0a7e0024008883d11c60a5c01984630f12235402387e5056200e2008c007008a153429f8009002220d414b8023091a147400480930042239c0b28c250fb9008e00486770cf60ac401d87dd184a239a008c463000e011428e8553082e0024011830502660314092890d00921d943be8011162e1b3a024c297110d008e2318001000e01142a6853f00120c1409980c5024a243410b8081168a0b8401188c6808f154c20b854d0a5200246128c1709a20adc0068cf6808b002447640078136011400380310322002442080b90a66241428e868b0d0e026c02387e9184a08b448884c7007603aa023c009000e210448280b9091a02ac1588020800f0024003809a808b0024071400d87260032019c43108c614d468680330b8603c42d54033978e3432009c001001222ac1038d4a8017002445840018002004c0058445001230e4222888a8017004c0054031801204843ce800902420342009c001088a000c04d400b852a0a6c005800900b220ea000c00b001200cc0238005000201643034001808e0014019800b000200c40048841017a004c06b8009063e23a405c844d060a011454e4013801600040188047000a00240198841017a23a405c845300a60c1454f80090e9e0dac023801303fe182a023c0330002002402381210efe1e32023c003002500ce0008013051a0a5414880330006) (q (ReplayFast.packedGroup 6 0x345d9802c80030004003828d0016214c4268399001e213a005c007051a2224003828d0016220a007c4c700e22cea005c007051a002c00088870206003c2a7801310dd003e29b80130bc2118c43d400d808a00ac0034001800e0a34022876f000e0a340058881196600240068001109a211c214830501be003c0db8844801f111c297801d15a50006003828d001622040078447000200342518cb3110e1244033853b003e005444d887910da004418283b504e60db200ac01310e204dc43e4013807601c415b85fb05920874019400d8002001c146800b094622046598045109e21ec4508897002a14f4223886f05e20ed4443801704e60132003c00d008a00243c480070036003400484a3121223fc01188f9020623540098021002a105c01282ef118a11641cc86810d66148c0228b6b08120062012c0250b6216cc2ef849904c215f2012c00901ea17542ef85888047003400d8013004200540048cb3088e235401188e311fe0a4c0b28d4d0fc9008e022800d0036004c0108009002a111c46a80c1196614843c08ca90f0e171414982610c51008600488b280370034009829b0171006629086251752329c6258143027a03dc23281fd00ba2f02006c01300160034010804500121e0c0118019082e006c65982b3017a001c00484a3004a238411288d2804b0024246802511ce236401e8cbc804b0acc004802502562332012c2b30a4214e40254023803632cc00488ab115206dc458401b9966001c004844708a6003c5cd80471156143425183d9116e00c4458400d80260084159800b0a42001c004800d008e0124251814100ee22da006c013004202f40058007008a0024011854f001a1e143c08053008200fc3c3400d8a9e001c00484a3001a1344475800900360092011c00b000e004c00c841700420acc29080090046128c013803911ed009e04988f28043004c005804f0042008e02280090f05008629180070012128c014800d04021c3c3868715008600dc68b854f0e11003600c8417000e128c00480270a9e00340108902801b002401a800d1182237c17783b0801b002401a800d005e008c45e402f80120bbc017403591fa239c09988c8804f002401388fd12062364464848d0201009e004803511ee234c46184c705da009a01ac5210a66131c21e82610069013e0058523000e0024659804f0946014438288b7116222ac0448429114e0bbc17b8c6d07910146005804f1966004c0048019088e0144387870b036e1c22028c00b0026006422380071966148c00482cf059630dc3a38227036a0afc3a680ff038a0de44e88085097605d402b404f8016148c0038045001202743678747059e13a425340258fce0094481401b8012014c00d80208097131c01a4013801220bc02280090eca001c00584a3002620f441d8be3007501161488009052e20da015c28d0edd0096158804e803f130c68c400f974a31142a98019003e128c001800f106a0a443b6400f8aa6007c00184a3003200540078c45174a00940228764804b154c00f800309462e94612802b02e20a440af80da803f000c00c8ba5009620ec00f8019174a012c00a84c7188a20d4246805111020c140118395030a0e3c41884610049014600c8ba5002a3114029883480972e94622800f002a007c0258051008a0054263848d0a3a00645cd8529188a148c01d8395056e216460b808900b600d2028c019002a003c6228ba5008a21e2025c04501f5007e001801f003200540078c45174a20fc022c0df060a10a400e8ad30e9e2a7200fc019188a000c43e4019808a006400f825d173614342a98c45009603741ee815919c607d41d4807308da025c18780788097007c0228c45174a0144146804a80a3007c022801904ba003c5d280510366035c02a8d2480a3007c022800f188a2e940284055952a0bc41a6405184ba01cc2368aa313a20a341878059167d012e473841f11b1011614b80450aa6003c5d2828d007d01162a984a3174a0a5c1468786807f128c612805d0eb500662a98045007e31142598ba509460054612825d003203ec470401984ba0c141468171003210a45814045807e007c5d28d24807f0bac00f8015001e2e6c2948c45174a0a3401f804b0fce0ac409c81650cfa17ac2f3859f04ca092c022867d0bce163c0b282b111ce12340c8805902460cdc25084cb02fe160c5b18bd30b2a071c0ed81d9012a088a025cd4d003e00fc022c297008100fe61282cf174a31142a9828d09460144259825d02e2006427680e4803f0a3400f82eb002a00fc02280b7009611841c7848306ee115417c4045974a23b201fc01f05d600546228ba5005d00de38580530e1900be2638021081a17742ef8b570bfa0452010c8e100a623da00fc01f174a2e6c007828d002a014c010802e806b327c2b486e6805f143447b81b301ba1c3c46982b300d1008600a84c7051a135c5cd85290aa62e9401d8123094e0adc60b87de803f0a3426b80150aa631145d284a711c200ec15b8c17003704bc3ee4015988a003c00d801500421f8c01a89b3005e007c41089a9182e0adc01b402f9a9a209a00fcc45003600540108ba513661484017839900aa007a017c191173614a4622802f182e0adc00b89ad006f1084067403580ba26ea010c01b001e2e94010805d11fe0a2c3e04021806a2e6c29480150f7a) (ReplayFast.packedGroup 0 0x400180050f26001c00482911159001e00180018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20218 : (runProg 6 (evenMask 217) (s20218,get4 s20218 0) p20218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h45 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h109 h114 h115 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20218 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z5268,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),Z6752,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2225,Z3829⟩,⟨⟨(R u71 Z324 71),(R (R Z5390 u45 45) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1389 u92 92),Z6911,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2491,(R Z4349 u115 115)⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5495 u114 114) u117 117),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1763 u114 114),Z7547,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R u57 Z2948 57) u61 61),(R Z4948 u117 117)⟩,⟨⟨Z940,(R (R Z5765 u45 45) u109 109),Z940,Z940⟩,(R u71 Z2013 71),Z3458,Z5093⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5298 u114 114) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1203 u32 32),(R Z6790 u80 80),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u36 Z2247 36),Z3868⟩,⟨⟨(R u71 Z364 71),(R Z5409 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1484 93),Z7166,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2637 u52 52),Z4582⟩,⟨⟨Z705,(R (R Z5611 u32 32) u114 114),Z705,Z705⟩,⟨(R u36 Z1829 36),(R Z7780 u52 52),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4984 u32 32)⟩,⟨⟨(R u28 Z984 28),(R (R Z5793 u45 45) u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2070,Z3583,Z5139⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5325,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1231,Z6859,Z1231,Z1231⟩,Z2269,Z4077⟩,⟨⟨(R u12 Z456 12),Z5457,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1584,(R Z7225 u52 52),Z1584,Z1584⟩,Z2825,(R Z4686 u114 114)⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5630 u32 32) u45 45) u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1928,(R Z7828 u52 52),Z1928,Z1928⟩,(R u121 Z3048 121),(R (R (R Z5030 u45 45) u109 109) u114 114)⟩,⟨⟨Z1023,(R (R (R Z5826 u45 45) u109 109) u114 114),Z1023,Z1023⟩,(R Z2131 u109 109),Z3707,(R (R Z5178 u114 114) u115 115)⟩⟩,⟨⟨⟨Z247,(R Z5369 u117 117),Z247,Z247⟩,⟨(R u28 Z1299 28),Z6885,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2401,Z4269⟩,⟨⟨Z535,(R Z5475 u114 114),Z535,Z535⟩,⟨(R u65 Z1700 65),(R Z7285 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4927⟩,⟨⟨Z877,Z5715,Z877,Z877⟩,Z1974,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5065 u45 45) u109 109)⟩,⟨⟨Z1106,Z6030,Z1106,Z1106⟩,Z2189,Z3778,Z5215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5272 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),Z6758,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2234,Z3835⟩,⟨⟨(R u71 Z329 71),(R (R Z5394 u45 45) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,Z7048,Z1393,Z1393⟩,(R (R Z2505 u80 80) u128 128),Z4362⟩,⟨⟨(R u93 Z631 93),(R Z5500 u115 115),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1802,(R Z7562 u52 52),Z1802,Z1802⟩,(R u121 Z2953 121),Z4956⟩,⟨⟨Z964,(R Z5770 u117 117),Z964,Z964⟩,(R u71 Z2021 71),Z3505,(R Z5097 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5307 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1215,Z6801,Z1215,Z1215⟩,(R u36 (R u12 Z2251 12) 36),Z3876⟩,⟨⟨Z387,(R Z5433 u32 32),Z387,Z387⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7190 u80 80),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z4602 u115 115)⟩,⟨⟨(R u7 Z714 7),(R Z5615 u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u36 Z1839 36) u52 52),Z7800,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,Z3018,(R Z4988 u32 32)⟩,⟨⟨Z1000,(R (R Z5802 u114 114) u115 115),Z1000,Z1000⟩,(R Z2077 u100 100),Z3620,(R (R Z5149 u45 45) u109 109)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5344 u32 32) u45 45) u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u57 Z1239 57),Z6864,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2289 u100 100),Z4126⟩,⟨⟨Z476,Z5461,Z476,Z476⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7267,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u63 Z2836 63),Z4722⟩,⟨⟨(R u1 Z823 1),(R Z5635 u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7847,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z5034 u45 45) u109 109)⟩,⟨⟨(R u93 Z1051 93),(R (R (R Z5833 u45 45) u109 109) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R Z2161 u46 46),Z3713,Z5193⟩⟩,⟨⟨⟨Z294,(R (R Z5374 u45 45) u109 109),Z294,Z294⟩,⟨(R (R Z1336 u92 92) u94 94),Z6889,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2432,(R Z4289 u114 114)⟩,⟨⟨(R Z544 u76 76),Z5479,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1706,(R Z7393 u52 52),Z1706,Z1706⟩,Z2917,(R Z4931 u114 114)⟩,⟨⟨Z895,(R (R (R Z5728 u45 45) u109 109) u117 117),Z895,Z895⟩,(R u7 Z1981 7),Z3331,Z5077⟩,⟨⟨Z1118,Z6726,Z1118,Z1118⟩,Z2210,Z3784,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5285 u45 45) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1167 71),(R Z6762 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2239,Z3854⟩,⟨⟨(R u71 Z333 71),(R Z5399 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z7145,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,(R u57 Z2518 57),(R (R (R Z4439 u32 32) u45 45) u109 109)⟩,⟨⟨(R Z678 u46 46),Z5506,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1816 u100 100) u115 115),Z7605,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R u121 Z2961 121),(R Z4961 u115 115)⟩,⟨⟨Z970,(R Z5776 u114 114),Z970,Z970⟩,Z2038,Z3545,(R Z5118 u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5316,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1222,Z6811,Z1222,Z1222⟩,(R u12 Z2255 12),Z3880⟩,⟨⟨(R u65 Z422 65),(R (R Z5437 u32 32) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1518 62),(R Z7196 u80 80),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4622 u45 45) u109 109)⟩,⟨⟨(R u71 Z742 71),(R (R Z5621 u32 32) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1893 u45 45),(R Z7810 u52 52),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z3022 57),Z5009⟩,⟨⟨Z1009,(R (R (R Z5817 u45 45) u109 109) u114 114),Z1009,Z1009⟩,(R Z2082 u100 100),Z3653,Z5158⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5348 u32 32) u117 117),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u121 Z1270 121),Z6869,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2294 u76 76) u100 100),Z4150⟩,⟨⟨Z486,Z5466,Z486,Z486⟩,⟨(R u1 Z1663 1),Z7273,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2874 u115 115) u117 117),(R Z4908 u32 32)⟩,⟨⟨(R u65 Z847 65),(R (R Z5641 u32 32) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1959,(R Z3121 u92 92),Z5039⟩,⟨⟨Z1078,(R Z5848 u117 117),Z1078,Z1078⟩,Z2173,Z3722,Z5199⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5379,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,Z6894,Z1341,Z1341⟩,(R (R Z2451 u109 109) u127 127),(R Z4319 u32 32)⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R (R Z5484 u45 45) u109 109) u117 117),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u36 Z1726 36),(R Z7469 u80 80),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2928 u128 128),(R Z4939 u32 32)⟩,⟨⟨(R Z912 u114 114),Z5754,(R Z912 u114 114),(R Z912 u114 114)⟩,(R u7 Z1990 7),Z3384,Z5081⟩,⟨⟨(R Z1127 u94 94),Z6740,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2216,Z3801,(R Z5240 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5289 u45 45) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1174 71),(R Z6785 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2243,Z3861⟩,⟨⟨(R u7 Z343 7),(R (R Z5404 u114 114) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1409 28),Z7151,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2586 u52 52) u54 54),Z4562⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5606 u32 32),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1822 36),Z7624,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2965,(R Z4980 u32 32)⟩,⟨⟨(R u28 Z975 28),Z5786,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u36 Z2047 36),Z3564,(R (R Z5122 u32 32) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1226,(R Z6837 u52 52),Z1226,Z1226⟩,(R u36 Z2259 36),Z3884⟩,⟨⟨Z436,(R Z5441 u32 32),Z436,Z436⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z7200 u52 52) u80 80),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,(R u126 Z2812 126),(R Z4654 u115 115)⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5626 u32 32) u45 45) u109 109) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1921 u109 109) u117 117),Z7823,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z3032 57),(R (R Z5021 u45 45) u109 109)⟩,⟨⟨(R Z1018 u92 92),(R (R Z5821 u45 45) u109 109),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u121 Z2117 121),Z3663,(R (R (R Z5168 u45 45) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5364,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6878,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 Z2391 126),Z4182⟩,⟨⟨(R Z490 u76 76),Z5470,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u65 Z1692 65),Z7277,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2888,(R Z4915 u114 114)⟩,⟨⟨(R u65 Z854 65),(R (R Z5647 u32 32) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1969,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5052 u117 117)⟩,⟨⟨(R Z1098 u54 54),(R (R Z5864 u115 115) u117 117),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2183,Z3762,(R Z5209 u32 32)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5384 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1347 28),Z6898,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2475 u46 46) u64 64),Z4334⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5489 u115 115),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7493,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z2941 57),(R (R Z4944 u45 45) u109 109)⟩,⟨⟨(R Z916 u114 114),Z5759,(R Z916 u114 114),(R Z916 u114 114)⟩,(R u7 Z1997 7),Z3443,Z5086⟩,⟨⟨(R u7 Z1135 7),Z6745,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2221,Z3823,(R Z5244 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5269 u45 45) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),Z6755,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2226,Z3830⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5391 u45 45) u109 109) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1390 u92 92),Z6912,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2501 u128 128),(R Z4350 u115 115)⟩,⟨⟨Z599,(R Z5496 u114 114),Z599,Z599⟩,⟨(R (R Z1764 u100 100) u114 114),Z7548,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u121 Z2949 121),Z4950⟩,⟨⟨Z942,(R (R Z5766 u45 45) u109 109),Z942,Z942⟩,(R u71 Z2016 71),Z3500,(R (R Z5094 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5301 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1207 u32 32),(R (R Z6791 u52 52) u80 80),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2248,Z3873⟩,⟨⟨(R u71 Z366 71),(R Z5410 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1485 93),Z7167,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2710,(R (R Z4590 u45 45) u109 109)⟩,⟨⟨(R u7 Z707 7),(R (R Z5612 u32 32) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1831 36),(R Z7792 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4985 u32 32) u114 114)⟩,⟨⟨(R u28 Z987 28),(R (R Z5794 u45 45) u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2071,Z3585,(R (R Z5140 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5341 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1232,Z6860,Z1232,Z1232⟩,Z2271,Z4079⟩,⟨⟨Z459,(R Z5458 u114 114),Z459,Z459⟩,⟨Z1585,(R Z7263 u52 52),Z1585,Z1585⟩,Z2826,(R Z4698 u115 115)⟩,⟨⟨(R u12 Z776 12),(R (R Z5632 u32 32) u114 114),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1931,Z7829,Z1931,Z1931⟩,(R u121 Z3060 121),(R (R (R Z5031 u45 45) u109 109) u115 115)⟩,⟨⟨Z1027,(R (R (R (R Z5828 u45 45) u109 109) u115 115) u117 117),Z1027,Z1027⟩,(R Z2157 u46 46),Z3708,(R Z5181 u114 114)⟩⟩,⟨⟨⟨Z267,Z5370,Z267,Z267⟩,⟨(R u28 Z1300 28),(R Z6886 u80 80),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u63 Z2407 63),Z4271⟩,⟨⟨(R Z540 u76 76),(R Z5476 u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1701 65),Z7287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2908,Z4928⟩,⟨⟨Z879,(R (R Z5717 u45 45) u109 109),Z879,Z879⟩,Z1975,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5068 u115 115)⟩,⟨⟨Z1109,Z6713,Z1109,Z1109⟩,Z2194,Z3780,(R Z5216 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5275,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),Z6759,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2236,Z3837⟩,⟨⟨(R u71 Z330 71),(R (R Z5395 u45 45) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1396 28),Z7050,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R (R Z2506 u80 80) u128 128),Z4363⟩,⟨⟨(R Z647 u109 109),(R Z5501 u115 115),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1813 u100 100),Z7585,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2955 121),Z4957⟩,⟨⟨(R Z966 u115 115),Z5771,(R Z966 u115 115),(R Z966 u115 115)⟩,(R u71 Z2022 71),Z3515,Z5099⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5308 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1217,Z6802,Z1217,Z1217⟩,(R u12 Z2252 12),Z3877⟩,⟨⟨(R u65 Z415 65),(R Z5434 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7193 u80 80),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R (R Z2717 u100 100) u115 115),Z4610⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5617 u32 32) u45 45) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z7801 u52 52),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z5004 u45 45) u109 109)⟩,⟨⟨Z1003,(R Z5804 u114 114),Z1003,Z1003⟩,(R Z2078 u100 100),Z3644,Z5150⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5345 u32 32),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u57 Z1244 57),Z6865,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2290 u76 76) u100 100),Z4130⟩,⟨⟨Z483,Z5462,Z483,Z483⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z7268,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,(R u63 Z2843 63),Z4904⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5638 u32 32) u114 114) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,(R Z7852 u52 52),Z1951,Z1951⟩,Z3105,(R Z5036 u114 114)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5835 u45 45) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2162 u46 46),Z3716,(R Z5195 u32 32)⟩⟩,⟨⟨⟨Z295,Z5375,Z295,Z295⟩,⟨(R (R Z1337 u92 92) u94 94),Z6890,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2434,(R Z4291 u114 114)⟩,⟨⟨Z545,(R (R Z5481 u45 45) u109 109),Z545,Z545⟩,⟨Z1712,(R Z7461 u80 80),Z1712,Z1712⟩,Z2920,(R Z4932 u115 115)⟩,⟨⟨Z901,(R (R Z5730 u45 45) u109 109),Z901,Z901⟩,(R u7 Z1984 7),Z3335,Z5078⟩,⟨⟨Z1121,Z6731,Z1121,Z1121⟩,Z2212,Z3786,(R Z5237 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5286 u45 45) u109 109) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1169 71),Z6763,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2240,Z3858⟩,⟨⟨Z334,Z5400,Z334,Z334⟩,⟨(R u28 Z1403 28),Z7147,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R Z2581 u52 52) u54 54),Z4514⟩,⟨⟨Z683,(R Z5599 u32 32),Z683,Z683⟩,⟨(R Z1817 u115 115),Z7607,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u121 Z2962 121),(R Z4962 u117 117)⟩,⟨⟨Z971,(R Z5777 u114 114),Z971,Z971⟩,(R u36 Z2041 36),Z3546,(R (R (R Z5119 u32 32) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5317,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1223,Z6813,Z1223,Z1223⟩,(R u36 Z2256 36),Z3881⟩,⟨⟨(R u65 Z424 65),(R (R Z5438 u32 32) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1519 62),(R Z7197 u80 80),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4631 u45 45) u109 109) u115 115)⟩,⟨⟨(R u71 Z745 71),(R Z5622 u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1897 u45 45),Z7811,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5013 u45 45) u109 109)⟩,⟨⟨Z1012,(R (R (R Z5818 u45 45) u109 109) u115 115),Z1012,Z1012⟩,Z2083,Z3654,(R Z5160 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5349 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),Z6874,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2386 126),Z4154⟩,⟨⟨(R Z487 u76 76),(R Z5467 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u1 Z1666 1),Z7274,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2876 u115 115) u127 127),Z4911⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5643 u32 32) u115 115) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1962,(R (R Z3123 u92 92) u128 128),(R (R Z5043 u114 114) u117 117)⟩,⟨⟨Z1081,(R (R (R Z5853 u114 114) u115 115) u117 117),Z1081,Z1081⟩,Z2175,Z3756,(R (R Z5200 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z5380,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z1342 28),Z6895,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R Z2452 u127 127),Z4326⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z5485 u45 45) u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1729,(R Z7473 u80 80),Z1729,Z1729⟩,(R Z2929 u128 128),Z4941⟩,⟨⟨(R Z913 u114 114),(R Z5755 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,(R u7 Z1992 7),Z3385,(R Z5082 u114 114)⟩,⟨⟨(R Z1128 u94 94),Z6741,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2217,Z3803,(R (R Z5241 u32 32) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5290 u45 45) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),(R Z6786 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u36 Z2244 36),Z3862⟩,⟨⟨(R u7 Z344 7),(R Z5405 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z7153,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2632,(R Z4566 u114 114)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5608 u32 32),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1823 36),(R Z7628 u52 52),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4981 u32 32)⟩,⟨⟨Z976,(R (R Z5789 u45 45) u109 109),Z976,Z976⟩,Z2058,Z3566,(R Z5124 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5321 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1227,Z6856,Z1227,Z1227⟩,(R u36 (R u12 Z2260 12) 36),Z3885⟩,⟨⟨Z440,Z5454,Z440,Z440⟩,⟨(R u93 Z1580 93),(R Z7201 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u126 Z2813 126),(R (R Z4674 u114 114) u115 115)⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5627 u32 32) u45 45) u109 109) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1922 u109 109) u117 117),Z7824,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u57 Z3033 57),Z5022⟩,⟨⟨(R Z1020 u92 92),(R (R (R (R Z5823 u45 45) u109 109) u114 114) u115 115),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u121 Z2119 121),Z3665,(R (R Z5170 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5365 u45 45) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6879 u52 52),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u126 Z2393 126),Z4194⟩,⟨⟨Z491,Z5471,Z491,Z491⟩,⟨(R u65 Z1694 65),Z7278,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4919⟩,⟨⟨(R u65 Z856 65),(R (R Z5648 u32 32) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1971,(R u63 Z3231 63),Z5058⟩,⟨⟨(R Z1101 u54 54),(R Z5866 u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2185,Z3763,Z5212⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5385 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1349 28),(R Z6899 u52 52),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2477 u46 46) u64 64),Z4335⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5490 u117 117),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R Z1760 u100 100),(R Z7499 u52 52),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2945 57),Z4945⟩,⟨⟨Z917,(R (R Z5761 u45 45) u109 109),Z917,Z917⟩,(R u71 Z2007 71),Z3445,(R Z5089 u32 32)⟩,⟨⟨(R u7 Z1137 7),(R Z6746 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2222,Z3826,(R Z5245 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5270,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1146 7),Z6756,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2230,Z3831⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5392 u45 45) u109 109) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1391 u92 92),(R Z7038 u80 80),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2503 u80 80) u128 128),Z4358⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z5497 u114 114),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u36 Z1773 36),Z7554,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2951 121),(R Z4953 u32 32)⟩,⟨⟨Z943,(R Z5768 u114 114),Z943,Z943⟩,(R u71 Z2018 71),Z3501,Z5095⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5303 u115 115) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1212,(R Z6792 u80 80),Z1212,Z1212⟩,(R u12 Z2249 12),Z3874⟩,⟨⟨(R u71 Z367 71),(R Z5413 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1487 93),(R Z7172 u52 52),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2713 u100 100) u114 114) u115 115),Z4594⟩,⟨⟨(R u7 Z710 7),(R (R Z5613 u32 32) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1833 36),Z7798,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4986 u32 32) u115 115)⟩,⟨⟨(R Z993 u52 52),(R Z5798 u117 117),(R Z993 u52 52),(R Z993 u52 52)⟩,Z2072,Z3609,(R Z5142 u114 114)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z5342 u32 32),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1233,(R Z6861 u52 52),Z1233,Z1233⟩,Z2274,Z4082⟩,⟨⟨Z472,(R Z5459 u115 115),Z472,Z472⟩,⟨(R u93 Z1590 93),Z7265,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u63 Z2827 63),(R Z4702 u115 115)⟩,⟨⟨(R u1 Z814 1),(R (R Z5633 u32 32) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z7830 u52 52),Z1937,Z1937⟩,Z3071,(R (R (R Z5032 u45 45) u109 109) u117 117)⟩,⟨⟨(R Z1044 u29 29),(R (R (R Z5830 u45 45) u109 109) u115 115),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R Z2159 u46 46),Z3710,(R (R Z5183 u115 115) u117 117)⟩⟩,⟨⟨⟨Z289,Z5371,Z289,Z289⟩,⟨Z1313,Z6887,Z1313,Z1313⟩,(R u63 Z2409 63),Z4274⟩,⟨⟨(R Z541 u76 76),(R Z5477 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1703 65),(R Z7288 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2910,(R (R Z4929 u45 45) u109 109)⟩,⟨⟨Z882,(R (R Z5725 u45 45) u109 109),Z882,Z882⟩,Z1976,Z3321,Z5073⟩,⟨⟨Z1114,Z6723,Z1114,Z1114⟩,Z2198,Z3782,(R Z5217 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5277 u45 45) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),Z6760,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2237,Z3839⟩,⟨⟨(R u71 Z331 71),(R Z5397 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z7079 u80 80),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R u57 Z2509 57),(R (R (R Z4437 u32 32) u45 45) u109 109)⟩,⟨⟨Z652,(R Z5503 u117 117),Z652,Z652⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7586 u52 52),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u121 Z2956 121),Z4959⟩,⟨⟨(R Z968 u115 115),Z5772,(R Z968 u115 115),(R Z968 u115 115)⟩,(R u71 Z2023 71),Z3519,Z5100⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5310,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1219,(R Z6804 u52 52),Z1219,Z1219⟩,(R u36 Z2253 36),Z3878⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5435 u32 32) u45 45) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z7194 u80 80),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R (R Z2718 u100 100) u114 114),Z4614⟩,⟨⟨(R u7 Z720 7),(R (R Z5619 u32 32) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u36 Z1844 36) u52 52),Z7808,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u57 Z3020 57),(R Z5006 u114 114)⟩,⟨⟨Z1006,(R (R Z5807 u115 115) u117 117),Z1006,Z1006⟩,(R Z2079 u100 100),Z3645,(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5346 u32 32) u114 114),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u121 Z1265 121),Z6866,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2292 u76 76) u100 100),(R Z4138 u32 32)⟩,⟨⟨Z484,Z5464,Z484,Z484⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z7270 u52 52),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R (R (R Z2872 u115 115) u117 117) u127 127),Z4905⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5639 u32 32) u114 114) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1952,(R (R Z3119 u92 92) u128 128),(R Z5037 u115 115)⟩,⟨⟨Z1076,(R Z5840 u114 114),Z1076,Z1076⟩,Z2164,Z3718,Z5197⟩⟩,⟨⟨⟨Z296,(R Z5376 u114 114),Z296,Z296⟩,⟨(R Z1339 u94 94),Z6892,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2448 u109 109) u127 127),Z4306⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5482 u45 45) u109 109) u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u36 Z1723 36),(R Z7463 u80 80),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2923,(R Z4933 u117 117)⟩,⟨⟨Z904,(R Z5741 u114 114),Z904,Z904⟩,(R u7 Z1986 7),Z3341,Z5079⟩,⟨⟨(R Z1124 u94 94),(R Z6733 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2213,Z3787,(R Z5238 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5287 u45 45) u109 109) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1171 71),(R Z6780 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2241,Z3859⟩,⟨⟨(R u7 Z337 7),Z5401,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z7148,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,(R (R Z2582 u52 52) u54 54),(R Z4530 u114 114)⟩,⟨⟨Z685,(R (R (R Z5600 u32 32) u45 45) u109 109),Z685,Z685⟩,⟨(R u36 Z1819 36),Z7613,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2963 121),Z4963⟩,⟨⟨(R u28 Z972 28),(R Z5781 u115 115),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u36 Z2042 36),Z3547,(R Z5120 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1224,Z6815,Z1224,Z1224⟩,(R u36 (R u12 Z2257 12) 36),Z3882⟩,⟨⟨(R u65 Z427 65),(R (R Z5439 u32 32) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1520 62),(R Z7198 u80 80),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4642 u45 45) u109 109)⟩,⟨⟨(R u71 Z746 71),(R Z5623 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1898,(R Z7813 u52 52),Z1898,Z1898⟩,(R u63 (R u57 Z3030 57) 63),(R Z5015 u114 114)⟩,⟨⟨Z1015,(R (R (R Z5819 u45 45) u109 109) u117 117),Z1015,Z1015⟩,(R u57 Z2086 57),Z3656,Z5163⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5350 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6875,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u126 Z2388 126),(R Z4166 u114 114)⟩,⟨⟨(R Z488 u76 76),(R Z5468 u115 115),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1672 1),Z7275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R Z4913 u45 45) u109 109)⟩,⟨⟨(R u65 Z851 65),(R (R Z5644 u32 32) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1965,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z5044 u114 114)⟩,⟨⟨Z1082,(R (R Z5855 u114 114) u115 115),Z1082,Z1082⟩,Z2177,Z3759,(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5382 u45 45) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1343 28),Z6896,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R (R Z2453 u109 109) u127 127),Z4330⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5486 u45 45) u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1743,(R (R Z7484 u52 52) u80 80),Z1743,Z1743⟩,(R Z2930 u128 128),Z4942⟩,⟨⟨(R Z914 u114 114),(R Z5756 u115 115),(R Z914 u114 114),(R Z914 u114 114)⟩,(R u7 Z1995 7),Z3386,(R Z5083 u115 115)⟩,⟨⟨Z1129,Z6743,Z1129,Z1129⟩,Z2219,Z3805,(R (R Z5242 u32 32) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5293 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R Z6788 u80 80),Z1182,Z1182⟩,Z2245,Z3863⟩,⟨⟨(R u71 Z361 71),(R Z5406 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z7154,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,(R Z2634 u52 52),(R Z4570 u115 115)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5609 u32 32) u45 45) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1825 36),(R Z7630 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4982 u32 32)⟩,⟨⟨(R u28 Z978 28),(R (R (R Z5790 u45 45) u109 109) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2059,Z3568,(R Z5125 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5322 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1228,Z6857,Z1228,Z1228⟩,(R u12 Z2261 12),Z4058⟩,⟨⟨(R u12 Z452 12),Z5455,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u93 Z1581 93),Z7219,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u126 Z2818 126),(R (R Z4678 u114 114) u117 117)⟩,⟨⟨(R u12 Z765 12),(R (R (R (R Z5628 u32 32) u45 45) u109 109) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z7825 u52 52),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u57 Z3034 57),(R Z5025 u117 117)⟩,⟨⟨(R Z1021 u92 92),(R (R (R (R Z5824 u45 45) u109 109) u114 114) u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u121 Z2123 121),Z3672,(R Z5173 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5367 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1288,(R Z6881 u52 52),Z1288,Z1288⟩,(R u126 Z2394 126),Z4246⟩,⟨⟨(R Z492 u76 76),(R (R Z5473 u45 45) u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1695 65),Z7283,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4921⟩,⟨⟨Z864,(R (R Z5709 u45 45) u109 109),Z864,Z864⟩,Z1972,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5060 u32 32)⟩,⟨⟨Z1103,(R Z5869 u117 117),Z1103,Z1103⟩,Z2186,Z3775,Z5213⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5387,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,Z6900,Z1384,Z1384⟩,(R (R Z2480 u46 46) u64 64),Z4342⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5491,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7539,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z2946 57),(R Z4946 u114 114)⟩,⟨⟨Z926,(R (R (R Z5763 u45 45) u109 109) u115 115),Z926,Z926⟩,(R u71 Z2010 71),Z3446,Z5091⟩,⟨⟨(R u7 Z1139 7),(R Z6749 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2223,Z3827,(R (R Z5260 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5271 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),Z6757,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2233,Z3833⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5393 u45 45) u109 109) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1392 u92 92),Z7046,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2504 u80 80) u128 128),Z4361⟩,⟨⟨(R u93 Z628 93),(R (R Z5499 u115 115) u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1791,Z7557,Z1791,Z1791⟩,(R u121 Z2952 121),Z4955⟩,⟨⟨Z944,(R Z5769 u115 115),Z944,Z944⟩,(R u71 Z2019 71),Z3503,(R Z5096 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5304 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1213,Z6799,Z1213,Z1213⟩,(R u36 Z2250 36),Z3875⟩,⟨⟨(R u71 Z370 71),(R Z5432 u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z7189 u80 80),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z4598 u114 114)⟩,⟨⟨(R u7 Z713 7),(R Z5614 u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1836 36),Z7799,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4987 u32 32) u117 117)⟩,⟨⟨Z997,Z5800,Z997,Z997⟩,Z2076,Z3611,Z5146⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5343 u32 32),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1235,Z6862,Z1235,Z1235⟩,Z2280,Z4114⟩,⟨⟨Z473,(R Z5460 u117 117),Z473,Z473⟩,⟨(R Z1604 u127 127),Z7266,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u63 Z2830 63),(R Z4714 u117 117)⟩,⟨⟨(R u1 Z817 1),(R (R Z5634 u32 32) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7844 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u28 Z3081 28),(R (R Z5033 u45 45) u109 109)⟩,⟨⟨(R Z1049 u29 29),(R (R (R Z5832 u45 45) u109 109) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2160,Z3712,Z5190⟩⟩,⟨⟨⟨Z293,Z5373,Z293,Z293⟩,⟨Z1322,Z6888,Z1322,Z1322⟩,(R u63 Z2411 63),Z4278⟩,⟨⟨(R Z543 u76 76),Z5478,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1704 65),(R Z7292 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2916,Z4930⟩,⟨⟨Z892,(R (R (R Z5726 u45 45) u109 109) u114 114),Z892,Z892⟩,Z1977,Z3326,(R Z5075 u32 32)⟩,⟨⟨Z1115,Z6725,Z1115,Z1115⟩,Z2200,Z3783,Z5219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5278,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1165 71),Z6761,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2238,Z3840⟩,⟨⟨(R u71 Z332 71),(R Z5398 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1398 28),Z7137,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u57 Z2512 57),(R (R (R Z4438 u32 32) u45 45) u109 109)⟩,⟨⟨(R Z677 u46 46),(R Z5504 u117 117),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z7603 u52 52),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u121 Z2957 121),(R Z4960 u114 114)⟩,⟨⟨(R Z969 u115 115),(R (R Z5774 u114 114) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,Z2030,Z3534,(R Z5117 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5314 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1221,Z6810,Z1221,Z1221⟩,Z2254,Z3879⟩,⟨⟨(R u65 Z421 65),(R Z5436 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7195 u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2735,Z4616⟩,⟨⟨(R u7 Z725 7),(R (R Z5620 u32 32) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z7809,Z1871,Z1871⟩,(R u57 Z3021 57),(R Z5008 u117 117)⟩,⟨⟨Z1008,(R Z5811 u117 117),Z1008,Z1008⟩,(R Z2081 u100 100),Z3649,(R (R Z5157 u45 45) u109 109)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5347 u32 32) u115 115),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6867 u52 52),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R (R Z2293 u76 76) u100 100),Z4146⟩,⟨⟨Z485,(R (R Z5465 u45 45) u109 109),Z485,Z485⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z7271,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,(R (R (R Z2873 u115 115) u117 117) u127 127),Z4906⟩,⟨⟨(R u65 Z845 65),(R (R Z5640 u32 32) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1953,(R (R Z3120 u92 92) u128 128),(R Z5038 u117 117)⟩,⟨⟨Z1077,(R Z5841 u114 114),Z1077,Z1077⟩,Z2166,Z3719,Z5198⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5377 u115 115),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6893,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R Z2450 u109 109) u127 127),(R Z4317 u32 32)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R (R Z5483 u45 45) u109 109) u115 115),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u36 Z1724 36),(R Z7467 u80 80),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R Z2925 u128 128),Z4937⟩,⟨⟨Z907,(R (R Z5753 u45 45) u109 109),Z907,Z907⟩,(R u7 Z1987 7),Z3382,(R (R Z5080 u45 45) u109 109)⟩,⟨⟨(R Z1126 u94 94),Z6735,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2214,Z3789,(R (R (R Z5239 u32 32) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5288 u45 45) u109 109) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),(R Z6784 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2242,Z3860⟩,⟨⟨(R u7 Z342 7),(R (R Z5403 u114 114) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z7149,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,(R Z2585 u54 54),Z4546⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5604 u32 32) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1820 36),Z7615,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R u121 Z2964 121) u125 125),Z4964⟩,⟨⟨Z973,(R Z5784 u117 117),Z973,Z973⟩,Z2044,Z3548,(R (R Z5121 u32 32) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5319 u45 45) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1225,(R Z6816 u52 52),Z1225,Z1225⟩,(R u12 Z2258 12),Z3883⟩,⟨⟨(R u65 Z428 65),(R Z5440 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z7199 u80 80),Z1553,Z1553⟩,(R (R Z2744 u54 54) u61 61),(R Z4650 u114 114)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5625 u32 32) u45 45) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1920 u117 117),(R Z7817 u52 52),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u63 (R u57 Z3031 57) 63),Z5019⟩,⟨⟨(R Z1017 u92 92),(R (R Z5820 u45 45) u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u121 Z2112 121),Z3658,(R (R (R Z5166 u45 45) u109 109) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5363,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z6876 u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2390 126),(R Z4170 u115 115)⟩,⟨⟨(R Z489 u76 76),(R Z5469 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u65 Z1689 65),(R Z7276 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2878,Z4914⟩,⟨⟨(R u65 Z853 65),(R (R Z5645 u32 32) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1966,(R u126 Z3207 126),(R (R Z5047 u115 115) u117 117)⟩,⟨⟨Z1087,(R Z5860 u114 114),Z1087,Z1087⟩,Z2180,Z3760,(R Z5203 u115 115)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5383,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1346 28),Z6897,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2463,Z4333⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5488 u114 114),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1756,(R (R Z7488 u52 52) u80 80),Z1756,Z1756⟩,(R u57 Z2939 57),Z4943⟩,⟨⟨(R Z915 u114 114),Z5758,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u7 Z1996 7),Z3388,Z5085⟩,⟨⟨(R u7 Z1132 7),Z6744,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2220,Z3806,(R (R Z5243 u32 32) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5294 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1195,(R Z6789 u80 80),Z1195,Z1195⟩,(R u12 Z2246 12),Z3866⟩,⟨⟨(R u71 Z363 71),(R (R Z5408 u115 115) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z7156 u52 52),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,(R Z2635 u52 52),Z4578⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5610 u32 32),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1827 36),(R Z7683 u52 52),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4983 u32 32) u45 45) u109 109)⟩,⟨⟨(R u28 Z981 28),(R (R (R Z5792 u45 45) u109 109) u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,Z2064,Z3570,Z5138⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5324,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1229,Z6858,Z1229,Z1229⟩,(R u36 (R u12 Z2262 12) 36),Z4062⟩,⟨⟨(R u12 Z453 12),(R (R Z5456 u45 45) u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u93 Z1582 93),Z7224,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2821 u114 114) u117 117),(R Z4682 u114 114)⟩,⟨⟨(R u12 Z769 12),(R (R (R Z5629 u32 32) u45 45) u109 109),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1925,Z7827,Z1925,Z1925⟩,(R u121 Z3047 121),(R (R Z5029 u45 45) u109 109)⟩,⟨⟨(R Z1022 u92 92),(R (R (R Z5825 u45 45) u109 109) u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u121 Z2125 121),Z3677,Z5176⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5368 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1290 28),Z6884,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R Z2396 u109 109),Z4254⟩,⟨⟨(R u12 Z503 12),Z5474,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1698 65),Z7284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2902 u54 54) u64 64),Z4922⟩,⟨⟨Z875,Z5710,Z875,Z875⟩,Z1973,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5063⟩,⟨⟨Z1105,Z5961,Z1105,Z1105⟩,Z2187,Z3776,(R (R Z5214 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5388,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1388 u92 92),Z6909,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2485,(R Z4346 u114 114)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5494 u114 114) u115 115),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7545,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2947 57),(R Z4947 u115 115)⟩,⟨⟨Z938,(R (R (R Z5764 u45 45) u109 109) u117 117),Z938,Z938⟩,(R u71 Z2012 71),Z3456,Z5092⟩,⟨⟨(R u7 Z1141 7),Z6751,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2224,Z3828,(R Z5263 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20218 ok20218)
