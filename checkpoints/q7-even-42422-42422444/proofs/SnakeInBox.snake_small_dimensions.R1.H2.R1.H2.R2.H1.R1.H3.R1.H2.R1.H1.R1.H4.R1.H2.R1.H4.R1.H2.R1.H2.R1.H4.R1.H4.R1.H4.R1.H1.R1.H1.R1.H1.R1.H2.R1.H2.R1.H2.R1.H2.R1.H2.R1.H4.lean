import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s34664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154631229464) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 1116998268757737496) (lf 1318945) (lf 1318945)) (node (lf 13893181639) (lf 1117002666804314164) (lf 13893181639) (lf 13893181639)) (node (lf 15638257865) (lf 7305586270103599759372) (lf 15638257865) (lf 15638257865))) (node (node (lf 109960357789828) (lf 116559775957003) (lf 109960357789828) (lf 109960357789828)) (node (lf 26940786647049) (lf 8486322014807327686684) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 8486367067296275890234) (lf 6375989319) (lf 6375989319)) (node (lf 2105593) (lf 747678907909849108) (lf 2105593) (lf 2105593))) (node (node (lf 9731940489) (lf 1116994970222805003) (lf 9731940489) (lf 9731940489)) (node (lf 105564995961004) (lf 954863182198259752) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865689) (lf 8486511190180933402696) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309861) (lf 7453277323980437848090) (lf 3309861) (lf 3309861))) (node (node (lf 10330573011789929414664) (lf 85765396856856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953542815) (lf 981886984891613242) (lf 12953542815) (lf 12953542815)) (node (lf 1585320401457250336) (lf 7305604282303086018568) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440987) (lf 8560081975002093977638) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597573) (lf 819740903416971292) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505680) (lf 128657088217112) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12101532535098593321030) (lf 1035951066443415604) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040943847) (lf 7674566187574735667212) (lf 16040943847) (lf 16040943847))) (node (node (lf 1206980094170578948) (lf 102263909990452) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 129205167055019) (lf 918844285615931420) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223433) (lf 8486457139288823463994) (lf 6510223433) (lf 6510223433)) (node (lf 3383707) (lf 6125039690877872898070) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 1008916274136809479) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 1035933474257109032) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 1117015866581385312) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 8560027928508030550048) (lf 3424565) (lf 3424565))) (node (node (lf 8043618171440365453450) (lf 105557411561496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222913568) (lf 119860459044954) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892579) (lf 738665111585325064) (lf 1892579) (lf 1892579)) (node (lf 3285391) (lf 7305703380186586021930) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 954848888546983964) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 8486367065097252634678) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 891789697939456012) (lf 974931) (lf 974931))) (node (node (lf 385035) (lf 136348770959412) (lf 385035) (lf 385035)) (node (lf 103915460010125) (lf 9150539909450900865052) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 9150485886046581620800) (lf 1745107) (lf 1745107)) (node (lf 3293455) (lf 936849887629803542) (lf 3293455) (lf 3293455))) (node (node (lf 83417800140907063963435012) (lf 981901273039798283) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 1035944469373550632) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 9150621008329054142554) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 7674737335355692335136) (lf 3440961) (lf 3440961))) (node (node (lf 86322065875085) (lf 15704883224) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 864791188308672564) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 8560081958509419560968) (lf 61029942616103) (lf 61029942616103)) (node (lf 3416479) (lf 1044943977549987910) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 123151745089547) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 864776894657495068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 8486457137089800208438) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307046488) (lf 7674539170375017906196) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695879) (lf 1035927976698888203) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 136350985551912) (lf 16040468655) (lf 16040468655)) (node (lf 14832803989) (lf 9150620994035402981440) (lf 14832803989) (lf 14832803989)) (node (lf 3195163) (lf 7453223280784909303834) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856606773254) (lf 128657491320922) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107355) (lf 123156845822004) (lf 12685107355) (lf 12685107355)) (node (lf 15101321375) (lf 6124985639985762959368) (lf 15101321375) (lf 15101321375)) (node (lf 3342667) (lf 891813892295540772) (lf 3342667) (lf 3342667))) (node (node (lf 2214846491) (lf 1008906378532012056) (lf 2214846491) (lf 2214846491)) (node (lf 1745091) (lf 128655343173684) (lf 1745091) (lf 1745091)) (node (lf 131407143297191) (lf 5534689831825006821388) (lf 131407143297191) (lf 131407143297191)) (node (lf 102263641554968) (lf 8560289158177139441734) (lf 102263641554968) (lf 102263641554968))))) (node (node (node (node (lf 548869) (lf 136347495104523) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 1008916274136809496) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 126457528238132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962059) (lf 828747003226963980) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 123156846141536) (lf 221195) (lf 221195)) (node (lf 10920940892388331929636) (lf 918836589034422300) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027448519) (lf 8043681238323460374586) (lf 14027448519) (lf 14027448519)) (node (lf 17249018049) (lf 936849887495585812) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805715081) (lf 112163071459339) (lf 10805715081) (lf 10805715081)) (node (lf 105564995944592) (lf 1116992771199516712) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426767385) (lf 1117021363871088712) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 1044936278955327514) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 900805692213133336) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581215) (lf 900825490133680192) (lf 1581215) (lf 1581215)) (node (lf 141302345490641) (lf 6125039683181291503624) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211615) (lf 101166210547750) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1204363) (lf 954848891969896476) (lf 1204363) (lf 1204363)) (node (lf 1008911880453062800) (lf 1117012562409111576) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15638012103) (lf 1117019159478976564) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 7305658327697637818380) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 13690634251) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 8486403079600620503068) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085573321) (lf 9150566947541339553850) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260681) (lf 7674566193072293806102) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 1035937874518523976) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1008916274136809512) (lf 1499191) (lf 1499191)) (node (lf 999920078253867210) (lf 8265123246295321624660) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3359031) (lf 747685504979615776) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 119852807553048) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526449) (lf 981901278542774356) (lf 12953526449) (lf 12953526449)) (node (lf 15772475619) (lf 828753600028393480) (lf 15772475619) (lf 15772475619)) (node (lf 3359091) (lf 1044928579018358826) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074084997) (lf 9328558120) (lf 11074084997) (lf 11074084997)) (node (lf 1315073083908046852) (lf 128653329760284) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 129206375243971) (lf 8265042165009354391606) (lf 129206375243971) (lf 129206375243971)) (node (lf 1666396739890462770) (lf 936825694213242892) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647215) (lf 900819990092513334) (lf 647215) (lf 647215)) (node (lf 846771849111306380) (lf 8486511165991677591580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1794259) (lf 128656552230976) (lf 1794259) (lf 1794259)) (node (lf 3227925) (lf 8191246163922941165590) (lf 3227925) (lf 3227925))) (node (node (lf 85771907383428) (lf 1035944469373550603) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 1117012562409111592) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 1117021365884354662) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 1044923081460219936) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 105557411659800) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 981884780365135924) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118798886) (lf 1044936277747367944) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 126452897726475) (lf 114361558040656) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1630343) (lf 11543150603) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 981870486713958428) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832771277) (lf 8486484158687564480566) (lf 14832771277) (lf 14832771277)) (node (lf 17181909176) (lf 6272613642368306118676) (lf 17181909176) (lf 17181909176))) (node (node (lf 7600842271574581133446) (lf 864793387331960843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433767) (lf 109955995041832) (lf 1433767) (lf 1433767)) (node (lf 14161600663) (lf 1008918480139583560) (lf 14161600663) (lf 14161600663)) (node (lf 3375389) (lf 7305658335394219212826) (lf 3375389) (lf 3375389))) (node (node (lf 819742003734659206) (lf 1035951066443415563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550758555) (lf 837769597792239670) (lf 12550758555) (lf 12550758555)) (node (lf 1827035) (lf 666607517547266056) (lf 1827035) (lf 1827035)) (node (lf 3260753) (lf 7674737337554715590692) (lf 3260753) (lf 3260753))) (node (node (lf 6375596059) (lf 900822184887795736) (lf 6375596059) (lf 6375596059)) (node (lf 1646725) (lf 954868679756480564) (lf 1646725) (lf 1646725)) (node (lf 1071984270166769830) (lf 6124985642184786214924) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 109960491499544) (lf 1044949469739286608) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 286739) (lf 85771235426332) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 119860458373144) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453641) (lf 1008922871206674484) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139978) (lf 693631314334793740) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1269899) (lf 126455381057638) (lf 1269899) (lf 1269899)) (node (lf 1342097980609806346) (lf 9150422815860589019164) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14966972619) (lf 9150485882748046737466) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 14027071633) (lf 981890280943468608) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 981886979388424232) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 128657089200212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 909811793030365210) (lf 3162411) (lf 3162411))) (node (node (lf 120407194837147) (lf 1008892084880637976) (lf 120407194837147) (lf 120407194837147)) (node (lf 1532079) (lf 112163609215048) (lf 1532079) (lf 1532079)) (node (lf 141302345375905) (lf 7674566185375712411656) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408225) (lf 7674737338654227218470) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 981870490002604060) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 136355146301464) (lf 2886000675) (lf 2886000675)) (node (lf 15638077641) (lf 918836590779252790) (lf 15638077641) (lf 15638077641)) (node (lf 7449944145) (lf 7453250294686092181516) (lf 7449944145) (lf 7449944145))) (node (node (lf 6346382602072256233604) (lf 119852807651339) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511147) (lf 1008918477186793500) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229322191048) (lf 9150620990736868098106) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3244301) (lf 738672808166719510) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 116561923891284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639155) (lf 116561923440680) (lf 12416639155) (lf 12416639155)) (node (lf 999919527894007962) (lf 9150593983432754987092) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359035) (lf 7305703374689027883040) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305635348) (lf 11543150616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 17248559281) (lf 1117009267364134996) (lf 17248559281) (lf 17248559281)) (node (lf 15772442787) (lf 8191102041038283653128) (lf 15772442787) (lf 15772442787)) (node (lf 3408249) (lf 7674737344151785357360) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155205) (lf 109960223064104) (lf 1155205) (lf 1155205)) (node (lf 1368103) (lf 112161730035740) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 954875283403079734) (lf 129207314768067) (lf 129207314768067)) (node (lf 15168323762) (lf 6124994653782087483412) (lf 15168323762) (lf 15168323762))) (node (node (lf 1302673) (lf 954863185621057590) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1117021360918298652) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8486457142587358347328) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 6051252716781923729434) (lf 3277079) (lf 3277079))) (node (node (lf 954848892909928580) (lf 1117009263874179083) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 136355146301480) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393756454942) (lf 5903588682303826657288) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260743) (lf 7674593222366639472676) (lf 3260743) (lf 3260743))) (node (node (lf 121506840682637) (lf 119852807651352) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 1116992771199516724) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 8191246156226359771144) (lf 128108608643271) (lf 128108608643271)) (node (lf 9060024344) (lf 1044957171689521246) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 79790579942186610048679940) (lf 102266124582923) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 1116978477548339228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 2105533) (lf 7674566191972782178324) (lf 2105533) (lf 2105533))) (node (node (lf 3288473613) (lf 954865381221548043) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 123151745187880) (lf 35737416622121) (lf 35737416622121)) (node (lf 14094483606) (lf 8043735289215570313288) (lf 14094483606) (lf 14094483606)) (node (lf 3522845) (lf 8560036932408750424090) (lf 3522845) (lf 3522845))) (node (node (lf 18143619768329) (lf 1117015862219309152) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 981884785868357686) (lf 12685107373) (lf 12685107373)) (node (lf 1826975) (lf 6124994647185017716744) (lf 1826975) (lf 1826975)) (node (lf 3473749) (lf 999889283538681892) (lf 3473749) (lf 3473749))) (node (node (lf 1319071) (lf 1008908577555300376) (lf 1319071) (lf 1319071)) (node (lf 1745029) (lf 128655745876020) (lf 1745029) (lf 1745029)) (node (lf 7047274537) (lf 7305577262904345001996) (lf 7047274537) (lf 7047274537)) (lf 116557292929048)))) (node (node (node (node (lf 1106053) (lf 85770967089180) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 136353133035544) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333810761) (lf 1008926169741606964) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071985919098699946) (lf 6272613637970259607564) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9887580933094851559428) (lf 136350985707640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102815948431523) (lf 8265006121918684200988) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 128656552181818) (lf 16040845519) (lf 16040845519)) (node (lf 3449251) (lf 8781587009179482718228) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 900825483422728232) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 128657491853402) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 6125057710773940551712) (lf 3244337) (lf 3244337))) (node (node (lf 120409073868947) (lf 11543052312) (lf 120409073868947) (lf 120409073868947)) (node (lf 864793395251757214) (lf 1035937877001551944) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 9445746397716005126304) (lf 6493992579054663139336) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3539297) (lf 8560226090190170095654) (lf 3539297) (lf 3539297)))) (node (node (node (lf 872488965) (lf 1035913683047514123) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 837755296490520604) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747592) (lf 9150422830154240180278) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 860209) (lf 101164465717260) (lf 860209) (lf 860209))) (node (node (lf 253969) (lf 126453166161972) (lf 253969) (lf 253969)) (node (lf 103915460059277) (lf 8043735265026314502172) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322158224) (lf 8043681241621995257920) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162383) (lf 747680007421476886) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 15705145355) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639127) (lf 15705145384) (lf 12416639127) (lf 12416639127)) (node (lf 14832853149) (lf 8486511200076538052698) (lf 14832853149) (lf 14832853149)) (node (lf 3522875) (lf 936849888300892192) (lf 3522875) (lf 3522875))) (node (node (lf 88521223397525) (lf 13691617304) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557105825) (lf 1117015864433901664) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908901) (lf 828759097586614280) (lf 1908901) (lf 1908901)) (node (lf 3506553) (lf 999895880608448560) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1105927) (lf 116557292929064) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 128654404452380) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058123378647646346) (lf 128656552149046) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2039929) (lf 5903651739295679725588) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 981884783653765174) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 116559775957032) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647124) (lf 8486484164185122619456) (lf 186922681647124) (lf 186922681647124)) (node (lf 3424537) (lf 7305631313796454940698) (lf 3424537) (lf 3424537))) (node (node (lf 84022336846697872777953286) (lf 1035947767908483083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 172627285393434) (lf 109962706092084) (lf 172627285393434) (lf 172627285393434)) (node (lf 123710025195727) (lf 5534689829625983565832) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457353) (lf 828759099465662500) (lf 3457353) (lf 3457353))) (node (node (lf 8117414157133615939724) (lf 136347495333912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13758963907) (lf 954865381221548084) (lf 13758963907) (lf 13758963907)) (node (lf 128108608413863) (lf 8560226073697495678984) (lf 128108608413863) (lf 128108608413863)) (node (lf 9060122648) (lf 936857580050448454) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 79791760605869320014209030) (lf 109962706092043) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 918834390011133980) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 918839889582620730) (lf 7449747535) (lf 7449747535)) (node (lf 2105583) (lf 6493992585651732906004) (lf 2105583) (lf 2105583))) (node (node (lf 5435957257) (lf 1008908580441292858) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681310224) (lf 837769590141796392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769429) (lf 9150539933640156676168) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 7453250302382673575962) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233365) (lf 136355146301451) (lf 48930482233365) (lf 48930482233365)) (node (lf 12684992669) (lf 1116992774689718326) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 7674521149379438624776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227993) (lf 828759099599880230) (lf 3227993) (lf 3227993))) (node (node (lf 14966579355) (lf 954868679756480536) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 981894675969933364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032745) (lf 8191020978444014092300) (lf 8121032745) (lf 8121032745)) (lf 119852807421963))))) (node (node (node (node (node (lf 90117) (lf 126452897726488) (lf 90117) (lf 90117)) (node (lf 35736342749213) (lf 112163608395800) (lf 35736342749213) (lf 35736342749213)) (node (lf 15503794375) (lf 116561923440692) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 6051225687487578062860) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 109960827576454) (lf 116559776407636) (lf 109960827576454) (lf 109960827576454)) (node (lf 57727649128485) (lf 9150404801462079504412) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 9150449853951027707962) (lf 7449731143) (lf 7449731143)) (node (lf 2105569) (lf 7674638249566820237332) (lf 2105569) (lf 2105569))) (node (node (lf 10805715085) (lf 1116994971498381370) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 981884780365135912) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 1053965471529566280) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 891813891624452122) (lf 3162407) (lf 3162407))) (node (node (lf 10330573015638421438472) (lf 819740897712504856) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1581243) (lf 1008908582655885370) (lf 1581243) (lf 1581243)) (node (lf 1585320401054597152) (lf 7453178234893030866952) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490139) (lf 891813892429758502) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204359) (lf 837755296490422283) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079196) (lf 1117009263874179096) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99135754527527676485877768) (lf 128657893621812) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131407411994831) (lf 720652912099065868) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 95117487743109) (lf 105557411659787) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167022243) (lf 7822320292945868685340) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750363153) (lf 9150539925943575281722) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178761) (lf 6493974572352735019030) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 112163608395816) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066907) (lf 128658297159782) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473717) (lf 6494001599448057430048) (lf 3473717) (lf 3473717))) (node (node (lf 8043618172539877081226) (lf 109955994943512) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559225) (lf 123158993928288) (lf 12953559225) (lf 12953559225)) (node (lf 1925347) (lf 8191093033839028895752) (lf 1925347) (lf 1925347)) (node (lf 3309935) (lf 7453376411968333201450) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 11543052299) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 981870486713860124) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 918844287360761910) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 8191246158425383026700) (lf 974899) (lf 974899))) (node (node (lf 385031) (lf 837769590141796363) (lf 385031) (lf 385031)) (node (lf 846773498580123812) (lf 8265123215508996046876) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698586323) (lf 954875284074168384) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 101165136805910) (lf 3326223) (lf 3326223))) (node (node (lf 83418980732527781374738436) (lf 1008922873824018516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282290327) (lf 128657088217128) (lf 12282290327) (lf 12282290327)) (node (lf 14832803997) (lf 1117021365079048282) (lf 14832803997) (lf 14832803997)) (node (lf 3473729) (lf 891800693055733792) (lf 3473729) (lf 3473729))) (node (node (lf 103914386186389) (lf 136350985551896) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602263833815416992) (lf 900819985864507444) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273252903) (lf 891813890416492552) (lf 57731273252903) (lf 57731273252903)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 126452897726504) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 900805692213329948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832738507) (lf 1053958873251741750) (lf 14832738507) (lf 14832738507)) (node (lf 141303956185273) (lf 693635712381304852) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433759) (lf 1035927979182309430) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 100059182432296) (lf 11745452199) (lf 11745452199)) (node (lf 120960574963860) (lf 1117021363334217792) (lf 120960574963860) (lf 120960574963860)) (node (lf 3244315) (lf 6272640667264605274138) (lf 3244315) (lf 3244315))) (node (node (lf 10671546515) (lf 1117012562409111563) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648939) (lf 126455380754484) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101321423) (lf 6493920521460625080328) (lf 15101321423) (lf 15101321423)) (node (lf 3178833) (lf 936849888569327652) (lf 3178833) (lf 3178833))) (node (node (lf 2214846487) (lf 128655074705432) (lf 2214846487) (lf 2214846487)) (node (lf 14295867593) (lf 1116994970222805044) (lf 14295867593) (lf 14295867593)) (node (lf 1071984270166999238) (lf 5682263784414951669772) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 102258473893899) (lf 936859779073704010) (lf 102258473893899) (lf 102258473893899))))) (node (node (node (node (lf 155659) (lf 136348770959384) (lf 155659) (lf 155659)) (node (lf 53330676293657) (lf 1035937872303685656) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 15705145396) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 7305604284502109274124) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 123156845821963) (lf 352267) (lf 352267)) (node (lf 10920940892388331913224) (lf 7822257242551085383708) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14966989007) (lf 8265042167208377647162) (lf 14966989007) (lf 14966989007)) (node (lf 17248821441) (lf 101165002588180) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879456905) (lf 954868683179196480) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 900822184887795752) (lf 1466419) (lf 1466419)) (node (lf 12691792317210304249880) (lf 981901280690258004) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 112160655245336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550856879) (lf 954868685662224448) (lf 12550856879) (lf 12550856879)) (node (lf 123710025113761) (lf 6493974564656153624584) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277151) (lf 999900283486847014) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 954848888546885643) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 1035951066443415576) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 136355146301492) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 7674593209172499939340) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 116557292929076) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1053952274437046300) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085556937) (lf 8486511182484352008250) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293449) (lf 720658409657204758) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 128656283328584) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759362289702) (lf 1035937872303685672) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 999920078253867162) (lf 9150566961834990714964) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408183) (lf 8560036935707285307424) (lf 3408183) (lf 3408183))) (node (node (lf 15944730714125) (lf 123151745089560) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526433) (lf 1008922876307046484) (lf 12953526433) (lf 12953526433)) (node (lf 15504007363) (lf 7305658325498614562824) (lf 15504007363) (lf 15504007363)) (node (lf 3506547) (lf 936849889374634032) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122437) (lf 100059182333963) (lf 1122437) (lf 1122437)) (node (lf 11611185315) (lf 1116978477548240924) (lf 11611185315) (lf 11611185315)) (node (lf 129207314784459) (lf 8486403093894271664182) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 999876089399148556) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 900819985864507403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580074636) (lf 1053965468576776220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728707) (lf 1117004870659801152) (lf 1728707) (lf 1728707)) (node (lf 3162391) (lf 936831191771381782) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 128657088217099) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1035951066443415592) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034767) (lf 5460866824533992112136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 6494001601647080685604) (lf 3162439) (lf 3162439))) (node (node (lf 88521223348365) (lf 109955995041816) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 1008906378532012084) (lf 1728707) (lf 1728707)) (node (lf 108203214755541699262988326) (lf 7453376393276635529224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 85770966892568) (lf 1044949475108126800) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1122313) (lf 11543863348) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 1008892084880834588) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027432077) (lf 1053962171786674230) (lf 14027432077) (lf 14027432077)) (node (lf 16712007864) (lf 6493974571253223391252) (lf 16712007864) (lf 16712007864))) (node (node (lf 1187857) (lf 900822189384204346) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 13690634280) (lf 16040452263) (lf 16040452263)) (node (lf 14966907031) (lf 1035940077903855688) (lf 14966907031) (lf 14966907031)) (node (lf 3391773) (lf 7453232287984164061210) (lf 3391773) (lf 3391773))) (node (node (lf 18143619768341) (lf 128657893621771) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816351084699) (lf 900819992575541302) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070879) (lf 8559955857719852957704) (lf 14967070879) (lf 14967070879)) (node (lf 3342673) (lf 891802892078989348) (lf 3342673) (lf 3342673))) (node (node (lf 6375596055) (lf 112162668757016) (lf 6375596055) (lf 6375596055)) (node (lf 1745101) (lf 981890277923356724) (lf 1745101) (lf 1745101)) (node (lf 1071983720075411622) (lf 6272559594774731063308) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 13691314200) (lf 1044957166320730200) (lf 13691314200) (lf 13691314200))))) (node (node (node (node (lf 548883) (lf 94568470077468) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 123158993305624) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745223) (lf 1035944469373550644) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857656139946) (lf 8781343810401557757964) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1400971) (lf 15704883211) (lf 1400971) (lf 1400971)) (node (lf 1342104577880973322) (lf 7379562406379015110684) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16040714443) (lf 954875283671515194) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 891794095985967124) (lf 3227907) (lf 3227907))) (node (node (lf 14027202705) (lf 981890277923356683) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 1008908577555300392) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 1117009269511618644) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 8191264180520473935898) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 1035913683047514136) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532063) (lf 954873083708735560) (lf 1532063) (lf 1532063)) (node (lf 1153045214564942032) (lf 720650713075810312) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440993) (lf 891803991590617126) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 1008892087498440732) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 94568469299228) (lf 11208532131) (lf 11208532131)) (node (lf 14027399305) (lf 7822257256844736544822) (lf 14027399305) (lf 14027399305)) (node (lf 7449944113) (lf 7305703363693911605260) (lf 7449944113) (lf 7449944113))) (node (node (lf 7526974222789667537028) (lf 119856096297012) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 1035940074951065628) (lf 97318390292621) (lf 97318390292621)) (node (lf 8265082710607389065360) (lf 1117021362931564602) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260685) (lf 6494001593950499291158) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 119860458373131) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 119860458373160) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 1053968770869805140) (lf 15101305051) (lf 15101305051)) (node (lf 3391803) (lf 792721501253402656) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305635340) (lf 102266124582936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 17248559265) (lf 1008926174841929818) (lf 17248559265) (lf 17248559265)) (node (lf 1908963) (lf 8560036922513145774088) (lf 1908963) (lf 1908963)) (node (lf 3424633) (lf 891809489148756016) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 109960491499560) (lf 11074183301) (lf 11074183301)) (node (lf 30239321546787) (lf 954857689472204828) (lf 30239321546787) (lf 30239321546787)) (node (lf 8043708269824413548682) (lf 981896881167351862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 6493929535256949604372) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 954863182198259723) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 11543150632) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1053958873922830400) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 6125039693076896153626) (lf 3293463) (lf 3293463))) (node (node (lf 116558702747780) (lf 1008926169741606923) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644571321) (lf 100067101294644) (lf 16644571321) (lf 16644571321)) (node (lf 1576312652513787934) (lf 828739306377019400) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3293511) (lf 747687704002871332) (lf 3293511) (lf 3293511))) (node (node (lf 6936696433977169445004) (lf 123151745187864) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235342531) (lf 864793387331960884) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 8560181037701221892104) (lf 128108608643239) (lf 128108608643239)) (node (lf 11543830552) (lf 1071984267011932264) (lf 11543830552) (lf 11543830552)))) (node (node (node (lf 79791760533807327459983364) (lf 102266125246522) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 6863008536317934354460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 9150620988537844842550) (lf 5436465227) (lf 5436465227)) (node (lf 1810621) (lf 720657310145576980) (lf 1810621) (lf 1810621))) (node (node (lf 5435957261) (lf 954865384912748602) (lf 5435957261) (lf 5435957261)) (node (lf 3288719401) (lf 126450682724392) (lf 3288719401) (lf 3288719401)) (node (lf 14899789974) (lf 8265096218100487585864) (lf 14899789974) (lf 14899789974)) (node (lf 3178785) (lf 8781397861293667696666) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233367) (lf 128658296324107) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685107357) (lf 1008906383632629814) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 6493929528659879837704) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 8560289139485441769508) (lf 3490133) (lf 3490133))) (node (node (lf 14966595743) (lf 128655343173656) (lf 14966595743) (lf 14966595743)) (node (lf 954875284611940484) (lf 1116998268757737524) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 66527500754985) (lf 7453151215494289850380) (lf 66527500754985) (lf 66527500754985)) (lf 116553869885451)))) (node (node (node (node (lf 1138821) (lf 85765396856843) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 981901273039798296) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852041) (lf 1035947767908483124) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 828750301761896460) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 100059182432267) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129204227498147) (lf 8486367050803601473564) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 1117004870257147962) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 1071938082557329428) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 1116998268757737483) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 954868679756480552) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 1117012568046501978) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309873) (lf 6493992592248802672672) (lf 3309873) (lf 3309873))) (node (node (lf 6862900449933387776138) (lf 3489988632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 128656283631688) (lf 1581121) (lf 1581121)) (node (lf 1153045214564843680) (lf 828752500516749320) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359079) (lf 999890383050309670) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409359877) (lf 128653329661963) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 864776894657396764) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 663601) (lf 1044936278015803404) (lf 663601) (lf 663601))) (node (node (lf 385041) (lf 15704580148) (lf 385041) (lf 385041)) (node (lf 103915728511141) (lf 8265096193911231774748) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229187940496) (lf 8265042170506912530496) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 15705145483) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 136353133035560) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 1053965472737525850) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 101165807894560) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 116559775957016) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 1117019162968784998) (lf 106115288670369) (lf 106115288670369)) (node (lf 15571108004) (lf 7305703361494888349704) (lf 15571108004) (lf 15571108004)) (node (lf 3539321) (lf 1044931877553242160) (lf 3539321) (lf 3539321)))) (node (node (node (lf 73735) (lf 116553870016523) (lf 73735) (lf 73735)) (node (lf 30239724199971) (lf 1116987276057837596) (lf 30239724199971) (lf 30239724199971)) (node (lf 8634058124478159274122) (lf 1117004869988712502) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693419988264484952) (lf 6051225691885624573972) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695883) (lf 1008906381149601846) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 119858310889512) (lf 11879702699) (lf 11879702699)) (node (lf 186922882998292) (lf 9150566950839874437184) (lf 186922882998292) (lf 186922882998292)) (node (lf 3490073) (lf 7453205266386399789082) (lf 3490073) (lf 3490073))) (node (node (lf 10256524826167014998022) (lf 1035947770391609434) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 172627285327898) (lf 13691617332) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101321435) (lf 5682263782215928414216) (lf 15101321435) (lf 15101321435)) (node (lf 3490121) (lf 7305703376888051138596) (lf 3490121) (lf 3490121))) (node (node (lf 8117414155484147122316) (lf 900819985864507416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646787) (lf 981886979388424244) (lf 1646787) (lf 1646787)) (node (lf 131407143526599) (lf 999873890375893000) (lf 131407143526599) (lf 131407143526599)) (node (lf 9328558104) (lf 8560226107782356140102) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 79174032212100) (lf 109962706640968) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663433) (lf 7822239228152575868956) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 7822284280641524072506) (lf 5302214727) (lf 5302214727)) (node (lf 2105567) (lf 7674584206371291693076) (lf 2105567) (lf 2105567))) (node (node (lf 3288604689) (lf 1035930175722176523) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 864791188308672552) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332377) (lf 8265123239698251857992) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326241) (lf 7674611231267590848538) (lf 3326241) (lf 3326241))) (node (node (lf 48929945329673) (lf 136355146457208) (lf 48929945329673) (lf 48929945329673)) (node (lf 864795044787617948) (lf 900822191598796858) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332287299617) (lf 675614716802023432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277145) (lf 7305703377987562766374) (lf 3277145) (lf 3277145))) (node (node (lf 1302679) (lf 981890277923356696) (lf 1302679) (lf 1302679)) (node (lf 12027736542807803314182) (lf 1008916274136809524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047028777) (lf 8559955859918876213260) (lf 7047028777) (lf 7047028777)) (lf 119856096296984))))) (node (node (node (node (node (lf 155653) (lf 15704612888) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 954873077803057176) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503777987) (lf 119860458373172) (lf 15503777987) (lf 15503777987)) (node (lf 16712016073) (lf 6125012663782550487052) (lf 16712016073) (lf 16712016073))) (node (node (lf 1138699) (lf 119858310889483) (lf 1138699) (lf 1138699)) (node (lf 57727112224777) (lf 7084387479601361141788) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 918844287629197370) (lf 7449862223) (lf 7449862223)) (node (lf 2105537) (lf 792714904183635988) (lf 2105537) (lf 2105537))) (node (node (lf 11879456909) (lf 900825487650652224) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 1008906378532012072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287234073) (lf 9150593976835685220424) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 936849887898239002) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 837755296490422296) (lf 1269787) (lf 1269787)) (node (lf 1581239) (lf 1035930180420157498) (lf 1581239) (lf 1581239)) (node (lf 123710025212113) (lf 693629115311538184) (lf 123710025212113) (lf 123710025212113)) (node (lf 3539291) (lf 909828290939273254) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335431) (lf 837755301926486044) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773776) (lf 1008926169741606936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12101532535098593320968) (lf 1117015860944044084) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040943823) (lf 7305649320498383061004) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293082253) (lf 105562444922932) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 8043681221830785957916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502259728) (lf 8265123232001670463546) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3211529) (lf 828750302432985110) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 1008916274136809483) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 954873077803057192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 1117019165116268646) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 828753601639006240) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 13690535960) (lf 1286173) (lf 1286173)) (node (lf 12953559217) (lf 15705145516) (lf 12953559217) (lf 12953559217)) (node (lf 1859779) (lf 8560027915313891016712) (lf 1859779) (lf 1859779)) (node (lf 3457393) (lf 7674737340853250474026) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9463472261) (lf 9060122664) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 1008892084880736284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 7822320307239519846454) (lf 129206509478091) (lf 129206509478091)) (node (lf 811091) (lf 8560181039900245147660) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 837769595577647158) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 8486484144393913319452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 981896881838440512) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 7674737329858134196246) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670547) (lf 1008922874092453972) (lf 117108525670547) (lf 117108525670547)) (node (lf 828762948696850582) (lf 1008926169741606952) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832738461) (lf 9150621011627589025888) (lf 14832738461) (lf 14832738461)) (node (lf 3506497) (lf 8560181050895361425440) (lf 3506497) (lf 3506497))) (node (node (lf 121506572230805) (lf 100059182432280) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 112162400288820) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 936849886690279432) (lf 61029808136231) (lf 61029808136231)) (node (lf 9059893259) (lf 111063023157322) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1237127) (lf 15704612904) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 112160655441948) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980237) (lf 9150539923744552026166) (lf 13758980237) (lf 13758980237)) (node (lf 17181909224) (lf 6051252713483388846100) (lf 17181909224) (lf 17181909224))) (node (node (lf 1695903) (lf 128655074705419) (lf 1695903) (lf 1695903)) (node (lf 1433771) (lf 102258474123304) (lf 1433771) (lf 1433771)) (node (lf 14967005383) (lf 954875284611039304) (lf 14967005383) (lf 14967005383)) (node (lf 3277083) (lf 6494001596149522546714) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 1117012563684425818) (lf 12282159251) (lf 12282159251)) (node (lf 12550824107) (lf 15704883252) (lf 12550824107) (lf 12550824107)) (node (lf 15101321375) (lf 828743704423596040) (lf 15101321375) (lf 15101321375)) (node (lf 3211601) (lf 101166076330020) (lf 3211601) (lf 3211601))) (node (node (lf 6375612447) (lf 1116992771199516696) (lf 6375612447) (lf 6375612447)) (node (lf 1679561) (lf 900825483422728244) (lf 1679561) (lf 1679561)) (node (lf 1071984270166999206) (lf 5903624713299868942348) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 102263909990424) (lf 999910174259609674) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 286731) (lf 85770966990876) (lf 286731) (lf 286731)) (node (lf 87045020344130017658339344) (lf 128656282812440) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933703852103) (lf 136353133035572) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 7453178237092054122508) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 123156846174304) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 8043618171436002656284) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 8486403096093294919738) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 999900282278887444) (lf 3162371) (lf 3162371))) (node (node (lf 14026940553) (lf 954868679756480523) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 112162668757032) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987383320) (lf 1008922878454530132) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326247) (lf 7674737332057157451802) (lf 3326247) (lf 3326247))) (node (node (lf 85232590831888008332066826) (lf 954848888546885656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550856863) (lf 981890283426496576) (lf 12550856863) (lf 12550856863)) (node (lf 141302345490593) (lf 828750301493461000) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 954848892238331932) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 128657893621784) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035271) (lf 7084387493895012302902) (lf 128107132035271) (lf 128107132035271)) (node (lf 1076488969238724782) (lf 747674509863337996) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112711552835717) (lf 116553870114827) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 9150485866255372320796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085556881) (lf 1053965470590042170) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326217) (lf 8560009908611962896406) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 1117002668079775816) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289686) (lf 128656282812456) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 999920078253801626) (lf 8486511196778003169364) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3424567) (lf 7305676353091263610912) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 15703801880) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559289) (lf 1035944474071318612) (lf 17248559289) (lf 17248559289)) (node (lf 15504007331) (lf 7674593206973476683784) (lf 15504007331) (lf 15504007331)) (node (lf 3252619) (lf 101166881636400) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 102258474024971) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 94568469397532) (lf 11611185285) (lf 11611185285)) (node (lf 129206509461699) (lf 1053952276181876790) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859763) (lf 5682272796012252938260) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 900819990360948790) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 8043735284817523802176) (lf 1728659) (lf 1728659)) (node (lf 3211543) (lf 999881586957287446) (lf 3211543) (lf 3211543))) (node (node (lf 116558702747794) (lf 128657088667732) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 128657893621800) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393756454942) (lf 5534653800828964536328) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 828753601907441700) (lf 3211591) (lf 3211591))) (node (node (lf 103914654638229) (lf 13690634264) (lf 103914654638229) (lf 103914654638229)) (node (lf 1859779) (lf 1035927976698888244) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118569510) (lf 7674737322161552801800) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 85763786211339) (lf 127555697705048) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 40134926016521) (lf 100067101294603) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 1035913683047710748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738445) (lf 9150566945342316298294) (lf 14832738445) (lf 14832738445)) (node (lf 140754200363192) (lf 828750302298767380) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1140957193) (lf 112162668757003) (lf 1140957193) (lf 1140957193)) (node (lf 1958063) (lf 116553870114856) (lf 1958063) (lf 1958063)) (node (lf 14899888326) (lf 128656552296520) (lf 14899888326) (lf 14899888326)) (node (lf 3440925) (lf 7674593216869081333786) (lf 3440925) (lf 3440925))) (node (node (lf 13745439023113) (lf 1117015861950873696) (lf 13745439023113) (lf 13745439023113)) (node (lf 846779546229620890) (lf 112162401255478) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070927) (lf 5903633718300100444168) (lf 14967070927) (lf 14967070927)) (node (lf 3391829) (lf 936838888352776228) (lf 3391829) (lf 3391829))) (node (node (lf 10805829787) (lf 954865381221548056) (lf 10805829787) (lf 10805829787)) (node (lf 14295867525) (lf 1008911876090232884) (lf 14295867525) (lf 14295867525)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841)) (lf 13690404875)))) (node (node (node (node (lf 548899) (lf 94568469200907) (lf 548899) (lf 548899)) (node (lf 123708011454623) (lf 126457528238104) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964745) (lf 128657088217140) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857655943338) (lf 6051252709085342334988) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1663115) (lf 15704883339) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 7822284264148849655836) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 981896881435787322) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 936830092259754004) (lf 3252619) (lf 3252619))) (node (node (lf 7674638256168252833928) (lf 1008911876090232843) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 128655343173672) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275482) (lf 1008926176989413466) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 936833390794637338) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 128653329661976) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499311) (lf 981894681473007688) (lf 1499311) (lf 1499311)) (node (lf 1013431976714698912) (lf 8560009900915381501960) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490145) (lf 8560181054193896308774) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880637963) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 85765396955164) (lf 11476967587) (lf 11476967587)) (node (lf 15638012041) (lf 8043618185729653817398) (lf 15638012041) (lf 15638012041)) (node (lf 7449747505) (lf 891813890684928012) (lf 7449747505) (lf 7449747505))) (node (node (lf 7527046280383705464964) (lf 123154631229492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 128656551936028) (lf 103915460059301) (lf 103915460059301)) (node (lf 941365585509941392) (lf 918844288031850560) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293453) (lf 828753600967917590) (lf 3293453) (lf 3293453))) (node (node (lf 29139004465171) (lf 123158993625184) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 123158993305640) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 9150621005030519259220) (lf 14832853205) (lf 14832853205)) (node (lf 3440955) (lf 8560081971703559094304) (lf 3440955) (lf 3440955))) (node (node (lf 1279038238836817932) (lf 105564659515416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 128657491591258) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638225061) (lf 6494019600652427411464) (lf 15638225061) (lf 15638225061)) (node (lf 3449251) (lf 8560181059691454447664) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1220741) (lf 13691314216) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 981879287236476956) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 1008918478931623990) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147447) (lf 828744804740546580) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 954863185889493046) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 109962706092072) (lf 3154468903) (lf 3154468903)) (node (lf 186922882998354) (lf 9150539929242110165056) (lf 186922882998354) (lf 186922882998354)) (node (lf 3326231) (lf 6272613645666841002010) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 1008926172627337306) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 102266124582964) (lf 1531963) (lf 1531963)) (node (lf 1576312102422429726) (lf 7305541231908302716936) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3342663) (lf 8191102056431446442020) (lf 3342663) (lf 3342663))) (node (node (lf 8117288054694580748428) (lf 126450682724376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 900822184887795764) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 909801897425715208) (lf 131407277777095) (lf 131407277777095)) (node (lf 11542921227) (lf 909835982286176326) (lf 11542921227) (lf 11542921227)))) (node (node (node (lf 79791760605864921497911300) (lf 105564659515403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 7084369465202851627036) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 1117021362663129142) (lf 5436465223) (lf 5436465223)) (node (lf 17181671612) (lf 8560009907512451268628) (lf 17181671612) (lf 17181671612))) (node (node (lf 2214731785) (lf 981886979388424203) (lf 2214731785) (lf 2214731785)) (node (lf 4362477615) (lf 15703900200) (lf 4362477615) (lf 4362477615)) (node (lf 122059885166742) (lf 8486457146985404858440) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211553) (lf 6494019610548032061466) (lf 3211553) (lf 3211553))) (node (node (lf 48929945346057) (lf 1117019159478976523) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 1035927981396901942) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 828744803935240200) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539285) (lf 828755801064947750) (lf 3539285) (lf 3539285))) (node (node (lf 10671579287) (lf 1116994970222805016) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 112163608395828) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 7674512144379207122956) (lf 57731273269289) (lf 57731273269289)) (lf 116557561364504)))) (node (node (node (node (lf 1204357) (lf 85771235524636) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 1008922871206674456) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874249) (lf 128657490919476) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927727) (lf 7305631306099873546252) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206973497100812292) (lf 100064886702132) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129205167038635) (lf 1053947876390469660) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465225) (lf 8043735281518988918842) (lf 5436465225) (lf 5436465225)) (node (lf 3514795) (lf 6272586621870053474326) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 954873081225707592) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 981890277923356712) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439179) (lf 1035951073288568928) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375413) (lf 7305649331493499338784) (lf 3375413) (lf 3375413))) (node (node (lf 8043492070650799079562) (lf 100059182333976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475369008) (lf 1117002670294368328) (lf 21475369008) (lf 21475369008)) (node (lf 1153045214430625952) (lf 7305649318299359805448) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3457383) (lf 1044926379995103270) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 1116978478555529244) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 900805692213231644) (lf 12013854883) (lf 12013854883)) (node (lf 1486230763019452426) (lf 7822284278442500816950) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7047094321) (lf 7453376395475658784780) (lf 7047094321) (lf 7047094321))) (node (node (lf 647185) (lf 15704612916) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 8486457122796149047324) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 8486403099391829803072) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 792716003695263766) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 136353133035531) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388647) (lf 981901273039798312) (lf 12282388647) (lf 12282388647)) (node (lf 15101305037) (lf 9150593986731289870426) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 1044936279357980704) (lf 3375425) (lf 3375425))) (node (node (lf 103914654638235) (lf 119858310889496) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695665) (lf 136355146727544) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 7674638242969750470664) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 936857586492899398) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 116557561364520) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 819740897712701468) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432139) (lf 8043735279319965663286) (lf 14027432139) (lf 14027432139)) (node (lf 206716307161192) (lf 6125012668180596998164) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302663) (lf 1008906378532012043) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 123156845821992) (lf 11879702695) (lf 11879702695)) (node (lf 14832804051) (lf 1053965470992695360) (lf 14832804051) (lf 14832804051)) (node (lf 3522841) (lf 7674566195271317061658) (lf 3522841) (lf 3522841))) (node (node (lf 10256632912558071889926) (lf 128657491288154) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1414162721943142426) (lf 116559775957044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321423) (lf 5903624711100845686792) (lf 15101321423) (lf 15101321423)) (node (lf 3195211) (lf 792723700276658212) (lf 3195211) (lf 3195211))) (node (node (lf 8117414157133615890572) (lf 112162400288792) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295867587) (lf 1008908577555300404) (lf 14295867587) (lf 14295867587)) (node (lf 131407143526567) (lf 1044909887320686600) (lf 131407143526567) (lf 131407143526567)) (node (lf 100064618266648) (lf 999907975236354118) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 900799099506311300) (lf 13691617291) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128487) (lf 8043600157037493141532) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 8043645209526441345082) (lf 6375989323) (lf 6375989323)) (node (lf 1958111) (lf 6494001592850987663380) (lf 1958111) (lf 1958111))) (node (node (lf 5436088337) (lf 128655343173643) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 900819985864507432) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 8486484168583169130568) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 8191120065332397817882) (lf 3195173) (lf 3195173))) (node (node (lf 48930482233353) (lf 85764591550488) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953542839) (lf 112162669690938) (lf 12953542839) (lf 12953542839)) (node (lf 1585320401457315920) (lf 5903651732698609958920) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359067) (lf 7674638259462424887334) (lf 3359067) (lf 3359067))) (node (node (lf 14966579351) (lf 1008911876090232856) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 1035937872303685684) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500509225) (lf 8781316788803793485836) (lf 66527500509225) (lf 66527500509225)) (lf 123154362794008))))) (node (node (node (node (node (lf 286725) (lf 136348502523928) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 981894675969933336) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 123158993305652) (lf 15503843527) (lf 15503843527)) (node (lf 136355080093896) (lf 6272586616372495335436) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 106507) (lf 119858311290970) (lf 106507) (lf 106507)) (node (lf 57727649128457) (lf 7379535384781250838556) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448523) (lf 7822320309438543102010) (lf 14027448523) (lf 14027448523)) (node (lf 17249018081) (lf 909828289731313684) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940557) (lf 900825487919087680) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 1035927976698888232) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769369) (lf 9150620998433449492552) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 101165405241370) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 864776894657298456) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581231) (lf 1116994973712973882) (lf 1581231) (lf 1581231)) (node (lf 123710025212065) (lf 6051252706886319079432) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162463) (lf 936849888703545382) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597575) (lf 864776894657298443) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 128657490919448) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027399367) (lf 128658296324148) (lf 14027399367) (lf 14027399367)) (node (lf 16040943791) (lf 828753600296828940) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479126669) (lf 109960491499572) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 8265042150715703230492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 1053962172055109690) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 7305631311597431685142) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 1008916277022687304) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 981894675969933352) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 136355146989688) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522869) (lf 7305658338692754096160) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 116553870016536) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559201) (lf 136353133461624) (lf 12953559201) (lf 12953559201)) (node (lf 1859747) (lf 6494001586253917896712) (lf 1859747) (lf 1859747)) (node (lf 3482023) (lf 8560199070791429079082) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3489988619) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 1035913683047612444) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 8043681236124437119030) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 909804096448970764) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 864791188308672523) (lf 647199) (lf 647199)) (node (lf 846773498580123788) (lf 9150566931048665137180) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916691) (lf 1035940077366984768) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 891795195497594902) (lf 3195157) (lf 3195157))) (node (node (lf 117108525670533) (lf 1035944471588290644) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 1035947767908483112) (lf 136902151184567) (lf 136902151184567)) (node (lf 8265136760400524181660) (lf 1117021365481701472) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522881) (lf 936836689329520672) (lf 3522881) (lf 3522881))) (node (node (lf 103914386186381) (lf 102258474123288) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 954863182198259764) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798918) (lf 101164197281800) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9060024331) (lf 1044946176573243466) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 954848888547082268) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 8265123229802647207990) (lf 121509793849485) (lf 121509793849485)) (node (lf 140754200363192) (lf 6125039689778361270292) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1695919) (lf 1116992771199516683) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 105557411659816) (lf 16040452267) (lf 16040452267)) (node (lf 14967005335) (lf 981896882375311432) (lf 14967005335) (lf 14967005335)) (node (lf 3326235) (lf 828753601236353050) (lf 3326235) (lf 3326235))) (node (node (lf 12282224791) (lf 1035951068658057312) (lf 12282224791) (lf 12282224791)) (node (lf 12550824091) (lf 136350985551924) (lf 12550824091) (lf 12550824091)) (node (lf 14967070927) (lf 7674512142180183867400) (lf 14967070927) (lf 14967070927)) (node (lf 3244369) (lf 1044936279626416164) (lf 3244369) (lf 3244369))) (node (node (lf 2080595991) (lf 864793387331960856) (lf 2080595991) (lf 2080595991)) (node (lf 1745097) (lf 112163071459380) (lf 1745097) (lf 1745097)) (node (lf 1044962122311188646) (lf 6051198665889813790732) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 109960223064088) (lf 999913472794493008) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 548875) (lf 85764591550475) (lf 548875) (lf 548875)) (node (lf 87046200935750735069642768) (lf 1117002666804314136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729796874311) (lf 981901273039798324) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 7674539165976971395084) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 126455380754443) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 8264979100320919928860) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 1053952276450312250) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 1044936278552674324) (lf 3187075) (lf 3187075))) (node (node (lf 11879587985) (lf 954868683447631936) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 954865381221548072) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1035944476218802260) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 7674755346455666966554) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 981870486713761816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532087) (lf 1116998272247857216) (lf 1532087) (lf 1532087)) (node (lf 123709890896033) (lf 7305631303900850290696) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342687) (lf 1071957877524906022) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 981870486713761803) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 1117015860944044056) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 7379535399074901999670) (lf 128106595147913) (lf 128106595147913)) (node (lf 909393) (lf 828755799320117260) (lf 909393) (lf 909393))) (node (node (lf 112711552966797) (lf 116557561364532) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 954875281658249244) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 9150593969139103825978) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195149) (lf 6493992586751244533782) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 116561923440651) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1117002666804314152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 1053965472334872660) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522871) (lf 828759099197227040) (lf 3522871) (lf 3522871))) (node (node (lf 10477894764999764770828) (lf 136347495235608) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953460897) (lf 128657088938068) (lf 12953460897) (lf 12953460897)) (node (lf 15772442819) (lf 747672310840082440) (lf 15772442819) (lf 15772442819)) (node (lf 3375481) (lf 1044936280431722544) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 105562176487464) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 819749700650844188) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 9150485880549023481910) (lf 129207314800843) (lf 129207314800843)) (node (lf 1728691) (lf 5903633724897170210836) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 112162400288779) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 9150620974244193681436) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 8265096213702441074752) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 1044917583902081046) (lf 3227927) (lf 3227927))) (node (node (lf 116558232961156) (lf 1117009264881107028) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 1117019159478976552) (lf 16644513974) (lf 16644513974)) (node (lf 1576312652513886238) (lf 5682227753418909384712) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3227975) (lf 7305658340891777351716) (lf 3227975) (lf 3227975))) (node (node (lf 103914654638221) (lf 116553870114840) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 128655074705460) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 891787498916200456) (lf 131407277777123) (lf 131407277777123)) (node (lf 85771235328024) (lf 130854232637528) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 40134926082057) (lf 100067101990966) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 128653329858588) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990906280989769868) (lf 8486511180285328752694) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105565) (lf 7305631310497920057364) (lf 2105565) (lf 2105565))) (node (node (lf 2214731789) (lf 954865384644313146) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 119852807651368) (lf 1450033) (lf 1450033)) (node (lf 14899888278) (lf 1117004871196672072) (lf 14899888278) (lf 14899888278)) (node (lf 3490077) (lf 747682206444732442) (lf 3490077) (lf 3490077))) (node (node (lf 48929945346069) (lf 1117015860944044043) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559227) (lf 954863188104085558) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 6051207670890045292552) (lf 1827023) (lf 1827023)) (node (lf 3424597) (lf 8560226089090658467876) (lf 3424597) (lf 3424597))) (node (node (lf 10805829783) (lf 981886979388424216) (lf 10805829783) (lf 10805829783)) (node (lf 1679493) (lf 1035933474257109044) (lf 1679493) (lf 1679493)) (node (lf 8121032807) (lf 828743704692031500) (lf 8121032807) (lf 8121032807)) (lf 13691346968)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568470110236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 15705145368) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259986953) (lf 1117009263874179124) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207784521898) (lf 6125039685380314759180) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155085) (lf 136350985551883) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 8043645193033766928412) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 1008918479200059450) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 8560226080294565445652) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 1035933474257109003) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1116994970222805032) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 1035947774753685594) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 1044919782925336602) (lf 3309867) (lf 3309867))) (node (node (lf 120409073885339) (lf 1116978477548142616) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499295) (lf 1008916279237279816) (lf 1499295) (lf 1499295)) (node (lf 1153045214564941984) (lf 6125057697579801018376) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3514795) (lf 936839987864404006) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 1008892087766876188) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 819740897712603164) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 8264979114614571089974) (lf 128107132035209) (lf 128107132035209)) (node (lf 860241) (lf 936849886958714892) (lf 860241) (lf 860241))) (node (node (lf 7527046286980775231620) (lf 126450682724363) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 1117004868243882012) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 7822320312737077985344) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326221) (lf 7305658333195195957270) (lf 3326221) (lf 3326221))) (node (node (lf 29139004497941) (lf 126457528238091) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639143) (lf 126457528238120) (lf 12416639143) (lf 12416639143)) (node (lf 14832853197) (lf 1117021364676395092) (lf 14832853197) (lf 14832853197)) (node (lf 3506491) (lf 891813892027105312) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888305586188) (lf 109962706092056) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557171361) (lf 1117012565899018330) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859749) (lf 765686709349597192) (lf 1859749) (lf 1859749)) (node (lf 3473785) (lf 936845485422542896) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1351813) (lf 13691346984) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 1035922482765021212) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478226456714) (lf 1035940076695896118) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798647) (lf 675621313871790100) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 981884780365135883) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 13691617320) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 8265123235300205346880) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3408153) (lf 828750302701420570) (lf 3408153) (lf 3408153))) (node (node (lf 30238650343447) (lf 1035947770123173978) (lf 30238650343447) (lf 30238650343447)) (node (lf 172627285393450) (lf 105564659515444) (lf 172627285393450) (lf 172627285393450)) (node (lf 15101321435) (lf 630578720528236552) (lf 15101321435) (lf 15101321435)) (node (lf 3408201) (lf 8560036937906308562980) (lf 3408201) (lf 3408201))) (node (node (lf 8117414157133615939732) (lf 15703900184) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 112162668757044) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 936823495189987336) (lf 131407277777063) (lf 131407277777063)) (node (lf 11543863320) (lf 8560199086184591867974) (lf 11543863320) (lf 11543863320)))) (node (node (node (lf 79791760605869319544422404) (lf 109962706608200) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 7379517370382741323804) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 7379562422871689527354) (lf 6376005711) (lf 6376005711)) (node (lf 17248936159) (lf 6125057704176870785044) (lf 17248936159) (lf 17248936159))) (node (node (lf 3288473609) (lf 981886982677020730) (lf 3288473609) (lf 3288473609)) (node (lf 4362477609) (lf 136347495333928) (lf 4362477609) (lf 4362477609)) (node (lf 53332287332425) (lf 1053958874459701320) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 828755800259641370) (lf 3244321) (lf 3244321))) (node (node (lf 18143619751945) (lf 1117019160754192486) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 128655075672118) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018337) (lf 7305586267904576503816) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178841) (lf 7453250308979743342630) (lf 3178841) (lf 3178841))) (node (node (lf 1302683) (lf 900825483422728216) (lf 1302683) (lf 1302683)) (node (lf 12027628456416746422278) (lf 954873077803057204) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121032777) (lf 666609716570521612) (lf 8121032777) (lf 8121032777)) (lf 119855827861528)))) (node (node (node (node (lf 1335429) (lf 819740897712504843) (lf 1335429) (lf 1335429)) (node (lf 864779649745649808) (lf 1035944469373550616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333745161) (lf 1117012562409111604) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648378493358686254) (lf 7453205258689818394636) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1206980094371930122) (lf 102258474123275) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816082649251) (lf 9150449837458353291292) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223439) (lf 8265096210403906191418) (lf 6510223439) (lf 6510223439)) (node (lf 3547567) (lf 7305604289999667413014) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 954873077803057163) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 1008911876090232872) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 128657894506592) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391797) (lf 738678305724858400) (lf 3391797) (lf 3391797))) (node (node (lf 8043618172539944263818) (lf 102258474024984) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 21475368992) (lf 116561924161620) (lf 21475368992) (lf 21475368992)) (node (lf 1859683) (lf 7674584199774221926408) (lf 1859683) (lf 1859683)) (node (lf 3539303) (lf 8560289140584953397286) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1409392645) (lf 1116978477548142603) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 112160655343644) (lf 15235080355) (lf 15235080355)) (node (lf 1486237360290619402) (lf 8043645207327418089526) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1657385142991847472) (lf 7674737324360576057356) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 253963) (lf 136347495333899) (lf 253963) (lf 253963)) (node (lf 103915728511117) (lf 1053958871506911260) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1053952276852965440) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 891813891356016662) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122309) (lf 981901276059746388) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388631) (lf 1008922871206674472) (lf 12282388631) (lf 12282388631)) (node (lf 15101304989) (lf 1053968771272458330) (lf 15101304989) (lf 15101304989)) (node (lf 3408193) (lf 1071957877122252832) (lf 3408193) (lf 3408193))) (node (node (lf 121506840682651) (lf 123156845821976) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197695649) (lf 837769590141796404) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 792708307113869320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3219847) (lf 108863999901766) (lf 3219847) (lf 3219847)))) (node (node (node (lf 319495) (lf 123154362794024) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 837755296490618908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301387) (lf 8265096208204882935862) (lf 121510062301387) (lf 121510062301387)) (node (lf 206716307161176) (lf 828747003763834900) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433735) (lf 1008906381418037302) (lf 1433735) (lf 1433735)) (node (lf 1450159) (lf 15704883240) (lf 1450159) (lf 1450159)) (node (lf 14295916693) (lf 9150593972437638709312) (lf 14295916693) (lf 14295916693)) (node (lf 3162395) (lf 720660608680460314) (lf 3162395) (lf 3162395))) (node (node (lf 10256632915856673923078) (lf 128657490919435) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685107371) (lf 119858310889524) (lf 12685107371) (lf 12685107371)) (node (lf 1843423) (lf 6051198663690790535176) (lf 1843423) (lf 1843423)) (node (lf 3244363) (lf 8560081973902582349860) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 954863182198259736) (lf 1302559) (lf 1302559)) (node (lf 1679555) (lf 1035930175722176564) (lf 1679555) (lf 1679555)) (node (lf 127008828350631) (lf 8560289124092278980616) (lf 127008828350631) (lf 127008828350631)) (node (lf 100064886702104) (lf 1044943972181147718) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 900799099506311300) (lf 13691617419) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112241161) (lf 8264961085922410414108) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 8265006138411358617658) (lf 7449731147) (lf 7449731147)) (node (lf 17181819102) (lf 828753600833699860) (lf 17181819102) (lf 17181819102))) (node (node (lf 5436219409) (lf 128655343837242) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 112162400288808) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972287513) (lf 9150566955237920948296) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227941) (lf 7305703371390492999706) (lf 3227941) (lf 3227941))) (node (node (lf 10330573015638421454868) (lf 94568469200920) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953542831) (lf 954865387127341114) (lf 12953542831) (lf 12953542831)) (node (lf 1585320401457315872) (lf 6272586614173472079880) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391835) (lf 792724799788285990) (lf 3391835) (lf 3391835))) (node (node (lf 1826975) (lf 128655745875992) (lf 1826975) (lf 1826975)) (node (lf 12027736546106338197510) (lf 128656282812468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 6272568601973985820684) (lf 16712016103) (lf 16712016103)) (lf 123151744958475))))))
set_option maxRecDepth 524288 in
private def p34664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2440fc913ea29b048401a514b83de03a235fc40309e1032e06586bf0f421e2c2a6514980c6012403f51478d7e032a86dc47321b545160249026a28710bc03f514182261224074513f822644f624580e8a2770b8418351398e961a8a89bc6e10e9944d608e81e7217d44ce1e28440a263044c896512f8e9a1d763df875ca25b024c16d80e888af025422b512b80b6032c35c87bd0d4601d400390988e9f043c11046bd81961ae435e87bd0f5a1a8c3a7807300120fda22dc09508b544a603382dd01d1449e06a80e70605449601c809ca24703541835121a1be1c5288dc0f708f6446a88ed11d0195447e02d841107f9447635e90df00e91b0e36180ca82b7016c0b8815aa2370a1c20b869580b61a5288cc6b90195426684c8260a22f016c13b803d00e1431e0b880f504f60b4438550a187360c1a385c05b218e1e34385825f0022001c85050c780b61aac36990c6a22b03440718306a2271b3c37147178f1a1c5a857c093215d444611a82c6a21f047c87147558e761d52886c1cb2081442e02782b7221308d412746bb8d76032a809c0cb094a404c35c5107a1ea0e82882c10505fd440e870820ca16f08cc85b510180b603b404c807321ff437c35847a580ce1e92147c08b051d0a26144870f0f6d1cce3e08732a1df041487750fd821e0c1a87dc76b0e761ada87cc105057a0bfa87bc2dd060d432e0478105057a432a87ac7b30e8143ce87889d7182a04e453750f1a1e204dc09d8abea1e3288409e8994a1df0af418150ed85ba09aa387c7a70e1d1a7634e87728f4b0b743d2477f8f821dfa39ec6550cba0cac13e839c8e631cc43e1873d21d70bdc1ce5075a0ea1cc23d9c7b50f651b0636080ca8edb1f043b650e9861e0c8a350c39d0d421cc2873c30f0641424e0819092a1cb1234074469782021a5a871c06503f60ce40b450d9861e4362388c7bd0e211c1e3d68706a1c31bdc86fc7ad0d4d434602f827b21a1437602e815aa17f017485f50db81fe032a86cc32121af41b41ac50d58f861cc2869d07d0cb901f6023807ca1a300ec03846af8f7e1aba865c04f016142f6045805f0462432c14887050e271efc389470380be432a34bc08f008a02c2347c7030e161a3c34b86a30ea642f2867c6bd01951a5606586b90d7a1a3c34a86a30e9e42f685e8074a19b1eb43a750cb84620982864c3c507fd431e038800502b14316024902080f7011c03d50c3812a121c07450c1a182032a367c7ad0d9d430635f903702b142fe06586bd0d2a1b3c0b0471b8d2e1c6a85ec00907f1424e04781cb21251b2e3de86caa14f017485350bb80ba00f407a8171217301c484ac0cb212a1a8a85bc2e900ce0cdc13546e58f421b9284ed09d0e0542d60f38158a1671ef438146e18f7e1b82858c09305ca42be11a82ac8e971ef43a550ad81961af434a874f07ed42ae34790a98de6083a0cfc091033d429e08e90a581961af434a86cf02b5428e08f81688da31b443d08708a1430564038909f8d9642763de86a28d8f1efc36350978126425a84dc6970e15426638580cb0d2e1b0284bc2e50551068e0488127034542563de86b8a1270134058509180ce0ba43d2c23304d5020603180808d371a6c3d2508f804200cc127500f8096403a846c10900f5422e04881a2a0a30fd4278472f8a0612842fb90508d3f1a7c397506da0da1cc2844c23d047e1942843c6030cc942163b9865f0d3b1a743dc5083840e15fa840c187036141fe2a484a10af9417e82f8730a0fb1ec438fc7c10e3d1a663d986990e820e7283dc689068e19a283cc23900691a86350873ca0ef082c1cf50758d421cf41cf5073873e0cb4838c73d0e531f0c394506f84120e7a390c721073e1a643a0506d8f861c72835c30d04b20caa834c6ed0edf1ed43b7477d8efa1f0c3745067825a194236dc69d0db541963c187970e6d418e3e1877ca0c31df482fc7c30f5d417610d859ca0b71bb482cc7b50e41415e2a280a70432076282ac3770ce9414e17282a4a0a3196c827c57d09771ecc3da8792896312c406a84baa09b007401883f2a09708dc11a836ca0930db4049823505ca0a9a15ac235056a0a92823c4eb09ca04c2822c063021601ea2c8c3cf0b21410e04a848f079e116a820c11f0291374e6e98dd7081e373a6e9cdd31bb2104c6e6503f86e20db281ec68520770dd433a4dd3883210346e9407d80c6042403e4001801200140008475081a0fdc0ad90398ea240de3d086d0a06b1024819c5d10ca140c606d80e1006908e611b82390ca140be08481ef043d40b624c80e8a057192c277466d8d1219b2814c10903de0882813c109204b018c03d47878f7a1e1a811c11f029508a606780dd0449088e11480d10445320e5c7837119054086031843700fd407e2c5901d891612e280dc063021601fa80cc063086a01fa80bc10f07760c1a80ac4a50e96404e3de87628b23025424784528b1316442c786748b0b16242c28674a01b02541e4900ca02312240348427078e1022807c063021a10cc03e500d88ba121c229500b8caa141c32f50098a8a401e1bc8674a00b0ddc801c5450ce9400611d82a49fff14f433a4ffd8bc23fc27fdc125025e075a7fcc12f03393fde2fe85030cc1131e32a865e898b131426380349feb197c32183209fe70c4c1ab4ff184760b8c1394fef84b20a227f6c4a11a41) (ReplayFast.packedGroup 6 0x40f445b8917061e49041ae9255a1aa1ba2929c67506e2223a928c29d0c25493e3c18516a49b19d41bc888ea4970d7447d52498112022c1ad838311f5491e47d88b7248b0c3c1ae5243846a0a9a920c089010e08240d9523f8d1619d291ec4bf0a3148ee02f8753219a426c867800d04c148e6047810301d148de18f9235803a093a919c5370a5d48c68de820ca45f014405951cb8222472a916c6af0e9948ae1e2841724530fe4913d13900e948960f98111227940e602e87bd20720582911c1ad013548862d48610a43f14fc0ee521da27201ca90dc0450165486609381d48acf159c90bc4c90a5148560fa81270335166e2918ff88b2b166c3378594a427042c80cc04b203148462608238a41f07d40b4520d899214cc2ab8528a41704840f681b9033548260cd819f025e14a2903c1ef075e089a902c1130605455e2d89156a407176c32852018a8619d28ffc6870ce947f62af8592a3f70cd41e8c3d307a219428fcc75507ed427684e8260a3ef0b7c1d491eaa3eb0f341f943b983a247d41e083b90ce947d60e78589060e0c2407380af096d47ce2448408a3e3053c2a181d8a3df12fc28951ed845a445c84e825ea04f012c81351eb82260c1a8f4c4290811479e23b8748a3cb01940fd80e8a3c70b7c8a851e18b16089a1dac3b50ce9477e0fe8168a3bb41c41ce51db8356026a8ecc3a90731475e00e9024a3ab0b84181514b80ca452a8e9c0e3043d47468638072a39f0ebc16f90fca39b0b5c86751cb8b1608928e4c1ff0731471e2a08674a38b0b7c1834381870203a289fc2df03fe44fa816c1ff20591c561178714a38716a430b51c18af612928aec1fb00ca45728dfc20f237b026c35786f4a05b0bb481651bb8b46185a8dcc6c90d6146de20d857b00f246d6870820ea367431c03851b1861e0d5a723c1791c8d46be1948398a043043481051ad8d461b2c8c451ab86421c7c39f839ca35315ec10751a7891212ca85dc10321750b061608674875b0eb433a5179a2f21a8a8d2c3c707e5468e3a486c30d461d5403a91a180120fda0a0d0d9028142a63a490a8a097412c127519f834a0542889d0dd22260632899d1330d891c5e012824e8d6b1c5c35a87a0a33b08c4859871104be0a3c194919b86aa0e628ccc1a50135465e86f8074a32b125c1e38408a3270e648c8c2ed0cfd463e2c48226a31b0eac1a4518b83f6428a8c4c1e7023a43728c3c49701d11c5638a8290a30b1d8c2525183a06e43728c0c4291ba545fe23580b2a16b1b2c85a517d824a19428bdc35507360e628bcc6cb02b545de083846b016945d635891738d9e43728b8c6cd22df1abc04e516d822208828b5c53d04490f361e69169879619428b3c1e90e914596038909f2169458e3408668a2ab1a0c2af867ea28701c48a0c6a322671b2c86e51258e521c7288dc1092233011c8125101886a0202864c22d0491431e35286af013542f6384903702c142ee2c484b8a13304740b0503580be42626e9c06920691f0e046911a8d1f018434747c183c642ea3dfc08d22651ef623e90c88f6b021c88047ad8bda374a3d5c1e322a91ea603491428f4f01a48a0415b83c6056a3d1c1e3218d1e8604391248f3b0b5485e479780a6093a03ac05b00e901c602d807080ef016c03b407380b601ca03cc05b00f1097e02f825e813b021c04e40a1810e0282148c08b05210636044818c831f02240c743fb80c20fea1fcc06107f110f6046843c87ef01841fb43ff80c20ffa1fec06107f9098e02f826284c3017c130416180ba05820aec05d02b9057e02e815e82b301740ac443f811a10fa04dc0870135027e043809e88830234220407b80ca01ea396c7b50e591b663da86d88dd71f0437540178f5a005a3bcc7ad0ef11b263d686c88e931ef488c468d8f7a1a323a3c7490e8d1ce63a487388e4f1d2439346f18e921bc236ec7490db91e563cb87948f071e5c3c147738f2e1dca3adc7970eb51bbe3cb86ee8f371e9c3ce47598f4e1d62349c7c30d251e3e3e1879a8e771cec3c7476b8e761daa3c6c78d0f451c063c687008f171e843c5477b8f421dea37cc7a10df11a463df86908dfb1efc37e46498f561922349c7a90c91005e34980168d231a4400b468d8d1a005a881c0f500b6440a85ac11d00ba42d28b0c0530291062e0f0818aa1db019c87650538126414a15ac0930569407e088901e88a7025422940b7811e02da05ac08f01693ff60338ffc84d7019c1354455812a115222cc09508b109ce033827284df019c137426d80ce09b2138c06704e10ab604982ac854b024c15242a781260a9a154c0930551400604990008557024c155440980d210220b4c06502d1020e03180828167023c05940b1811e02c203fc06300fd3fe60488ff8833b02440ce419b8122066a0d0c0910341406e024901aa18b04348624ff180ce3fc28afc6830ce9457617690e4a11b0194846515b82fa083a881d10300e145660f790a380ca428a0c5c0890236069c0c551578b5e00d238cc46b09691a9e35387ad0e320be2868c0f721a1436e8788be083ab01940f7816883a7075433981d28e2b1bfc38a508d808a4232855c04502024092149c08b05251d8639d87608dbf1ef436f4099810e03c402080988dff1eb437f82488d7303ec04690db0af642ac35c5155823205ac0ac5153859245460828306a29f)) (q (ReplayFast.packedGroup 6 0x1c943b9888310bb13ec418c4bf09ad1f7e04780290036024446287df113a237c187883106461c943b99201029e23540ed84fb0a72135c25f88d89063023c04881330276076c2a188d48f9f00ac014831f0d124c1c3e780db005a130427891810cc91fd604a80910a6a4c3a3e7c029003605240669025260e023c04887cf106223143ef8821113a235418783230e4a1bbc3b987f510ba4c6c04a84bf11b2483498b88de90bb208406b80cd012a080411081b1030e483446c47f5875639323e7c7cf10ba1f6c09e87f490bb04e409b88ae8f9f1f3c40e813b105920c641880290036052406c802b04d64c1c06b80cd105a217498c822090bb21743fa80cd0036409404780911c9a23dc0b981711ad120c6014801b02920364015826b019a409498388a1104a1f3c40e881106260c8c38e87250e521dcc1d588f71cd635640b984d7097e4b9c4184e6b862605c40be832d0c82135a47bce671aba09ec1d48e6a914300a400d8149019a409498390d70fca228418683230e4a1dcc97b83ab012a023c0488e4d241a23dc25f931b89ae05cc0ba8d5ca5ef1f9406b80cd11f2088498b50d78052006c0a480cd204a4c1c06b808f01224b9c86b93190442393497b8187262e255297bc0911ab605d497b4e4d9c9a37840d48e4ea6334c1c34480db005a19948aa855f075613cc2ca85d5085a102286bc3130fb61fec191818721ad4c5e27d82071ce54c5626b931386464c463938774a3e3023c014801b012247c40e9530f898614ba986c01b0056093a985d1bb12f54c26047809305914c1e06b802902d14c1618382c48b9f173c3285303858e03640668306a45711ec91553018b42194249dc095012646ec49d52e7812a024497352ff812a221c906888ca5f7195497d52fd8e661caa97bc08f01224bdc73152fb865a197c97cc69f0f754bde76f81ad1c214bd62af8596a5e712e423752f180724bbe03990ff0f41449632a83130646449419650738caa0c4c83952ed827a2282707c1ad034e383a975c67307854ba634486689c4706ac71152e7899215a429852e585c608ec13652e385ba4b72970c05101694b7e12082430ca14b76119826ca4cb49941bc80b2888311ec1e283ff225e1102346c05f045a1a328f4c3c723d14b6e08783bb05fd4b6623f83c50b8a0ffa96bc5c507f94b5622a845b0a6e4922969c08d08fa1d22968c2871f194b3e0ba815ea59b15d42a952cb820a0acc05a52c983ee0da40cd52c7821e4b160f880e8a5870eec18052c1821e4afe0f980e8a57b0b6c18152bb891212d295cc2db055e4ade11a82a4a56b07c416f83af07314ace25f8514a54f019495352b1a52a03a4048836ca5530d440f892a8a55f0f1423d8415243b48741fb52ad9bee05d46f052a9a552089a955c16d02f63af2954c687069219a2953c06909e54a9624b867ea54704440818df4a44f11d4208922707f94a86029814ea53f178413940a18356028294ec2df07314a6e20d87b4a53303b401c809aa18f431c86851db8d9a1abc8ed519981da00e48cc91caa52f03e423990a4a52b024c17280e8a52708c41485291a01a37ca947c2e904d54a360e78674a51704b41b3856921154a2608c811d1bc54a1e2af84eea50b04b484552838e7e0e7a852c05d21494486890828ea50308c4147527f80ae00d293ec6830cfd49ee2d58650a4f30b3c1178290a4cf123c933527783ee0da41728398a4eb0da48294309820a02d2180c30901a60c02939d0590e8149c616182c703a20b02937c545015e0772936c6890ce9054e090819a829b054c00e814ca4d7181433242b585ce0ad2934c107096d499e1e78408a4cb041c05a526380a2119492fc3c907e5492e29a84c309c525ce345859292d3192c2dd805707960fca4acc4c109c52526225920c926f1cd482c90e8922f0a7481f48e18b46184245bc537089614a2447c5a7006920e6044808d247a12fc3c0876f09ad1f2649b88b70d0a245c341896911c21cdc377924110721f240428089011a021c4478973015e25244ac844b2376383414d83df07de065401a494991c21cdc3c18089011a48f44a44975a4ca0c8a4a4c3eb129123ee2d385a50069238647088fb0ad2256247dc8b711c219dc044808b24c6223c4b985a30ca2184c185829d2495238645b868112ea1a0c4b48089011a497c4ac88fb129248f427c87810f66238247dc3eb126d238645b868112ea131c4709267071e23ea933c08901160d74932c6430cbd498e45b868312d21a044ba8089011a12f428c87810ede49842608948a4c313e426a525f92e6132445b866f0a52112c49b525d898614a292dc1972493132429552478c3619fa45bc93724921e1439c88b712d214f444786750112022c1b89246a4a70dc433a524da1ea0e7a109c219042603a2924c8b712d24924926895924a624da92cc13d0369495e176862ca4a722dc4b4855b0cfe0bb4929844b088618b2929c8b712d2156c33f82ed0f92021429692530c5a12342c9525383ee19fc17686250cea03a41b084ad241208642cc524d916e25a49248089011a145c28c8549097a13b48088592a493022404685330a76493245bc089011a22dc92487370f06494a924c8b7249220e42a28936a49322dc044808d2492245c92086e920c6494e49b85370a8249364ac923d129122de92988fb249a20e4044808b111e) (q (ReplayFast.packedGroup 6 0x218c24d806900c64d2e3028438a3570c348d54fbb8e3e1cfc7a4c2f70741236e2ff88c90942236a756c06900ce018c6d58ea99e9e0a047bd4ea180d2019c031840d083636aa73ac2f7120923262ff86051191247613a82771b7d218e75088d11239180e30188631ce93a863fe87e711a213dc3f84e759cea1a0433288d126c939d63e880df019e019c0318e751bae36bc9bf93889ceb1f4406f80cf1cea09ec13f8ea126fe0c1c7db4ea181be033c1838fba9ceb1f4406f80cf00ce3e5c9bf8f9d050e0c1c7bf486381ba180c067822700ca018c011801910c64e047508e7502e605e49c18d589ceb3a840328063004600646c88d6d26fe05bc9c18e749d43019c032817502fa3a84754827f26fe3ab2431c069128e4e2c9c68f471e864dfc7a4934b0b8609fc431538d80ca05c49b68ecb04fe4dfc767538b928e037c06780631bae364c9bf936d2713377413e83071b7d4e1e3a3839ea70b09ec0bd8e78a70323449c04f299ae605bc6b1494780ce01940318daf1d7205c4794460380ce1a243328603128e4dfc7cb538391a2053a9bfc0e1019e4e0a4a3c023003223440a7894726cb1ff43f884f712cf18143f3494780ce019403189471ae205ec728494780ce018c0ba816f1ac1180e344866522c60d1c9bf860311a301a403284c109e1180e4688603123a1ff43f884f70fcd247648e84ff09f6248a48ec9430a0a2472468d3652702236c27d894704b2234246dc8db04b2259a9c0c85f09f621629bfc06326fe4e046eb53838c0a12e29c0c06500c61a2407080cf00d2008c00c84f10982053c6b48819200a12da9bfd163068e1a240348065004600649bf8ecb09e21994260814f1d2a05b42ff9364a6ff038406784b926fb1a249354fb9a3d63ee29b2c7d126ca1f729bac0dd019e01949ba937f02ea05f49be8ea4a6ff4dd406e80cf00ca3b0c0b8937d1e754dd606e80cf26ea4df69748226a6eb4dd4032806326f7371c0b98d74a6ef4dcc9bb8d6500ca018c9bcc16b1ae94dde032937326eb018c6c65373a6e605c40bb8e54a6e739b40b68ea4a17b42f41315371804600640a7536f81ba033c113837704414db642f820b109d370613a8dc0a4df0de4937536b8e3e0c8a9b4c9230fce082c4825367823242923c9d0590f254d9612c8802a6c719d42a1854507e54d863408664a6bf362413e8d8aa6bb037c0678306915709fc1438f2290332064455535b8a7219d273ac06700c639d4733827f1ab94d6698890e89ea33d4413f8d9ea6af01bc6c6535580ce018c6d48f7905023d32494c27b04ee3d62464c8c904b224a29a9d03526a300541ff534f84f61f429a6c2771bb14d2e0348067269316842f34f6180d2018c6e182771ec14d1e07080cf09714d16354875108220fdc0048072a687183430785e2a13f427c0af534185a240d2347c68f04c14cfe325864f04894cf629c81dca64f0b641305197894a465c3b34045808a4c9a99dd03108114ce624b8408a66f16a430c53358bb24b7279acf3504f63caa999c6230b52178a998c465265f0f2422945238a46422a996d08904d54cae1b99002831f14440c7509983ce4262994c103037602c21ebc4cb07ae1942889c5370886159a08ec1e7023a069c0b59112a64f040403f5325a49a1982991c21d095a1662990c37903b2487c090908aa63f124c30483d708a9221e2af91550d0623e497a88870b26456419f84c109da480c808525f8426497a455c7cb0fe204f43ec48199156206409d8828915704e409b88aaa63b019c136802b01d14c6e3be81b2a6330dbc33a53178ca6196a98ac4c10ca140ee345903aa61f011c040530b8c82190c98a525f8a7e16628e1c4c90a52499c27a500b83e24a5215ac5a323760ad43084fef8b76015c92f48b98b460a5c309489d86f202bc163487387b60fa401a40b780a202da424c0950126470a3e7c7cf25d2402c43987df06ea0254047809323760b1c16482ef048e25ec471865d0f621edc38f870f21ce227445c8fef10914bfe12c8f8ca50f168484ec4030bcd402e04a8093201617e48dd8864a0171f3c2f6866d11ff0254049930a90e7025404991bb11fd1f7e3ef8872918b427403a47df8fbe226434487cf0cd1223618f8650910f13049434883812a024c8dd46498c921dcc26a487f811e00a400d8091029e076a437c54508dd1f7e43787df110521ae7368e5f035237ba40bc53311891f7e43787cf0fea221c3ef85430a76205c0c3886a8fbf1fd444380910fae1f7c40b81871e0e142443d83e310fd21ae40b87d701ae0334048888d0442081c76b47df811e02441bb87df03b62234099900b10d64bde3d892e78e3e43a23e7c7cf069d220e43587d70626220c280813b06461c9439387730f76135c80584bf25fd49c619187270f76197a86bc08f01260b1a735c30d026e0c8a726c30d06451f7e1bb808f01221f7a498c4c10d7d23e629d895891ef39940d48de691c7195432988e291bf1ec446cc71f21cd23563dd87ee918b0254048855b0a591fbe2fc865c8fbf14fc10d81d88f9f1a243e7837723e2086c3ef87ef10d60eec1bb809324e11fbe1bb91f104360eec3449201011e00a400d80930122053c0ed85450a720b1c443830d0fde1f9447988f9114304ec191931110b91fbe45087ef11192286874888302761f5a3f7c8a10fde04ec49848a18fde) (ReplayFast.packedGroup 6 0xdc44a743618ae602847ef817701ea03740348023041e06943628ea703360d8449f494f85fe38ca49fc585254d1b160d280cf003245fa050c06900c63f7c6e180a11b9d062e0d6818a8453033c00c82b70161062e077809a8143018c03480651aee102c06e80cf004e00640b786c509a613dc1f9818b0452028429e82208453018c03480651aee05bc06e802327761ff46c0938f09e502860508675077e08a415fc58d254d02860318069276e02849cb8d808143018c03480651aee046486e86cd0d5e009c00c83f300ce36ac067808901423554931846b0162372c6e682b9057e11cc6dd8db501fe429a050c03f0141062e20586c509a6009c00c806900c60fcc27b80651aee05bc08c813301be06942a2893f1aaa00fc0c5894f1b02076c0f3837921ba1b34357809b01e24b6a0c5c06300d235540998d8f03ba03bc0c5494f837a19d41df93a101ba033c03480631ba21634113493f8816009c00c83f30a8a019c03480631b5601946bb926308d602bc6e58dcd011a11cc1de8dbb05a203fc85281e303ce363c9948d808d8b018c03480651aee05bc09980dd0046253c3628d55127e36040ce81c912b21fc249fc06300d201946bb816f0266253c3628d55019e00649dc80b301624eec9de846d00d20194279934b127e061c47783710cea0efc2c68228a77b4d2c41453bb80c601a40328d7702de363c0d387caa773018c03480651aee05bc09987f12267150c4ac46c580c601a40328d7702321b146c081e722664ee2362c03f00c601a40328d7702320374011819d034a050c36286c90d961ac486e80b901354b6e96d8dba929f01a4032924b09e6155c30189439286140c4a753b9807e06ac0a1539781ba008c9cb53b780c601a40328d7701ba008c0f38d81272f06f41b0819aa727009c00c853b272d062e031806900ca35dc0f180df01ba01649c9820f0dee1bd436786e10f560ca41d1839906aa0d840c58d80a72701a403181ad1aaa0374067806900c6008c00c81a5034e4e4c05853b580320094160824e9db300fc0778ed8a76701a403385e69b6b0b4416a8db4a7630ed48f551b582e246d403853af8a9a1cec36a53ad80ca13d21ded35d076b0ef41da53ab8f7619829d4c3a926b94e9e06e802321160dcc0ce475b8eb610829d2d0dd0daa1cec2a953a38c9e13d234ec69d09a93f7e7ef93a18a924a9a83ec65d20fa0c8a9cfc0f704f60b449cec749214a1a8c0028070a7371a2c33a83b70b2d4e562088e949fd301a49ca8ddd9bba10542088fc89bbb3efc20d8fbc8f5b01a40318fe90f5a37742068dd89fd310547f44ddd80d2018c3d68ddc9fd3104420b8fe8a73308c481a470385aa1c0a8f6c27723d93d3e7f380f700d2019c7a78e29007a1e8487f80709fcf0bbc13d8eac9f733ee47f353978a7a0fca9cac06900c6370c6e3840d1b894e4e6c0939186e2066a9a0c27526814e3e2ab819ca71705cc0f18210a707434c7264fdf9fbe4db62af92a6a6cb037c06783029fbf23449b6860312da250c27e80631fbe102c03493470f5a4e0c3304fdfa6da180c4b6894309fa3f7c20580e1019e104420b936501c2033c03385b909723e5c9bfd37f1ed93f7e9b68fdf11a2126c301896d00d2018c4a184fd27163a827efd36d01c2033c20584b91fbd4e363d8871f1c993f7e034806700c63e447ef8dcca717373c7efcfdb0b724dfc7b54ea180d2019c7c98ea11f213dae7b5841b1ed13f6e7ed841b083a3f7a7edcfd9083e3f6a9c1c7b10eda136a9c0c27b10bd4dfe13b885ea6eb1d448669037219e002c86e536d8ae64db420580e1019e12e49ba53778b4216ea6e0c64b09e136ce6e08db28eb71d6c3dc53758942180c03193771bad4db69b685ed09424dd420a904f26ea10549b684a10816180c07080cf00ce12e47cb85b91eda09dc43353758942102c301937526ef140c27b88d1129d4dd607080cf00d24dda9b6c4a108160384067806926da4dd420f937789723f629bac40b01c2033c03484b91fb54db620a84170942102c07080cf26cb12e47f453558e3e0c9a9a5c54112b1413e8278660a45b48b420f84151f8148b67df84171f9948a620593469e8724a49aa4ed9835a3d0a753cea71db206ac70e4ea7835a069c7054e6f80d20194753816d1cdd46e622586109afb0afc17f4d5b83ce429a6a8c7b10e3e0c826a7cd4f1aba352c0d48d5a9a9f353c6a881ab1af9353e0d681a71a9d3d0e04d91b902853cce39090e892cf0054003922891b70194031937691931a8c3a583f6908b48b404d466d868e19b2301c8450d121994464884520f63d0c9b286030c0a1f9c9ba88db0756251a464cf430c06126c03480632696214242cc34922c521164228f4326ca21649b0896701ba033c11380df128e09ec3029369060e3cca42cc0dd019e089c032802300321f449b68eab02da4e02422cf4326ca037406780630d02199442282271b2618149b4484580c6008c00c88c90fa22114468814f10b204ec6b448c9a0f6019c03188c91b5d3d0e03193650c06019c8b186810cca4e0c83d8f431b5e236c9bf885e9e870eac7a1538381ba033c1138f4327120374067822700c6364c0328d7b004600640b593831ad13d0e7a193889bb701a40318ddb08223f727a1c06900ca104476381711e854e2625087fca7034e0c739537f8c0a128442853658c06)))) (q (q (ReplayFast.packedGroup 6 0x364c02c840b01ba033c0138019057e0884113936f077e4d8a15fc40b1fbe0164031816b1b264e4c15f83bf076e19d215fc40b272602840318fdf02d6364c35a8dd701ba033c10f81cf04530afc33a41cf88ea019c0318daf01be037401281cf037a0de41b98d571b0a0a9404380f31b6e0b548d7913480b33f7c0318059045205b40b78dc68453028403280631aea105476140599fd2102c07080cf09723f7c031805908161c646a9803f00ca35d408c83b51b1a078c8ba818a80b3016403687d080b3028420b841100ce01641148f871f96445c2dc8f6284533f7c01d805900e2102c11487170b723d0a38bc0e101be033c8f584b509720c0c234903a845301a491640599fd2127435186cb0d4a3f7c01d80a1082a04cc205806700ca01643e287171e763b0c7c4885f0f56078c08c8fc508f60f1411447179fbe019435186cb0142104479c8ec10d93078c348c11921b908a6114869084b707ac86e422984b61d220a1d0f50cc1028605080690452050c2058ddd0d6b0ed49a34229828602847ef840b00d201941b0822925563ecc20d841f1f623ed403486b51c6603b40338f7b0d921a9488b85b91eb51b26076803b22dd08a620581431fbe028401d80690d9205b438b82290d6a3a8413d90d10d4a1bf42dc90c91ed508a6034840b01c2033c00c82291fb612cc93285888e2f1b240b680f70266102c06e806900ce01644098fdb1066217c444841f1f2a3f5c16890d10d461a9435783ab23321c5c7f0488982da03dc06e806900ce01647c98fd505a243441d586a30d4a1abc8cc87171fb9217e013801910ab1174806924b07e520ce722841f1c81204e364816d01ee0d8401d840b00d2204c75090d10d4a1abc04e8e3f08363902409c13301c2033c0138019102612cc47c83f29027204c2dc893e902711740b680f7007601c435186a50d5e16e47a782d1013a407c03480591c8638f438bc1eb25a51b2607b803b00d2102c03380651d6e3b1c13d841b02f63b1403886a50d5e1ad404e8e008d6b03840678019217611ac932449da4520ed62c592a686c30eec9ae425381ba033c2a2916a845311ac7ed414381423f7c034806702863cdc79382291e62094c9b28361057a3c7413b885486c311b41de425380d200ec70e80ed04a60d84358809a86c301a470e80ed00ce3c9c0998e6f0076437c038911704fe3c742dc8f4484a701a470e81a51d4e008c06e819b06aa01a49648f2d00ce01a4793823105aa03b435a828e84533f7c050814300d204cc0338f2704f639bc3e84143814201a403283610452050c12981e31d8a106c763425381423f7c0bb806900ce01941298f911d8a3ec408c849c84a702847ef817701ea00ec0348067083a128410786f721be01c449f825321a216e47ca425380d216e47da414384520ed405080f51fbe00ec034813301be019c03282530e2e12840a18f831d7e35f40f191b50a7e487c7b0923f21f1050e38b84a10142106c12982291fbe05dc07a803b0266102c06f80cf004e0064409811903c60ea410786f705fe1b24937814309a60fca409c06900ca3b1a38bc36100d24ea47de4253845202847ef81770f9508a61b080a11fbe05dc07a80dd019e01a40338023003206940d681a704523e4471f8f0d0162066c1aa825321960acc7b48fa5222e08b416a912084a7008c06e819b06aa01a40338f911f62094c86886a30e224b249408fa484530284034806508363b1c1b08ea11fbe06940508717083606b403482291c8112768bc90d084530374011819d06c202847ef80cf003202cc1148fe90a6e0ef2114c229019e006423280b28453094c06e802303360d540348813093a08a2409c08b011a0da47d1425380d2008c16882d525923e82114c1e3023205dc07a803b00d201643a486bb21821a8c389807121a224fc1298229051e3e8238bc1a7034a05dc07a8069019e019c032805900323a9c7748f031d3e02cc0f1846d08ca3c2c1de808d08e63bfc86882d121290ed61b086730ce216741b080a11fbe05dc01d81331afa204c1da8097035a22240e98d770942019c0348f91101a355413d871705763ec21dac3611afa204c7ef813300d20ed40e98ea71c7e128441943b5902619cc33880a11fbe4ed46aa84a110be24fc1da894e9aab05dc07a803b01be0374034806700ca3e447628f0d1ed2078c0d38277220620348b2839b06e646ba409c0a100d2019c6aa88131c7e38a42508d81270238ca6c0c06700d238a433980df019e0ed442f82ff04ee0aec7124d7d86c202847ef817700d24e247de48139fbe06b46aa8889014205dc01d80dd004635dc2508d7d03360dc44094d7d80ce01a47c880df019e0de41bb8d7d05fe3ec26bec1ad02ee03d401d90c69aef078c07a91be91133f7c03480651d8a380425088889aab037406780230032071c9c880b0911306b4419837911110d8620580e1019e01a4032836103c607840f28e9f1d9235549d3855b097135561b081e300ca01a40f28ec90b0a48a21b0c40b01c2033c1b084b8929f037c0678d7c927f3f9c0348ead0d8b09dc7ad436186c21b14205871981c2033c38c46c5927e02847ef817701ea00ec37b90df0dea1abc362809b129d1c5e00c8716929f19cc03480df00ce38d471490d1276238ca362c17701be0374067806900ce008c0d281ad1d4e38a40cd90d106de) (ReplayFast.packedGroup 6 0x13049a088d1270147c606680d7044e47c29c0c37326fe00d40c992daa6ff0c6c18e8034a52f023494b536f8b4e09129b2c22703b144868218457224213d29b1c1d703b6040c11353558bee19829a7c5ff0cd54d1e11c824ea17712fc85d5345806a0c6c42f53418636169c328532987921162993c6810cfd4c867ef866096ef2ddc73589c0a62f04cc92553138b5a194297fc06f03054b6e1b682e5054d3b061048ec0a5af0c5498a52cd82663932963c29905914aae34c865ca43f0bbc90f52a987aa13b294fc13b09ad4a0609d8fe8a4f70a341645265a626136a349c30d0cae1a4a2e3c3f50b8d2f363298bcca4c313e4610525b99e617f459f488f8b760fbc447523f89fa13e45535231899213b2916c5270ca148a609d89889aa335442634097812e06da913c7750dba060a90fc2010741486e1868320a41f0dbc936520789f247f609e8fe8a397013c05951b789f23fa69858fe8a36b091c1904eff9dfe13628d9c31524f546661e7848f08a94186830923ca32f40fc0fb819c9aa30c346a8504f81a60354827517f9fbe197a8bcc2091329453604a84e3079245328bac03108b545ae1ba926ca2b708242508582920b009c482492b804e24aa89ac187248944860728168a20f0b6c1565103821a01fa87cc185248942ee27c90bb0cc143d627c8660a1a304ec19150c9899600d2863d1070cbd42ee3d8876d24c1429e342867ea0db41b48d8509589260b9c827c2ad0066116a824c4f909fa340a81cc5ef262d40062fb865a9fd707d4093819c9fd3197c781c7b10e3e1db47814fe7822212e27f2cd510cc13f860b484f49fbf4d543d84fb9827a3ee27eec035063a3f6e26686509faf04f409d89869fab05947e2c4cd02613ee61048fb59c9a3ece93983a09d830e8487a865c984f2bd46138bcf1d8230aa7d8d0590f013e962018d789f4713e426d4fa185fa0b2a7cdc583097712ec3304f95a48a41b48734f7b8f2a1d1c2c18f718c760e827b5d38d098d3da692684c69ec707b40744f61a0b239327adc13b027a26427a7c4f709f22ab27a2c2db060d3d0e46f865e9e6b08240d84f3184760b8c1564f2d827a08247394f2781a60344156802f03353c7609081509e1b07b41124f0389ae3bfe32383229dd313dc27c8c009d9b13e427d89d89d9703e48cb4ec98a7e4c82763c0f9236d3b1607c9344915722ac79a4ec18be64bfa75fc0f522b53ade23b92cc9d5b03e49134ea983fe4a2a753c1eb20713a8608792069d3f010404e418f83d2063a737c48325ad392e16f92c69c8b1a0c97a4e0188f61efa3dec0610f79373629c8e00847b08f46e64e4383f212720c5c03f03153906175929e9c7f041c9324e3d8a72496a71ac127241d38ce0f991ca8f53042c3d447a181da1e82714c5c50f91148e0fc85229c4b1a1c334459b83f2166a711c2e3200138761e484549c2317143474e01832e14b26eec52b0c9e0db26edc089011649126eac5ff0cc93746119826a9b9f0b7413846bd8d7a000c007921c9b9b0ccc1374dcb846609ba6dbc3d123e536d600783f69b1f168c2dd4d858c9e0d126c0c6a300e535f61d592a892cf124c173860d0c591a3e4b3868e9af313242b484ec9aef15a492444a38946388c76f4d578a76138a6aac113021e16526a9c5a10bc5341e6838d4d8bde17e45954d07965e17c4683496d82160c1a4a7c36d055e41223fec0390ff9148e09785229287040490d493f8ce60a6c1644889898614aa0a9c1f902a5217e32883cd106716b401a48138baa4ce23fec0ed23651f4e097852721151b16754827b0d891f4609390e28f8b16bc22486108f5b0a74161471980a202c238bd0cd07ed0ef6110903b043d02863fe84f9077901662e29326804f01942058fdf01420164013841508223b2c9a3806500ce01640508fdf004e105475c840b08223b2c38b8ebd04f64e84766858b1d5605dc3e8402780ca018c099840b1af610346bc87191a9a009c953806500c635ec2c585851ada05e40d687cb06f21f4a37fc6ff0d6106ee0dd80b28f5712fc26a46b58f2a160a346c22d26811276292819c876f078c1db4361865249da15fc0ef2461073e25f869c80b3102c15f80a1039e104420a849d27263f7c02c86830b3a1a341b08fb68d1b019c7cb816d269d127615f8fdf039e05b408c93a10abe1272251c1ad034e384224ec40b00b23f7c099885f0e324e4c9cd80a1082e10447ef803b082a037c0338feb1f36392c7f28fb9010e0f1486886a30d1a16e47b842bf857e073c7ef816d077b180c40342bf8816038406784b9039e028420b8411082a01a403287ad09e6152482780671f2e16e49bf41cf9fbe04cc0e7936d004f102c0138019057e23441f942bfa696180c4a184f709fa25b20e7cfdf014204cc2058063039e11d423d8dd710be37520e7c2bf00c63f7c0e787c51b2601641de80630816375c25087fd27261a0c2ce43bd83c6019c0318daf023247dc6df82d1076f03ec85241cf893a073c205939304a71a0c8fe41cf80b2028424e83bd1fbe046415f80631bae11d41d580dd019e08941db8253214a03740318059014212746eb83ab019e08940e781eb03ce376c6c2867b037e19d21dec06700c636bc06f82d1202e36fa129c063094603fc49a8dbf04a60ef21dbc0870112355c0dd8d84876b0e842c187950e890afe0318fdf02d6)) (q (ReplayFast.packedGroup 6 0x1aa403954898b524942a43d05b036152163999480a90704f47265481861e0d62a35c50728d5236e1a788daa8ff01a403284c90ad213d2a3ec06700ca19341a2493586260caa491c02712460f9449a50958bc2501a762c4751d891b260b586c89d3f183484a47ad86e21eb2078c0f11d3d46463409190a6f314cc9bc53fd8a724ff28b9c16f22e5430602e90c08773041c1dc519d85aa46729bac05d26e94e1613b93848e131c243548071000e098290ec1711d8a104481b815b0026001490e547b8112356a7d9cfb321d10bee17e82fb01d1221e29d8886a8f3157c2ca5477840a41a2023c04700fd51d609e90e8a8e701541f9547182224392a37d08128db416c874524da49a1972a35c13724e141a625f813909ae41a4840546985c24b02a33c389070e03a2a32ce8b1b8e05b47614fa1814a3e82a31c04b010151863098e230bd54d96048808f26c9517e0b284f1287613baa2ed41f1fb54ee629c93b8a8b716ec2d283f2a8b305dc0b58d72924f249c28185070fd1249e4008509124d501637086a4a7735014297856703f203a29d4d3a92771515e2d3824b0b7551560ee81d902424a82a29c1f103a51ff66e38f650ffa09dc7c453798aae49229b9d3731b1a4de46b254518122024c1b6544f8ce207729b2c0cd01ae4d92a18c09528615136a0f93c2a7fb06549fe544b85b60b84309544981a60a92a13c5a30b76015ca1353d9846e4f62a23c1f7211548d60179234a8630f2401a4e579cae322c27e8c9e9caf13e4a184d7b9af639cc6b481711cad3aae59f82591a5935eea228d7b02ee3aaaa22c16b02da364aa21c2e5055950de1ea8452a193019409590c8a7534ea42819436a8831c84190543f9b8e3eb413d8f88a87b0ba4136543b892a1022a1cc1910a5550de6228c4909f2313aa1ad41f0ca150ce01d80729b7304640f190a4925336e46cd89291e9950c62818c86a85f04ac328542d83fe13caa15c33509e1370e207841d1b8550a65cb84f91725509e2d18617221216eaa12c7ab1765507e18b941ea2ef01448bb5423973a2ee427b8bb0a8430394204541b899250126dcd41b1b71507e18c80348967122c259541d804e2142a03c2eb04d94f569ea8a050a0e33ca9eac50109f228229cfc05f273d4e9ea0393629d8f05f47634d079a0e4e9c9ea8d30a8370a0413a8da8a83337247d7827b1f19505e4399415899a0c6432854138a86131401a814509c55046057886e8ffb371c3fe8e38a7734ee463253ada75a330466a84f719bd4eb69d684fd09f232ea6dccf79125236e2a07c31f07991af603086bca81b01540a751ff8a7e47fa8bec12322f9502e06a80e5044d50260978650a7f34fe47bc827f1b71501e0f981d6a80b14e42945403861e0c3461b540198de17c458253ff8ca204a427853fd89a214aa9fdc16709e94fe613e82871b514fd65ef8ae504b22efa6eec3790b460a7430993f5032e14e433e8ddca7eb168c14e86130c2e124c9fa932ea7ef0de49f953f58706168c14e8617012a184c1bc80af0a8a0fbc44e844905920b841258307019e043c01a819303b14fce29f915e8703151481e437f86fe0e029f8c379014a0bf416352f58d16086c97a53a1939e14245fb5057a0ae13f42808a0ca0af33dc2848a2090ef13c48ef84ec8ab3009c43b42198d0e157c29f8e250b2e08646be444387160e341b993a1120a065c96d9057004a03a422185591b994fbe25684a701d144862a184e290674f3489045ab8b5620ca9f6c6470a29491e2a49246a7d743ec25253e9a0c64aca9f3c56f0cfd4f9698884d8a1a30c3486853e389f615fa9f0c16d1d794f7e10583b4a4e741dc9398322a7bb1c7c36b45c984b217228c3c069230d4f6e18688a0a7b3015c12753d78c0a4d829eac50519f14f4e27f8bfaa7a317b49b053cf8c36152499353cd8922115a9e5c2f715b54f2605a93c780a2076a9e2c61b264d2416482868126562e928dac30b23694f0e2648650a77716849dd53c1827621729dfc5e305d609aa940c50125014eee20185e2a76b1524279509d8b42180484e53b184160e82842c655210a1eaa05ac1d703b6040c05a5381803e00cc1f94905920a2e92824c5691c7924161f28bbd278215144828d7707de0dcc9d8904b0b764ed4495c4f909fa2e5a482d32b07de0f7c49589049a0f4eec9d34c2789f213f42808a089257192c2d0867b270124165de932b0d0a0fbc1c793c10696241449585bb048e093c11982390cf212f42f28c2720923fd427e8d069feb13543ba87730e4e1ee47fa5049a0924efa495c5450c0e17b497983ef07be064c49553b58bda19843d8876d0f562ed2824c6470c860c3432e87b10eda4ed426a492b925641249a28661097a1a729e0c905175d4efe8248fe4a77b19543298c60a77713ec27f8d04a77331c427b8c4ea76f0c3432a832aa76b13e49d453b18c9a169c96d53ada75a333a774cee91802309427b8c169dd34ec4774850317ed4ec65fd84fd18214eb62818cb6a753317c27e8c48a74f28bc50784f714454e060c9809126824cec9d69380a5e7023c04a80cd01b64bca3f3c0270fcd4e86048802b25b54e6e2508bf4a72f115c9c9c49109264c9a9c8c5f70bf22ba29c4c5f717fd24169c483f107ce0f842a1837309824d044829381070647c2482c905271f1a1433a538987360fc41f0837323e2) (q (ReplayFast.packedGroup 6 0x7a46fc8d7d2aaf19f495195558c6a37f2aa9c1e11c6a378aaa8c67d1bf9553e71a8de303c237940878d7caa9b24dca40554b857a45daaa4c42910254f561bc80a503b9341e6838c27a7aa309c844c5090a062872435c98d132213e44cb46ff8dfe21aa752c4e52111363679d8d8d02ea3a92727c17502f605f4727554789f22fb4aa2c4f9027a2a62aa1ccd5153e04f45f954b3a96252caaa0d5412a86294c09d8a4caa8704dc09c8b5caa8326ec4bf813d136150e629c9438aa7f072ca9e52f181da4bc2a9ec04d02a154ee3ae843caa7301540a8541985b209fc895535f9336269c09e897ca07f12143e04f67a14a4dd47a5c01307ed366e6cd8f671f1a09dc6e44d9b9e9609fc13c8d9a9e973d341428da89b4f07dc81f4da593262af409d8a6c94774fe4a0c48ab91564d7c6ca49a1947626826cccf1904fe361a58fc28504f2362251dcb1f0416081c51d4b1f963e081452249a193562684104897c9b2f04b40cd42839b4a0a0c7a58d971b4a0a0c7a58d9885073694141828504f2369a6cbc27d1b2d54de0858082a9c7118c28d94de92f70824840485792f60f9442b497b92f6538c2fc8852a9c717dc4bd505f897e04e426b4e63898e417c7f944a38946398a99bc08f0122150ca71485792f617e442b5065861e2282768c08f012619c41644e65a0ca146272dc09501264cda47bc8f71cb5385670a8ed1035639927a5c27f050e0a147a55535a19a5272a99c3e525e54f460498091062a40fa70bc1ab1c2d25ee44193d112f554c66e89376a26f06a410747bd8f7a44dc0c74a138b52284aa97c4c90a6154b693391f308dd54ae0198031063d40162d09004a92300c42679233292214a20ccc5a300620a7418e9251237640fc249819908a554a614e83710f5a549e1649525820a02ca188c5690cfd04d618881350645548e87f87a0aa432714a8fc9df027a260aa8ec11902b91e7e32a90d324351a7e34f879eaa371d2c3bb5519a2725272a8bc21b0b2d059e0b384ee80ef44e403b551588ea4054a4e551388d648ba422c0f3108a5272a88c6552499543e6968507143d28ae27c850114555436560813b14e1542e2d48612aa13150493645c98cae1722a83c5a928bb1884309520186f24802802c2e30bd50f561ea852108b526fe32885eb211226fa509c6210bc526fe174833d04d5200602a89588d33200449185a10d32284c1ef83ef137e28b4a2b8f570c42523c01a945d05c527f63408dd48d3317b430085ff135628bca8386610f621db434c950b14251a665099509097a17fc51785ed0c02541c33087b10eda1a64342900513a6130450e8f5b09ad1a664fe85ff145e17b430095070d321982a84c5ff145e26ac2f685a10c02541c33087bb0e8e1ec43b6871f0ca20c2c509950b2a1254344fe89d32a1e0fac50e550f874226fc1918201026649bc7ad55098a82542450e550da07a26faa84c5370a8a2894a848990aa170bdc4df89fd0d0a40f480485410a6e264450e8a252a1312fc26b813d13a5541e6138a1d07d6284aa34d45d00693e0624c94689ebf18849934dcd889637327abc6210bc936ce26494369b4b3d5c6d98da49eaf3d5c13d82771ebd3d5e7ab82811f01541602d80f7059e451aa81d4d505021a9aa80c5350ce953fe299853f033953f633982c6a9f72564820c0552081421627c9084a9f3015447c522da45a0db2a7bc0550291386e32a87ee8dff53dc37f8e1aa8e3024c1739470a9ef06b470d54f5835a069c7024e1189063842a79c0ed00e953c617382aca5db195c7d7c25912691a863508ff29eb33d647b38faf04ea3e327accf59050609e47bc4f599eb209f47a64ed78b2604442cb4e5d9cba37a2733d2ed11e5398e6fb8e63035239ca72ece5d0352399a70dce1b034e382237fc1ab1dad010602086ff01e1535601e94d4a9df0a1c03c54ed807a01ca9bdc27b1d713b0e9bd817d02e23b0a6b9cd7302fa05c475e4d73a9de35ca758d4ed02fa3ac2a77c1731b7d53b66d081731add53ae13d8708a9d3422413654e7805e0522a72d17d0291538e1bb81d8a9c34b7c152520983ee0da490454df89224cbaa6ec50f0339536e96f9052a9b3080472254d78ba61942a6ac28100e1534e01c80729c3b121c70e54d18a761672a67c31306b152460fc819aa8b35244a2c8d62a99b015c1f08034a997022c0448e06a81f00cc018940ea9930de48ff54c79592264c1058a9aa98b1a1c2ce51a981fa46a2a61c5a10bfe16ea171c23b05c609aa87bc10b21ed53069b181ef03ad40d60078015206952fe26084eea38310348e054bd889648caa5dc2eb04e12946a418a50a97314d46bb54b78922114aa5ac64f09dd52c6a5889bf09f226eaa59cbb1177213ec4e154b18a0e14045d547898a9a063437087888eb71d6c32d54af88a214a2a56c4cd09e149a602b943088c3118493454ab8d0e1992a54c569283514568328514a94f17142e08fc08543489424484ec852b0a8414a8904a51b0744946511d80b64472a52c5d923d1528e01d811b034e03d40c6940500e552860f58690a27b043403181ff2279527e04982e301d1527623d83c507ed526e08d81e10319526615482a504861842a4bc57703ca3afaa4ac1271c85524e1d983a70ce952460bb81711ca5523e2d18612a90b521439f48898a6a2222758c1711d61523607b8074a917) (ReplayFast.packedGroup 6 0x1b46f4879d04ee37bc6f392c307760aec8c7479d9bd216f46f7901705b61e746f5429185ae0a42ad9cded2b5f37ecaa8c6331bf94dd69ba83f6a5130434041433d878e50ec19e8de90bc217646fe95af1bf50cf624a84eb1bc21394a1d806d201e37d4aa89095067a37ec2ea8dd31bfa0b64a3d928b1bc50cf6aa8900f1bea12548138de500da215c944833d059a0b44ac98dec867b50ec2de84eb1bc2078c84a939928f637ac19e8de2aaa3403c6fa84792aa14a2613c827d1bce406c6f64eb7883637da036c06d1bea077c0f88de503f607dc0ff8de1251237e4ad98df721ba1b5439d8eb6a12b03e407e9094ab6f409c6f255038daa48163b584a480db01b48078d4a80db07c40fd81f71bca3784944806d207f40dc0ad406da07e37ec0ff8df92a0607dc0f88de501ea10c49028df12b7a378c044806d1bd2017c0ef86a9222e379cadb9146ab7b121423e8dfd2b7a37caadbc06d1bd2038c16a82d12b6d48160fb8de3011207c46f280f503fe37e40fd8de12512540c0368de903be038c240825b273e356c81b8ded05aa1aa46f59117240a379aadec3cf102556de6f58ded240b0abc902503fa07e03d4adb503faa0637dc0368de904fe107c03c86a30d9640fa462c27f05b22312adad2df055956c622e84b4a28703ec07b90959bca409c6a5503f83be07ec0fb95b51bc101b60fd806d1bc242546fe95b1207e450aad8d5b11bf64254ad78dfca59f176413651439bc201b40ef80e31a96540cadb80f51bee4b3c81b86a900f201c420f8415007a37ec6f893351bcd42568a19094ab773784adcd0272b6637928a1c0d1003e4094adb8d4b1bc205c48a155b783e23792adad28921b956bead395a080db56bc6a5950300d956bead895aeab6705cc6fb55b181a24062ad7cdfb2b4e55be6f6900f2b3950b62418dfc80db038c03691d5aada09c2036c06d03f637820afc3031bd901b68ea8dfb0bae37f42ec8df10906352c0368d4b01a2038c13582331bce0a046f683071a9637bc14083a91bd901b66f88dfd0b7a077c194815f0daa1d541fe83ff00da003c00990c105ae55ba8eacd4b01c60a146f38def066e374284ad09503f650b28a1cd4b03be08cc6f3803d23aa07c40fd81f71bca378494480f5228547566f38285050237ec8ea8decaa0737dc956817d03de379281fc32901a2038c13582e3046637ac6f3808b05ae40fca818d4aa3ab034407185d723aa0c1c9729586ab5b0abc18155ab80d2215c07482df2b4101de2df841700ee0ff281fc1f103fe379481f8df8aa07007c81247c185ae37f41678ded0f82540a915d22b0b7a52ea915c0bb2b5637b43d2922b1bcd56ae16795a8aadf55bc6f555a985c637aaad3c10b2b3d5696087914aab4710bc6fd55a18c6637b2acfc04b2049567631e8df4ab37403c6fa559987a2102285ec00b001a42f2aafc2630da2426280ecdfd01a611e4241848508fe37d46f88df91be6542c20190430aae40721a1c3431bc11f062eb8dfb01aa034406980cd0f82352c08695931d5b55ec6fa47c18bc237c42eb8dfb01d600f420b828500ea1a8c38887c124f237b23e0c1131bea1f0423a84791be217846fe47c1822637d401e85bd0f823ab46f847c1821e3794075805b011617846fe82d70f821d246f081e52abd565e0898df508ea11dcaaf8df0aa07042c6a5810f1bca044c6fa80d32a0637a4acc959704d956660858d4b022637d40878de52a0637a4069959b1be25664136559b821e37940858d4b022637d4075921cab3303ac0858d4b022637d40878de52a0637a4019817103c60354204840b1d4a37dca768df90af61a8c3c38552ab2f11d423b8df11d4a37e2a81c08b05aa09dc3e0921988ee11e48f6d5511bf145ee167950322f60a3a8ecc1eb03d207946f08de32432379285bc74b2ada3ff47f88df10b7a175c1fe84171bf51ae620f80f70d4653bc0be8de50c7a4a8a19ec3690a4601a40ff8495252a03ac17286b91bda042c95c8d4b1bce05c419e8de923da0ca48ec8dee867b0b8c972833d0bbf177c328504f9bde42dc6f34f27821a37d40858ded085e564235cc3690a4612540ff92950d7237cc292904f2116183c83346b9ab2e0da4291849503fe4a546fb80eb00ba11cc04691470df20da404981730af61ae410881a507364b247939277003a00c42d49434ab2f0174933943b1be600c46fb92c902e6069435c559580220982ac9c063021603a2898c2d105aa37b48988deaa4ff0f3493f55918c7a37eaac7cdf92b1b18d4aa850a1a1420842ac5c6351bd9562608492a31a9655dc140803d2af148ae142803d245543de11d823321ee561e1ba82c8ab0b0ea46f750f7847608cc87b82c4ab0710ac03f513d890244f46fc55818c6a37d2abfc437010555f687e83bb1bdd55ee31e8decaaf303e403a5577881a37daabac33b1bdd55ce24183fcaae337446f3556f85c655b619b8deeaad710ac041539981164e62ab4cdeb24ee378aab3d0c52acb18cc6fd556384fa09d413d8dfb1bce352c31a90c51be955862e28483219a1c1c1fc801500b103fe07f82d904f610447084e1d88ba387289ec47b08ea37cc6fa8095227950662929042918b17044629418aabf13ac6fc555d8fa237ba462c003001a2312aadcd7d1bdd55661408de6aaa7352caa7c4151bed35f6aa98de503aa049caa78de31bda))))) (q (q (q (ReplayFast.packedGroup 6 0x574956841b1bda1b4c81b818f21361aa46f48073000e098a346d027067a05cc6f243d59bee0164061815d0da640dc956909b08361aa41ea833b1bd1177e84a803102c210242de84cd00b23784061811703d611dc85f8089217a378c6f4812d0bbd058602c840b02c240dc354842b1a961a346f4818f1bda4ab41ead14329de52946fd42a780b200bc23c84771bfa37e472082a7063250641ea8130831f00bc03682bb05ba063a346c42b1a96058481b86a90da6426c20580c306761a346f680bd05751a3620580c305b209fcaae42d985b201d219dc27b291a0b66003825e82c301646f0816103c637948138d4b02bb01646f08117255a05720b0c0591bc2045c0b042bb85be01646f080c3022e00c4011802900da03a43d3959301d6043c6fa8d4b1bca05c40f18159218240dc04480030d52378c039812d025e102c20e8dd31bf5063eae08dfd0bc209b202cc18f00b203161768dfc80b3063c02c82df1bd901660958129005e01646f480c51be2177c0b2826e818b01646f491430576352c017812902560b646f781271bc604a409580c3005e0cec062826e85b30a1c6fd8def0676535c13742bb831e034c8eb4059aac6450c15d818f01ce049c6f1808900620b646fc848500b2352c02f8df10d1a16f42e095a308111a3602f8df12286034c3468de70c66568c8a4405fa28617143468de70c6a559c6fa40598576017c0938de30112030c86790cd0d82426c3c58df10b8a4d4402c478b8576049c6f180890186063c073812b025200c429887618816374c373cdfb083e37da298d12b118a16f43b042d985b2450c00e85311a9618cc31a8dfb204237d2298c2bb00be049c6f180890186433c2758df12a9e558215dc18f01ce034c0938de30186008c01480b903d207846fc8de5205a409c72582e91bfa352c6f68de904f613ac6f8954f1c21063e014802300da0aec074818f1bca4a8c3738dfd2b4a562a0c7c6e71bfa0b640938de303c214c43738dfd0052008c03682bb01d203ac0c78de900be0224061860a8a6314c46f886e71bfa0aec0c78de90b7a17043b0d1e91bf514c63738dfd0a6200a4011806d057603a4075818f1bd2049c6f180890186171424187611bca078491d93528ec303ac81392a32aee38446a546e78052008c03682bb01d203ac0c78de900be049c6f18089025604a406180310cfa19446fc81e90dce37cc23e851125c6451a298c0290576063c6f4812b025200c413e8dfb0a6246046f845318052008c03682bb01d203ac0c78de900be049c6f18089018614c46fe85c52ac6120c6f68e4b1bca0784305c6c10f1a187a298c031024e04a409582bb0052008c03680e9031e37a413e8dfb0b9e182c075805f1bc6022406186510cfa37e40f491470f1614c46f986e78c121b9a2f4c3391bdd14c60f485110aa90aee3b0818f1bd2049c6f1812b212a15446fa8dfd0912122c2438df11bf214c46f985c50a22253c2f48d4b01ee03d46f68de51bee105415d8cfd09523a822f4cde3212a37d42438df3091637e428884891bfa409c6f280fb1bda35f487285e89afb37a484a8df5091237c42e28b46929f558c6f687bfa3ee37ba3b0c7611afa37ba3b0c47101aa063c6f4805f024e378c04480c30d82433c361909b219a1d843df8dfd129e123c2438df11bea1714823801500b2558c6f69585060d411e238957707f1253e0938de3031e37a46f984710112030c02f86c30ec2253c2888df9092a37c41e2843c929f11c421f47bf88e2125c24c84931be237e46f985110f7d09f6036827d04fe37b4ac98d4a8dcf116c22a85370a55182e3058df908fa37cc96a86508c1713ac6f8860b08f637ca305c62d0ba718243284551804600a403680eb212a03a42468df486bf102ca31955285b304a40938485090637e48238df0831f55d40c740c5818a37f424185bd011219442e98dfb082e556c34a42a7805e390430494148187030cab680c3059a063e017826a818b177432840c381760b3408b8031003a008c014806d1bd20b6416882d51bfa37b46f591311bea030c72595931bca352c062835526fe0da41af8de3054e253c6f3867d0c5a00f413b8df90af2154409584d11bc2116c0b88df3222e50140c745518192480c6f884111d950a9e6f482d51bd6031401880290046007416c8dfd005e182c7ee40c59bd20b446f6806d00520b34061802301d20b546f582d91bfa00bc15690530c160bf4a0a8398818737a416c8dfd092637cc24b8df1078a12646fc8023226237d416a8deb05a237b406480c5018603041668117005e189415382ad055e0d541b48de71bc608b4288818f0dc61b9c00b873b007a15446a585792b6d44c616c8dfd00da123489855c38c161942971c78b0aa94b56249860925a935f619c8d7c8c33499c6a5841b0aea18646f692e32abb10a46fd52e3a12a5574a7680791bce09fc9718de8aabb11dc84a9205a40a1ab230cc48f23d25642200c1eb03d23784aae8de2847f3a946fc823f1bee08ec00f94a501aa123c20086192b8601fc6a555c38aea106c8aa8d02ab8311e4241847f1bea37c46f980950f4d523613d948cab7f5644aaa95bd892e4b0e2ea91e8a31f11cc25247a9892e01b417095930036215c3d48dfaa1cb10dc0898082a18b0b84872501784ea09f46f390c51bf51e7607a817d00e50aee8138d4b0226) (ReplayFast.packedGroup 6 0x177c6f482eb08bd1a368138d4b091a182c03a803d0c3f16e46f3460b882a4b0c6f845df80da0bb41d5919c8ba7409c6a58111091a01b404982e728e2452c03480271be24ab403c9139293a37cc3068e1c88bf01b403385d7293e4b746f592791bcd110617081131bf612348f58303207a10c40c7c4b50a7a12e20abc2dd02ad05768458de2818b079496940c3885a37ec42b806d0f4e568202fc67d1bf237946a581711bee15dc4d540598226431200dc0070056006c016809510ae37cc6fd847b1be21754216933a800f00c40038df100be378c096812f00b211c4241848108f637f46fc8df30a4a174c22d405980b237f40c782ba80b3063c6fc80c508be017c6f180071be201646f0801d0046030c6f6914f1bea05746f2921d208a352a0aec0c5018655f46f640c3800e37c40ae8de90b8a063c6fc80c508be01646f080c3004600a4ab180bd03c6379481392251a9603fc6fa40c582ba37a40038df1018a0bb46fe85c505be0b946f68deb2ac618d43818df50e1a1d5496c9290818b031402f8de3031e37e42928df30a1e05746f480071be217142204555ab4e562a2a8c5252019117e011802900da03ac84a80e9091637d21ffd0a724ed0cf630694f0854f1714ab180bda47640d41ff405f817a017c6fe80591bc202240038df10186008c014806d05c2154415380e92b26043c0898d4b1bca37d40b884751ab50a9e02f8dfd00b237840f38089000e37c402e80c308e2124c24686c31be637d43aa82a6817b017c6fe80591bc2079c04480071be201740618ded22860cf43618755017a124c2468df31bea0a9e1e2957707ed02f66f6914300b237840f380c30112017419e86c30e761aec38980bd1bde0ca4153805f1bfa19f46fc85df1bd605746f4823100b2378402f8dfd03ce030c018806d0cf215542a9850f0a2237cc229828f06aa0e641d583a31bca19d42bc845f1be9177e02c8de100be37f46f6867d1bf2450c0f380c30112017419e86c30e7600c42aa850f0a2237cc306845a867b017c6fe80071be2120415dc67d1bf102f66f682a702ba37a40038df100b23784011802900da02f42388475227a03a49518d4b0f46379205ecded228602f2153c0c500bf05746f480591bc2079c04480071be2030c2e28483054e0aec6f6805f0bbe352a15dc2df054f001c6f8815d1bd2171408b8023005201b415382bb01d642548a180e91bea37b424584871bde37e46f983a923361ef215dc0591bc205746f480071be2120c0f380c301120174360878d0b8a187a153c0071be2120c0ae8de90b8a01646f081e70112030c08b8329217e001c6f880591bc2045c011802900da03ac84a80e91bea122c2438df91d4e37ca0aec02f05d2055eab6826a817b01646f0808903ce045c06190be800f0a9c6a5815d0b7a001c19480591bc2030c018802300520cf46f48def017a02e40f581e303ce055c6fc8de51bc612541d5812d025e49dc7258deb1bda08c413d826121661a8c3b08078817b01646f08007067a37a46f782a71a9602f40ae85bd065201740618031003a008c014806d0bbe0aec6f687a7075237d41cc909526fe1a3413f8dfb0ba217543288dfd025e378c044860a8d1b00c40148023003a016400380c302ba16f405e82a71a96177c194806d1bde0aec6f683a907324dfc3d38df5212a4e646f592771f890aee02c8de11bde0a9c6a5815d0b7a030c08b914304f60aec1d58de502e2460c38442bb82ba1a342ed80c3017a16f41538d4b000e177c1948031003a008c014802f00da0aea346c0c3228602f40ae85bd054e352c13d93991bd6177c6fe86331bf605742e88dfd000e0ca4018801d004600a4017806d0c6a37d421684cd1fba0e64a6d82ad22aa40f4258845f2441177e16f82e51bda37ac8a1827b27310cf60ae8007065200bc2f085d921da56ca153c15d08060a9c02c833d099a13ba05ec0591bc202f46a595b9017a352c238815d004600a403685df01d24a54176901c8bbf3c9c086833d1bea11dc6fc42a780b256ea05ec059054e4ab405e42bb9fba0e62153c47102ba001c1948029005e01b415380d3057637ec143827f1bda44a46f442bb8bb217546f48dfd04f611e46f687bf1be90a9e036826b1bd209fc13d8dfb1bda1754ae08dfc817b0a9c05e80c702ba16f402c8de10186045c03c90dd206e1c246f485d90dcd0a9e06380591bc2045c8a04161a52a37aa0aec03102ba10240b084271be905860ae80591bc2008c014818f1bf205840f18de51c9656346f641618062057402c82bb1a964ab484a840908163784061811721ba058494b903708f237cc3548dfd054e01e46f4827f07ab55246fd42bb80620574204842f1bf618c46fe87a92b7e37b20c7c4cd00b21524277416180620574204840b00b23784061811702c2437485290370006522a0b0c0592559057602c8de10186045c2388495091e12246fc8df31bea07ac0469095214a3784adc92ad1a95001e02c8de10186045c0038471092a123c2448df91be637d40f5808d212a42fa003c01d02c2001c6fa815d2206352a0aec18f1bda450c0188161081216f402c80c31bee4ab40ae90370d5253ac6f485d91bf6107ca77418f800e37d401881610812008c014806d0576044c3d390c5225a4072003c03102c210242de80591bc2030c84a85df1bf237dc3468d4b07aa)) (q (ReplayFast.packedGroup 6 0x1646a58ded02ba37a400d80cf019a001c19480bd1bf2139c6fb841500ea379c153823924fd02f616880591a9609ec00d8481017a07946f292a32aee155419d800923f21c3205ec01b01d601646a5805b017a08f46fa841101fd0576003806d2aea05a207fd1a30006155200dc16102ba37d4380801b1bc200b60f5958e803705746fa801b01fe37c40168de90e02450c02c8d4b09d637dc6fc841b0aea1a343d3416182c237ac049815d1bea03fc6f880690e0201b40c480e905ce55520c4c70101fe37c40ae8df5092e55520b0c15d1bea006c07f8df10e0200b46f482d100b2352c13d914300b6022c9cc90cf0b7a0f1c0b093392aa9058602c8d4b0e0200b46f4840b0d1905760ae80ff1be201a4244806d0882215c2ef415d81fe37c40ae85bd2021057e0f18de482bb057c6f980ff1be21224036806902c24a546f5802d1bd208c400d870105a201646a5827b000e1c0c38287130eba0a3c1aa843f0a1e06240ae416181fe37c4244801b00d21c040168de905a201646a5827b228601b416c939902c10b66380802d1bd20b448a1815f1be6023402c8d4b003637f407f8df1091209ec29882d91bf616f42e98df685b337f4319870082bf057c6fe42a7800e01b40b483351bdd057e07f8df1091201b4ad587091bf5006e07f8df102be37d400d901082bf057c6fc80ff1be201a423c84731bfa37cc04a902c803701b407f8df100d2006c6fe847f1be6430c23892952039006e0af8df901fe37c4034801b2059057e07f8df100d201b423b848508fa37d46fe8df305da430a07fc0ff018e057a07fc02d1bd203fc6fa823d0e020b4402c8d4b04f6450caa7868e847f121c384423d8b8a08fa0afc15f00ca0a9c23d823d1be50a9e07f8df50e0200b46f482d100b2352c13d9143017a0a9c11fc5c3088237f211ec0ff1bea01646a5806d2186553c07f8df50e0200b46f482d100b2352c13d91431c2237f422082e70b8637ac381870d21661d5435183fb001252320afc0ff1bea0fd4380802d1bd20b4402c8d4b04f6450c11e85bd047e37f422085ed10ae057c2408df9205a37049d9423f8e0200b46f482d1228608fa11ec701005a37a41689143047a37f411fc483054d08f607f8df50e0200b46f482d100b2352c13d91430882170c20b87c31be6259c6f5870321661a8c956807881ff0fd4380802d1bd20b4402c8d4b04f6450c03680ff05b2104423a8dfd047e37ac04982e701d201946f083430f8e08f211fc02d1bd201646a5870104f603fc6fe83f505b20bb411f83431bc247940488de303d20aea1a1c1eb057508fe0168de9011611d402c8d4b08221c04168827b228608f602d91a2805b1c0401682eb1bfa56040168701047a0bac6fe8633086237ea11ec02d05d637f43809565047e37c42ec91f307a645a411e8dee847f00b41758dfd01ce1c0402c8d4b047e16e46f3835f08bd08fe02c8d4b0502187a016c0670e0201646a5806d047e37d48618df3005a37c41a18281209d00b611f8df500ce01b424480e9005a215c6fd85d9085a47ca1a1c23f1bea019c38080591a9601b41a18df9091603a442b84411bfa1004205845f1bce4b7472d8864880301646a5954f10a50d0e02c8d4b2a9e11ec046823f1bea019c380914300b2352c20084411bfa0b4c1a18695223a16f401e92dd1bcd100638080591a9601b442b80e9091a37f42df82d308021f0a11fc70105de08fcabd8dfa847f1c0411f85d72aa908fe11f8df10e020bbc036958b04da1b9c98e423f847e1764036849726391c063808dec8e1310c4ad84701ab0a47122aac4112af108b613b822d007a55e412487010d55103e170918687f308cc93f415f882e1a3a02cc15f0b7a1e341fc80591bd90fe6acd87072b21057e3838dfb0f161d846f887071bf6057c6f485c32ade01663b08df10aaa37f43838dfb10ae409c6f2806300da016417087091bea03a46f9909508ea103c24c83c51bf20fe42bc90148f4f1d9c252415f8aaa37f43838dfb10ae018c03682eb280e1e34074848d1bea43dc31e815e8f1b1c1c6fd878b8216043475647618e0e37ec2aa8dfd0f5237b43b0810d2b391d862aa8dfd092e1c1c6fd885700c601b42ef45558aaa566a3a9c2db2b59182e1178290801f11d40f18173081a182c0078f668c1705cc206860a886f10dc944470989260b84ac9470780964402305c1e326e90b666f88de905a2018484a84710c6a37f424984991be637e404683c52aee42b4003806d03ca07ac6f28de1204e352ca4e87530eaa426c356860b05b11b9e6fe84931be612646fc9577078a0234030909508e208ec6f582cf215a0d0e8ec81eb068508fe11f92ce8da73a94a1e46c3aada373a360d1df1bf101d601e80eb0f3a01d46f28281021e37b2346c27b05a2450c003806d21be1c1c03c833b255a182e19481688ba710546f8848923d1117e01e82d32286384403a8de90d46019c388806d05a649e47088deb293e37a2220c5d3021a352c2208ded1bf612346f7845f0d1a37a413d8de50c1637dc0be84311345182e3058df68d1b034c2eb91d48ba737dc6fd84411bda174cabf8d4b091a182c218848d00da214ca0e85df85da03a22e9c48d00da174c6f4827b202e352a22fc48d00da409c0888d4b08be09ec6f485d385d6175c98e445f9bee04448a1848d0ba61a346f586a30e22) (q (ReplayFast.packedGroup 6 0x513a02cc1f728a500de07e91e6805b0144a18401b9a0e3a2a00ac10505664af2005c46525c1001e0038329017a37a400a8de10016006c01687a51bce1f04ad4402d800e0ca405e8de900b2352c02f800b003637b408a82d3059e00b46fe8deb1be211047f8922b0bda37cc9a18e1c800f02f46f480151bc201646a5805f1bca05c4005801b01d6001c03680371bda045416982cf005a37f46f58df1088208ec20b94ef01861a8c85a8de2806f02f46f4800b002a378400d80371bd61f046f3823302ad00de05e8de900ea00546f080591a96017c6f28171003603ac003806d0476030c6f19165006e00f46f382af049d030e1b492c924ea422c29c93d4817b37bc00a8de100b2352c02f8de502e2006c07580bd1bce00f400582d11bda0ea416a8deb00ea001c036830105620d2419491651bc60da4964933d211502f600582d11bda0ea416a80bd1bd501d600580591a9601d46f482d105aa09dc6f68deb1bce37bc1d480bc80eb002c064807480bf002c00d810f1bda0b3c6f582d31bfa0b446f480c900b2352c02f90b70d45017e00d810f1bda00b46f8800b05a237a4ac4904e805b002c1678deb05a637f41688de92ada3ff2005c01b0016017c01692192545017e0ae8ded00b2352c13d80ff1bd100b6005805902ba006c08a815f1be637940ac8df1002a37840698d4b005a37a406286a30d9642cc0b084af0186017c6fe4161a4ce16f4aca815a82bf11fc23e91ec818b37940168de9002a378402c8d4b02e2057400d81151bda002c0ac8df101d601c400290110b7a40fca75402d805a006c0699571002a378402c8d4b02e205746f6802d003603ac069806d29aa1a8c388815f018a37aa0afc15d1bda00b400581591be23fc47fe85d92b5d03fe0ae8ded001601646a580ff2ab10576005801b01a601b408995c11bea37f423b82ba805b002c0ac8df1018e00546f0801b01d6035406980cd00b2352c194802d1bd2057423c84731bfa37cc1e7815f021e37940b8870b04fa0f520afc00b065200b46f480c7002a378400d80eb00b2352c6f6827b255a1c2a0aec0151bc2006c02c8d4b1bea4a8c0898de50f4637b2016c329018e00546f0801b01d601646a5802d1bce05746fa92a3022637946f68171213e53520aec1591be211dc23c8df91bfa1784369402d8036034c0ac8df1266a37ec119826d005a37b42f0955082b3120c24091ec81ff08cc00d80d300b2352c136802d1bda0a1c6fd93350bae50b46f8402d8036034c03681132b8237d46fe84750bc237c2005c02d1bd2002c03ad56d002a378400d80eb01a601646a582712122379c14082851bda37ec089810f0bb237d46f2921d1be1002e0168de9002a378402c8d4b001605c46f78de5066e4632005c0151bc201d40af8075002a37840f58df9005a37a400580ff1bda555c00d40c5845e45ea03ac02d1bd2002c00a8de1003603ac02c8d4b00b642e4002803d2182379c1948074801700546f0801b01d6034c02c8d4b000e01b4045808d011202fc001800b1bd637cc6f1807104760da496486a324ea422c365851f02b24f54a4991ae805b005402c8d4b255a031400d80eb02ba37b4016839b0d4e031400d80eb00b2352c038823100060622016c15d1bda03140b08189003600546f081e31bca00b49514231803600546f081e31bca4a8c07580591a963adc03c418982ba37b400a8de100b24e7c6a54161802a378400d80eb00b2352c0458089017e37ac6f183610e15057606280151bc2006c07580591a96043c6f281e30e1637bc19483a901fe022c044956881ff00546f0801b021e37940f180eb00b2352c02d939c818b006c06a80d3019a01646a5827d01fd01d6119801b01a609aa00ac01b00b2352c00a810f1bca01d40be8df6817b0abc18040758bd201d405e8de880eb006c00a810f1bca05746f884eb1bf207940898df508ee37dc2bd80591a96106c6aa807501d6016c062818908062ca4624892502c106265a58c6f0f92058612a8748818b006c00a810f1bca044c6fa815d1be237dc2bd84eb1aaa37e403a80eb00b2352c02d85bd0c3237cc062825704ba2c120aec0750e96006c00a810f1bca044c6fa80eb00b2352c003841108ea39bca4e83fd1bfa37cc2de89671bd60b5435e81e50d8102f603a874b003600540898df501a601646a586c30b7a4cb42748df12b2e447a03acdf7003601646a58015017a37a435181131bea033c0668007083601d46f387a504660d0493f40bd8d4601646a580bd04fe03fe13b861f1bf502f600d8015021e37940898df501d601646a58df7083605f403c4015803601646a58ded02ba37a413d80151be213a46fb80bd0d461ae46fd80ff2b7e37d207fc01b01d6033c06680591a96001c0888de502fa01e4a6a80710ba6379c01b840520f102f66fb80591a9603fc20d80bd1be903fe00a8df109d637e46fb80591a9637b40ae8de9003603ac3468767017a37d423b8575094902f63c380151be213ac6fc8df71bda05746f482d100b2352c00d80eb00b604446f281e50aee03146f985530a9e1214213850f1bfa499c3109042802b37b40ae8de905a201646a5827b017a1a8c3a590b306be03fc11e8261002a0fea07fc0bd0d461d2c1af8ded02ba37a416880591a96006c13d90b3000e37d408a847507ee005412f832903a902f6003806d02d2) (ReplayFast.packedGroup 6 0x224288847d0195095612a8a1b027a27426f0cde11b0e271a6f0c13702722f623b0ced7043e165a129c2530ec239126efc18300de2d224bac39f0e7e1d0438f87b312e9373e9ac88309b6343a410294869b4b3694a868139026e305a6d2ca23132e04f44ec4da3952613dc54c4d5b8c9a1862615c37906e230ac6ad4d7f863221ca3d1cef51daa3b8c74e87a31afd366625088649acb055c5244c2b899219cc3388569062235dc61583950a52124c90a86091aca13d26adc37106ea19cc33885691ab635da6cad46d0e11363609e89869b13082c1028a8e9b0f361c545813b1309361e09e813713d935f621485ba9aeb3d843764d4b899215a46a54d658bb618b26adc1f723253556a7d84f099bb0de41f894e48f171e2c66e8acb040a28b26a5d249242a13ba139cff104e60baca474d3f859e1c5268bd1fd150930ae2648d770ca207dc6cb4af5899215a418894b915ea485427a91c30c424662381c64f2b691b46a67835723121b443814c238ade4a920d0c12d03411d6e2fb875a983b128468a48bb83c222ea3b0c1110ec1175e0f085d6801f03f40074447888e524260ac08b2a09303e07b94ee981707cc8f04bff86ee3e825f8c27b25a10a1620e82848e03044c38047a58d161e9213ec57304f92f862d48f56979f03b4a694b65807253ca230c48708c12c7e0b794a0960b069ca4d495d8a7a2572298c6830a612bd629a925c8683072c1a0434383720d0a537c0872995068e0fa81a29457041ca894a1f823245ca4ebc3cf255126ee0b7944492c30c5c989495d8d164c8a4add3af0d21253e21391a68377040c0dd48bd80a641e245dc0ef226d1f1e0328093046a047c029803505ca414c921836502bd1e362f284088763121cad84285807a0a14abc43a5874a0ec433a42e985d209c23c5c78b040e082c54e478ba2f227fa386c78d17e21c343dd874721d62bd2386c78b0f8e30ac3868c23117643d460a486584120ed23c5c78b0f8f1a043e38c0a90a715a46bb87d123851f1e3e3900916c91f1e3c68bf10e1a308c53782090f8e199457a82f7076a12843028bfe8f8f1c34611868124d6214c5ff478d8f1a21945ff87c7182a0f8c60547c78f1a1c3461184fb13ad1e36605894f18561e344a78c2b117a29bc3e38c1d16ca1c346118685240242ec60a47c7929e30ac45e8a6f1816151482484c90ad214ac5f08385030a2f3c3e387b10e66533a4abc2170785253e45e8a6f181623162a2837724d922f660588bb182a1a143868c23117a1e443d888c50a920e1433f8383179e2f841c387c71856275c103858320d2128460e8bff2226421c31648c5917a1e443868c232106275a45ec8bb182a1db45b2903d0a6e307482f89d691770fac60547c78caa1f1a432c70d1846214e28289d68f8f40041f28bfe8f87166c27847c184164f8a3dfc26704891ef629e915e8e1b157c38647a98a7e4172386c6830e191e2e3c58c2a8f4b14fca8b478d87ca4e223c5c5f915e91c3645e88bb0e1a3b5c2cb85930cfe1d8624680748e1b14f4605466d8bfe19b2385c13d09b51c2609e81b08e03123425c46e7a772113c074856b8ad650e2369c62124411b0e2d485ad05591b06094831e8d7b130c3fa88f90aae4de490694f902424a9c70e84ef0b2a456490a84ed062a217c93346b9821e089a353d52b07a118ae278811f10ed187e1518244864b0c3c1924619868a0ba4a7441719e4a3ad40b88da88bd317a430f862b0c311a5632b832a850f0a1c309468f97120bdc56a462b89f618aa346c569099222da315c605136d187e2f48b930c0a18662b994b28bd313dc28289ba8bc311d490e45df83c6083a2ecc1792351175e0bb94a28ba704dc09d8a948aa7439c193813702762a2a2a7c5d7297514c62b184ad8c5219fa237c7330efe4fb41ac445f85d24722220c0d323a510b60178033111e4e02200cda5080204e409e89d48803287c09b8c1287f71a2c98c43f9890215dc1fb951b0a150f56243845287a7525c870879c85a3014c02781da844b016c13d82d12171035e06680d704490d8614e81991bba465a1afc12103390d0e09081ed03390d06081833b809a02ca19ac6170592124c99842ab80660a9415582e70f890b6616c83351b1609dc7914335850209d46c442d99e36361c13d8f1885770da429142b18092020213fc29d06e20b2213cc2b104f2366413f85791ea109fe7aa827f1b4509e658f828504f236c42bc8dac85630ac47908f730af23dba158c2b1057609dc79585791f3d0aee6ca85791bbd0ac69a68f98851317e43f782f705110a9e10281371f65097e13e8b4504fa097c32a8c67070a335c1c78ca50ca634e432182f7073a34ec39f950b0e660a1e146835684fb097c8aa426186f2075a12fc25f04c234ec13e853d1a3109f634186290c5619544b0895d18d6157c1cb8ed701d1098612f86531a7d097e32986550c42189c312895b18d234e44ab855f0d060e5c074825f1a2e14f42c9425f8ca612b468b425d806200840a44257827204ec5354255847a2ae409b8c0e847b04e409d8a68847728aca874231812a124495f418983f2422a0b0d46502c239540bd8d7482c305d40b78d6482bf16bc8b4415d80ce0fe20accec31b19055e09e80ffa6b2136a064c29d0c2d03162258616817b033c088926908dd01d617692c480db1194994405f8cde)))) (q (q (ReplayFast.packedGroup 6 0x50ea1abc371028604741ba83570c761e647b58c2c8f330dc41bc811d02860dd41ab863b150a0ca43cc8c810ca645fc32f87b10f721bac36d87950363279c0bfc207030605fc0d881b70b0603e401e917121311e661ba837106f2164c1ab8a85023a196411189e7040e1b641a98e6c8db3168466e463b8a0631dc1f18c7886af0dc41bc8593028604741ab863b0a062a1c1f18a888c7725d46c4898486af050c08e820906ae18e631c83a1218e1cfc321936a8c7318e410486610f721e5431d435786e2141c28189e907c627aa0a1c1430b2630ac1ba811d06e20d5c4e389d113a627240c382090c6e3cd21abc3750b260de41b8835717a6362436c8741073d1b661b8859306ae2f74283837906ea2f4c6c48c2b17b604743d986d90ede197c0bf885d1b0e194c0aa8bd912622f7a1abc1430b2630ac1ba811d06ae2fb460c8205210218de3778745073d0d5e0a1811d0a0e081c1ab8c2b06ea2fac99281430c6e18e44324357840e141c84086ed0de21ecc3cc86610c6e160a0a1c59306f229ac0a1850309f2298c53383e314c9050e1bc859314d60dd453086590446206208ecdfd0b260de41ab8375023a215c45a88a5115e207410484f9264904766fe859318560de41ab81430cb20dc41ba811d1dd22a6c111825715c637cc76f820704122722571c65906f20dd453088199302082c719411d9bfa0de440c8ae306f2164c1ab8dfd04ae0dd45f489cf0416141c992811d1bfa0d5c74e8aec95c70de42c983571bfa095c08e865906ea3b3457189c913020824992899b0be634fc4ea4ae386ae19641bc85931bfa095c7668375027229841058ae32649095e608825713a53a762f98d3f18252b8e1ab8379146a04742f98d3f14d904761ab811d06f229746fe8bc706ea164c5e08bcb041213e499285f915c52a6e0fb819e8b3f507c01a85b126290d5e099867312b20dd41ab859f06f219262e989f88b3f0dd4615837906ae04f454b84bf0b26551c0a1830f1d4a091c2cf85ed1d39167e9bb85bb1536167c32986489d4b0dd4615837906ae04f454b85932a8e050c87387250ee61eaa6fec1331bf934ce104898b830e38421abc357027a164c3398133131625640a1811d1a66091c87387270e3e1eec39f8ea520de164c4918945167e34fc6968ea78ca617cc32e4ea5827a317c5808ea184123d22699c98b1a6639be30093769a670d5c09e8133131619cc4ac8e6f0bda363c5a185f31a6539be33989590b2639bc1f28b309cdf39bc3a087b30cba194c1f28d0e9cdf3d2410483e51a190d5e1bc86730266262c4ac835707ca2aba1abc98b06ae164c1bc83e5156134fe3008e6e90231cfc83b480d9eca3eb413a8f8886af04fc27c898b028604741bc8ea11022203451b8d3f0bda0d5c7378a4686af0c3c329865f0f621eec38f87330e8e0d5c8734d3f89f20c3c3308fe50f621eec399874706af0d5c69f839c9d4304ec6158379131e17e485d4e9d839e1982737d4570b42505a722c6071b1d17f62fe8a449c8346ec6974e11a90a0e7a4c5c1330cb2164c339898b12b2341a4c5c98b1c82384231dc63b0b0539061058e4093170de47228e111856263c4c4898b131a25f40e78ff69cab1db43d5498b87d6262a722ce11041239061ba859306f2088c32c8e3386a63cea708c1330b260de43398f5b1c22256450e4e118b260de47ad8133026e2aec6fec67312b1050e099867312b2050a6f0ca87026e27a26c3c37106f2164c5ee8a5f17aa0824250854b8bee3e6a0a1c54b0ce60dd41b88379065630ac2c9814317ba297c5ed8bd9041212fc26a869da70e1dd20a1c37106f2152c6158143027a2a3425f8a390bf21a74330414386e20de433983750656152c1b883791516164c64f8209161e17e40a18f488a970dc41bc81330ce625642c98dfd1b0e2f6208ec59306f20dc408e8de10a9637f627c8a8f027a2f722a5cde10ce60dd41b88379023a0cac2c98dfd027a152c5ee4dfd98560dc41bc8593151e42145464de18ce60dc41bc811d026637844ac8a8a9bc319cc1b88379023a04cc4ac8de08a9708247b4432b82662a145e9813d12b231ea08ec37506f2164c08e832b2a8e30ac32a865f0f621db42a5813d0f562faa2a5c37906ea1eac54b432b98560dd41bc811d026619cc19589590caa197c3d88733199a2a540c394ce865719cc1ba86590b2625649d683e5198504761898655023a131c7b492fb0f621ebc36487330e521b341958ff2823b0c4c32a81330b260de43398959023a1ccc7f994cf0a960e7c839874102de462439686cd06570cac389873d85aa4a4a2a5c11d0e66533c32c8179034e21aa08ec6550e7e1ec41ce86390cb903ee18984c71ed24bec3d887bb02d6079408c86c90e661d1c3678ff3299e0e7437b808b059e069c08e80fb076e152c10746d18caa0c4c892832320fa1c74393871f0e5243543dd873f276e1cf41cf81730bde1b426f4cbe31bd22a426fdc1f1232515862b081669ab305cc6ac4df985ee292a6fbc1871a5604f460f4df58c7241f26f9c18704a9164e1bc86710ce60dd42c94761a5ce1cfa2c9c55f0b261d842cb4df1829a53e40a447619c6607c43b04defa87637021a6c34d1cbd36560c3813d1b2937b6a2b88728a2b061c25f8515299d37ae2c8943709e137a609e8ca29bcf2efc539813d186537962af91929bc7) (ReplayFast.packedGroup 6 0x49ac64589a189fe39ca4bdc67112f62aec7ad89911b9e13fc9358aa692f7061c195897b026e28724bdcdb1143906c612b846f023a164c615837906e20dd43398671036231fc66b8a9919be1b64667832ba8ea04f425f93e4836306c461583750ce20dc41bc811d19b631f454b825724d632e458e883d13f506c61ba811d03620cac66a83eb19950cae338867306ea0dc41bc811d08de06c419585931856095c36c8c7b030e27e409b82070446053454d8e5892eb45f4a9c432b953e1b6454a41b18b260dd41bc825706e219c40d884f7065625ec4ba926b1b4525ee9358c7692eb061c6ca94750aee4fa438e432b86ea0474641825706f22a7c0c384d32a861c24a4041b186ea0de412b867306e206c47eb8dce83630cac41887750eda1b743c889e727b625d43ba86f10e4e3f5c874832703622a124bad3c11b1a20c21acd3111061095e237859318560de41b883750ce619c41ac86d904ae2fa45f58a6117da2f4c4e4820712e9095e338867306e20de423783590db2164c615837504ae2a1a36cc6d90cc9095e12b8af115de2b94576899b134225d627d9068876b0ed452293d318210ed64e589d309ee273a12bc6730ce20bdc1da825712f524c631f93cf0b010ed65ee8bd9041249ac5ea84f70769095e17b820507421cfc37582568db313044ac8d5512ea0974214943a84af081412b926b0db1095e60c825721011b6610286d917f22fdc27d893092f7271c4e989d10412061c1d0873f0dd61ccc3bf897b026625644e7923d08761c348dd828d06b52a1e1ac86710cca0de45438a34959347749764a8786f2164c535898104160bdc1d0873f0eda0de44c08593185629a4535846f0ce619c45438a67098235542148142950f12fc27d84d495072fac530818717a525d62608974948b141427d8bf68f33533c97e92ec86b30dd42c9811d1856307c612837914e22fcc104835925051b461f58ee886b30dc45f1837914e2061c399877f06b20d6c323828d0a3210ec8dd870c88df19c4368846f0bfb1524522867e88df04743cc83710da22f8c2fe8c2b183e061c1ba8bf30b263094104846f25052916310870c8e131cd439b876f0dde1e0c41887090aee4aca368c375023a1e643688c830bfa30ac66d81870ce2520439b8ce30c4219fc91085490876493a368c799023a0dc43688a8713ea13042c98caf150620a4191830b26011b465418593023a30ac3cc85fd0da2291255ed46d12f529165228d3c950f2a0c2c9811d18561e642fe8371150e32bc6548ca304122af439f83a105ee2c5a55ec4bf0eda1362543d0e90e3a4354a4081870da234f2541c593023a0de461587990bfa0dc43398133027a29fc1048dfd1bd237dc7084a7f92b234c2522d0e90e4a1bbc84082050d3125d6a7d84ee92632fec5fb89cb041241a2479d075299d20f6103813721d24f74416c50525fd20a638f88108db314141da45fd98560de42fe811d0f322b1a2fec11d0b260de4338882d0ce20de408e88290bfa421c420883d1a7d17f6338837506f204742fe86d9155a23cc4cb42b98572498c30b48f386f2082c28283b514951b661bc867106ea04742fe88f312621b6455188ef931a14145208aa311de263236cc6730db22562498c975126239543c8493192ea134c3e089310a921db44188f5f21e125d627d84f7131124c63e0854910223d7c4ca47c18f8215f4250898891e729c48438a63130228d428288ef84160ed617b84a1076922be09d8dce905319c41bc8593023a20a4416cdd5159920a63388379023a20a46ea8a70905319c41ba8379023a17f43cc8a8310522a0c6fc91ab048e4dda414c379023a17b4338837506e217f45488df90d420e7414687430c022b44a85869b155a186c250863e8f3319c46ea45fd9baa2a7a263d2f71fed0d5e32a907c82870f1c6118408823b131c0a18357061e047461590e90e3a43542fe8799105241f412f818706b120a62fb84c68f3343a439387bb0f3117f60a1811d06ae43a439387bb098e164c1bc88290bfa198428489909053050c08e835721d21c9c3dd84c70f33140c9aa44c782860d5c08e83790f3222bc26386d107ce43a438f873f20ee2622368d0e90e3e1cfc83744c7828604741ab88af21d21c94377879918560de4263897b11dd131e08e81430f3222bc1bc91b706ae131c87487270f7620b44148aa314f634fc55e8ea71481131e87487270f761b4426348efa36e43a438f873f20de2ae2457cc2b06ea0de43cc814306ae047445783e707d632d2457d1b721d21c7486a8ccd152a20de0c394808f33050c1ab811d0b2630ac1ba87991976335c1f38ccf103b12fc9f290e88f33164c491814306ae0c3c08e8c2b21d21c9c3dd8799103a061c67d895504be49c43688c671a7e34e47538b44903b050c08e835721d21c9c3dd859312460de4553883707ce2aec7f486d114fe34fc5648ea714891e660a1811d2a9a0d5e3cc83710b260d5c40cc3eb192d1e660a183710b260d5c08e8c9f1fd2395c31cc3e5192d0d5e1b88379028604741ab87990c7213e45458209103230cc32a830d1bea3ed240cc79906f20dc41ab811d028618e427c8a8b103232843298b0f0be60bdc760481986e20d5c08e81430b261e6431c84f911de23cc69f8e568c730de41b88fe91516082431c479986ae0dc40a1811d06ea46dc63d463b878e)) (q (ReplayFast.packedGroup 6 0x14dc33a40df8c4219fa06ec53515e9033e0878f4480334db43018018804b0c34099907c8033006406f834e803324649b68019124623443ec87f1100e13e48fe87cb0a8a1faa00cc8d10031008e6d68d9f04ea36f200cd2a701be1524070936d004a51fc06e80cf044200643e587f10fc21f7428a87f68033008c00c814b11b500961c1802481c30094342905481bf0e1401240a19cfa358c13b8e7880d314ec8af4067a7c23a12031cd7104ea35ba013c17b02ea394a012c027004a018c050406585b235cc0be81731d6209d46b840638c0a0d4a013c0e100d2009c06e80cf00ca018c033822726d2218c6c98d7b128e242c13b8f1e80cf4d742ac80dd019e019c10f853f06f208a2033c06900c6019c070884f00ca0bdc6b98d8a80cf156407080690142008c141806702da0bfc06f8e8522c253241a942ff80d2009c73a406780ce01949bd8ebc85071564034884f05ee03840ba817d0142019475187e706a5037e070806900ce037c0ba8f5d04ee3dfa06fc06700ca3abc13b8eb2804b009400c88ab00d2019c03180cf01be0bfc12782829217008c46892a09157019c031806901be033c18380e10142213c03282f706a61f9c455890b28b11f9e06e80cf044e532410f40e181c20284301835281c31f9c0708d338c0a52aa66ec47507ed219e287845290a3143c0c640e186a60282034ccdd004e01a4428860510cd01a666e8867283a01a403183e50872033c07094ab096d3376050865906a5328609d8efe86af0c341ab491186f202bc16540b9817201ca401d1ad179d028648c80a111a21fc2050c91922c64db4491806900ce201c05089111942195432987dd100651f433e85ea9943197c3d8876d28fe1eac3fb491180d2019448884f50fba132484287f6923301940318023003223440a78160922301a403380651b0a13d2485c8d126e1213e4278ca1123217e4a3f8911254e157c49188d12176242a650d36d0c05320e31085ea99030a046d74c798c9e1344151836c987301549e34c2d8cf249421b5c65106d65382173c6110c2e0b9ca704c2b85ca1c0a5f9c313061e2f2a5efd3411fb908ce2d382330b752b967d792f91d4d23de57288f697b72f6c0d581a91ce12f6e00381a71c412c5e0488f6295cb38540d681a71c052b8e0e9890521152af608e82ca85d70bac1584aa7810e02347064a998ca22a462908491286d2a1e2788dc10c9e29fa04ec473094a43ec04e4a858116021c0468e3094670bdc5194a7fa2d251a22f1c1a51c85177632884d189a2133c01a42eb886a0bac02480cd20490bae2f182eb1ba208cc0318873280e1774a0a45e38466018c2f18a7f04da03642db94168bc7372c21585b70bc529fe2158d5294c311b49174a458192124c9284a1b840e2a424f3cb05280a20b24d0c5b10536184a4c9c08922cd262e0fb83671b2d237e46f865a92f737bc81548efa84624ac2c9483d899213ba3e0c7c103a520b601d80f502ee01c2414c3011f551f0699e81a28ee3022c16790ce8b2717a45d544d99c0244bca4e446f853a523a12bc493265d06c614d824482ff0614708411d86f20dc43398593023a095c0d8817f09b22b34548846f158225643b8820b132d1dc60998f3288df30ac0bf8379023a136456384bf0b262b342378773156e0f947a784d488df1c9412b817f06e20de408e84d915220c3c2378ab715a20c8436cc2470d3b363c2a9c3e50c0d13662c9811d185605fc0d8825706e2136465786730aa61a740998a7e8d3b34f487487250dde42041028a2e8aa70cac69e44d9823a30ac0bf81b104ae0dc4104855309b21b647dd8b4889b3095c0d88553027a082434e84bf09b11b66a3a8ca88aa706c41048593023a0de40bf825708de0dc41ba85530db22c5c11189f506a604dc736877106461c9436d882d07ce32423b8c4c106160c3461c861902ca53da36cc17f0362047461582570db22d2451486dd85ee0a9a36cc2571a6606c22a9c1b104120474615817f04ae0dc4695898b194505fe0d8825708de164c1bc837106ea19cc33886d912f620a43b8817f0aa627b412b81b112f620a469987708aa708246ca817f0446053493589e909ee3cb20bfc209026e1f04111814d1cda0d24194883d278213ec3ba876d0dba1bc4393879102fe154a41ed26b190e141473947c1826e2af23b8c97b0b260de4338867308de1b640d8825706ea088c0a6883d081623bc12b81b106e20de4338867308de1b644bd88291342164c1ba8223029a20f44f38a1b0ee21db434d8791132617d427b840b0f82128417b8549278a18fa50dc37904ae06c4338867308de1b644bd88290b260dd4111814d107a13dc3d549e789ee082c03793c10276489a4d0ca3912fa4194520483d907a082c4d084fb027639ca4d0d26b154520f69358988905306c44bd8c2b0b260de4338867308de1b6412b8375105220f44f38aa4907b2ae4111814d131e082c09d89a0905325ec338867306e20de423786d904ae30ac4148c9d13ce33c459e883d143520a64bd81b11856164c1bc837108de095c1ba813d041219c433986d9044605344f3882909ee39ca4f3c67124d520a66448a07105251d24bdcc2b0b260de4338867306e211bc36c81b104ae0dd44bd8ca5168a2b0c69494750e3e1cfc51282051e9125ee33886730db225ec5478c9f027a088c0a689f1040a) (q (ReplayFast.packedGroup 6 0x43c47a480690f152a761d089e10caa196c3d8871f1f562a721d0c3a11f7a278432a865b0f5e1ca43d8871f0e1a27847da8ade87431c347de89e10caa196c3dd87470f621c7c70690d11a2219644f086550cb63ef43d8871f0f761d1c1a88fc51cf20e827e2c9e10caa196c7de87b10e3e1eec3a38e0d16713ef64f086550cb61ec438f870d21a2334c1f58cc89f77168498a4fb58caa486c9558275276d3ebe9378e339222033c4684e178c02385a1d0d21b1c9a091c099854306f237f41f3946326e608041d082ef12520b8c1614c798592441c16546499fae19225f7c25917dd1bf62508ba281b7205c06d8e5c8ae315c471942498dfa092257acaf518f2298a5bbcb770e193eae735870c8543039c150497b8b4225ea572c65315c910b6015842c817f030405f4f9b81fa3e6a2f0c0f50bc13e8630093ba8f531a2c3d44b4b89be2d2a223c537088d302e0888c0a954f02245534c2b86ca30aa19ac3350c253e7e02d90b8817b029c05e422581ee0892061c1f7018501de24180768543036c150478983d21e22373c4c90dcd02fe05f90bc806f079401b4f9b88ea47027ccc92b28452dde5bb8a58925750a4495850317553e063148dcc9ec719441e684df28e535be01884051ec51a6628185090d310e461c983911add3dee2b78dcc9ee706e42ca4309857a0c2204bc65f218e1ec417786eb012e0b2a7a7c55f07561652523c5ef0bf2291a4f0cf4f07ca27827b7caf109f22bb24f0c5f91671277e4f084f90a0e277a7b5c4a9095e3732769c2070b05397692b91549c2f100ca2b85a1277e4a1a637ce5d29ea385c7694bcd8caa2f324f0c9e10a02317a609d2611825318663784f918c13d9e2b584c927fa3f827b1c4cb10ed3d862808aba9eb70de47ad4f199e320b0a7afc13d24c93d6e48882cb0156516a7abc15d0bde312a7aac53b2075371608182c69b87061c1ae44179b86371420b8fbc9ea3041c8e54f4f8bee17e45964f458a7e205a4aec55f12ba373279acb6b1aa22d62799d48f23763cb6312845284db4b941364af3806a23ec8b448af8bf22bca0aec15d07ca215c1f483db1b263cb42f688ae9e5b3cb40ae83e51e652c862fc8b209e6717bc6914f2d82ba215c2f685a1080650549a4826710e53cae2b4853523853b7e266945e82bb05741d64eb787c23ada0aec5f70bf21684a0a8b2310ae17b41f783df1dbe364c0ae8be116593c9e2b492169e4314fc97a4f1f89a214a2756d20d23323ab2457cf1f1b1d166659388af1615129e253859896970494a064af38bde2bca16ec03305b92d062fc85ef16822d2a590c5ef164135362db8a7e85bb00c4790426d84da0b7416143ad8bee35321d1c3a307593ade2d083f11d6d3c8e2d194149e43215c4394f1f90ae17b42d194151bda19441f49427221236cc24986129e3709b4a0388b89e33472c1634ef59b264c5276bc64d1dad3b8e6e38e8b02ee3cea76fc8570bda223e1ef888e9daf4f642dd497b8b4a25ea299c5330ce92d0627c8b409d9b130427a456b899215aa761d4990c293b06a0d92152a5d3af626186509d6f13146f7438d872a03a21c5c38b071a03a2759c11d0591361e4008d869d63140427e89ca8bcf192c27485e69d5f07fc074449989320b840744a8782ca2a1a756c5572461094e34182529d4b099c2f34ea3823e0d1274ecd9314fd217e265885e9cfb091c93d4e79a59a23e273ac53d0b3939c622886109cb30de4311c0af0a8a0762247c6232666123c9104e55a6361462729c5412079094e129867e9c97198410487b91ef61eea721c0d501ca087a719c56f01d1388628884d89c2b0ddc2a1938e895b15bc2564e0da436393412381331c19384622586d29c1b49bc90f891091a30de4468405980b2464a701d153058537f671a94c098f32bd49144019803231e258bc019162d2a1e00c8a868bbb00642ee44d180321342129c01904a529fe00c8a7e97bf00645ef459f8032167a45ec019117937b600c8dec9aff00646bf46e780321b9a118c019046110b600c842c9bf3006492f45ab803216aa6fbc019218500b600c802c9beb006493f4df3803249a203ac01900e937be00c943491f7006447d4de980323f726e8c01929990bee00c82fa9b9b0064a3342a180320a826dec0191f0136c600c94309b470064a26437f80320dfa6cfc0192825365e00c93ee9b270064a0f4d8d80324dfa6c5c0192689223e00c888e9b0f00648a6485f8032217a439c01910e5361600c900a9ae700649604d7180324a526b7c0192561358e00c8e4a9aab006491c42138032084a6a9c019205934fe00c913e81d300640744035803200d2262c019098934e629e881695eb04f409c89ca902f006440b4a13840a0e824abc55924a1251e1bb853924d9248e1ce828d05de227248cc4e529c1242e2d4946091b7188414348d1815e0b22455c0190712519c17d895690c704a4871484f94261644369481784a64552403c11d0ce91fde326867d0c251fc6a2591048fd71fac1b494bc8fd7112c33e86148fcf22dc6e6864b0fcd0d8e00c88830b460d8c07047e78a6e112c06292090a590d8e06283ef05460d8c2ee47e18c0e16ea3eec6071fdd1f6600c84d1295e00d217fc53305fd1f2e2ac86508c07082450445598032455a17fc019102e094c0a542838ad220f2114c6212911052e2ad927c81c3) (ReplayFast.packedGroup 6 0x2e9489385a31b1e512c92583f10c0e4cbc8dd8611098a1304a705087910e294c56b8ba51b1e0fc4740808102d940ce67685031a3d3af6603850317e9294e75e8b908ffb13042d18883262a2f7c84d4021a09a4e042d18383206600820d0cfcf11c1055e32c802502ae294c1a58d8f07ca04744028e8107be168c1f783eb110613443de8d4b066a419414b8035099a45f40d086070ca21b4c094846505960c1c08793730dfe341c3fe41a1834250226a5c371053a0cd2268c44b018a0a6c01a84d120ce48ca446d381209a2232529c02502ae41bc6a580251b1e294c21481570b46220c7fe9085853621cc841c4cd27fd294e012815720de352c5298024a0df54a4028827ea0bf41bc6c7504fa7024134819c31f27851c5616a8714a03b130c1f895070c42411c819829b1ce204b4a5c4a539b1e1964303870b8b46413a0abc02502ae363c740870b11df541c264903306ca417a385c025203a055c1f58d8f06023a0432c834b0c0241d431091550e1623bc406470b8cb223bc33087b10eda294c3858ad8a03b055c0128d8f1d02380e2d18a55a10a320a262c3e11b1e168c4418d8d14aa13142e74a558636420a385c7ab0e162bba529ca430f562902173cb310f562cca0abce03210e193c01285a3110641d480e83e507be0fbc6c6837b05ce1ef4225892b0cc21ec43dd876d0e8e055c5298b8a82af1eac5c08a5502ae2d7a80ed0ad2039426e32785a305ce3ccc22980e729c1421e843909b213e0f9401288831a7224aa84fd09b210e427c856c0251b1e19641a58e8120e62b5a84fcb9f09fa2e4284dc025212b168c98a5087804a363c32c901d20df102c218843506963a047e48dc71eca08b47c4501d8cb2391401240218b464e04826906f0c4e00841528da09c0700946c786592039099697282651c0542162ea859111c1420e6c78e810c3d41e63458532a0eb17b46c789e0a0e7363c21a83011251256e0f5895aa0df523c47082a501ce4cba834d1eb0a4e5042832c29b06692b868328ae09b8317446e04439a23610e206cc093011e033406c93048aa7154c2dd4fcf910641727dfd267267218526ddcff91fd613ba4ffc9ff09d936ae3628dab04ea36ea2e2c2231f123cec71c8fcf1f7e3c1c0d485c5298d419617b8b8ea06716a43108be1206617aa1ffd5070c420ffa82fd4db2a0d415629c905526b54176313862501d141563ec86771ce10c260278308a09f188482386d30b2217aa7b0d2df288521ae43585071ec1411e31082e32a1541161ae923d207f0a3421d91baa02f18843699017207940d62258537297a14b43258677237140b6439860691e70824479502184de3a04119501d87ce181a80bc51b214d12ae1c392b687ab12ac1ea45658d061884a8580df052e159254cc5a901be2a643695015872e03a2805d1910c59124e249867ea003185c3088627256d3ff679983c923753cb679686168acb15941cc4ff3a96e19fa010c021003e189c31282a508a6185a7f6c6130c2a16bc229444d889a15563128610807b00f42aa4dc38626370a738c91d012615647388034953f1fd454f4c618ca619546304d4b8ad2352c141866f03f6464a00cc19700321942517d4b91c6a0a0a500ca2f1402082c5664fe18f562e8275ec50317452a7e2ac8ebc940328045178a9e9fbb16a43098e230bc93f160fb836c93ef499c8ca86108a5f27dc4cb44cf832e14e426784510a5d0aae2d782ab1f893f5e17584169fa7549c1614cdf9fda33ba517c207040a337a4fbca2f04122802301c60313ed3f2e31293e69f8b112430b4567889e159a7e1c491214d3ef622491ba9f2321247c84fb5a87610247a9cf5309dd3eae2ce85970226122c25a4833906600c422c4f9383f213ca47bc8f71a9d12368aa848d1cb93e462d4885f9fb6217c01a4f7fa4ce4ce44704f5d8b524c526afcd5f04ea35827a9c0e521453ae62508b3498df125c85348f791ee09dc6374e8185c6153ca474c81990236a22e0cf8902ea3ad22dfc5bf0b82170c7e145bf9f0616fc7c74da19b6246ea640cf8308223e1a48ec6130c2a02542ac416d82da24746d0827b1eb905b67bf8c811ea5019e0b6827b00cd05b6740816d1d713dce2c4916c9b5b3dcc6d6840d1b553dce20a841b1f2136be6d78f9308223e5a6e4c0f50421105e20b8dc91f9610447e04ead9f863e3c2e18fd29cf350f41a24e0d91f63bd235ecead07c623e490693790aae1af470e8f7298c7439c61a4b779886140c62a4acb8126023c9814a5394a641bc5d54a9d808a36a2524c2470f3d288629b8d4a93ff432427949e38b4217724a6c0f900e520160229213059501a6a6781a72a210096034802513c614242808c4d18c60f8c62c402580d200944a68a2109f228b440288170a7a285a4a6c65513c2009432e87b10e3e01a44ff894d11f127fe5168503141a0f8c50b494da59a1c32012c06913c21404012894d19a62afc1029510929b00940348507110e19544f0865d0f621c7c7d58aca804b01a42838501004a25347a28d2e804b19544f084c10a86138c012870c8743273c27c89d280d301a44f1870d07424a0463143a180d20fac62c406980d227fc4d689e10caa196c3d787290f621c7c4f08fb50e1901a61d0806913c2195432d87b10e3e2dda034c3a1153a04744f086550cb61eec3a387b10e3e1c347358e4d1492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19646c788830b4602dc32d8223029a0984267842907d20f6c218830106a6364c08a8651072e0e3c82e8611291e1f4c97286ff10d6171232dc5a30032196413084cf06020d4c17f8ffd25ca24a456b459d8d8a36ac6ce45678c96356a267c4350b75131e6888501142d131626083e128be0ffe1f883e11c190f2e9c083f307960f1c8d98f3129e217aa1dfc3170f7d0dae303805128b50c4e7c9908a84c3196472241958b460fc4441813587c23bd200cc385002b04d462c80150032220c2d183e107e206541bc831320ca367a0cac3f107c228bc3fe4019826a316400c8015032a0daa00cc2611b1e04d400a865900320ffc1df8659098e4ea21ffc2790029006629c85a311060dcc0cb84cf1872363400c436b826a2db20c8c37327e504d609a819116710c4e1f385a3203a27dc1b541918cb2005418983ff0b460de483288830322363a1ffc0150a72363c6bc85670ad235dc1ff91e886d715a47b34313826a2b5a173c7b10eda0b9a14bc7b10eda1312130c0150a7e098497a802484c300540ecc53f1106205a0abc31306b904d609a801502ae00942a1903d1749055e09a86591b1e3a041f386071c06196409a8d8f07ce181c80e813507ce19646c786071d0223ba09ac1571a2200540ab80251e4204d427c8501145904d60ab8d1102ae04d483a86550cb61ec43b687ab1a31055e09a8157002a06561bc86591b1e220c2d1906503231c2c30388730852420a09ac157002a14e409a903d004904d60ab90750caa00541bc935b0cba07643dd87471da204d432c8d8f06d60a5c9c68133032208047a484c72759064629c837904c2017c9ea8195032202ac82e89a120a9131e2148d78852f0de49ad8ed10ad60a5a1b5c01502ae37746c78e8120ea19541bc935b0cba1ec438f8539026a19641df8bff20320dac26392cd04c1131e7688191052f2ffc29c8379052d0efe2d1905f209d0a5e2b386e705f60a5c161436b87820efc49441d9a7ee00520abcba50cb2363c740815703b20d2c1809073125241349c0804b010651246d041d98cb200540ec8d8f20ea09e41b5859309f22e8a13cc3770d0a4d6a0abc659002a07646c78e8120ea52c41b5827902ad0dae32a865b0f621db47f08b9e84f30dcc29c84cf032e4f24a3983a3074a10d449441d98b46363c74088830a7e3c841a5830120e624a482693810096403c0228083021200d46d080d30b3a0f2c338836b03b104d638686591b1e04d426383e70c0e09e480e870a84f30f9c32c8d8f1d0209e2263c659026a0d2c6c78e810caa005483a84c7180619743d8876d0f5a13e47748e6f20e630846ee8ae517b91eb632c85a3002a135425e8b5b20be377444644c7802a4fdc32c834b1b1e3a048398279860209e20abc34b1b1e3a04180880c826b005409a8e15180504d600a84d31e420ddc32a9075180e197427c87b10eda1a149ad84c4804304f49858f030cb5005600a8c59002a04d468890750caa19743d8871f00420054a418ab480431c3400ac135002a00840ab8c5114f2481c62a4157804204d400a815718a22db41ba906f20f2131c09e8a78898f314c40e8c3080432f1400acd8f004210a41f485a31106055c00a8375210a3f4a00ac65520ea19743d68135098e41d432a865d0f621db43998d8f0042180421a83e91d02055c5ad837520de3f4c1468c0718062bac5328c0917ae13e47d1816d04b20c4c1ae8015035638b2263d0750caa19746c780210c020fa409a8157098e29441ba906f1fa641e414687af0e521ec4399871f14aa520c5448ab325da28fa52acd0b192644d45574a51898e41d432a865d0f5b1ec438f813514a22e7a263d0750caa19743d8873300420fa40ab8b5b06ea41bc7e99079051a29945eb8dc31809052e29886210da6052c99740218cb2363c303813502ae131c01090170a8e40f2263c6591b1e181c09a904d2702055c345802120de0c7c54c402182ae04d401044c5980610963d58c0484f30d3ca318928826b0f9c09a427782160b2a09ac887026a2ddc09a84c502ae0dd41f88fd305c609e444390750caa19743d8871f0cb240cc72685a31b1e04cc303924b14a904d6262815706ea0fc47e982e3110e12c413c813520ea19843d887b70f721c7c3ac879504ee31546218a790942316414e8c31098e2ac48734277898a055c1ba83f11fa60b8c4438279026a1eb418690750cc21ec439983750cb20fc47e9828d04ee2a846768d8f053a181c642835d030e405c6734277a0ea19843d8871f24361edc3ac84b10942108421283f500d609dc6d74ab18b0610940d6828104ee38aca928f7c8f5b09e418690750cc21ec439984c502ae0dd432c83f11fa6221c5588d1f051a363c14e8607192e0d740c390171a2909e65e288871d7a13140ab83750cb20fc47e982e3110e12c43d690750caa19743dc87950f6e1d6409a8bf527361cbc3ad8583084a15241fa820100d609e430385b319061c323d6c887180d04d68438b230a062bfc2628aeb210e221c0ab87ad05fa41d432a865d0f721e543d8871f061a12c42698e4d164628fc250946b026a160c76c922f1c911eb683a86550cba2bac262908702ae0dd4161828d0f721e543d887330e3e0c347268b39164628fc25087ad0b062c340d3835ca10f221c59a44c5910e294c5b690750caa196c3d8871f16b6393409990870cb2) (ReplayFast.packedGroup 6 0x43a469283eb101938fe5dd837906d625dc69285a31f7a234444e83ef0a8a364c4f2865121fa3fea716d4750e3a4354a408185030e4de46a0436b86d60e0c658436b9c5a2b3c5dd83750d0a30a46a48d250b4603843de91c71a82351469a8187064a0dac9228247051a0cd2716cd6d1a4906de09b8e6b040e06da707c0f5215119a6343859526c2458c3348e0f1c570ce42794e0f8d0e16549b086691bc713b427984cd03a9372e7cb8fb704f6375a6e3ccf117f204f45524669902619a401884cb09de07bc8fd81689b8b1494a5b4dc389163aba429c53710a536be00f94e69b57022c8e64da79b5a36ba6d0c5110f1136760d48e3a9aff0f7c00a4d7ba4aa49626b6c3770d0a400a6a5d06d21d103162d18ddd053a352c062906e9abb130489083e11f6a18aa6adc13b09f62044323c71f0eda191a6acc681240131c609b820728dd191e1918647253d1cc639891b098cb4e5474949e5849a092c01a49df93ca277c63284fb18e1348e6d181688d8308dc3604d1f80ae4b848e5824b0031153e07a807888bf153c22f4d1980ae014463c4d11920a0aa2664c4e51ba50d7648b864d01910c961878187064a0dac21d835d051a46ea641d1b526290c9609e8187064a3ec491e4bdf89820f841f88bde98b30f2c2d1829d07de3ef46c689171b4e3fe43284c558d163ffa283cc550a0e140459f4c55934e13e44d549e593be2792628c4e704712ffe27282389657013c71f85848c5f034c06883988b872cb48b185c30c0e1b4c3108b231e7e11743178f388b87458c5978f3d13c2170c3108bfe8b87458c5978b2b0bda05744f090751b962ffc79291950b863cda5ffcf3d1e7e2ffc47083c91b1e523c11a80570b463cf442b8de925712ffe3198f2e97b70d9c9424ba38d961d2c2408f4b04b526d617b89b482eb05ec9c281751ca126ee6bd8e4f174626ec0bc8d6c9747393c6ac8d5c96ef0bdc5c54b39a22a4a72032c06502d9285e63c91e30585117e22f9326886f020c21b8109298907760ee8a1703b5038e35c80e321f92ad61eb8452956742ac13b80829563502c7f34aaf84ba05246c98ea2953319bc9754a899f0612047c546678bfe199a53cc2090b05296614c83be819f0b2406782ca94ab402c9934a5197b63b745ed8e0f1cc116961ef83ef0b663a720ecc64b0b4a076251fc375075e28ba447d457006a093444741d99b26076401a4a2f9b8a3c62516c53722d5285e0f686b891df168c1f784d091731a0480448ab86323f52261c4c300ae4d1a446c057006921ae2d191b8903b0f7c1f78d92836f416c0db480d9a6a04f456747fd830a52023fbcbb1027a296a3f5c62112151f9e0c38c1e8fb3150c61c47bf8c9e29fa3d6c29b11a111262248034892715141b98675032e40d200cc53927fa00621d0d17521150e46118849284ff0e8428085071821075e88787d103ad02b6a8382e317c102a61b8829d04fe02b40548fbd011e36347e2839120ba111430a478b8c423f72385c8831a711c263458fcb12b91ad652c8021175d0f2e22580c90c960f2a2d7c31b0b5d0e36341838c8ac704741bd438d872e417433f85630719187e2d48dee8acb08a42b246198f72140c35a46119d624e822e2c6530caa2a022d7c5b10c3d159e0188ede877f16b41df444d8b5e1132296c375115507a60f48de28573168c15c40bd8a8a02f2263c3650fed006600c87d887971fac3f3436b827a1c2212ac1a504a90d1618b8d7e85cf37342b790a6852f1a147e5426d85f60b0a134c4fd004106c6186830f15f103663109154818703245228452812f54ac1eb40198122025429640158032025c0d880d90b42005406183f10269030e04b85a103620064737801505ce09a473785a127024134310945d0da622e41e4926328e6047406182cb22464cba061c6210622047426485690cde0b2c2958307019e030a134c11d270231e402883cb07e63f4c16183c7014a0c1c89d82690bd509961bc935a836300540d88195174909863fa84c312c23ada0d8cba5012e39bc00a93810b4251741c7905281b736c478f409784c20f9c13083e907b6005400c82e7052e025c1bc81b101b2364c136865901b641d4132823b06a6194c1a2865d02ca1ec443988fb0e660914146870d236232620d8c26107d20f6c00c8097052e0de400a88830b46364c13281b114fd09b632c8019012e0a5c1bc8261002a0fa406c826d06d50b9e1c78014852f09841f38ba501b652c413085a300320c0426790750cc20a5c7fe92e502da0b9a14bc70b0029098606d80970032005432c829706f209848f883f10c0e0dae2dd84c711f5098604b829704c2005432c9381071e0de4303836b1eb6441c164429784c22e920ecc1650c31036e04b853f03b2036a136c40b086a10c41a98f651b8e3f241168f8904cb0994136409d81e602720ecc1d9012f025c00a8297032a221c1f39032812f005414b8195110e00645d2870d1a460474329878b142e332455a8137012d131e0b283530acd0a5e2e280150cb20a5c263811d1b1e220c2d18f230e161842362c13d15250a5e83a86c50b8a047400a90750b4641bc33087b10e661db43858335052e08f41468a548e173c8c2d188830ad213249e1831710e627dc276423d89b61eac11e86e784aa263a362cd110e1a008455a465b93ee13d2308d065205917165d28019002a)) (q (ReplayFast.packedGroup 6 0x36a41af82031d690d7e04c8f8706be3c942bd86ab01d6540c01b91891d523b9a1afc0370d56035406880d31aaa389c5e786a30d960d7c75a918925163b9a1afc03704070cfc09491de806f080c71380991f0e04147bc8037067b18d433e8f8e84070cf46d486ab25e2033406a803701a6080c7928d73067a36a47c480991f0e17040bd8e7f023e13ac27383cd007b22f401e8f8284070cf46d480391f1200dc35580991f0e15ec3ce86a50d5a1abc3b586ab01323e1c07580d10316026c2528e7f08e6080a19ec33d1f06042c7bc803701323e1c06a83c708563324142433d81323e1c23a81091e4a3e2401b86ab1f361d9c3b290cd0eba1abc8d081011c4e0424792818b1cfe03ac068809b067a06940d4850f01e30d7c773403d9ef23d3401e90ff01e10cf607580d10316026c7008556806f02647c38f8b013a00da142c63d1f1902762ba8f88806f3e2c04e8f83050a389c01b8f25022704246d480991f0e11dc35580eb094a1d9435787a0806f021c03080991f0e11dc35580eb022600dc8c24113822602647c384770d5611546d4810b1ef20b3c7ba888d0ece1d9486686af067a52747c2433d81d603c47a68235067a0da43e3809e88ab02647c384770d5603ac3d380390d56437c24241139f1e044c7bc810b021e018422a80991f0e11dc35580eb0c3a1e9c35590cd2ae511566d480391e4a021c04c8f870d5600dc3518484850b02747c18f8b050a3e2c7c283c502063c940f281051ef2018404c8f8708ee1aac07584551eea1c5c3b844559f0a041408080991f0e034c22a803d056e490c2dc9426807b36a4494803d1e9911561e280991f0e11dc35588c8850b02647c384770d5603ac25281031e4a018404c8f8708ee1aac3b38763219a0a146da8036850b04147bc80d505a60b3c7c78f750c1a11941eb8454813b3e2c142809c8f8f06a4773428581323e1c23b86ab111a1d9c3b290df0d5e0a147bc8105021e042c7138f251b5200e4242c79d1f110a1635582d3059e3e3c7ba82851c4e03c47a682352b7a015c3e38da9021224842428f249243035406683c7085600d420485db22f91f1e5f88b64850b3dd417786ab01323e1c08081031b523c944908f8d1476303c142882d02e23d3473f82b70f8d2486ade8f8e813b02647c38f8b08ee02747138101020622346d48f2501323e1c35580eb01961c6a446c6ab01323e1c07584a48e37016c3b3876321be00dc0018072813b02647c38f8b08ee1aac0758087013a3ad402e81eb2025027604c8f871f1611dc35580eb01aa034c066871b1e4a0424ad28da900b600e404e8f85079e22344c98ee71d9636a401c86ab01d60334494892125dd2eee8b786a49243049c2748f89117a05ec73f488d8d5602647c380eb230902766d4803901323e1c355809c8e373e2c0f2808701323e1c23b86ab01d6404c10086ab0132016c6d4842b0b2a2482355c0991f0e3e2420d840d083236a47c18f8d021656f47bc86351f1d155e73f820384063e1224ec10b090718f47bc41138132043631a8f86813302647c7810d1b52044c7c482f9883e10547c695bd1f05044e089810d1b52041c9788e26840706940d48ee702421272089c10d1b52044479280cb82fa3e2204cc1131ef20b4c0868da900b6041c7138039010e044479280eb01963e0c2418f89082a1e7435186a50d561d24357871b03ca07840f18f8b1dce3ad42ab8f4d0132080c49482f88aaf049c06691df067e31446fa4485831639fa065c42702263de4169810d1b52041c7138039010e04447928f8902fa032c2758eb5090a11fc7c2845d201a155c258448583c60f1c07580cd1f3e0edc494811717fe2232065c10d1b5204447928f8902fa044c7bc82d300b6041c713808701d603447c58577090a079485480cb034a06a42878dbb1dcd2d3e7928da902e205dc8518e7e95eb47249934acf8d024caa22dc45b12ed2a8e7d28d0694ab076c14690f892ef1a34889856914a9248e24989049223515c302938091df07c4113480d81560b2a311c24720e90d8e1b183df11de0dea22dc5a1103a4f0a220caf5140a2a8c09b8bf6870329045768137134d04c67218441162e452c09842db88b649bc1bc862302420b6c46883eb25410b6e22d926f06f2188c090809105b60f7c4f242db88b649bc1bc8623024202441c0891105b60fbc1ef80350532203216dc91105b60de422d862324de04844918381032e41a4ada480da22a422a22dc45b101a248c2d1917c92470f7c1f7888313ca1eb401a480d87be0de42a280af03b6116c44185a3101a1cc6097906688b74fdc1c0854506f254cca05873120060f7c22d8923111e19ec9fe4923870216e47194731a8220444398480d870227947194731a8220f9425c455ba8ea1c7483190d5247a40fc922436b9776156c1b58cb112ee349462c8d488ab70dac6588bbb1bba35221b5cbbb0ab60dac6708c2902fe34922adc36b19c21cc46398c29159e156c6a2820911e60e7c0c3873f1a821c7c8748133249620322adcacf0e6231cc6148e45299e06140c38d410ab622247168d348e631cc46a4417f82fe04cc874871d0e3e435439f8923236105fe2a280af06f249bc0ed820102fd1cc6727839518520dac6708e3f051a1cc45a74e4f959e30a47278e45106e3502727cbbb06aa25dc692844711dd3916614873520b2) (q (ReplayFast.packedGroup 6 0x2f3c03c8e27147603ae8778d9a81cf180c4c44047821a011c7c1803d00a63e240bd8da9082a043c073903702a63e1c23a817d01f23c9407587550d5a2f3ca9f8e2681d7011c7c18055007a014ca4e83f71f0a002493180731c4e1a9407586af1dce026c8c481a520463ad20bec475082a3e6c3b390cd21be0fdc004879c82a7014c235845d1c4e032c7c2410f808e3e0c20a803d00a600dca3983c91f0a032ca4e8e270ea20d0491781c10df23c940d28ee7292e07847c591a909663e1a086c047024a047c4bd93fe81cf1aa402984151d8a2f3c7c3846b1c4d011e01e81531dce011ca9c8123023e3ad407385a11fb5039e1e3805324ce1024a1d8f8508e23e2c8c485110d9a1d7421f4047807a01541e383f30a8a54cc01e8055078e0fcc16d80e7246a00dc023805322fa16cc2d18d9b1359039e01e8055078e0fcc01b803511f601fc16d817d085a56f47c7822b021a10b47c480370606039c08791e8821b3d347bc89290082389c235810c82fb3e241e380370b723e340418da9083e05f451d8b25165213e43358b2e82fb0c0c07382e10f19054e7c4803d024254e401e8055078e0fcc2a281c105b654b4087d34f1f3103ae09081b92a7100f6029817d1f0e3e241f3810f141200f47c183c709be05f47c382a11b523e241f380eb1d6a043c02980370af615d47928f8b03e650ec0a98ee7231240dc3548bcf1c4e072c110415380aa02440dc81211b16054a150c3e702f700dc023410f806e106c0238da881d73e240be8f87006e03ac20c841b02f63e32075cf8902fa3e1c01e8f8307ce014c2758f8b0aea282201ec3e71f1205f47c38053006e0fd420684c1059e047c150857b0aea3c947c5807d03e6043c6d48e27044200e406581a501d63e148e7803c859f130482842a580a63b142f090371e4a46241a18ee685433e240be8f87081a0f9c0298a08850b462475a41cd806e07320bec3eb006e05f40e6c487096d05f60be84331b52102c1f58037129e3e0c7c484d31f0a07347c5848b096d07361e2805307f2032c79283411c4d05f61f584b082f740646d440f1a3123b9a065c415013f0f1423d88c9179d014e01b80531e4a027c7c3817d1b523e242e0817b03de39fc8ac80cb01e2089c83d8d0709820a847f340f180a63c9404f8f8702fa36a42e08f8902f639fc08f8df1039a1622065c0531e4a05f46d485c11f1205ec73f9159023e07bc04f8f87006e0a1425480cb012206e41c5819a819703c47bc80531e4a05f46d485c103de027c7c38285095200dc6b88f75059e162c7c585730196389c076805b1dce4de40f48f8507920f52142c0531e4a05f46d48f8902f639fc01b85c103de089c1c291588407446c792417d813e05ce8078f868197014c79290ab0195031e1de8696813f031c855809e819736a40658e7f0b82043e026910c813f36a406380531e4a00dc04f810f1cfd027e1a081cb212611b404f83bc82b700dcacf41138c623e3a063c0c701e3014c8e78f248197043c6d440c79c4e00dc7bc959f1b5200e406381a51f12106c07580cb050903ae1e483c71f0a21147c140cb80a63c9406380372b3e36a47c4817b1cfe17040e6811f083606947138039019610a47c188451f0a2d2c01ec0950079032e2dc892905962b52063c0372b3e36a47c485c102f6410473f409f83de170204ec47908ee3e3c6de8f8a80a700dc0658da900a63ad40b591191cfd014e0298e7f02f23e2204cc0370105014e0658da900f600de06680d1013a3c9404f8e27020236a407881a5006e05dc5a78e7f009a2aba01bc09f1c4e04046d4805b020a3de40638f8b013a3c940f280991f0e15e40298477006e1aac07580d102b63dd408982b71252153c35186a90df22f6c1088ee705ea264a0adc05b03ca15e423b8c150ee21be486f821105ee153a089c03701a609041b282a481e3027c0ad8e26813f031c7c5809d1e4a02647c3857908ee1aac07584a50eca1abc04f81131cfe0274792805301a206940d480f0822702647c380c71f160274792857908ee1aac075803f035a4fac04d410f82f63e2204ec109021e027408981718b7228ea089c0d101a603546aa8e27021236a4355952316c9027606880d301aa355471381091b5200e408786ab01d624a45dd8b6480a7031c01b864f0a1e02740898ee70a5619cc29b81711c4e06a40d58f251cfe0424087817300a624a41658ad682e700dc287809d02263b9c0b88e27035639fc09180c71112467a0b8c0c7006e143c08988891dce02740d281031e4a069c73f81232a79044e04e81a5131600da04ec0991f0e031c7c5809d02e23c940ad8e27018e044c7c5417181323e1c0638f8b08ee00dc07580d10af207940b88eb50a9a1cec37d820f02e63e220adc03701a2056c0b8c129067e05a20adc0991f0e031c7c581031e4a15e40828f7902021aac07580d51d6a05c42ef86f70de6437c5d182031f0618d48f485d51f1d031e04c8f8702fa031c23c847508e63e3c7c18f852b7a13ac7c68f891d6a0cf46d485c102b50cf604c849d1f0d056e7c680991f0e035406980cd02b63c946b9848282b736a404c8f870af6080c35186a90d961be40ad91891d7e045c2f18ee6840736a43558bcf0a9e389c0828a3a82fb3e2401b833d1b52080c0be85c102f63c9419f91591cfd0cf604c8f8702160cf47bc4203806e) (ReplayFast.packedGroup 6 0x45c22e810e822f499c1e480370b224de4444894f07e63e1c02b94c3002a337a078c40b006e3e2420d8f87201a11742929379096503ae35286af000239fc0d5929880fb1b2475a400f800239fc0d38f89001e36a403cc3c9009610cc42a400f800239fc0f085d91f0e003ca4b8f8b09d640347c1850f082a175a007c1e1000239fc08d8eb5143e1b8c007818c80bb04649d24039890e15cc04a803700723c9458b82e500ea523c70e4039810e120403080011cfe014c01b81e501de06b4854820f059a1bdc6fb86cf03ea1a4475a4013800239fc2b981ab000239fc08d84810f12003e287900c8013215c01b863d0c623de42078f8e8003003c7c380091f063e248078da9082a003c7c3900f1b52004c5158e2700aa014c5e786a30d521b2c3bd800109a6054408f812101e23ad2000cf89000215cc029850a801f00247c18f890026014c01b840d00ba1d9c86f80391f0a01e47138bcf001d01e6232833a80bb00247c18f89081a11d4000857300f201746d44079806e446202ec0f9094900e67c4840d2a690026004805d1b51002601c801300123e1ca9c83eb084e122401b84b48013002471380531f12106c97840099f12004c0298037067628ac2328f871f0a11cc02e8da901f2106c03c87670eca437c3ae800900e5017602a80372b0500e600980010ae6014c01b8117023e048475a8ee700ba02240f380391c4e0cec5158f87008e437436a876b00f2020c6d44079802628ac7c3803706763e24000857301f2106c03d404788ca3e142398053081610ac2148da91f1a03e403d87670ec6437c3a48079059a03ac9fc4039823e3ad40908ee7078e014c01c840b0856200c6d44039823e3ad40908ee703ce049409181171f1200042b9805321ba1b3c81b86f70d5222ec792807d1b522f3c20d841f1f0e3e342448dd2802700e471381cb1e4a070477381e1034a000401b801308d605ec023809da01e36a2023cf830ae6014c07a820f0dee1be486f80471e9a53b4035c4151f11011e8bb846b2a960adc5958f791eea2a2460a40138072389c0e58f2503823b9c0f08089034a00042b980531f0e03f410786f70df6437c3b580471f06018423a90a9002636a4640854f29da01ec1798f4d06123de2009cf87008e3e0c23a80391c4e072c79280010ae6014c0d280fd006e3e242068012808f00dc023956b1b51011e01c8e2703963c940e08ee703c200042b98053034a3e1c07e820f0df61dac37b90df00d6011c2a794ed1e9a01ec184817080f71194150404780f63e1a01cc1a5008e36a404e8f2500723e1c03d82208073054c77381c3013a3c940238da900023e240d2803882f7109c95d4039807203b404d85850d663e2c37c949682a7027479280471b5200e40768001034a15cc02991bd117502760238da900720694000805303723b9c9bc809d0f6a043e7c3807b1b510276076805b0ae6014c2c5900d1f163e247c280cb03d214447c182cd0ff61224109407b88363e22023c203201e3e1c0008047006e3e240d2857300a602747c1840d08ea004e009807b1d69004e0f185df00261bca04ec0552b05011e0798172807b1644276400fa23236a2002c2cd01d1000600080470816014c21984271b523e0c0028eb5001e3e1404f949d1c4e1d445159037038203c2007cda91f063e240a981cc800b00f40874001807a01540be8eb51f0e00147c580470816014c0078f83000210d46d482a51d8a143c81b91891dce149426c8f8480033ad47c4800f008e3e1c000857b08723c92007cf8700023e242bd8f25093e05ea000cf87008e00f4007810f1d6a000423a84731f063e1421480951f1a0274241417d823e053a000c00f00aa00f40bd8f830002079c77381b91e3905ee0028f8b03e63e1c0238053006e10a421584951f1a36a442b80f901d20b34a3d8ee70372482c1bf8f0c80033e247c380470816014c00080130d4605ec4a68da882f7446c007cf891f0e011c2058053006e3c9407e817b085610d403d8f831f1a3ad423a800f03c60b3400986f3271618f41cd896d1ef1004e3a586cb07ee004c86e417b9f0e3c9402a8f89008e102c6d4817d050a05ec71342a1a31e3e12142c0fd006e0cec2328f8508e612943b3876521be1d743ce8009801210f20becda91f0e3c947c480470816014c0d282211c4e070477381e123521bdc367817d0509088607e8053007247420bec1a51b5200147c58f891f0e014c0e08ee703c246a437c84eb1d8a3e0a002c03d000a3ad4087c11f281904362ba840b00a60794a4b8ec70dee1be43bc8ec50a1a3e0c2fc82ce800b04340d28f8708ee3e242ba80470816014c0f5817d1b52043c36582a121ba3c9400283d282fb05542a4817d008d04367c384771f1215d42a48055008e00f40868f2520463ad4150810f02fa36a2087c40b00a6043c1108f83059f10a47c642a183d6014c365878723121534773850f0685088607c85750d461ddc03c85f90a19043e07c81eb00022e8c6c0410d9f0e11dc7c485750a920154023840b007a014c07e81e5021e3ad402e87ff1e3a13cc7738429085604348c4417d885613ca0bdc03d00a63c743e38990821f3e1c07e84771f1215d4023840b006e01ec6d484a503ca03f402987670ed21c6c86f86f9179e01e4a768dc91c4e0bc47a690cb1ef104366d480530d9e40dc86786a9059a)))) (q (q (ReplayFast.packedGroup 6 0x77c1948f8b1dce45247a68043087a1d7c00b822b045e3dd493b8d8506d249d41d783a7076615b40cf928d0595011e0078f85078a11eca9d874c80233ad47c1800f1f0a000473f80531b5200ec02380112939011e6d4806b1f05004e002901f1e4900463a88755206e1ab405c8690800b00140258e27008e004402d8a9c802300440028f870af203f40078f8508fa079404680011cfe014c03b90cf0d7642a438981a5034e3b9c04e80051f0e03f40078f85002211f40f2808d000239fc02983c700264d9c75a4013800a012c7138051011e049c90a803506aa0da4115801280ef00140258e2700a2011c04780110a9200dc16680771d6a01ec04e807d1f1e0b4c03c8f78813b00147c38f8301e2003c7c283c5219a001466e8f8680fb0f1c8ca95bd092e176c07484e90ca2059c0b193771b1a08dc18f407b800a012c7138051011e00447c3857901fa07942a4800f000239fc02980370dee083c10881a5034e0bd40588a611dce3de415982bd024e3fac06d933f0a5101de166800500223e1c2bc80fd03ca014c01b80771ef201ec36786f7214101ee00086c91cfd01e616680050096389c028803705ae3dd496582b308da0e941824077800239fc08c8011000a3e1c2bc80fd03ca014c17a82110dee1b3c12d404780f63e0c20580050096389c0088f870af207940078f85011a000473f803708563e246d4805b00f2011c03b407b8816003c7c283c5002200147c3857901fa11f42528767219a337203bc1a5245d001600881e5000239fc0298077000a3ad436486cf206e1bdc354807b059a02ec106839b201e36a403e882c80f700440028eb5000239fc08c807b0816003c7c2847d03ca023402990a5076e03d47bc95371b51001603b900f1b520274773809103ea3e2407a805b001e3e14008847d03ca023402980370aee047c0028e0e81d7107c7c4409d9b5203d40008e7f00b601dc0078f85002211f40f2808d00a614444f38b050dca1b7c8a386f3059a08341cd807d85e247ac7bc407b9f1201dc00881e5000239fc2bb809d00f300ec3ce90e11d7d01de0008e7f034a06b4038ca2b1c4d00460078f85000239fc7c58f89002211ec239847f1f063e1c7c7807100ee36a401d879d0d461b2c275807c80ef003c7c2801108e605ca038cf8905f2027202ec40b0131004602e809d1f1607fc01b805d091635c47ba8f89001e3e1404680011cfe014c07a8011082a0be47c18f8f09d60b5c6dc8eb4802303d40008e7f00763e2c02e8f890f3a1a9435780112446389a008c6a50d8e1a8c38890df01ea000473f803b00b607fc01b848b1ae23dd4029808f1456354c6e18d3f034a3e3c1668f79052236ac1499279002207840a0405d9f123e2c0008e7f006e3e1c02580fd0af6389c0478d531f1e01746d4803b08361e7435186ad0c6a0144388876b1ef201ec96583091eea182c7a6405d9f0e00dc7c5804b1c4e023c6a98f8f0c623e3421a804b008a389a025c0011cfe06b404d403f90ae00dc31e86311ef212647c7402d9f1a3e1c1768112801f003c0168e2680270a3c7ba400f800239fc0098f25035a00fc04d8f8b001e1544773400f80263c940008e7f035a026c08d81e1001e1bd480686e110a1004e7c4805300ba36a40258f83082a2f3c00980eb1dcd004e02e843b00263e2c292900d087601740098f8b0a4a012c0f9809b034a3fe4a4a84f0809710ec02e80131f1607cc01b84911b520254000804b1dce1494038809b034a3fe40ce819f025a0dfc0984071812a3dec605404b800239fc0d5804b0219017602e80372ad5017600080791f063e240008e7f00a63e1c04d81a503563b9c0388eb50f863e2c2ba847503d60172038c1ed292a40bc814812729fe25ca01fc0011cfe00fc7c4805301de07940d68577237d004e6d480ed1f0a3e240098f870aea36a420d847700a6000473f803b007348140394013806e121c009845d096d004e22e8f89000239fc6d4803b00a6004c03886a30d962c7c75a8da9012a000473f803b00a600dc11f83b11f1a109c7c1807722ba3e3a009c037047e0ec451d8d9b084e0c247c18e270072004c773411f800239fc01d8053090e12247c292af1f05043ea8c807281373e1c0008e7f007e014c7c4810f023e026c3da8da8813700dcab58f871f0611d47c4810f023e03cc0008e7f007e00dc04d86b10d6e43343b584a51f3615d47928f8b07fa08c404c84351f1a18f42df82e11ef1047e206804b1f05043e7c48f87000239fc01f8053006e4a6c6d4810f0816020a087c053000239fc01f8f871f123e1494d8da9006e2114ab58f82821b000473f803f00a61ed2016c0370002047c7c3810f1f12119491781a5005a074429c94e31e4a01b412b8f8b021a168ca478da92216133a016c0370002014423283c9023e3e1c7c48095245e4b840918f8b0aea11dc092806d0b22095c2d189a1210600b2092cf8b000239fc029850f0ad64ff44ad88fb1a463ad2091c465079237146bb94de823f043c2328487201a38742188d8f096e2cac68f410f88ca48bc899926281e310347c4404b881600dc025808301e1012e20583c9006e047c2c8851f00960ec47c3404b8936102c000810f12b2012c1f9411f881600dc22e8083021d045e04380011cfe014c01b811903d6429434882cd0d9a2c5c357818b1e4903c66d480f10816) (ReplayFast.packedGroup 6 0x1ec43b680db1ada08f44e7406b80d60bbc4ea80db139a35b44c0899b136240f451683750a7a27444e980f5138e2a6c0c380f70cd60e1454c8605138a0ba41c48f73139609642508eec80d7273c03580c701b601ac4e680f9145a26c207cc0db139a35b44c0806b01ea271c4e88187153627544cd89b1207a14f44e980f70cd60e1430289c505d2272c12c8ef309423b943808eec81ef266c4ea80db068e271417482591ddd03d61c180da818f036c4e68d6d1302186c99383850e1a15241c189c510d6271c28a89d080d727544ec90390f6e1a6c4e689d90196272c4ea80c701b61c342d180f513a6128431f861b070a184c7f8806a81eb036c4e6853d01e740f44d840db81e627644e680cb1396036c9aa87bb0e8e2724875899a81e74f5c4e489cd139626c445c899b13020bdc1f580f30f7a274c1da8d9880130d241748259001101ae4cd806b138903ce08e89b081e314f492940efa8964542076c5a3018a0fbc125829d1f7a37a2075c3db1bd1036e1f5861081970f944e640c78bee0f944e540bb85c6424416140b9a2c6157c05890e3025600c440984ec816313cca5a85d51b6d027e5148d2b09fe33fa04ece671049026e02b85ba81333c246ce8f3c80fb14f4403407b830e156a03cc21d042a0e1c29880e880ef04e409b8bc680e71e0439a904480a31a14310838700a2037a038c6590d3a0052035c34f00b501a61f2801480c3168c064824b049a0664228803480bb0b6c4918f21004a0c54221404d809a04840e0814880b709640004051aa0e2464485403f8a8a0de40578a5511a100f66d9803c806f304401b803f193e01446678681143a2eac59f82f7054e2aec8048d0c807f0e3c01f4051870a00fe01f8c1080970ac4559403f9a5e00dc01f868924d6343401b803f167e317c0258eab20422874679806f118a0fbc55d814d010204dc6b0404b806e00fc023c6891ba900fe62f8b3f199e0bdc608803723560c34123839d29861d046968eab0e5a1a5201cc24d15e500de698803718be19545d58c110072327c68682db157600fc3cf93830cba091c3d8873300d2333c1ba903d0a6e34a40c39245051a0b242338e40807f0f9492d4039982200dc62f8d31175600e4123879f167e27842f982291a5900e65d580c51a5d00de6978c111a6205741c78c9f006e188469686531a1a19743d8871f0db2439a01bc38f193e304468688e10876523c14685a31756251416d886b0f8a0fbc55d8d291b26061c3289245097a3992016cb2909f62c9200bc53d0029004e1f280151b1e4d84693400fa6c2003c1f280150026024c0478eb31131004e0099361069e0e141a940138026003c1f485bb26ee08cc0ec826e8027003c1f2801526c2567c0858f591675003e0098049204a033447d8ded01aa0344069914505d642749b0842b07ca0f9c1ed8873046e08d4a06802d21564f0c799862d1cba0e14571834f001e005a016c3e70026012481280cd07b650344398235046e0f9421588fb1bda035406880d3228a42ac175909d26c20d4c9e18f330c5a39740078ae3002f0dac200823b1d15004e21585b721050046014802f150d003e0ad94a71d5900165658d928003014c0ad8da90012102c0008e7f007600442138f8701f201cc356876b001e3e1423984291f1a3e240028f25094a15d47c581f3007d00260ad8da900263e1c07c800f1f0a004400495bd1f1e11fc1e380011cfe00ec0298f89083601cc356876b094a15d47c5943b24422832009c011006e122425a8037002200b47138489001e3e1400495bd1f1e11fc0028f25000239fc23480131d6a13ac2748f8b0a5212e42b98589002e3b9c0de8fea802f046c0d58da0802700dc008802d1c4e12240078f85001256f47c7847f002e004c7c5401782b636a407680011cfe00ec02981eb022e1a448ed8ee68013056c6d48011006e3e340048f872022005c75a802d1c4e03ac0008e7f02323e3442b815b1b52003c0298037179e1a8c36590dd03d63e2c6a98d3f14764884596402d88d64aea00bc01120223e340ad8da901d600442448f8d10ae056c0028f25006e45746b185e5147616a459640099f1a00440028f25002e3ad40f78008802f014c0ad8da91f1a10740008e7f007603e403986a30d96126c00880051e4a00dc348918903d63b9c7c58495005a2c5a008c011201e3e0c6d4806b000239fc0088017001e3e147c180051e4a014c04f949d1c4e1d54356943301ee0ee47bc40118022102c04c8c808023005c0028f25034a026c7138f870022011c07c8038808f003c7c28f83293a1d543568017000a3c940d2809b1c4e00440008e7f00a650cc01cd08d1b51005e0088f83000a3c940078f85000239fc02980391f0e005c8148da9190200ec07c810e802f00e47c380051e4a00440f78f83001e3e1401b8573002e011c71380f300ba5452023c94308da031a00bc0391f0e003c7c28f8308f636a46408016807300440028f250072162c2c78f8b008e003c7c280011cfe014c71a8959241a3b9c28886e6808f00147928037002207bc1c2821e807300147928011001e3e147c18053205236a47c480cb00e1005e0008e7f00a600ec07c80388023003c7c28f83078a11ec008953b0d9900460078f851f063ad4023949d08160f1423d8011000239fc08c8061000a3c940468053006e1a44a8e825b2312)) (q (ReplayFast.packedGroup 6 0x964108871d0e4a083c3b986451e422e5c27d929e8423002409d868921d22dec9958b90841f0c3432b87290f1e1a4c19785cb097a0554828420d8d121c1c33242038d1216f483d83770372086408b85bd27ae400c6ae84b1076a4e6c7cb8259178906e683d82e882c30d4c0b081b882eb360c78784111e1505be7ef87ee80cf43a40294027804e3ca46df4027804e019a031c0a102ea080c0b78062814302846af828104f639da101c1751e5107d6260862a83df308cacc41ed9bae4c3c74a41eba1ce014a0f4c1932656156433c861281233f3404883391d9d02467e68329066e024478b90990d9a1c4c0498fa90e7a3e720f3c9f303b24d840ec86810bfe168c30289eb0b720fbc1ef814303ce1a344f741e78fca143c4d9811d2106419401a41e58286369a0f1c64303bf057432e40e78caa039a0ecc9eb13ea01ac0ec8985136604743de8053240e0fac4f641d985b626ca073d0590f66486c311865c801301ac0048a0f141a1fa450189b701da27a416d8989141a0fac502920700f628244a48a0680130024073907b13b5039e004806b141a26dc8b58375070627a4073824714061ef46b68a2d0a8228244c48a07064a2812073c009019e27f450589b722d60dd419482e904b2000407383a90595039e2368a028013039c4fe8a0b0652002406740e7936e276c0358681071e27a40ec8a030cea1ef416d8537238e039c4c48a071b2a28120ecca0d071e27a4340806b0fd20de44c48a0307d60d8c502807b140d073628284ff006d07061c08139027628d20acc159037324a406741ad8a7e401a067c0cf134a26640d3c11d0f79033e0d389a7019e26ac9eb802d09ee4d842ff81ad12fa26944d68977135201ac9af819d00f626741c7899e835b269416d8998819f033c0d3c3eb1349044e12380da819f26944d78507134e26ac035920712fa35b416d83530602044c7d6405f819e017a0cec3591c99059e0b38e248233220c08c405d89260172008c01d002106362d68ea4831707dc5ed417d87ce13120bdc435100905ce342852c82e3380c5f0411f825e511a016c9a302e22ca40a08ae902c600b408f8b250a861304271907b02662c64939830f071e2c2a08fc02d15d205c45948163027605cc59385390ad2047a0b9cae902824f043ba907b0e8e41dc58c411f95d2058c71e9249023e2c2a016c02d02c605cc59285430982138c8c584ee82e72ba457e830d02e22ca409d84fb24e62c6457481630282251c0bd402d95d22bf41868171165205cc592802d027649cc58c856902f70e0c2cc41738282058c2a184c109c618ac1e389fd2875058e51e814102e62ba48b189fd02c505ce0b88b1913462c8c59483eb164a356c5744171828202e6a55855f22aa02e43344167a956455405c8f4e82c72cb4591838307d6214c5858b2500f62c9a0adc3c91bd1054e4ac866f0cc905060a08b2282a308a4884950682832cbc0a08ae915aa0dd416d8a3d18aa2ca49038e53164905060a08b290f7a047456a41418ae62ca458c89a30416050411183530b85050616d8ad48263340c67b9207155504ae5ce82db19dd049e2d18883019237746f98c59033104961348036822f2bc409281271842045c5e5870d04b240841a78000824f1c34612811717962d845788e1b0f621ccc11485a300a62fcc46d4117870a045a092c1170e1a2d841ba8c072a1200dc4628a6b145a30648b58385179627f41c183e515e23084810805315362fec2f88259030e2fcc77880730ede16e42d189f708d220146d687aa822f301c3868bed022e30845b08af105ee0b6c53595070da6384411489fd051a10ec60c8053184a061c35083eb179600dc830812a822f04c40a08c07024a0fac6128b6105b62fec45a80371dd240e43d8876d0e1a168c1f78123022e3062092cb61180e0b6c535814100a604c45f68af105ee04945e5812718320fac01b806b076a51da0a0cc0716c222d416d8c590e1904c61f28c06824b04945f6405187060142095c8b50b42057432c8661282a04ac00a89e507b61a645fd412b87ca1b42093c8b508b5049656480528247111c268411f830a553208dd52b02bd046603080c4822f13f43d54113936a2662087c2a3077d042e1ef888e80a718e440c80371916014c6578e570bee2f740108113151d014e5c189fd021631fc5ee8cab162627c41c2805282172c4c08b810b19160bdc4f8806f05161c3c3a18a13021e2a3a08bcc8b0bf62c4a085c10b02272e0c087c2db192d0436340935a82172f7440c80371916042c27f89f082172a3c123810b195e043464594c3195617d4589410d903200dc547813d1916043408789f11626518c0378d6a821f091c547810b195e206401b813d021a2c4c5c18c971d16198c08e86750a6e329441887750e8e1c9ca418c37068e27c463f8d891e91043640c8cad0b4625d2085c819006e395c83a802117b903f652480da80a730dc12c85bd01fa0d3c656902100a503f6a0193d71916206401b813b09fe499207cc9f71b4d03de1a98e7881eb365c6fc40f3a0ba255a06dc3eb0029032e24a8c6e818f25fc47b899880d7036c4e6806b0a8203ca035c0cb00d627343ed8d39076901ae03589fd139a01ac1f289cb01b61a144ec93550f721e544d8903d0a7a274c25085fd0af901ae06d89cd00d614dc079406b93aa273403589d92072) (q (ReplayFast.packedGroup 6 0x23c419801513c2221c1f3824d01020d3c1c18a9b1ec20e241c38a3f09620f0c17e82fb05ce3e042b884970c0e3f447e08fc7082e3884784408f800a0154047802480ab059c02a408f8a8640f202ac88707ce04740dd8685238e12c4002811d03761a148e383e703e20374047801d288e221c02a834f19be3c147448ad104ae28c20f8c3830375023e002834f023a06ec34291c7110e0f9c26083831ec2037454d81f119be12c41e195251e0a08cc0478e3683e304740f8874f145d095e09b823e837706ec443820f044600141a883e707da08ca11fc7e717c506ee443800507ce083c111835103763424040935716a108ce2588cdf1e71089e88882ca83eb00ac014821883970c9c38641bb804a28c20d4c033029316c414d823c81ef0e3c7b04005800a04742609315260216dc984817c81af1a0433a409181ee0522047c1a915a1001618c8005011e0ffa002c0d7000a0c6418a8195098202442b088f90d7a3b240a44091800a0c6418b8315032a04741ff83e718f2215c3fa85b901222b2c83d9337124e2594405897112062304638884081af0c5c18a819501ad001618b8315032a001406bc11d1a3100164438385000a48041114005823a130406b868b0b1a13b41e3800481af04740dd8d9321ae0f0406b41bb8cde40f418a8195023a088c0dd81cb03e207d20ddc66f04460c540ca811d09820f741e3823303e206ec0fac2270d72034c0fa40d7a3e2035a04ac095089108f6796861284674e9c9fd936284630c6418a818927f6422a117c04504ee01fa110c321022d086601a91f10291083608e84c128a2245c14e8121009a22f475941659b4a39b207bc20d02ca52b4214838502ca00bc26686bf06324d8407b420f940214ba106c165063205341f5897b1ec5080e40e8d4c8337511ca54819a83eb1c0c16341e587ca24ec00941d5a886047450b41d19e662e920d8cbaf250227020cec5e9022d0636337867105a105e61f483db1b26100c30085a1031a217a009c3e907b6364c9eb83e50026368c53f81791e6608d414d8015174d05e600983e907b6364c53f93d707ca05e412580151a4d05e61f28ba4802716dc2d9801282cf349c16d8bbc81f30a5c6e6406583a22a62031c5050361011e02380cf0d1241ec332806300ca03e40bc934b03821814016819d14822c0472687250f2a059c01b81cd03631284769419d8d121994302802d0bfe033c07c907b02f24d2c0e084ff03aa06c429e853709fe07940ce8dcf07062be20f2cb03168a393425087250f2a3b4a0d8c0cf005a13fc83d920f03623d7a0eaca37033a25dc5214179829a07d41f183ed02f2080a07cc1d50ae61a2433280cf20f618142ff802d0962141425081e5028603e2101c21903e90796067814d03823a520eac6890cca18140b38b3483733dac7a74065808e019446281e5166901969be86890cca011c83d8065118a17fc6ae8b3080cb011c03188c520f62bfc06783770d124d6c9ed8b3280c7011c5758047118a1a2433286050d12199483d806303ea17fc10c4063805a08343448665019e018c0328aed038213fc6b48e9518ca56f474d8aeb25d21a242508635022e3a141dd8e7480cb4d2c5754063945600b451a86890cca033c83d806300ca03e457684ff0946407c6f140f9898221dc07c84f080c717fc8084047808e018a0bcc5d129c902de2d48d6f26963d742a088011b5e45f46c6831e810752ec7f8861280cb38d43e184f280c71a2493580650d12199410785b900c501dea90807714f604ec52e4063810602dc08e8063020a2984936406380c61a2433292e921c603e626681290405018e099821b080241ec04190ab0372018c035951f04b211044bd8a2b01f243ca05bc083026655049a580b681074ba41d48082818f503c841803481072af411092e921c641ec34492e90cca020c063836f1c6a024c017801d006204a496d85a31bd1031e109823121c5020e0dc81330d121994974907b044238d41178213046207540b4817901a2020c0634231899a080a0bcc1d502d20344041817905b1084e32781292a56084c43b422f86de218c1b64221aa82086e26084f10c7613ba107d07b05d20194107821a843f298433a421ba5d20ea483d81f528c6028434485b90cc9086612e814d081250ec2608f52842750840b442118a7a40ea107c689028507d60fa814c840716cc32841ed839a340427d8cf480cb011c032417982da05e405041d782523f6a031c06302d9019603288c5040634749be907b1aba080c46284b103ae285468784fb027633ac03784a103d9080e9be816683af1a241bb804720063022032d37d0406075c03241e586ee47fa0ebd2e9075216f416d907b1aba24441bb90d703ca075c2d18ddd0ca254ac18f8f7f025252b20f2c4cb099a2794406803483af16f43448665200e41ec6ae82db122209bc1bb804b2992075c0f284ef03f6428c0b481290ca216d4165816d014207440bc82d883cb0ddc86b85bd05b641ec6ae89110ade0e0ca2193f11b99075e25881d704b227720ebc0090b7a0792032c68906ee019480189b880cb083c2de806520f61a246ae837720062e7a032c06f20f64ba434486651aba0ddc27f813b2006084429f821b0f4a1ea42ae84371f56075c25a810728aa0ba4032421189621bf40f6420fa0f616f434486651aba17b40048b9316d6) (ReplayFast.packedGroup 6 0xfd42ea87c90cae0964196869f0b99039600380e51036051c079882b02761f32079c00701ca040440d40e581e6039417f811702034c5c0a340e581e6022404382ff022e039401b40f381e6022404592410dd243541ad40f3800e023c0448087104e228c6ed87370dde49640da9317121903966bd8dda81af046447640b7848e3e52018c89712f200c405b86e921aa051448083cb127902de018808f1236001c41f924105fe25ba018c007107e023c48d8089010e258c018924112de06d409980b711f2254205bc007107e022404381d70063022404686e920c648f40188896815714eca688d57145640342cb859b154d00c600e8950800f001c45f8007112e001c4bc8007006237744804031800e023c48d817f1279001e04781dd000e00c41aa80b681530224046923d1f62434203ac13b006d001e01880850112022c0559393000e02a4993919101ae3bf4057862f00ea3b5453780890116118477d8579111502be1cb80ae81af183484b40af810a03a41948089011629bc77b8d550202041419c83370f4502a60558031000e02a453793930ad24cc2054d3930112021c71190970c1e18340ff94db1ae22a440538e051c2613942f58e291c15001e0558031000e425c30693270576536a003c0ab01ae4e4c01880070a4a07e4291928501520e82003d3930d02021c0459327232207dc1cc87d31c5e1f441988dff0ca218241d0935b038606f40038e1902d61f52055c681006202ac0578031011202340458ef9212e0b94761808d0112022c77c803120a608d477082431c463bac3409097015619f4789928d0fe23b6c78082751e2215dc43040d78d0202be0e381c90ce902ae043808d011638c4553905303ee00bc0cd4031811a021c04580ab015e035c07280311c622a9c9939191288e062c017812f2b860ab2018d39301ca035c05780ab01e604341bc8a6f02ea048444e9115006104861098a6e8063422c018812121fa49bc229417585c20b1a086c0e5264d03ce07280d7015e3a7c99340e5815e02ac07980e503f207cc0fe8aa71cb237aa079c0af01ae02ac0448087117203cc9e694b700620f5c08d818906623822079c08d010e022c7188aa721164a14291802f0ca2168ca2140d7959e02bc05580d727264e5c55a829d06ce29ba06bc0ab010e035c0038aa706f2023404386810cea06fc70f87ed011a021c72340d781e602ac55381c506f2035a079c0af01e612446ee820c81e7377422b40af86f20432055c3790d024d6c05581f1014a02bc1bc8089011a356448880f313fa168c78d821b056e363c302817b0962498c4fb8d8302ea3c3c775822d1dc1086e48880f30b4602148dd823d0c260f5c9c98627202a54aa079c089011a022c9cb94431df102ae0f880a5015602bc0428939122e0c741c980f2843323a46ed88a283e31a040f84213834616449d184f5156a03943e9420d93ae11620f8c1c9200d07760428f44811f011c04741398112021c92c81b5027201aa047c08f112d052691e877d24b1023e0a4808f0d160dd47aa89510a6620fc044808d010e258c91e87850de2075e92c88be82933c84047c047011e20220a2cddb117d023e0a2808f008e258c45f8193029225420c9c13b09f620e20a4c08f028a011c4b188bf010e385441f81b718e2239c1be8900828f24dc6ed41458112021c02388bf070624046ed87370dde09e441f925912a214d481e8896816f21f45678870811f011c4b740678a6e40f2026c067022d00761f38005023a221c047805f023600742a18e15016e052471a804d03ba02bc15985a32a0e3cac11e404d8292047400e88870a86023c70a9365000a017c08d84c1028e05140268219117a0a6c7594149823a00744438543011e38549b2800500be046c26087d92972064c0a28219117a1eb40a441938a86221c0eb40b7823a00744438543011e38549b2800500be046c05b81930fb252e40d48035028a075e6fe93a7297d064e08e801d110e150c0478e1526ca001402f811b0b464c54096831f13ca0a6c16140b785b6007604781d71eba0074002805f023604740c990d70c42268401a812d297207c491080b70b2107c6a8386212009075e02f808f000a0f9c0eb4193800a017c04783e70326075e10d85a304264c520c9c2ef003a028c002808f00be046c06e888707ce047431095071cb63d742d489a1051a0abc159803503ae04b48be815f86a2088c11793730dfe079c4c386a113050076047800500be007c00e831f212902a62d186508147023c08e888301f20bf405480a300ae0b2a054c005011e017c08d811d0d0a54048e38f33011e04744418685238e54040d4829708a600d447084c10cfa570c09494be80bf0e0c047829d0452221c1f38005023a130402f8541238e1a340548fbd0472015c7df92f31b3e19ec12b8ecc80bf023c119920100be245c3268c2c80bf023c119904900be19340f880c280bf08cc0c9808f023a221c2a19365240213040af87cb041a02ac02b805e84af3fac48b831d072605a2119c4c1011e41bc11c82330a6a52e46c38f268467023c14e8ffc83e30f2406441bb853a3f2c7f683930cfa36ec01e835c81bb458c02380050691023e0028055008e216202ac3e7000a047402a80250d0a471c04781bb070603720ddc055000a009408e8685238e24ec00284c1023a01540128685238e))))) (q (q (q (ReplayFast.packedGroup 6 0xd141f2809b091e278c55a4089800e00343d8805d03be194c3e4808902ba1984001800501b2247c27c89248113000c003800d0f6201740ef86530f9218848aa800700ba00343d8815d0cc2077c32986990f91021e003800d0f6201740ef86530f92000c31080d91f42222c43c8ff71085017600687b10006001c02e80870caa19742f685ef0f9216a483a809b02a1021e4258007001a1ec475387c900ba000c1148e1b10d9017600687b1000e017446186550fde213202ec00d0f621cac001800700ba195449a865d04a217b45f085ef0f91017600687b10006001c044808b11363e54123805d0cba198432987c901b2237428180691195017644d808b01123e541239075000d003602e8869010e00343998ddb09a6039a043c087000e003400a871f048e16dc90d92d7119d021e1f5800c80bb00740064031818a091c190830b07d604641b0400d8e66000c042800d006224bc05b80ed11e100c604680890efe48f40068733000602142d1805d05b60fbc018405d800622a44998ddb01ad00c60768123011d0036440887d10d20234044877f247a221439986eb0006021c6ed925910e2124c40a400380061ec439980a900061ec4375803111260dc407b915f12d6490441d82db1271000e0038031073600944f081df0cc2194c3e4805d001a000c18a800703ca01b67dd8c26801b19641308aa28007001c018839b004a077c32987c90cb2022404580af00060efc079800d00da02ac00380310736030c012406d800e2784046808b20864b3c7d3400d800e00c41cd802503be194c194808d011600340d180c320863aec05f8f76801b022404680870116381c0368ef88007001c018839b004a000c1ca82ad005e511a001cf31015e001c018839b004a077c32987c9065203cc15486c30006410c74f85ea8007003400180c1011202345538ee11dd60acc1318f010e0a09d412440f3800e00c41cd8395004902be858800700620e6c01281df0ca61f244f08085011a022c05781a3018610148218fa7150a3704027811f1bdd030e0d18011062502be003803107361964044808b01570d4c77b405d800e00c41cd802503be194c3e4808505fe0e5c40b853f071e0e54298819f002e42c40574031800e017401887ef0cba17dc2f787c9108e27842f680f30112022c6c782471f2a001c4f085a90bda026c6c7802d05ba21341f2823d01864422018c007006219540558385113502ae0038655006204040558383118504060558ddb0e6e1e0c00386550c8203cc044808d0a32235a079c031000e02ac07986550ca61f242b4868501be2392079c00700620174044808b0fde197c32e88470bee41d4016824707ce3e5442d884d09f20dbc83c8860816f376c456408f8efe1ccc044808d011e03cc6ed80b681e71dfc39988f11bb6023a05bd23d11e9023e044808d016d01763d8877f0e6600c4044808d01560174342838301e6023c70a82651bb602da079c7330112022c079889b02ae227a07bc77f01ee257c29b893881ef0224046923d003a252a079c7331bb61c7c37580070112021c46188232436496412380db11e1039e47683eb11e1017604480070f621dfc39986eb011a021c43680e7002a036c43488811bb6496491e8871102a017444240e78f621c7c123921b10d103960288070816f22b491e88b081570e1401840a98e1a376c47e408f85b623b2018c875015223a404788270062228c0a3813d000a2432054c38f0061023e04787b10e6600c41c78218811f001c018815d010a19847a28005122a13e44864031914621d44638007004a021401880e70e6a086462c89088063001c044808b1bba0b6c47480b70029001e003808f006221d2003c03110d2001c0188089010e1f541028137035e1bbc3a28f491085001e0188007102900c601880dd01520394003808f0112023404380ab1162228c40d8117115a12fc1048e54815702a40728007011e02240468087011602ac111814d01e6250401b890d0fe608240db813718e2395473488d311e212f414e80f681e703cc4a989131ab61fe2079c089011a021c0a440ab81520394003882f106a20ac0c987cc815300c434080e5000e0214044808d010e02a429d925304a6152407987850a2e20bc45888f51bb6051c39b81330dde06cc10080aa81e702a401886810a76494c0728007011e022404386f10e7208640798ddb103606cc102806a81e702240438823036606d410080f2815300c434080e5000e0214044808d01521bb4374905920c64354080923d115a376c4788d390376252a080c0e5000e20bc45889411bb604f447a8e4d071e235a054c0e5000e02240438101015220bc458925912810406003808f0112021c41388a324b22432054c0070112021c05481b3027208143f940a9903620ac3e680a90276207c0a3838f104503ce09980aa81cb0394003808f05fe206c4518121022d03960728031011e022404380f302021a0408688e906e254044869259027a35d2086c0f3021a048692082090c6d043617f810101e60224043810d0e4a1bbc92c8037262e06d2086c2ff1c9a520c98b80368203039417f810100a60e3c46e410180620374072808f020223a44788d5b0fc50406018868124a614dc1c788ce81e70394003882301e60e3c40f40f3861a00c434080070ad20c44332883d0c3635e42f6880f02aa) (ReplayFast.packedGroup 6 0xe9c25341c38d8250ba072d207186501461c2838300a203920d9c6550ca64ef45e68a8104d2312a028c051036619543298b74836706f444180d703861c242d18051036e35b48008247055619640d9803f03922d8c32e87af0e522b4c5a992ed16a907263cf8b7316d22dbc1928a4e838b19647cc8f348367102c7bf860708ba118c1d181b2838748442d181c3200213346f941c38b4648dc32841bfa34a4d220dec0d7002a0e0c255908f03a106ee884823c836f0f941d641b5897615fa03cc55f080613cc983855f1ed601e42ca41b3a8c6105a0d7cf5128f1039e0738b5a81af1a141c2838306220a0c2b48ec101ae005498f86c12785035e6b680d68347570c470419f8d6a1c320cdd21b21ce30c20c9c1eb022d05260a48ae683171c7c3b6818b14e630cc0108bbe8317439c5e387ab179102ce78c94f1003e02cc11341898a0613dc695417f8b46066414e91bb1bda3fba09cc1390b420c549e8812f14fd03de2d180f682cb05d44878be919a6330c5c585a305b60fbc1c78a95024631ec666830f030e059466a80110f621c7c3998321248a091c146811d066905960a580371a6605920baccc317160b6c0a88cd5121e052c69c803682a330f45f4830d02ea05fc668865902a105fe4fe8cd5187a19540ba8cb70bee19743d88733004a2fa4a83828d236231ec1148b8a82eb05d49eb8cd482eb01a41238c3d163617e43cf8be882d72384791801507de36c20b2c90f1e8a0bfc6668c7b17d22a540a686491536061c72f815781520d220a8cb1b0b7a33543038ea70f621c7c19082471b1e334a0a5c57326c227e40a58605196d052e01b8a9517d2174c0e68207029a088c739414997de2f020a3c09b221105161f78b5a8273092c52c40f786e20a7452280c901da48b455a40e7a1ce2df2008c011110e0574330801103ca0fac0028a528023057433080f701ce03640ae86610022415a073c15d0cc2077c329823b023e04740ef86530f7a00541238c0903be194c1c280e70e82331c8758b36825f0934093c3ef00290046201811f023a0e14034801107b62b2c4f2411f823e049c06c88951a722e92093c15d0cc21964093411f82ba198432c811f024f07947cc411f83be194c2b982ff071e097c08f8bad170a22441958f4514ad047e0ef865316c503de0f28c2681cf41643d981e30641004e452801317c9035e1c18a208037530c2d085bb24260ebc00d801501ce429c1c283a901ee138426e80d709d626fa07bc975209a477c06b40e78b420ebc00d80151536530c31080e7023e25d407b8ad0823f0ebca6184e101ee296a073c6210b4216ec33980e718f2173c26e9380803716841f589750a7a16eca61811f0752006a08fc5a107d625d454d80f787521bfa00dd21315360e6c683801b1e0e3cec71c8f651dc6010c0f082be81cf011c07380f6823341349c0831e81ef19343f040e7870a039c61580e70c9e0e1c99680f70c520dd498482c302030bf46e640f786ea4c2432685eb214e30ac1c4849504d9039e81e86850da6405c7e58463265d000e001822481af4dcc00640c38f824dca058c68103dd02a6712855f22aa52ac19c80b10cd1021e3d8871f010d00fe05f80c301ce03dc01f80a901ae339c0808ddd023d040600a824702321e7c0f28c5281af0f9405f82db007e33ec552920707d633c2054c03f01ee02fc06b82db015233ec5529207003a33c206bc0bf01ee00fc6738015048e035c093812f0e4e1eec3f7865f02022d12097d21b18c5049e0ef81218f621c7c8738c9481af195406b8601109e047a054c11f00d2091c08c80a90f3e035c1f28601109d04662fc83e702322d1208fc1e5004902a6034824707ce02a201fc0b701ee02fc13e8683023e00fc0d6806907ca091c13e812107ce02a42fc85ef02962d1a054c65d0f621c7c8738a8d01523272090c9e10cba1ec438f90e7194d00fe6448141061e17e43f7907d0f6204cc38f87330642091c00a83eb007e371a08fc68324a6005c1258127021b0e3c012410189f2007459e40f781ee0e0c05f810100a60434903801d1939043654682db1929040605f80f706ea040403482470d0a439c39387bb021a2ccc5a291c71ada046659e9207148504362fc87ef0cc2097c27c83e707ca342a080c0bf0d0a03dc1ba80b719f605040808247002a471c6b68cf11b8e46da080c5f9017e1e7c1c28c4681ef0e0c1ba80bf04fa0404644903d18aa005c12380f682033d5413e83751e423154034824701ee2c445468c9d0bf202a207bd0e70e4e235459940e7816e039c67f40f387d6346a073c3e51a35035e32981e518d1030e5ca83e517410306873879f186902fe5fc83e5180902de9eb80ab817e0e6c0558349016d02ae05f802d17f202ac6788a0702762fe41c790eb0ec2322205fc047197102de623802d0d02199c67e82e900b502be9e58b8c815700741f38b94815304f4903832704be434a04bc4a127bd023e04b8452811b04ec323408b87120bf44418dcd20ba3f0c30a4089a05a16ea043c11728060882042cb6d0f3e2d6a02ecb090bde2c1a006ca3114320034514806b00ba079c042899700f60fac511408585b6270a02ec80b01da270a003c353000d00362648569143222dc5184007829a088c10781648007021c0018007001a1ec402e81df0ca61f242d480852a0e1b4c14d80890c02)) (q (ReplayFast.packedGroup 6 0x19405d815100522dfc5b78b5d0caa0d5c731893521d6010c38a40bb8cc21ec43b68065001e073c01f84d509b619043978b71170203ec5c640b380ca011431382e5291d023e08b91b100a501961c7803d00ca00443d8876d011e0b6c2d1888305560274059812700d2364c32884bd12561352059c08f00ca0b6c155888300221ec438f824701660c2c6c98321028902ce04780110f6200f412380650b460b6c04e871f032613e43b68651097a135204ec03d006e168c32c80110f6e1d643d8871f02ba2dfc5ae90e7048e16ec03485e91726128421083f50fd61a72047c03d00ca023c00a824700221ec438f80e71106168c00887b10e3e091c0c984f90eda0934125809d084a09942ee80190cee0c64738409d80221ec438f832101330c2c53f408f80221ec438f8c031926439c123801480db13f4844406583620e3c00887b10e3e0b6c047403d807a14fc0328379102e14fc43f4065807a01b404c809d016602ec03282ff16bd02ee17f8099175102ce17f8b7080cb0bfc01f84fd0322003c13e865d0f621c7c06087bb0e8e1ebc3948357027e2e045c690eb00c9027617f85f7007d026601e8099007a01b405d87b10eda0274059806b0a021eaa059c03d00da02ec3d8876d013a12fc0598501253d02ee02280d90cba238c7a240b3807a1f5c7a2409d80da011406c803d0a7e003c0a893bd29b2493204cc8571e8901b61c7803d0a7e021c0368895102d01b61cb8883071a034c036408780221ec438f8015048e039a036c55f0d06220c7e580f4807b003c036803d010e0e3c1bd87bc810f0114385803d807a01b45ad403d810e0e3c0368015008a1a0c12382ff0abe3f2c01e8099003617b4a13409985fe003c0368045013213f401f8683010e157c7e58393250236ec01e8659029a0d444bf813d069a3a342888e86813300541238050810f1a0c0368ba51f96157c00a8247001e0bfc07387270f76047c6f281fb007a40ac800406d810e1c2c0368087071e0bfc54d81a9002a003c00887bb0e8e1ec438f803915d643ac5f34039848e0c848738327061604cc04e88ab0071021e03680110f621c7c04381a7011f0054123870d21ce3262043c00f021901b602285a312ea021c047809900da2972047c087001e01142b290210cb20d2c0008071048e168c4ba879f00da28d412c8a6c80db003c02285650d0619641a580710496220c17f806d0a7a0f9407682c10c0e2a6c71d8e8f03563c22043c0450b4625d400786590d060d2c2b2807111060bfc2f681b7148e05fc043808f1ffa2a6c15a82b70dfe19d42c38dfa8133003c022856500e2091c04587270f76026458385f90fde315c1f281b281331964329865d1d4e0172045c88321ce0c9c1908de7061603da03cc15116421e7c53a8c4115f604f4329816e80db09cc1a5800118122f1412c8aea80cb24d438a8e6280a335445b64045801e0092014cb5d00371e7c5b740179d7200b2007c6850cb2014481e800f042214ec00d80170b0e085410e80451f9e168c06f87dd11c1005e028903d001e005c125821101ae01941c2928f02e20194028903d001e1684298801b002e093412580290abe217c066818f0b2900a6028903d0d0a003c00b838300ca0e1c85782110a620e1412581ad063e00a408081af29f901961c1801b00a240f4007853b0422035c32c8607070a0194246947880cb25a42d18fef1ffa04640d1401b80360114007855f070a01e42468594808b0144342800f035a08441ba821d070a0e0c8aa92b50165006e00788830036087407c401b801e220c0dc8051207a003c00b868506ea0f0c17e87530115003e007888300360e1402883750cb21a1407c82fd021202ea007c01b00a20dd4007804502f64dda022c38300a2003c00a83ef06ea4c240e6864b0b4e3d8406182c2801f006c1c1838500a240f4125824d05d6510c022909d001e10bc3e785b5018d0116022901b29f9006e1c1838500a2019400d824b049a026406180290f9e0c7c70b806c81870bf41c4838705f615c406589fe813301941c38051003643bc12383af07520e0c1ba8659013205cc09981d3018606140ec90d900d505ce028806505fa006c3a9808b13c219843d8871f048e072a04cc1a100ca014417e801b0ea6022c4f0838721de0ebc1d4838301ae2a6c0b980990dfe16d44ba417380ca0e241c280510d0a05cc32a85c5104212b417d417380a20e141c1806505fa006c3a9808b13c219843d8871f0342091c0b941a18146014200dc38300ca00546b6805105fa40f406b8a6107ca561c00d81cd00e2169ca21406580a240f41ba8065002a11b4165417382e62784386921b11be379a0b9c9e10cc21ec438f81ca80cb19641c2868500a20dd403280bb869e0f0a043c625089a3fcc2aa406580a2092c1ba90d707120e1c1c1903d0d0a0eac0438065042e05cca7e83910342510a043c05106ea0e1405d903d01ae021c2f689e117c20eb40db83e70a8d021e1c1805104960dd486b8389070e021ca2182c71aaa032c126824b0369021e0e8868501ae0e0c1008051048e0dd486b8385207a168c0438549003a046c06f854713ca13340e183e50cb50746123838500a2196400e89df0f3e09fa0dac56f13fd021e0da80870cc1073632c8553002906f6303810a80a306f402883eb036306c438641c98d0a3ffc29e895d0abe) (q (ReplayFast.packedGroup 6 0x12600e8012807b00f401680351c361eec3a390ea807b050401a803d0bf201245f28b890f3e0d5c1238133002a036c7d786c502c9012600780348087220c0768bf4807b003c61d4035980200d40958aac806b00d4684803d1a0a0bfc67f807b110e33e201ecd090b4600d41aa81a5125a2e7401e8cef07de048a01ec03d1982342401a8cff030e01ec4798cf9032a313a01acc91006a2e7201ecb9d19de0e0c648868506ea300401e8aad00ce471c67f832b19f100f66b68cee806b24b468480ed19dd00a632b90eb20e241aa00dce6b0f26018a009c01b007a0004009802900722d32014c01b007a00040098029006a00e6903870c806b000402289e1007a003c08b812503ca32ea014c04500221eec3a387b10eda1c7c7a48209022e008609e8efe8037000402280110f761d1c01e800f02ca004c01b8ea11685004e00c80010e1a2afc0008045071e006401e8001008a079491f80130cb2181c00780110f621c7c4f08fe921b6439c123842d03aa067a000c019000200443dd87470f621c7c01e801300e2091c00d90e7004200a401b838f15163a845874029804200040098071048e006c00887b10e3e006419390e70f761d1c09e802921d628e2014c38f0001008600d801300e2091c0078019000200f40b280110f621c7c873800f064e55141c78d168037004c038800100221eec3a387b31106168c00c803d001e045c00d812f04960e3c010816517a62f9c0918beb1506026403940218032000400887bb0e8e00f408b87b90f2a008451a8f6f14f208247b840218032003c00080110f761d1c01e811700360e3c2d1812f0f621db44418f490412299c53284f902461eac534401b95a62d5c7508a4c8003196401e800f0026006400d834b00e240840008247004200d401c802900b2014418781b71fc900e632c834b000201e40a4403580a64fd46a880e514e500a601e80190026006c0108071048e196401490e71aa20c3c38f8fe50e7e291c02e8ea1280100a62d1812f007a0064009801b004201c41238883022e22bc33087b10f761d1c0148bc50246062a014d0eb1ed2082451a402180e2091c6308b410cba1ec438f819309f200a40108c131ede2f1c5728bd880431e7c045401b806a0a8ca4786250032003c441831b01ee46ec9a0803d002636cc32c85a301060d2c03881b70002091c02c879f0072006c0108a4e806b168c44180352376010c04d815a8087196400986070bda00d400982730cb200f4007801900d2091c1a5800100860c0402c80790072006c0108a331f59010e034948f1106006401e8c5900c20dc42a386790ce900d600c800f053a004c1398659007a220c2d1803500d2091c02785ed00860c041a591090cc2000402487b10e3e01643cf8327003604f4a1f8a3680b32d8c5a9825915a5013e04d80ea808701a412385ed033a00e6630865d0f621c7c3cf8327003604f4527403580260a742d1865900e2181c0a34013803200f432c85a10086188472d950711c2013c0098039200a0f3c01a82a31bd2049c04d82470bda1e7c9d48077264100d602186212a0e00e4802804f006a00642d08975001e1964711830120a6007c1209313046a13a4317807f02c100e601a8043009e004ca83828d007a00443d887330eda0e3c043809d20a6258425e91b11cae135201ac043009e006431080130b42238472d846f025e268401a80111d3a29fc0b587b108a2101426582310e3e00e201ac0430c4226842d0812f08de013c00780190026541c1468659007a25d44708e5b023602b408e8f91006a17b41858129025a0164123801508ca2af4177815e80b31964190879f0e4e4ea49d5404f8c423e82009c659008600f408b800f00321884a838ee9002640141fa804f2722392c5e08be50caa12843ad404f807a196477480432a0e0a3400c8a5d1cc6297c1148a4c8027045ca83828d001e00443d887b90f763c8c39987950e8e004c25085830afa152406f838f0cde4b246bb804f041243ac51a404f97a62a0c1ad4013822e298c0098ea102c5010e386803d003201140f28131007a01b4007804500221ee43ca89e10032010c03680110f622afc046899480870494903915b02c900660328019008601144418059009e0fbc1b481e8809f0114027837307de011474088830b46412c2d78d7f1bd101660328019008600541238045009e17b4042404f9106168c1b98d8f01363b5ca139235221224741b6922d0c4a07a499740439bba011200cc0430cb2019402285a30032013c2258e1120021a72027c04300ca01142d18019002a4004227800f009e36cc11c404fa46a1e5c127831f009e19442908527031a016200cc04505b604bc00a824b0ad20062021c03d00ca0114059804305b600540d4826b048e05c405d80c10186198432f88af0c823fd2061c7af0e52030c5eb8bc518124bb457540c38f621c7c0cd40c199264ef47a18c0281772d04630865d0f621c7c0c984f91926439c6014043807a019402180bb0bda030c32e80c1048e01a449540c3808a00f432c865518c24ea4823909c81831ec438f819309f200a205dc03d008601b403280450166363ca078247256e3ccc1f281c48087019402280b3008617b483a878b048e4adca078f3307ca17bc5b18d510bee3d5a021c66100861ec43b6803d284a00da021c6610f761d1c3d78729001e) (ReplayFast.packedGroup 6 0x3c1cd80b700422ecc057802513790086007800105b6356468a8a111ab6342a00cc03f081602a4007c031176a008401a800f16062bbc030803e801f008401a800f003230fc70d87b10e3e003c0108001171a0b6c6ee8015048e010a00cc0210bf200d4000801901b6091c01e86550f3e0a245af825104b20b6c0b88c1a807b00045b882db18a500d600080351bba00f2021c00f17d6439c63e403d80020b6c6028021002a091c0908010806b008400887bb0e8e003c057839d171900c60248020801f003c010c0211a3500b61a588288043000416d8bb6803700cc1518f328003008400d8001001a1a1c4de807d1421008600983eb1422006e01f801b004203cc0184021804200b409b80310a1200042b9825f022645fa016c031005a04cc47c8000805b00042b9801b183e097c284804317d6197c3dc86db0042081401681828063006c0188013183d00c601082550036102c021801319b6027c6958205011a1b5c6ef4021803629a45638509004201447f48ab8804300042b9801b158e097c284865f0f621c7c53488f929f204cc0488e4d14f9006e0008e250086102c0ab400180360004021802117d62a5c63e803f0062336c01a814b28ea1c943ca806313f500d602180288063010c009802987d63312010c01b004229a4104803f00d2307c5348209073e1d143ca8a6927ae0024031806a8043000400d8021003600fc52182f7131e009628280968043082401f84a100d2008401288650b060bdc3c8871f162251d459e83eb1665009625084f726c217b401282091d420bdc3a187450d361e544984025967a037456d40219952346c01e82091f660bdc5a4401b800228940218cd7022e2b0c02986dd1689000600089551766345462c8d3a800300840008029008600fc34084a100362fac58e85fb004a052ca41813d09ee4c2c39187250f361dcc3ca857d09ae152433284bd0c8a4c9c2ff84ed0c36171c66c40258086006c02f8b8c803700a4010803f004a006c5138029004200fc012820925061c7c90d8247290612840218d8f018a02bc4328ba107d6164a012c8b30e1a30140768b5e804300a41c78043179230fc6338b031d421cfc38f876d18d600c40108c5c800300a41c78043004a00d40008bc9187e319c63692071d42317439f871f006300c45b84001804a00d4014806500e6000408b40739c361eec3a3804300023a845f54065804a00d4021802919b6307c69e82f71d423ee439f8bb71a561c7c018402580860e3c0128d42806b00a41c7804300ca2fac66d8c3f19ae481c0ba803501f9019601f806518ce31b410480698942140c2a54065807e019460f81170caa17dc32e820909421862032c03f1692018600985f701f9017607e801280530e3c0218a6914fa00a45638025148600062fc80fd000100a61c78a7d148629a40218a9713fa00a4562405991063c8c1f8859e80a304dc09d8ab880870e14021404f93420252021c047001e2edc023800f1a36011c0078c1f158e00f41088d3d06ea31b4186803f0d0a12848e38d2b03122d2419185fb0e461c943cd87730f2a135c2be86450a92429c30d8d430b92037c1b5403d827a0fac69540358bee0f9c004402d80de2bba004c035007a0024054803480130024027805100862ff42608961114e3ada004c04f008600d4004802d20f632f2016c00900a200d4027866d2986168448380570269002601a89fd009e0024021805c801300241238051009e010c01a94c3000a2e62004c02d21ce1c7c39f805905ee4ec4004405980a20fac674405180a2013c021805917fa33d467e800903da04ec6e7805d871e323202cc9fd0069014602780350d02014433384c906624c02028c0350d020144132804f005a010c6808bfd19ea0e141c78aa9197a323409e820905ee3eca028c0350d02010c6ea8b98809f00d401ec03d10b1010e01e804f171200f40278043006a01440548cba80a300f4021804f006a0e3c63b800917ca241c3408cb511722a4c63880ab01c20d8c65f404f809e1cfc875802c809f013c38f876d00a22d6400483eb19422e4a028c04f00860e3c028805907de00d445c8a6317aa229c375800907d6081422090810e1a048c05f40598086013c1c780510b461c32028c035117200b402885a31556323c36e800880a300d445c876d07de014464788eb024600fc00483eb1bc2321c42e80a900a5014601a88b90e3e43a41f58440809f010c5c8838f190a013c5fa8035005a1c7c87480090dba04ec5508d5919c9013e01a8681005a2e4439f800905ee284c9d88aa1035a33a2021c0350086037401e8b8916d600f4021802d0d1e2b2443d8b9b16f6168c5ef404380862dac021802d16b200f40148b888087010c16d804f1bba33b2027c04305b600b4621804f05ee2b24642404f807a32d2021c02d007a013c0218be5120e05945498cbf196a168c07683ef18ee048c195803e808700a417b8ac917aa010c386404f806a1a045e18c4514ee013c62482ff007e0cac61792530a7a310a027cc45178629dc09e8c3b05ee2334750820918861cfc7d9871f185e03b43868aab189a520c67b403d808e00d201cd39b022d00d601a804f007a2e6c01e80351a0633b416d83eb155600e467b403d807a168c028803500221ec438f80131906036a028c03500922d62027c887002500f601e8b6b006a)))) (q (q (ReplayFast.packedGroup 6 0x25c3288287017613b42778385017e1b046be404981d63d02008c02d00920df400840498092001402c80ad010601a4008809900c20c9c1238d8f0b4a043c34e406180da1c7c39f80a914260032008c06100b20e0c0088005010601cc038806d01523ee2008c01100d2205a008c53d0021017e16484650c2d00766b38e9501b63a5a002c01d00be011c00288588053128c6a780dd14a10016045800507ce17fc2b384c107e20f842d98e0d00564cec0149162800b022c0238005098252ac33281530cde19c476b83e1100207d4980817c8117001402fc3eb0131015e33786d301be08a421d85490182024c8f780628023015c04c803500220a3414e806700be022a03dc07b0139022e009808701da352a02fc01d0131004601a80990ce6017c00e801080bf168c02f4011806a168c02b948f0c4e1894a8391bb002602540518099048e09340458067002202e41858d8d098e0e4c30380c5288203a40668201095e1652045c099049a091c01a91bb0b46004c04a80a300ae19cc1aa808b018603143288d930c5e2ce478c408ba1ce1c7c39f871d21aa20dc875808a812747bc28b818700a1015e2a280950a8a150c29f81a500ae02740488d5b001900b605b80ef06e64fcc4828099265619e433d948f11c20a8c93a802d01de0dcc9f9890505460a5404989670c1e19fc1c983650cde19441eb80f510ce30e405a40f5888a03a40538b4b03b502d6818917d016900b6077837327e62414a8382a3052a18843698383071e401407a802d2a622f8207ac3cf120a16a442483ef1bd102de05b809f000103ce04a82f700b903be6ee80248113279404440ed827a0272000c09701760002004c40d001103ae20a800881cf104c004406f80de0022072c4ff00110386250800881bb106c00440db883e002206cc4f70011035e2fd8008819b143c2a340cb8a1e422a000c52b0001031e2258000818b114400040c38a3a0002060c51b000102de0cb8000813f14e400040978992000203ec3d1199101e644180f680ef012c4774055a08e4082027c88301d9004e386804f0c4202bc04b8059013e03b402b81a50b460fbc09180b700fa015434e8799049601e479180131d39013e04b80590e1a027c076807d07de015c435804f016e01dc3c28739299e030203bc09700b21c3404f80ed00ae21ac470843b016e000491e801d00ed015e02b805905b6025a060cf2300f102ae3468000805b180425880ab015200b205fc6a7267102ee2b480008173220c0bf403f8e661c7c8738e7d2361003e007803e800f003c003400d801e003205bc00f047d02ce007820e815f003c1b540ad801e1fda055c00f19bd02a60078ae08147003c47f409f801e230204ec00f1a25026e0078c5a8133003c5d34097801e303204ac00f199502460078d208117003c5254087801e2ada042c00f1599020e0078a5a80fb003c5f14079801e2f4203bc00f182d01ce0078bb080e3003c5dc406d801e2e3a034c00f1131019e0078c9a80cb003c5c34063801e328a030c00f16f101760078b3a80b3003c5b34057801e29c202ac00f15ed01460078ac0806b003c6934025801e00946718035001e0094671805101462ef2028c00f0e1a00845688d3700a2003c024802519c6019c6934035870632ca012c035071e003c01a80251a8e1a0c69380f117790096007870d00422b440128c751a6e520c38f873f1d422d42024c00f177900d60078049006a351a024c00f19661c340108ad10412009469b872128e900960078024806b003c6598887001e0bfc000870d00422b441958d36804b01545de4021801e059a00dc8d91925004e44183d90379003e024800f00c200842fc8013110601c41f59235004a01745b680870986006c6e8402580260fac5ad40158a7a0fea008c651148a0324a1b837101920a74916400f80c203640308883004a05e400480110f621dfc791815d065216a42de80151b1e026c1ff806d001e0f7c08582030c3e368ca1391090456099c25e85e7000210ec7678fa91f3a146416a955e801f003c8fa8333037d005602c801500ae016400a8061004a16a401a806500c606ea01ac015048e220c0bc800900221ee43ca87b10e3e3c8c09c8005049627940c9806d006a101483f84ec809f013c470405980c2009402c801280cb423c6bf405987ba0162031c5b5261a423c6d140618026007400983eb17490086010804915bd008603085a300264b5c010406180260fac00a824700c2008400887b10e3e439c586406180260074569405f858603bc164405186560002025d3610c0a02e2022c1c126bd010e17f8000807f286c02940358c961efa014d42b0ca100960098021803a01141f580210b460f841f88025005e08d411b8a9f047900961f8824e8043036c00940198a6e0002007c009037e12c48d28fd68003003c0008024801f011c0074001801e011c010800119b200d45f58009163a17d44fd806f0032335c282802902ca04ec250808d0dae1d5c3c88181084615f40aa83f5276900a601080288003003c010800102ca00d40048b1d0bf616842ff8beb13f601bc09d94631ad600f68be940c80030084007803500122c742fd85ff00020faca5584b1183a27ec0378dd9171a0de40254035881600fa010c02100022d7c16d8c0480631414004402590b2003a010c00f00420e6c42c40218032) (q (ReplayFast.packedGroup 5 0x17ac33e8e2a804700b402680228087035406980330056007c024881300da01746c6807c804700b400c80110206044410080d3006600bc015801f11f616e401a8def00a212f400280428013008c004816c8087007c019802b1b264e0416d838f10de010c19b936e808710ec008828d1a22259c063805d0a92144c3c087850ede1d1c39c808f073e010c02b40239b961674075802280ef0cc432840498baa0174203833100f900de6c880491e8d007602c8037003a001401ec5b3007901d619b8018800302c40004073959e0002006c001001a01da038c001001a117a036c00d15ea0002034c00d1561019e00680e280cb00348a84063801a2dda030c00d2229017e006856280bb4c9c000405b9baa000202cc6810001015e006816480ab00341834053801a0c12028c00d0445013e0068986809b17fc000404b801a0c02023c00d069101163028000806f19940004035801a0d2400c401d80024f5c00e402da6c2000200ec01d1d2e3a540168e9101d61c1c6b3402d800200b400c801d1d2e198c0a1402d800200742ff8e96803b17b401a802d1d0654dc00e40359d22039c74a402d805a39ec2f682b1003900b601a82470bda00b201ac6331d3100b69bb9194804b4f5c000401380262902010c013131900668b18000802b03940188036801300242ce4013802600049eb800d0002035c0b282f70d02012c01b82091d4203843a187450d361e5431f92470b01004e00080cf008a012c006800127ae05340b28205006e088c0188e728023012c000400f80ea045a006c047000300140008012800f168c125829b00bd000601a8001000e084400a83850fbe0722003c0010d0600d400380f10021001e0038001006a14f42b1915e800f00040518f44800300340128001006a0b6c016813b006a008403290e90e4a1dcc05593c100e100060068025027600d40078085000e014c026871d21aa0cac00c87fd0001001e1c18006801f0034012813b09f6003c1c1814d044602cc739400f804a003427d808d0f22003c0068025027603fa012c00d006a00dc039805500a20094027806318e202aa02ac2db0069003e01a800f00a6160c1f280e0802b005401a404381b21eaa01ac0a3006a02642d180550086019c03c80c90452066418d80c50111010e02a80430122004c02c8057012a03cc006813b04163eca02bc05900aa0264009903d00ae027c0434055806a004c030808700aa019c002807a80ab026401a838f04520e0c04d834b00aa02bc02d805c80c3016404c837927e6024400980ef00ce0c3c450800c80b3001404e4057834a0c3c26994750e3a00d4195906321aa40f402b85a306aa) (ReplayFast.packedGroup 4 0xe3c008806b019e079c002805f0042008c01480cd065625fc009873f08da00fa014c0bb2056002a011c38f00be016433a401f800a00f40164013a1d6013a005c019012e01da003c01100ce0b7c03281d2800707dc065807329b90006016801f006600ac6c98003009a0002001c05900b6000c1c78028800700b400c8003066e01c2001c023003e01fc9c08043005a16e4004804700060b6c009800705720a6c16240038046007c03f9381005a16e40218009008e0164115804901c200747cb8dd71fb23edc7b6803b008239240058719251a3f8c801803708f6071c0bb800303c23c52023c0430b72016402385e90093004456e404785b6017c10f8abc80870b7c02a401380261c346b28b14805300b4011801f00fe16e417485a7006600ac6c685af048a0a7c14c805300122b7a011c023003e0202011c02f01a6034401180430052012401685b9071e09c40b4804702b101260168029020a16e40258371258d00a6016803300460344017802b003e00d400288fb00b200646f7814f012e032c02e85b92702012402f867508da0454014804b127e0ce44dd899480bb03440178033003e00ac01a88fb1bde025c0658005029e01640088023020e12c40e9805f08d219d2024c2db014e012c08a4043805a00ac017801f0b5600d413380190086))) (q (ReplayFast.packedGroup 3 0x372c01280388003004c010800f002a0034088801100ce409c03a802d00b2402400b816d246a011400080bc802f003c0088117005a13ec2c9401580b22bac8048ad2801f0044010800d0222019c813801300320b6c0078015003a009400b401582762cc2007c0130042409c0088067001a044400c82db071e01d400a800f0276015c011816d1022091c00d4023804a00c200ac021204e004400f802500de00546b44019803e01d401680190276007401185b90141008e024802501c1006600c801f00ea2b6419c8063004d008600c801f005a1c1c19c89ba8027006400f802d0022014419c80130e0e26ea009c0190672) (q (ReplayFast.packedGroup 2 0x31e2000c02d0b720094009800306f20b6c03a8001019e004402c84b1072e2af400482c3014a308c6b84003805a01142b380750002033c009801f005a016402285b30016000c0a180088007004403484b122ee000c0e94001800a008400681110022019c813801300ea003c00a8001002e00941da40178022) (ReplayFast.packedGroup 1 0x35005a013401680030e0e0002001c38f0026007c01680590096018416f8065000e401c1bc809f019600bc39885b50b46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34664 : (runProg 6 (evenMask 217) (s34664,get4 s34664 0) p34664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4024 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R Z4836 u76 76),Z758,Z758⟩,⟨(R u107 Z1796 107),(R Z5361 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u114 Z2695 114),Z6910,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4215 u22 22),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z982,Z4961,Z982,Z982⟩,⟨(R u7 Z1995 7),Z5516,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7103 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4415,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5092 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2258,Z5688,Z2258,Z2258⟩,⟨Z3495,Z7347,Z3495,Z3495⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4735 u76 76) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u95 Z1582 95),(R Z5227 u22 22),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6772,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3737,Z7586,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z806 u76 76),(R (R Z4864 u53 53) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1839 u34 34),(R Z5398 u90 90),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u127 Z2862 127),Z6941,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4260 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1064,(R Z4991 u38 38),Z1064,Z1064⟩,⟨(R u56 Z2047 56),Z5546,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3341,Z7189,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),Z4485,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5122 u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,(R Z5736 u38 38),Z2332,Z2332⟩,⟨Z3566,Z7409,Z3566,Z3566⟩⟩,⟨⟨Z650,(R (R Z4755 u76 76) u84 84),Z650,Z650⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5260 u22 22) u38 38),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6802 u108 108),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3823,Z7636,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z4911 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u53 53),Z5438,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2940 57),(R Z7018 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4308 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1119,Z5019,Z1119,Z1119⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5596,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3388,(R Z7252 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z461,Z4559,Z461,Z461⟩,⟨Z1381,(R Z5152 u84 84),Z1381,Z1381⟩,⟨(R u126 Z2391 126),Z5830,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3616,Z7469,Z3616,Z3616⟩⟩,⟨⟨Z683,(R (R (R Z4780 u22 22) u53 53) u76 76),Z683,Z683⟩,⟨Z1652,(R Z5314 u90 90),Z1652,Z1652⟩,⟨Z2620,Z6837,Z2620,Z2620⟩,⟨Z3875,(R Z7752 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4163 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z4939 u90 90),Z940,Z940⟩,⟨Z1954,Z5468,Z1954,Z1954⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7063,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4351,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5071 u22 22) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u98 Z2180 98),Z5645,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3443,Z7314,Z3443,Z3443⟩⟩,⟨⟨(R Z519 u43 43),(R Z4636 u53 53),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u95 Z1476 95),(R (R Z5201 u22 22) u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u107 Z2434 107),Z6735,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3670,(R Z7524 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z707 7),(R Z4806 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 (R u98 Z1746 98) 114),(R (R Z5336 u53 53) u90 90),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2658,Z6884,Z2658,Z2658⟩,⟨(R Z3994 u76 76),Z7830,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4043 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,(R Z4842 u76 76),Z774,Z774⟩,⟨Z1814,(R (R Z5368 u38 38) u90 90),Z1814,Z1814⟩,⟨Z2757,(R Z6922 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4226 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z992 u28 28),(R Z4968 u38 38),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2010 71),Z5524,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3303 126),(R Z7132 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4427 u38 38),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5100 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2262,(R Z5703 u53 53),Z2262,Z2262⟩,⟨Z3503,(R Z7360 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z615,(R Z4739 u76 76),Z615,Z615⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5235 u22 22),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2488,Z6780,Z2488,Z2488⟩,⟨Z3752,(R (R Z7593 u28 28) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4082,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R Z4881 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u98 Z1847 98),(R Z5410 u90 90),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u127 Z2868 127),Z6964,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z289,(R (R Z4271 u38 38) u90 90),Z289,Z289⟩,⟨Z1073,Z4997,Z1073,Z1073⟩,⟨Z2061,Z5564,Z2061,Z2061⟩,⟨Z3355,Z7197,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5131 u84 84),Z1341,Z1341⟩,⟨(R Z2342 u125 125),Z5761,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3572,(R Z7419 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z654,(R (R Z4760 u76 76) u84 84),Z654,Z654⟩,⟨(R u95 Z1637 95),(R Z5269 u22 22),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 Z2544 121),(R Z6808 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3833,(R Z7683 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4128 u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z4917 u53 53) u84 84),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1903,Z5447,Z1903,Z1903⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7027 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4322,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u118 118),Z5037,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5604 u38 38) u53 53),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3415,Z7275,Z3415,Z3415⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4571,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5170 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z5864 u53 53),Z2401,Z2401⟩,⟨Z3620,(R Z7484 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z687,(R (R Z4786 u76 76) u90 90),Z687,Z687⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5319 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2635,(R Z6846 u28 28),Z2635,Z2635⟩,⟨Z3955,(R (R Z7759 u28 28) u108 108),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4191 u22 22) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z4944 u90 90),Z961,Z961⟩,⟨(R u98 Z1961 98),Z5483,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),Z7070,(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z333 71),Z4371,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5076 u84 84) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u107 Z2230 107),(R Z5656 u38 38),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3451,Z7325,Z3451,Z3451⟩⟩,⟨⟨(R Z540 u76 76),Z4655,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1487 95),(R Z5208 u22 22),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6744 u108 108),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3692,Z7547,Z3692,Z3692⟩⟩,⟨⟨(R u7 Z720 7),(R Z4814 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 (R u98 Z1754 98) 114),(R Z5342 u90 90),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R Z2664 u123 123),Z6888,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨(R Z4004 u76 76),(R Z7844 u108 108),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4052 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,(R (R Z4851 u38 38) u76 76),Z783,Z783⟩,⟨Z1825,(R Z5375 u90 90),Z1825,Z1825⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6928 u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4236 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),Z4977,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2018 71),Z5530,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z7153,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z369 71),Z4438,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R Z5107 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,(R (R Z5713 u38 38) u53 53),Z2310,Z2310⟩,⟨Z3517,(R Z7384 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z629,(R Z4744 u76 76),Z629,Z629⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z5247 u22 22) u38 38),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2500,Z6788,Z2500,Z2500⟩,⟨Z3759,Z7613,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R Z4899 u53 53) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1856 98),(R Z5420 u38 38),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u56 Z2884 56),Z6976,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z294,(R Z4283 u90 90),Z294,Z294⟩,⟨Z1104,(R Z5005 u38 38),Z1104,Z1104⟩,⟨(R Z2077 u120 120),Z5579,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3375,(R Z7211 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z436,(R Z4516 u38 38),Z436,Z436⟩,⟨(R u95 Z1368 95),(R (R Z5138 u38 38) u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2347 u125 125),Z5772,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3589,Z7437,Z3589,Z3589⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4768 u22 22) u76 76) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u95 Z1641 95),(R Z5275 u22 22),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R u121 Z2551 121),Z6815,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3859,Z7713,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4142 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z917,(R (R Z4926 u22 22) u38 38),Z917,Z917⟩,⟨Z1914,(R Z5454 u38 38),Z1914,Z1914⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7040,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4330,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5052 u53 53),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5612,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,Z7293,Z3427,Z3427⟩⟩,⟨⟨(R Z491 u90 90),Z4583,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5188 u53 53) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2425 u63 63),Z6716,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3647,Z7496,Z3647,Z3647⟩⟩,⟨⟨Z693,(R (R Z4791 u76 76) u90 90),Z693,Z693⟩,⟨(R u65 Z1700 65),(R Z5325 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,Z6866,Z2642,Z2642⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7766 u28 28),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z162,(R Z4199 u22 22),Z162,Z162⟩,⟨(R Z968 u84 84),(R Z4950 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R u126 Z3203 126),Z7077,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4383,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1187,(R (R Z5081 u84 84) u90 90),Z1187,Z1187⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z5664,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3458,Z7330,Z3458,Z3458⟩⟩,⟨⟨Z551,Z4668,Z551,Z551⟩,⟨(R u126 Z1535 126),(R Z5214 u22 22),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6751,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3712,(R Z7561 u108 108),Z3712,Z3712⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4819 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u114 (R u98 Z1758 98) 114),(R (R Z5348 u53 53) u90 90),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u56 Z2673 56),Z6894,(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,(R (R Z4857 u38 38) u76 76),Z799,Z799⟩,⟨Z1835,(R Z5390 u90 90),Z1835,Z1835⟩,⟨(R Z2771 u125 125),Z6934,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4248 u22 22),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1054,Z4984,Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R (R Z5538 u38 38) u53 53),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3333,Z7166,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5115 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5728 u38 38) u53 53),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z7398,Z3547,Z3547⟩⟩,⟨⟨Z644,(R (R (R Z4751 u22 22) u76 76) u84 84),Z644,Z644⟩,⟨(R u95 Z1600 95),(R Z5253 u22 22),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2504,Z6795,Z2504,Z2504⟩,⟨Z3764,Z7625,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4103,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z4907 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1869 u108 108),Z5429,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z6997 u28 28) u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4296 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1110,Z5013,Z1110,Z1110⟩,⟨(R Z2081 u120 120),Z5590,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3382,(R Z7223 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z453,(R (R Z4539 u38 38) u53 53),Z453,Z453⟩,⟨(R u95 Z1373 95),(R (R (R Z5144 u38 38) u53 53) u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 Z2384 126),Z5818,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3596,(R Z7448 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z679,(R (R (R Z4773 u22 22) u38 38) u76 76),Z679,Z679⟩,⟨Z1646,(R Z5296 u22 22),Z1646,Z1646⟩,⟨(R u114 (R u98 Z2602 98) 114),(R Z6829 u28 28),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3863,(R Z7727 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z88,(R Z4150 u84 84),Z88,Z88⟩,⟨Z926,(R (R Z4933 u22 22) u53 53),Z926,Z926⟩,⟨Z1922,(R (R Z5460 u38 38) u53 53),Z1922,Z1922⟩,⟨Z3071,Z7053,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),Z4340,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z5063 u22 22) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5627,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3434,Z7300,Z3434,Z3434⟩⟩,⟨⟨Z514,Z4631,Z514,Z514⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5196 u22 22) u90 90),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2429,Z6731,Z2429,Z2429⟩,⟨Z3656,(R Z7512 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z702,(R (R Z4797 u76 76) u90 90),Z702,Z702⟩,⟨(R u98 Z1739 98),(R Z5330 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2649,Z6876,Z2649,Z2649⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7823 u108 108),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z166,(R Z4207 u22 22),Z166,Z166⟩,⟨Z974,(R Z4955 u38 38),Z974,Z974⟩,⟨(R u7 Z1987 7),(R Z5510 u38 38),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u95 Z3246 95) 127),Z7084,(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4396,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u22 22),(R Z5088 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2254,Z5670,Z2254,Z2254⟩,⟨Z3472,Z7337,Z3472,Z3472⟩⟩,⟨⟨Z559,(R Z4715 u53 53),Z559,Z559⟩,⟨(R u126 Z1546 126),(R Z5220 u22 22),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,Z6759,Z2463,Z2463⟩,⟨Z3727,(R Z7578 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u71 Z746 71),(R Z4828 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z5355 u90 90),Z1788,Z1788⟩,⟨(R u56 Z2684 56),Z6898,(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4030 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z761,(R (R Z4838 u38 38) u76 76),Z761,Z761⟩,⟨(R u107 Z1799 107),(R (R Z5363 u38 38) u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2700,Z6918,Z2700,Z2700⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4216 u22 22),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z983,Z4964,Z983,Z983⟩,⟨(R u7 Z1996 7),Z5519,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7123,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4416,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5094 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2259,(R Z5689 u53 53),Z2259,Z2259⟩,⟨Z3498,(R Z7355 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z572 u28 28),(R Z4736 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5228 u22 22),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6773,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3739,(R Z7590 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z807 u76 76),(R Z4866 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1843,(R (R Z5399 u53 53) u90 90),Z1843,Z1843⟩,⟨Z2863,(R Z6942 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z285,(R Z4263 u90 90),Z285,Z285⟩,⟨Z1067,Z4992,Z1067,Z1067⟩,⟨Z2048,Z5549,Z2048,Z2048⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),Z4486,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5127 u38 38) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2334,(R (R Z5743 u38 38) u53 53),Z2334,Z2334⟩,⟨Z3568,Z7412,Z3568,Z3568⟩⟩,⟨⟨Z651,(R (R Z4756 u76 76) u84 84),Z651,Z651⟩,⟨(R u95 Z1633 95),(R (R Z5261 u22 22) u38 38),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6803,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3824,Z7667,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4123 u22 22) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z4913 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5443 u38 38),Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z7019,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4315,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1124 u118 118),Z5029,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2115 121),(R Z5598 u38 38),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,(R (R Z7253 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z462,Z4562,Z462,Z462⟩,⟨(R u95 Z1384 95),(R (R Z5153 u53 53) u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u126 Z2393 126),(R Z5833 u53 53),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3617,(R Z7470 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z684,(R (R Z4782 u22 22) u76 76),Z684,Z684⟩,⟨Z1658,(R Z5315 u90 90),Z1658,Z1658⟩,⟨Z2623,(R Z6841 u28 28),Z2623,Z2623⟩,⟨Z3881,(R Z7753 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z4940 u90 90),Z943,Z943⟩,⟨(R u98 Z1955 98),(R Z5469 u53 53),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z3115,(R Z7064 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z330 71),Z4352,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5648 u53 53),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3445,Z7320,Z3445,Z3445⟩⟩,⟨⟨(R u107 Z532 107),Z4643,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1478,(R (R Z5203 u22 22) u90 90),Z1478,Z1478⟩,⟨(R u127 Z2435 127),Z6737,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3689,(R Z7526 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4809 u53 53) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1749 98),(R Z5338 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2660 u123 123),Z6885,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨(R Z3995 u76 76),(R Z7833 u108 108),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4044 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z777,(R Z4844 u76 76),Z777,Z777⟩,⟨Z1818,(R (R (R Z5369 u38 38) u53 53) u90 90),Z1818,Z1818⟩,⟨Z2758,Z6925,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4227 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z996 u28 28),Z4969,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2012 71),Z5525,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3306 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4430,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5103 u84 84),Z1235,Z1235⟩,⟨(R Z2264 u43 43),(R Z5709 u38 38),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩,⟨⟨Z620,(R (R Z4740 u38 38) u76 76),Z620,Z620⟩,⟨(R u95 Z1590 95),(R Z5237 u22 22),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2489,Z6782,Z2489,Z2489⟩,⟨Z3754,(R Z7594 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4083,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z4884 u76 76),Z811,Z811⟩,⟨(R u98 Z1848 98),(R (R Z5413 u53 53) u90 90),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2869 127),Z6966,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z290,(R Z4274 u90 90),Z290,Z290⟩,⟨Z1074,(R Z4998 u53 53),Z1074,Z1074⟩,⟨Z2067,Z5567,Z2067,Z2067⟩,⟨Z3357,(R Z7198 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R Z4498 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5133 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2344 u125 125),Z5766,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3574,Z7421,Z3574,Z3574⟩⟩,⟨⟨Z657,(R (R Z4761 u76 76) u84 84),Z657,Z657⟩,⟨(R u95 Z1638 95),(R Z5270 u22 22),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u121 Z2547 121),Z6811,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3840,(R Z7692 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4131 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u114 Z897 114),(R Z4919 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1905,Z5449,Z1905,Z1905⟩,⟨(R u121 Z2961 121),(R Z7031 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4323,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u118 118),(R Z5038 u53 53),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5606 u38 38),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3422,(R Z7283 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z488 u76 76),(R Z4575 u53 53),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5173 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2403,Z6713,Z2403,Z2403⟩,⟨Z3642,Z7490,Z3642,Z3642⟩⟩,⟨⟨Z689,(R (R Z4787 u76 76) u90 90),Z689,Z689⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5320 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2637,Z6863,Z2637,Z2637⟩,⟨(R Z3974 u76 76),(R Z7761 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4192 u22 22) u90 90),Z141,Z141⟩,⟨(R Z964 u84 84),(R Z4945 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1963 98),(R Z5484 u53 53),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7071,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z334,Z4376,Z334,Z334⟩,⟨(R u71 Z1174 71),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2233 107),(R Z5658 u38 38),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3452,Z7326,Z3452,Z3452⟩⟩,⟨⟨Z547,(R Z4659 u53 53),Z547,Z547⟩,⟨Z1490,(R Z5210 u22 22),Z1490,Z1490⟩,⟨(R u107 Z2440 107),Z6746,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3696,(R Z7548 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4815 u38 38) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z5344 u90 90),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R Z2665 u123 123),Z6889,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨(R (R Z4006 u38 38) u76 76),(R Z7849 u108 108),(R (R Z4006 u38 38) u76 76),(R (R Z4006 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4054 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z788,(R (R Z4852 u38 38) u76 76),Z788,Z788⟩,⟨Z1826,(R Z5377 u90 90),Z1826,Z1826⟩,⟨(R (R Z2767 u118 118) u125 125),Z6931,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4239 u22 22) u53 53),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),Z4979,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u71 Z2019 71),(R Z5532 u38 38),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7154 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z370 71),Z4439,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z5108 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5715 u38 38),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z7385,Z3519,Z3519⟩⟩,⟨⟨Z631,(R Z4746 u76 76),Z631,Z631⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5248 u22 22),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2501 u108 108),(R Z6789 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3760,(R Z7614 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R Z4904 u22 22) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1857 98),Z5421,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2885 56),Z6985,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z295,(R Z4284 u90 90),Z295,Z295⟩,⟨Z1105,(R Z5007 u38 38),Z1105,Z1105⟩,⟨Z2078,(R Z5582 u53 53),Z2078,Z2078⟩,⟨Z3376,Z7216,Z3376,Z3376⟩⟩,⟨⟨Z440,(R Z4523 u38 38),Z440,Z440⟩,⟨Z1369,(R (R Z5140 u38 38) u84 84),Z1369,Z1369⟩,⟨(R u126 Z2377 126),(R Z5779 u53 53),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3591,(R Z7440 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4770 u22 22) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u95 Z1642 95),(R Z5285 u22 22),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u114 (R u98 Z2589 98) 114),Z6816,(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,⟨Z3860,(R Z7714 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4144 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z919,(R Z4927 u22 22),Z919,Z919⟩,⟨Z1919,(R Z5456 u38 38),Z1919,Z1919⟩,⟨(R u57 Z3020 57),Z7042,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4331,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5057 u22 22) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5613 u53 53),Z2136,Z2136⟩,⟨Z3428,Z7294,Z3428,Z3428⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4623,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5193 u22 22) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6721 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3649,(R Z7497 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z699,(R (R Z4792 u76 76) u90 90),Z699,Z699⟩,⟨(R u65 Z1701 65),(R Z5327 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,Z6867,Z2643,Z2643⟩,⟨(R (R Z3982 u22 22) u76 76),(R Z7768 u28 28),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4200 u22 22),Z163,Z163⟩,⟨Z969,Z4952,Z969,Z969⟩,⟨(R u7 Z1981 7),Z5501,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3209 126),(R Z7078 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4384,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1189 56),(R (R Z5083 u84 84) u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z5665,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3469,Z7331,Z3469,Z3469⟩⟩,⟨⟨Z553,(R Z4695 u53 53),Z553,Z553⟩,⟨(R u126 Z1536 126),(R Z5215 u22 22),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z6753,Z2454,Z2454⟩,⟨Z3713,Z7564,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4822 u53 53) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1760 98),(R Z5350 u90 90),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2675,Z6895,Z2675,Z2675⟩,(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4059 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,(R Z4860 u76 76),Z800,Z800⟩,⟨Z1836,(R Z5392 u90 90),Z1836,Z1836⟩,⟨Z2825,(R Z6936 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z269 u38 38),(R Z4255 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1056,Z4986,Z1056,Z1056⟩,⟨Z2030,(R Z5540 u38 38),Z2030,Z2030⟩,⟨Z3335,(R Z7169 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),Z4463,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5117 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,(R Z5730 u38 38),Z2323,Z2323⟩,⟨Z3550,Z7400,Z3550,Z3550⟩⟩,⟨⟨Z646,(R (R (R Z4752 u76 76) u84 84) u90 90),Z646,Z646⟩,⟨Z1606,(R (R Z5254 u22 22) u53 53),Z1606,Z1606⟩,⟨(R Z2505 u108 108),(R Z6796 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3784,(R Z7627 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4107 u53 53),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4908 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5431,Z1871,Z1871⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6999 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4298 u53 53) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1113,Z5014,Z1113,Z1113⟩,⟨(R Z2082 u120 120),Z5591,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩,⟨⟨Z456,(R (R Z4540 u38 38) u53 53),Z456,Z456⟩,⟨Z1375,(R (R Z5146 u38 38) u84 84),Z1375,Z1375⟩,⟨(R u126 Z2386 126),(R Z5819 u53 53),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R (R Z7449 u28 28) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z680,(R (R Z4774 u22 22) u76 76),Z680,Z680⟩,⟨Z1649,(R Z5305 u22 22),Z1649,Z1649⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6832,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3864,(R Z7728 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R Z4935 u22 22),Z928,Z928⟩,⟨Z1923,(R Z5462 u38 38),Z1923,Z1923⟩,⟨(R (R Z3092 u58 58) u64 64),Z7054,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4342,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z5065 u22 22) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z5630,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨Z3437,Z7301,Z3437,Z3437⟩⟩,⟨⟨(R Z515 u43 43),Z4632,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z5197 u22 22) u38 38) u90 90),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2430 127),Z6732,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3658,Z7515,Z3658,Z3658⟩⟩,⟨⟨Z703,(R Z4801 u76 76),Z703,Z703⟩,⟨(R u114 (R u98 Z1741 98) 114),(R Z5332 u90 90),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2651,(R Z6878 u108 108),Z2651,Z2651⟩,⟨(R (R Z3988 u76 76) u90 90),Z7825,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4208 u22 22),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z976,Z4956,Z976,Z976⟩,⟨(R u7 Z1990 7),Z5511,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u95 Z3247 95) 127),Z7090,(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4403,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z5089 u84 84),Z1210,Z1210⟩,⟨Z2255,Z5680,Z2255,Z2255⟩,⟨Z3475,Z7338,Z3475,Z3475⟩⟩,⟨⟨Z561,(R Z4716 u53 53),Z561,Z561⟩,⟨(R Z1547 u90 90),(R Z5223 u22 22),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2472,(R Z6760 u108 108),Z2472,Z2472⟩,⟨Z3729,Z7581,Z3729,Z3729⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4830 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1789 u43 43),(R Z5356 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2685 56),Z6899,(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4036 u53 53) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,(R Z4839 u76 76),Z770,Z770⟩,⟨(R u107 Z1805 107),(R (R Z5365 u38 38) u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u114 Z2706 114),Z6919,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z194,(R Z4223 u22 22),Z194,Z194⟩,⟨Z986,Z4966,Z986,Z986⟩,⟨(R u7 Z1997 7),(R Z5521 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7124 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4422,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),(R Z5095 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2260,Z5691,Z2260,Z2260⟩,⟨Z3500,(R Z7357 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z599,(R Z4737 u76 76),Z599,Z599⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5230 u22 22),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2482,(R Z6775 u108 108),Z2482,Z2482⟩,⟨Z3741,(R Z7591 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,(R Z4876 u76 76),Z808,Z808⟩,⟨(R Z1844 u34 34),(R Z5401 u90 90),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u127 Z2865 127),Z6952,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z287,(R Z4264 u90 90),Z287,Z287⟩,⟨Z1070,Z4994,Z1070,Z1070⟩,⟨(R Z2052 u38 38),Z5559,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3352,(R Z7192 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),Z4487,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5128 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,(R Z5745 u38 38),Z2336,Z2336⟩,⟨Z3569,(R Z7413 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z652,(R (R (R Z4757 u38 38) u76 76) u84 84),Z652,Z652⟩,⟨(R u95 Z1634 95),(R (R (R Z5264 u22 22) u38 38) u53 53),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6804,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3829,Z7668,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4126 u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z4914 u84 84),Z859,Z859⟩,⟨Z1900,Z5444,Z1900,Z1900⟩,⟨(R u57 Z2945 57),Z7020,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4316,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1125 u118 118),Z5031,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),(R Z5600 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,Z7273,Z3412,Z3412⟩⟩,⟨⟨Z473,Z4564,Z473,Z473⟩,⟨(R Z1391 u123 123),(R Z5165 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2394 126),Z5845,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3618,Z7472,Z3618,Z3618⟩⟩,⟨⟨Z685,(R (R Z4784 u76 76) u90 90),Z685,Z685⟩,⟨(R u1 Z1672 1),(R (R Z5316 u38 38) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6843 u28 28),Z2632,Z2632⟩,⟨(R Z3895 u76 76),(R (R Z7755 u28 28) u108 108),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4176 u53 53) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,(R (R Z4941 u38 38) u90 90),Z954,Z954⟩,⟨(R u98 Z1957 98),Z5471,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),Z7068,(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4355 u53 53),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5074 u84 84) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u107 Z2226 107),(R Z5653 u38 38),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3446,Z7321,Z3446,Z3446⟩⟩,⟨⟨(R u107 Z535 107),Z4644,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u95 Z1484 95),(R (R (R Z5204 u22 22) u53 53) u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u127 Z2437 127),(R Z6738 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3690,(R (R Z7527 u28 28) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z714 7),(R Z4811 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z5340 u90 90),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R Z2661 u123 123),Z6886,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨(R Z3996 u76 76),(R Z7837 u108 108),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4050 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z779,(R (R Z4845 u53 53) u76 76),Z779,Z779⟩,⟨Z1823,(R (R Z5371 u38 38) u90 90),Z1823,Z1823⟩,⟨Z2761,Z6926,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4228 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z4971,Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z5527,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,(R Z7134 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z367 71),Z4431,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R Z5104 u38 38) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2267 u43 43),(R Z5710 u38 38),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3506,Z7378,Z3506,Z3506⟩⟩,⟨⟨Z621,(R Z4741 u76 76),Z621,Z621⟩,⟨(R u95 Z1591 95),(R Z5239 u22 22),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2490,(R Z6783 u28 28),Z2490,Z2490⟩,⟨Z3756,(R Z7595 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R Z4885 u53 53) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1850,Z5418,Z1850,Z1850⟩,⟨(R Z2874 u120 120),(R Z6967 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z292,(R Z4275 u90 90),Z292,Z292⟩,⟨Z1075,Z5000,Z1075,Z1075⟩,⟨Z2071,(R Z5568 u53 53),Z2071,Z2071⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),Z4508,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5134 u53 53) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2345 u125 125),Z5769,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3575,Z7427,Z3575,Z3575⟩⟩,⟨⟨Z663,(R (R (R Z4764 u53 53) u76 76) u84 84),Z663,Z663⟩,⟨(R u95 Z1639 95),(R Z5272 u22 22),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u121 Z2548 121),Z6813,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3854,(R (R Z7693 u28 28) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4135 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z909 114),(R (R Z4921 u22 22) u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1909,(R Z5450 u53 53),Z1909,Z1909⟩,⟨(R u121 Z2962 121),Z7037,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4324,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5609,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3424,(R Z7287 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4576 u53 53),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5174 u53 53) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2423 u43 43),Z6714,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3644,(R Z7491 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z690,(R (R (R Z4788 u38 38) u76 76) u90 90),Z690,Z690⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5322 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2638,Z6864,Z2638,Z2638⟩,⟨(R Z3975 u76 76),(R (R Z7764 u28 28) u108 108),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨Z160,(R Z4195 u22 22),Z160,Z160⟩,⟨(R Z966 u84 84),(R Z4947 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1968 98),Z5486,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7072 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4379 u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5078 u84 84) u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z5659 u38 38) u53 53),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3454,Z7327,Z3454,Z3454⟩⟩,⟨⟨Z548,Z4666,Z548,Z548⟩,⟨(R Z1498 u125 125),(R (R Z5211 u22 22) u38 38),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2441 127),Z6749,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3708,(R Z7557 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z733 71),(R Z4816 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1756 98),(R Z5345 u90 90),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2666,Z6890,Z2666,Z2666⟩,(R (R Z4007 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4055 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z794,(R (R Z4854 u38 38) u76 76),Z794,Z794⟩,⟨Z1827,(R (R Z5378 u53 53) u90 90),Z1827,Z1827⟩,⟨(R (R Z2769 u118 118) u125 125),Z6932,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4240 u22 22) u53 53),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,Z4981,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z5534 u38 38),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7163 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z386,Z4443,Z386,Z386⟩,⟨(R u121 Z1274 121),(R (R Z5111 u53 53) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5725 u38 38),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,(R Z7388 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z632,(R (R Z4747 u53 53) u76 76),Z632,Z632⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5250 u22 22),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2502 u108 108),Z6791,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3762,Z7616,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4095,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R Z4905 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1860 98),Z5423,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u56 Z2888 56),(R Z6994 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z296,(R Z4288 u90 90),Z296,Z296⟩,⟨Z1107,(R (R Z5008 u38 38) u53 53),Z1107,Z1107⟩,⟨(R Z2079 u120 120),(R Z5587 u38 38),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3378,(R Z7217 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z446,(R Z4526 u38 38),Z446,Z446⟩,⟨Z1370,(R (R Z5141 u38 38) u84 84),Z1370,Z1370⟩,⟨(R u126 Z2380 126),Z5781,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3593,Z7442,Z3593,Z3593⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4771 u22 22) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1643,(R (R Z5288 u22 22) u53 53),Z1643,Z1643⟩,⟨(R u114 Z2590 114),Z6818,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3861,Z7716,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4146 u38 38) u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z922,(R Z4929 u22 22),Z922,Z922⟩,⟨Z1920,(R Z5457 u38 38),Z1920,Z1920⟩,⟨(R u57 Z3022 57),(R Z7043 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4332,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5061 u22 22) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z5615,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨Z3430,Z7295,Z3430,Z3430⟩⟩,⟨⟨Z493,Z4624,Z493,Z493⟩,⟨Z1447,(R (R Z5194 u22 22) u90 90),Z1447,Z1447⟩,⟨(R (R Z2427 u43 43) u63 63),Z6724,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3651,Z7498,Z3651,Z3651⟩⟩,⟨⟨Z700,(R (R Z4794 u76 76) u90 90),Z700,Z700⟩,⟨(R u65 Z1703 65),(R Z5328 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R Z6870 u108 108),Z2645,Z2645⟩,⟨(R (R Z3983 u22 22) u76 76),(R Z7819 u108 108),(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨Z164,(R Z4203 u22 22),Z164,Z164⟩,⟨Z971,Z4953,Z971,Z971⟩,⟨(R u7 Z1984 7),(R Z5504 u53 53),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7080,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4391,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5667,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3470,Z7332,Z3470,Z3470⟩⟩,⟨⟨Z555,Z4703,Z555,Z555⟩,⟨(R u126 Z1541 126),(R Z5217 u22 22),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,(R Z6754 u28 28),Z2459,Z2459⟩,⟨Z3715,(R Z7568 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z742 71),(R Z4824 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5352 u38 38) u90 90),Z1765,Z1765⟩,⟨Z2676,Z6896,Z2676,Z2676⟩,(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,(R Z4861 u76 76),Z804,Z804⟩,⟨Z1837,(R (R Z5393 u53 53) u90 90),Z1837,Z1837⟩,⟨(R u56 Z2832 56),Z6939,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4256 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1058,(R Z4987 u53 53),Z1058,Z1058⟩,⟨(R u56 Z2036 56),Z5543,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3337,Z7176,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),Z4474,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5119 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2326,(R Z5733 u38 38),Z2326,Z2326⟩,⟨Z3563,Z7404,Z3563,Z3563⟩⟩,⟨⟨Z647,(R (R Z4753 u76 76) u84 84),Z647,Z647⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5256 u22 22),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2506 u108 108),Z6799,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3789,(R Z7628 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z4909 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5433,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 Z2897 56),Z7016,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4300 u53 53) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,Z5016,Z1114,Z1114⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨Z3385,(R Z7244 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z459,(R Z4547 u38 38),Z459,Z459⟩,⟨(R u95 Z1378 95),(R Z5149 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2388 126),Z5821,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3614,(R Z7451 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z681,(R (R Z4776 u22 22) u76 76),Z681,Z681⟩,⟨Z1650,(R (R Z5308 u22 22) u53 53),Z1650,Z1650⟩,⟨Z2613,Z6834,Z2613,Z2613⟩,⟨Z3866,(R Z7749 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z4937 u90 90),Z935,Z935⟩,⟨(R u98 Z1951 98),Z5465,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7055,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4343,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R Z5066 u22 22) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u98 Z2167 98),(R Z5634 u53 53),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3439,Z7302,Z3439,Z3439⟩⟩,⟨⟨(R Z517 u43 43),(R Z4634 u53 53),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5198 u22 22) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6733,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3663,(R Z7518 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z704,(R (R Z4802 u38 38) u76 76),Z704,Z704⟩,⟨(R u98 Z1743 98),(R Z5333 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2652,(R Z6879 u108 108),Z2652,Z2652⟩,⟨(R Z3990 u76 76),(R Z7827 u108 108),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4211 u22 22) u38 38),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z977,Z4958,Z977,Z977⟩,⟨(R u7 Z1992 7),Z5513,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7096,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4407 u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R Z5090 u84 84),Z1222,Z1222⟩,⟨Z2256,Z5682,Z2256,Z2256⟩,⟨Z3489,Z7340,Z3489,Z3489⟩⟩,⟨⟨Z564,(R (R Z4733 u76 76) u84 84),Z564,Z564⟩,⟨(R u95 Z1580 95),(R (R Z5224 u22 22) u38 38),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6764,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3733,Z7583,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z749 71),(R Z4831 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),(R Z5358 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2686,Z6900,Z2686,Z2686⟩,(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4042 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,(R Z4841 u76 76),Z771,Z771⟩,⟨(R u107 Z1808 107),(R (R Z5366 u38 38) u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6920,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4224 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z989,Z4967,Z989,Z989⟩,⟨(R u71 Z2007 71),Z5522,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3302 126),(R Z7131 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4424,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5097 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2261,Z5700,Z2261,Z2261⟩,⟨Z3501,(R (R Z7358 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z609,(R Z4738 u76 76),Z609,Z609⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5233 u22 22),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2484,Z6779,Z2484,Z2484⟩,⟨Z3750,(R Z7592 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4071,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z809 u76 76),(R (R Z4879 u53 53) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u98 Z1845 98),(R (R Z5408 u53 53) u90 90),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u127 Z2866 127),(R Z6961 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z288,(R Z4268 u90 90),Z288,Z288⟩,⟨Z1072,Z4995,Z1072,Z1072⟩,⟨Z2058,(R Z5562 u53 53),Z2058,Z2058⟩,⟨Z3353,Z7195,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),Z4488,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5130 u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,(R (R Z5748 u38 38) u53 53),Z2339,Z2339⟩,⟨Z3570,Z7416,Z3570,Z3570⟩⟩,⟨⟨Z653,(R (R Z4758 u76 76) u84 84),Z653,Z653⟩,⟨(R u95 Z1635 95),(R (R Z5266 u22 22) u38 38),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6807,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3830,Z7676,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4127 u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z4916 u84 84),Z864,Z864⟩,⟨Z1902,Z5446,Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z7023 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4319,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u118 118),Z5034,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2119 121),(R Z5603 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,(R Z7274 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z484,Z4570,Z484,Z484⟩,⟨Z1427,(R Z5167 u84 84),Z1427,Z1427⟩,⟨Z2396,(R Z5848 u53 53),Z2396,Z2396⟩,⟨Z3619,(R Z7479 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z686,(R (R Z4785 u76 76) u90 90),Z686,Z686⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5317 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2634,(R (R Z6844 u28 28) u108 108),Z2634,Z2634⟩,⟨(R Z3903 u84 84),(R Z7757 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z4942 u90 90),Z958,Z958⟩,⟨Z1959,Z5481,Z1959,Z1959⟩,⟨(R (R Z3119 u122 122) u123 123),Z7069,(R (R Z3119 u122 122) u123 123),(R (R Z3119 u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4363,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2228 107),(R Z5655 u38 38),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3449,(R Z7322 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u107 Z538 107),Z4654,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u95 Z1485 95),(R (R Z5206 u22 22) u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u107 Z2438 107),Z6743,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3691,(R Z7529 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z716 7),(R Z4813 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 (R u98 Z1752 98) 114),(R (R Z5341 u38 38) u90 90),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R Z2663 u123 123),Z6887,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨(R Z4002 u76 76),(R Z7843 u108 108),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4051 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z780,(R Z4847 u76 76),Z780,Z780⟩,⟨Z1824,(R Z5374 u90 90),Z1824,Z1824⟩,⟨Z2764,Z6927,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4235 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u22 22),Z4972,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2016 71),(R Z5528 u53 53),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7135 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z368 71),Z4432,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R Z5105 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z5712 u38 38),Z2295,Z2295⟩,⟨Z3512,Z7383,Z3512,Z3512⟩⟩,⟨⟨Z625,(R Z4743 u76 76),Z625,Z625⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5245 u22 22),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2495,Z6786,Z2495,Z2495⟩,⟨Z3757,(R Z7596 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4887 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,Z5419,Z1854,Z1854⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6972 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z293,(R Z4276 u90 90),Z293,Z293⟩,⟨Z1103,(R Z5002 u38 38),Z1103,Z1103⟩,⟨Z2074,Z5570,Z2074,Z2074⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R Z4515 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5136 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),(R Z5770 u53 53),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3579,(R Z7434 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4766 u76 76) u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u95 Z1640 95),(R (R Z5273 u22 22) u53 53),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u121 Z2550 121),(R Z6814 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3858,(R Z7695 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4138 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4922 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1911,Z5452,Z1911,Z1911⟩,⟨(R u121 Z2963 121),Z7038,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4327 u38 38),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5049,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5610,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7288 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4582,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5185 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2424 u43 43) u63 63),Z6715,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3645,Z7494,Z3645,Z3645⟩⟩,⟨⟨Z692,(R (R Z4789 u76 76) u90 90),Z692,Z692⟩,⟨(R u65 Z1698 65),(R (R Z5323 u53 53) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,(R Z6865 u108 108),Z2640,Z2640⟩,⟨(R Z3976 u76 76),(R (R Z7765 u28 28) u108 108),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z161,(R Z4196 u22 22),Z161,Z161⟩,⟨(R Z967 u84 84),(R (R Z4948 u53 53) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1974 u118 118),Z5489,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3202 126),Z7075,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4382,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R (R Z5080 u84 84) u90 90),Z1182,Z1182⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z5661 u38 38),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3456,(R Z7328 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z550,Z4667,Z550,Z550⟩,⟨(R u126 Z1530 126),(R Z5212 u22 22),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6750,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3710,Z7559,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z736 71),(R Z4818 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z5347 u90 90),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u56 Z2671 56),(R Z6891 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4008 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4056 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,(R (R (R Z4855 u38 38) u53 53) u76 76),Z798,Z798⟩,⟨Z1828,(R Z5380 u90 90),Z1828,Z1828⟩,⟨(R (R Z2770 u118 118) u125 125),Z6933,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R Z4247 u22 22),Z247,Z247⟩,⟨Z1053,Z4983,Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R Z5535 u38 38),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z7165,Z3326,Z3326⟩⟩,⟨⟨Z387,Z4451,Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5113 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5727 u38 38),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,(R Z7393 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z635,(R Z4749 u76 76),Z635,Z635⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5251 u22 22),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2503 u108 108),Z6793,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3763,(R Z7623 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4096,Z35,Z35⟩,⟨(R u65 Z845 65),(R Z4906 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,Z5424,Z1863,Z1863⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z6996 u28 28),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z298,(R Z4295 u90 90),Z298,Z298⟩,⟨Z1108,(R Z5010 u38 38),Z1108,Z1108⟩,⟨(R Z2080 u120 120),Z5588,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3380,Z7220,Z3380,Z3380⟩⟩,⟨⟨Z452,(R Z4535 u38 38),Z452,Z452⟩,⟨(R u95 Z1372 95),(R (R Z5143 u38 38) u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u126 Z2382 126),(R Z5784 u53 53),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3595,(R Z7446 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4772 u22 22) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1644,(R Z5290 u22 22),Z1644,Z1644⟩,⟨(R u114 (R u98 Z2596 98) 114),(R Z6825 u108 108),(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,⟨Z3862,(R Z7723 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4148 u38 38) u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z924,(R Z4932 u22 22),Z924,Z924⟩,⟨Z1921,(R Z5459 u38 38),Z1921,Z1921⟩,⟨(R u57 Z3033 57),(R Z7049 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4339,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5625,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3433,(R Z7297 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z499,Z4630,Z499,Z499⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5195 u22 22) u90 90),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u107 Z2428 107),(R Z6727 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3653,Z7499,Z3653,Z3653⟩⟩,⟨⟨Z701,(R (R (R Z4795 u53 53) u76 76) u90 90),Z701,Z701⟩,⟨(R u65 Z1704 65),(R (R Z5329 u38 38) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R Z6874 u108 108),Z2646,Z2646⟩,⟨(R (R Z3984 u22 22) u76 76),Z7821,(R (R Z3984 u22 22) u76 76),(R (R Z3984 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨Z165,(R Z4206 u22 22),Z165,Z165⟩,⟨Z973,Z4954,Z973,Z973⟩,⟨(R u7 Z1986 7),Z5509,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3245 127),Z7082,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4392,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1200 56),(R (R Z5086 u84 84) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2253,(R Z5668 u53 53),Z2253,Z2253⟩,⟨Z3471,(R Z7333 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z557,Z4704,Z557,Z557⟩,⟨(R u126 Z1542 126),(R (R Z5218 u22 22) u53 53),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2461,Z6757,Z2461,Z2461⟩,⟨Z3725,Z7572,Z3725,Z3725⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4826 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1787 u43 43),(R Z5353 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2683 56),(R Z6897 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z805 u76 76),(R Z4863 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1838,(R Z5395 u90 90),Z1838,Z1838⟩,⟨(R (R Z2851 u53 53) u63 63),Z6940,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4259 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1060,Z4989,Z1060,Z1060⟩,⟨(R u56 Z2038 56),Z5544,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3339,Z7181,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),Z4475,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),(R Z5120 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,(R (R Z5734 u38 38) u53 53),Z2330,Z2330⟩,⟨Z3564,(R Z7407 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z649,(R (R Z4754 u76 76) u84 84),Z649,Z649⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5258 u22 22) u38 38),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2507,Z6801,Z2507,Z2507⟩,⟨Z3792,Z7630,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4115,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R Z4910 u38 38) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5435,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7017,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4307 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1116,(R Z5017 u53 53),Z1116,Z1116⟩,⟨(R u57 Z2089 57),(R Z5594 u53 53),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,(R Z7250 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z460,Z4558,Z460,Z460⟩,⟨(R u95 Z1379 95),(R Z5150 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 Z2390 126),(R Z5828 u53 53),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3615,(R Z7452 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z682,(R (R Z4777 u22 22) u76 76),Z682,Z682⟩,⟨Z1651,(R Z5313 u90 90),Z1651,Z1651⟩,⟨Z2619,(R Z6835 u108 108),Z2619,Z2619⟩,⟨Z3868,(R (R Z7750 u28 28) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R Z4938 u90 90),Z938,Z938⟩,⟨Z1952,Z5466,Z1952,Z1952⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7058 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4344,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u98 Z2171 98),Z5636,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3441,(R Z7303 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z518 u43 43),(R Z4635 u53 53),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u95 Z1475 95),(R (R Z5200 u22 22) u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6734,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3665,Z7520,Z3665,Z3665⟩⟩,⟨⟨Z705,(R Z4803 u76 76),Z705,Z705⟩,⟨(R u114 (R u98 Z1744 98) 114),(R Z5335 u90 90),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2655,Z6881,Z2655,Z2655⟩,⟨(R Z3992 u76 76),(R Z7828 u108 108),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4212 u22 22) u38 38),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z980,Z4959,Z980,Z980⟩,⟨(R u7 Z1993 7),Z5514,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7097 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4408 u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R (R Z5091 u38 38) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2257,Z5685,Z2257,Z2257⟩,⟨Z3491,Z7346,Z3491,Z3491⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4734 u22 22) u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u95 Z1581 95),(R Z5225 u22 22),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6767,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3735,(R Z7584 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4834 u53 53) u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1791 u43 43),(R (R Z5359 u53 53) u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u114 Z2694 114),Z6905,(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z4023 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34664 ok34664)
