import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s35627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981870489734168604) (lf 1044946171204403274) (lf 57349)) (node (lf 14966579355) (lf 9150422815860589019164) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 8486511180285328752694) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047028777) (lf 909804096448970764) (lf 7047028777) (lf 7047028777))) (node (node (lf 1138699) (lf 102258474123275) (lf 1138699) (lf 1138699)) (node (lf 57727112241189) (lf 1035927976698888232) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 981896882375311432) (lf 5436465223) (lf 5436465223)) (node (lf 17248936159) (lf 7674593214670058078230) (lf 17248936159) (lf 17248936159))) (node (node (lf 9731940489) (lf 1035930175722176523) (lf 9731940489) (lf 9731940489)) (node (lf 35737416572945) (lf 954865387127341114) (lf 35737416572945) (lf 35737416572945)) (node (lf 14899888278) (lf 6051198663690790535176) (lf 14899888278) (lf 14899888278)) (node (lf 3195173) (lf 6125057710773940551712) (lf 3195173) (lf 3195173))) (node (node (lf 87970997764232) (lf 1117012563684425818) (lf 87970997764232) (lf 87970997764232)) (node (lf 12684992669) (lf 112163608395828) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 8781559980984648679432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227993) (lf 7453376409769309945894) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335429) (lf 9328558120) (lf 1335429) (lf 1335429)) (node (lf 12953329821) (lf 1008918477186793500) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 8486403096093294919738) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 693635712381304852) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 126452897726516) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 128655745876008) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 1053968770064498760) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 8560199059796312801302) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 1035933476740448320) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 1035937877001551944) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 6493947543058389352456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 7453277327278972731424) (lf 3178801) (lf 3178801))) (node (node (lf 6862900449933387776138) (lf 864776894657396764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 128657088217140) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005126304) (lf 7674512144379207122956) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3539297) (lf 909828291207708714) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483101701) (lf 123154631229480) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 9150620974244193681436) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 1053965470590042170) (lf 128107132035209) (lf 128107132035209)) (node (lf 860241) (lf 7453232284685629177876) (lf 860241) (lf 860241))) (node (node (lf 647179) (lf 112162400288779) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 128657088217128) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 1117019165116268646) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293453) (lf 6125057707475405668378) (lf 3293453) (lf 3293453))) (node (node (lf 10182836931262867980292) (lf 1117002668079775816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639155) (lf 1035951071141085280) (lf 12416639155) (lf 12416639155)) (node (lf 14832853149) (lf 738665111585325064) (lf 14832853149) (lf 14832853149)) (node (lf 3473723) (lf 7674593222366639472676) (lf 3473723) (lf 3473723))) (node (node (lf 88521223397517) (lf 1035922482765021212) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 8043618185729653817398) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638225061) (lf 693631314334793740) (lf 15638225061) (lf 15638225061)) (node (lf 3424633) (lf 8560181059691454447664) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 116559776374868) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 105557411659816) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478226456714) (lf 1117004870659801152) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147447) (lf 909808494495481876) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 123156845822004) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 9150621008329054142554) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 8560054946807259938842) (lf 3326231) (lf 3326231))) (node (node (lf 1302679) (lf 1008922874092453972) (lf 1302679) (lf 1302679)) (node (lf 172627285393450) (lf 900822184887795764) (lf 172627285393450) (lf 172627285393450)) (node (lf 123710025195727) (lf 7674638242969750470664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342663) (lf 8560289139485441769508) (lf 3342663) (lf 3342663))) (node (node (lf 8117414157133615939724) (lf 7379517370382741323804) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13758963907) (lf 9150485880549023481910) (lf 13758963907) (lf 13758963907)) (node (lf 128108608413863) (lf 747674509863337996) (lf 128108608413863) (lf 128108608413863)) (node (lf 94568470110236) (lf 1071967774337515594) (lf 94568470110236) (lf 94568470110236))))) (node (node (node (node (lf 548869) (lf 1008892084880637963) (lf 1071971067906162768) (lf 548869)) (node (lf 1318945) (lf 8265006121918684200988) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347334) (lf 1117021362663129142) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835915977) (lf 936825694213242892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 614411) (lf 105562444922932) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 900822184887795752) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 8043735289215570313288) (lf 6375989323) (lf 6375989323)) (node (lf 17181819102) (lf 7453277321781414592534) (lf 17181819102) (lf 17181819102))) (node (node (lf 10805715081) (lf 1116994970222805003) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 1116994973712973882) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 7674512142180183867400) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 7674584212968361459744) (lf 3211559) (lf 3211559))) (node (node (lf 101165808386184) (lf 1117015861950873696) (lf 101165808386184) (lf 101165808386184)) (node (lf 1581243) (lf 1035937872303685684) (lf 1581243) (lf 1581243)) (node (lf 12986944728738332016672) (lf 1044909887320686600) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440987) (lf 7674755353052736733222) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 102263909990440) (lf 1335431) (lf 1335431)) (node (lf 123708011454621) (lf 8043735265026314502172) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745161) (lf 1008918479200059450) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943847) (lf 828750302298767380) (lf 16040943847) (lf 16040943847))) (node (node (lf 112711552835717) (lf 15704612916) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082649251) (lf 1035937872303685672) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750412361) (lf 1008922878454530132) (lf 53331750412361) (lf 53331750412361)) (node (lf 3547567) (lf 8781587010278994346006) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 112163608911944) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 119860459044954) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 8559982879317617229832) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391797) (lf 101165807894560) (lf 3391797) (lf 3391797))) (node (node (lf 8043618172539877081226) (lf 981870486713860124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559225) (lf 128657490919476) (lf 12953559225) (lf 12953559225)) (node (lf 6913024067) (lf 8781316788803793485836) (lf 6913024067) (lf 6913024067)) (node (lf 3285391) (lf 8191264189316566958122) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 11543150603) (lf 9463472261) (lf 9463472261)) (node (lf 15235080355) (lf 102266124582952) (lf 15235080355) (lf 15235080355)) (node (lf 1486237360290619402) (lf 918844288031850560) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1657385142991847472) (lf 7453250299084138692628) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 647215) (lf 954863185889493046) (lf 647215) (lf 647215)) (node (lf 103915728511117) (lf 1117012562409111592) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229187940496) (lf 1053962173799940180) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244303) (lf 828753601236353050) (lf 3244303) (lf 3244303))) (node (node (lf 14295408787) (lf 119860458774618) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 136355146727544) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 7453232278088559411208) (lf 14832804045) (lf 14832804045)) (node (lf 3375425) (lf 828759099465662500) (lf 3375425) (lf 3375425))) (node (node (lf 103914386186389) (lf 837755296490618908) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602263833815416992) (lf 918839889314185270) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 6125039685380314759180) (lf 1892455) (lf 1892455)) (node (lf 3539321) (lf 8560199074089963962416) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1237127) (lf 119858311290970) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 119852807651368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 1053958873922830400) (lf 121510062301387) (lf 121510062301387)) (node (lf 206716307161192) (lf 8560226080294565445652) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7600842271574581133446) (lf 864793392365174842) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450159) (lf 837769597792239670) (lf 1450159) (lf 1450159)) (node (lf 1531272257522515988) (lf 1117021365884354662) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277083) (lf 909828290133966874) (lf 3277083) (lf 3277083))) (node (node (lf 12282224791) (lf 128657088667732) (lf 12282224791) (lf 12282224791)) (node (lf 12685107371) (lf 1008908577555300404) (lf 12685107371) (lf 12685107371)) (node (lf 15101321423) (lf 909828288926007304) (lf 15101321423) (lf 15101321423)) (node (lf 3244363) (lf 7305703377987562766374) (lf 3244363) (lf 3244363))) (node (node (lf 2214846491) (lf 8264961085922410414108) (lf 2214846491) (lf 2214846491)) (node (lf 1745091) (lf 1035940076695896118) (lf 1745091) (lf 1745091)) (node (lf 131407143297191) (lf 7453277316283856453644) (lf 131407143297191) (lf 131407143297191)) (node (lf 819740903148535836) (lf 1044957171689521246) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 548875) (lf 128653330571292) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 918844285615931420) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15503777987) (lf 8043645209526441345082) (lf 15503777987) (lf 15503777987)) (node (lf 131407411962027) (lf 7674521155976508391444) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1663115) (lf 13691346996) (lf 1663115) (lf 1663115)) (node (lf 10920940892388331929636) (lf 1008908577555300392) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449862223) (lf 9150539933640156676168) (lf 7449862223) (lf 7449862223)) (node (lf 17249018081) (lf 909828289865531414) (lf 17249018081) (lf 17249018081))) (node (node (lf 14027071633) (lf 112163071459339) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 1008911881190768704) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549291054346960968) (lf 7453160220494521352200) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3326247) (lf 828753601639006240) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 1117019159478976523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550856879) (lf 119860458373172) (lf 12550856879) (lf 12550856879)) (node (lf 141302345490641) (lf 5903624713299868942348) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211615) (lf 8781559997477323096102) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597579) (lf 109960491499560) (lf 1597579) (lf 1597579)) (node (lf 123708011454609) (lf 9150539909450900865052) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638012103) (lf 8265096210403906191418) (lf 15638012103) (lf 15638012103)) (node (lf 16040943791) (lf 720657310145576980) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046280383705464964) (lf 837769590141796363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 119860458373160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750363153) (lf 1008926176989413466) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227913) (lf 6051252716781923729434) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 981894679258415176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 1008922876307046484) (lf 169328347856916) (lf 169328347856916)) (node (lf 999920078253867210) (lf 7305631303900850290696) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522869) (lf 7674755349754201849888) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 1116978477548240924) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526433) (lf 1117015860944044084) (lf 12953526433) (lf 12953526433)) (node (lf 1859779) (lf 8559964867118130970636) (lf 1859779) (lf 1859779)) (node (lf 3482023) (lf 891813893100847152) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 102266124582923) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 116559775957032) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 8486403099391829803072) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 8560081965106489327636) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 1008906378532012043) (lf 1302673) (lf 1302673)) (node (lf 846773498580123788) (lf 136355146301480) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1745107) (lf 9150593983432754987092) (lf 1745107) (lf 1745107)) (node (lf 3178773) (lf 8560036932408750424090) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 15705145483) (lf 1237015) (lf 1237015)) (node (lf 12282290327) (lf 112162400288820) (lf 12282290327) (lf 12282290327)) (node (lf 1826911) (lf 8560036922513145774088) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 909828290805055524) (lf 3506497) (lf 3506497))) (node (node (lf 88521223348365) (lf 954848888547082268) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 8486367065097252634678) (lf 1663171) (lf 1663171)) (node (lf 61029808136231) (lf 7674566187574735667212) (lf 61029808136231) (lf 61029808136231)) (node (lf 3383707) (lf 936857586492899398) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740061023700435124228) (lf 126455381057638) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875364007) (lf 136347495333928) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849485) (lf 1053962172457762880) (lf 121509793849485) (lf 121509793849485)) (node (lf 17181909224) (lf 7453178242589612261398) (lf 17181909224) (lf 17181909224))) (node (node (lf 3288473613) (lf 112162668757003) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 954863188104085558) (lf 16040452267) (lf 16040452267)) (node (lf 14295916693) (lf 6051162634893771505672) (lf 14295916693) (lf 14295916693)) (node (lf 3440925) (lf 7453376403172240179226) (lf 3440925) (lf 3440925))) (node (node (lf 10805764233) (lf 1035947770123173978) (lf 10805764233) (lf 10805764233)) (node (lf 12550758555) (lf 900825483422728244) (lf 12550758555) (lf 12550758555)) (node (lf 14967070879) (lf 7453376393276635529224) (lf 14967070879) (lf 14967070879)) (node (lf 3260753) (lf 8560081975002093977638) (lf 3260753) (lf 3260753))) (node (node (lf 6375596059) (lf 7084387479601361141788) (lf 6375596059) (lf 6375596059)) (node (lf 1646725) (lf 8265096208204882935862) (lf 1646725) (lf 1646725)) (node (lf 1071983720075411622) (lf 101164465717260) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 837755296490422283) (lf 8560226107782356140102) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543052295) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 8486403079600620503068) (lf 10805829789) (lf 10805829789)) (node (lf 57729796874311) (lf 918844287629197370) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857656139946) (lf 6493947549655459119124) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1206973497100812292) (lf 119855827861556) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1342097980609806346) (lf 112163071459368) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16040730831) (lf 9150566955237920948296) (lf 16040730831) (lf 16040730831)) (node (lf 3187075) (lf 891795195497594902) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 981890280943468608) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 112163609215048) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 5903651732698609958920) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 747685504979615776) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 94568469299228) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532063) (lf 136353133035572) (lf 1532063) (lf 1532063)) (node (lf 141302345375905) (lf 6493920523659648335884) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408225) (lf 1044926379995103270) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 116557292929064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 9150566931048665137180) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147913) (lf 8265123232001670463546) (lf 128106595147913) (lf 128106595147913)) (node (lf 909361) (lf 7453223277486374420500) (lf 909361) (lf 909361))) (node (node (lf 385041) (lf 900819990092513334) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 136353133035560) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 1035951073288568928) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178765) (lf 7305631313796454940698) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122323) (lf 1035937874518523976) (lf 46732801122323) (lf 46732801122323)) (node (lf 30239992635415) (lf 1008926174841929818) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 828752500516749320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522871) (lf 936836689329520672) (lf 3522871) (lf 3522871))) (node (node (lf 1279039888305635340) (lf 112161730035740) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 17248559265) (lf 7084387493895012302902) (lf 17248559265) (lf 17248559265)) (node (lf 15504007331) (lf 828747003226963980) (lf 15504007331) (lf 15504007331)) (node (lf 3506547) (lf 1044936280431722544) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1220741) (lf 109962706092043) (lf 1220741) (lf 1220741)) (node (lf 94569074278532) (lf 15704883240) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 981896881838440512) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 7453376399873705295892) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1035927979182309430) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 109962706092084) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 8486511200076538052698) (lf 1794259) (lf 1794259)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543))) (node (node (lf 1252030385236402182) (lf 981901276059746388) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 16711688377) (lf 1035927976698888244) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 8560054936911655288840) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 891802892078989348) (lf 3211591) (lf 3211591))) (node (node (lf 121506572181645) (lf 128653329858588) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 8043681236124437119030) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 828753600296828940) (lf 131407277777123) (lf 131407277777123)) (node (lf 85770966990876) (lf 936859785516154954) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 9740205152083120300038) (lf 136350985707640) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1035927981531652230) (lf 112162400288808) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832738445) (lf 9150593972437638709312) (lf 14832738445) (lf 14832738445)) (node (lf 2105565) (lf 7453223278585886048278) (lf 2105565) (lf 2105565))) (node (node (lf 5435957257) (lf 954865384912748602) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 128655075672118) (lf 1450033) (lf 1450033)) (node (lf 14967005335) (lf 7453115184498247565320) (lf 14967005335) (lf 14967005335)) (node (lf 3211553) (lf 8191264180520473935898) (lf 3211553) (lf 3211553))) (node (node (lf 12416458901) (lf 128657490919435) (lf 12416458901) (lf 12416458901)) (node (lf 12685107373) (lf 1008911876090232884) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 8560181037701221892104) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 101166210547750) (lf 3424597) (lf 3424597))) (node (node (lf 1319071) (lf 8043618171436002656284) (lf 1319071) (lf 1319071)) (node (lf 1745029) (lf 8265123229802647207990) (lf 1745029) (lf 1745029)) (node (lf 66527500754985) (lf 891789697939456012) (lf 66527500754985) (lf 66527500754985)) (node (lf 900805696709787676) (lf 936859779073704010) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 90117) (lf 981870486713761803) (lf 1071967769371279434) (lf 90117)) (node (lf 1302679) (lf 7379562406379015110684) (lf 1302679) (lf 1302679)) (node (lf 12027628456416746422278) (lf 1053965470321606710) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500509225) (lf 8191264172823892541452) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 106507) (lf 102263909990452) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 128655074705448) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 1035940077903855688) (lf 6376005711) (lf 6376005711)) (node (lf 2105583) (lf 8560036930209727168534) (lf 2105583) (lf 2105583))) (node (node (lf 10805715085) (lf 128655343173643) (lf 10805715085) (lf 10805715085)) (node (lf 4362477609) (lf 981886984891613242) (lf 4362477609) (lf 4362477609)) (node (lf 14094483606) (lf 6124985639985762959368) (lf 14094483606) (lf 14094483606)) (node (lf 3227941) (lf 6493992592248802672672) (lf 3227941) (lf 3227941))) (node (node (lf 101165808402580) (lf 1035951068658057312) (lf 101165808402580) (lf 101165808402580)) (node (lf 864795044787617948) (lf 954873077803057204) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1585320401457315920) (lf 936823495189987336) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277145) (lf 7674737338654227218470) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597573) (lf 100059182333963) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 1035940074951065628) (lf 15100813469) (lf 15100813469)) (node (lf 57730333810761) (lf 9150485882748046737466) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927759) (lf 8559982885914686996500) (lf 7449927759) (lf 7449927759))) (node (node (lf 112710479126669) (lf 126450682724363) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 112163608395816) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 9150620998433449492552) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 8781559988681230073878) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 128655746490432) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 128656283631688) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350219) (lf 7305604282303086018568) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244337) (lf 7674638256163890004000) (lf 3244337) (lf 3244337))) (node (node (lf 8043492070650799079562) (lf 900805692213231644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475369008) (lf 1117009263874179124) (lf 21475369008) (lf 21475369008)) (node (lf 1153045214564843680) (lf 666609716570521612) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424615) (lf 7453376411968333201450) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 126452897726504) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 1117021360918298652) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747592) (lf 9150593969139103825978) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 860209) (lf 7674593213570546450452) (lf 860209) (lf 860209))) (node (node (lf 385031) (lf 112162400985142) (lf 385031) (lf 385031)) (node (lf 103915460059277) (lf 1117009263874179112) (lf 103915460059277) (lf 103915460059277)) (node (lf 941365585509941392) (lf 136355146989688) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326221) (lf 6493992588950267789338) (lf 3326221) (lf 3326221))) (node (node (lf 10182981046450943836164) (lf 116561923440651) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 128657894244448) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 8191093033839028895752) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 747687704002871332) (lf 3506491) (lf 3506491))) (node (node (lf 103914654638235) (lf 128654404452380) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695665) (lf 8264979114614571089974) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859749) (lf 8559982881516640485388) (lf 1859749) (lf 1859749)) (node (lf 3449251) (lf 7674755358550294872112) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 116559775957003) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 109955995041832) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634058123378647646346) (lf 8043735284817523802176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798647) (lf 8191264177221939052564) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 1116992772475125814) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 126455380754484) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1117021365079048282) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 7453277323980437848090) (lf 3162395) (lf 3162395))) (node (node (lf 1499287) (lf 1035944471588290644) (lf 1499287) (lf 1499287)) (node (lf 172627285393434) (lf 112162668757044) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101321435) (lf 792708307113869320) (lf 15101321435) (lf 15101321435)) (node (lf 3457353) (lf 828755801064947750) (lf 3457353) (lf 3457353))) (node (node (lf 8117414155484147122316) (lf 918834390011133980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646787) (lf 954875283403079734) (lf 1646787) (lf 1646787)) (node (lf 131407143526599) (lf 828755799320117260) (lf 131407143526599) (lf 131407143526599)) (node (lf 85770967089180) (lf 114361558040656) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 286727) (lf 1008892087766876188) (lf 1044957166320730200) (lf 286727)) (node (lf 35736342749213) (lf 8486367050803601473564) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736546106338197510) (lf 7379562422871689527354) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016073) (lf 999876089399148556) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155211) (lf 109960223064116) (lf 1155211) (lf 1155211)) (node (lf 57727649128485) (lf 112162668757032) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 8265096218100487585864) (lf 7449731147) (lf 7449731147)) (node (lf 2105593) (lf 7674638250666331865110) (lf 2105593) (lf 2105593))) (node (node (lf 11879456905) (lf 1116994971498381370) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 900825490133680192) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 666607517547266056) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 738678305724858400) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 1269787) (lf 1269787)) (node (lf 1581239) (lf 128656282812468) (lf 1581239) (lf 1581239)) (node (lf 1585320401054597152) (lf 8560289124092278980616) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490139) (lf 909818390100131878) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 105562176487464) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 8265096193911231774748) (lf 12953329809) (lf 12953329809)) (node (lf 12101532535098593321030) (lf 128656552181818) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131407411994831) (lf 7305631310497920057364) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112711552966797) (lf 136348502523956) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 128656282812456) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465225) (lf 1035944476218802260) (lf 5436465225) (lf 5436465225)) (node (lf 3383707) (lf 999881586957287446) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 954873081225707592) (lf 14161207443) (lf 14161207443)) (node (lf 837769598262853778) (lf 123158993928288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066907) (lf 6051252706886319079432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 1044936279357980704) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 1008892084880736284) (lf 1286173) (lf 1286173)) (node (lf 12953559217) (lf 1117012562409111604) (lf 12953559217) (lf 12953559217)) (node (lf 6913024035) (lf 7305586270103599759372) (lf 6913024035) (lf 6913024035)) (node (lf 3309935) (lf 8560199070791429079082) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 11543863348) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 105564659515432) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 7822320312737077985344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 7453277320681902964756) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 981884780365135883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1035951066443415592) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 7453232287984164061210) (lf 3260687) (lf 3260687))) (node (node (lf 14295474325) (lf 123158993625184) (lf 14295474325) (lf 14295474325)) (node (lf 12282388647) (lf 837769590141796404) (lf 12282388647) (lf 12282388647)) (node (lf 14832803997) (lf 7674593206973476683784) (lf 14832803997) (lf 14832803997)) (node (lf 3408193) (lf 7305703376888051138596) (lf 3408193) (lf 3408193))) (node (node (lf 121506572230805) (lf 864776894657495068) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 7822284278442500816950) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 828750301761896460) (lf 61029942616135) (lf 61029942616135)) (node (lf 3187075) (lf 8781560002974881234992) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 123156845821963) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 123151745187880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 9150539929242110165056) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161176) (lf 8781587009179482718228) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187857) (lf 900822189115768890) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 864791195556511798) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647124) (lf 5460866824533992112136) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326235) (lf 101165405241370) (lf 3326235) (lf 3326235))) (node (node (lf 10805764245) (lf 1117009264881107028) (lf 10805764245) (lf 10805764245)) (node (lf 12685107355) (lf 1035930175722176564) (lf 12685107355) (lf 12685107355)) (node (lf 15101321375) (lf 936849886690279432) (lf 15101321375) (lf 15101321375)) (node (lf 3178833) (lf 7453277330577507614758) (lf 3178833) (lf 3178833))) (node (node (lf 2214846487) (lf 8486322014807327686684) (lf 2214846487) (lf 2214846487)) (node (lf 14295867593) (lf 128656552149046) (lf 14295867593) (lf 14295867593)) (node (lf 1071984270166999238) (lf 7674638245168773726220) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 819740897712504843) (lf 909835982286176326) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 286739) (lf 1116978478555529244) (lf 286739) (lf 286739)) (node (lf 10625756967207516225564) (lf 7822320292945868685340) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8486430125394151096454) (lf 8265006138411358617658) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 8559964871516177481748) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 116557292929076) (lf 1155085) (lf 1155085)) (node (lf 10920940892388331929608) (lf 128655343173672) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14027448523) (lf 8265123239698251857992) (lf 14027448523) (lf 14027448523)) (node (lf 17249018049) (lf 999900282413105174) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 954868683179196480) (lf 14027202705) (lf 14027202705)) (node (lf 105564995960976) (lf 1035933478955040832) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549304248956297288) (lf 7674521149379438624776) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3424553) (lf 7305658338692754096160) (lf 3424553) (lf 3424553))) (node (node (lf 85232590831888008332066826) (lf 1117019160754192486) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550856863) (lf 123158993305652) (lf 12550856863) (lf 12550856863)) (node (lf 123710025113761) (lf 6051198665889813790732) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277151) (lf 936839987864404006) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 13690535943) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773776) (lf 8265123215508996046876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490512009) (lf 8486457139288823463994) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 6125057704176870785044) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046286980775231620) (lf 837769595577647158) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 123158993305640) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396644407632502259728) (lf 1035947774753685594) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3260681) (lf 6125039693076896153626) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 1008916274136809479) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 1035944474071318612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253867162) (lf 7453205256490795139080) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359031) (lf 8191264183819008819232) (lf 3359031) (lf 3359031))) (node (node (lf 18143888187405) (lf 94568469397532) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559289) (lf 128658296324148) (lf 17248559289) (lf 17248559289)) (node (lf 1859747) (lf 6051225687487578062860) (lf 1859747) (lf 1859747)) (node (lf 3506545) (lf 909828291610361904) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11074117765) (lf 102266125246522) (lf 11074117765) (lf 11074117765)) (node (lf 1315073083908046852) (lf 119858310889512) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 129206375243971) (lf 1053952276852965440) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 909828289731313684) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 1008906381418037302) (lf 1433745) (lf 1433745)) (node (lf 846771849111306380) (lf 100067101294644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 1053968770869805140) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 6494019610548032061466) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 136353133158520) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 828762948696850582) (lf 954863182198259764) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332690034767) (lf 6494019600652427411464) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522881) (lf 101166076330020) (lf 3522881) (lf 3522881))) (node (node (lf 103914654638221) (lf 981870486713958428) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 1053947878135300150) (lf 1728707) (lf 1728707)) (node (lf 108203214782563847118798918) (lf 720652912099065868) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9060024331) (lf 108863999901766) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 9740205138888510980100) (lf 15704883211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 837769590141796392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832771277) (lf 9150566950839874437184) (lf 14832771277) (lf 14832771277)) (node (lf 17181909176) (lf 693636811892932630) (lf 17181909176) (lf 17181909176))) (node (node (lf 5435957261) (lf 112162669420602) (lf 5435957261) (lf 5435957261)) (node (lf 1433767) (lf 981884785868357686) (lf 1433767) (lf 1433767)) (node (lf 14832803989) (lf 6124949611188743929864) (lf 14832803989) (lf 14832803989)) (node (lf 3490077) (lf 8560181047596826542106) (lf 3490077) (lf 3490077))) (node (node (lf 12416458903) (lf 1035947767908483083) (lf 12416458903) (lf 12416458903)) (node (lf 102816351084699) (lf 112163071459380) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070927) (lf 7674737322161552801800) (lf 14967070927) (lf 14967070927)) (node (lf 3342673) (lf 891813892429758502) (lf 3342673) (lf 3342673))) (node (node (lf 6375596055) (lf 7379535384781250838556) (lf 6375596055) (lf 6375596055)) (node (lf 1745101) (lf 8486457137089800208438) (lf 1745101) (lf 1745101)) (node (lf 1908841) (lf 1044936278015803404) (lf 1908841) (lf 1908841)) (node (lf 837755301926486044) (lf 999907975236354118) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1106053) (lf 11543052299) (lf 1106053) (lf 1106053)) (node (lf 15100813471) (lf 1053952274437046300) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453641) (lf 7822320309438543102010) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857655943338) (lf 828747003763834900) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1206980094371930122) (lf 119852807651339) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1342104577880973322) (lf 954868679756480552) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13893198023) (lf 8486511190180933402696) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 8560181045397803286550) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 981890281211904064) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 954873083708735560) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 6051225685288554807304) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 8560036935707285307424) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 85765396955164) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499311) (lf 981901273039798324) (lf 1499311) (lf 1499311)) (node (lf 1153045214564942032) (lf 828743704692031500) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440993) (lf 8560289140584953397286) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 116553870016523) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 8486511165991677591580) (lf 2886000675) (lf 2886000675)) (node (lf 15638077641) (lf 1053962172055109690) (lf 15638077641) (lf 15638077641)) (node (lf 7449944145) (lf 7674584206371291693076) (lf 7449944145) (lf 7449944145))) (node (node (lf 647185) (lf 900819985864507403) (lf 647185) (lf 647185)) (node (lf 103915728511147) (lf 981901273039798312) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556881) (lf 128657894506592) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 7453205266386399789082) (lf 3195149) (lf 3195149))) (node (node (lf 46731190509573) (lf 1035937874786959432) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633159703) (lf 1035947772606201946) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 7305649318299359805448) (lf 15101305051) (lf 15101305051)) (node (lf 3359035) (lf 828753601907441700) (lf 3359035) (lf 3359035))) (node (node (lf 1279038238836817932) (lf 954857689472204828) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 7379535399074901999670) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442819) (lf 7305604284502109274124) (lf 15772442819) (lf 15772442819)) (node (lf 3252619) (lf 7453376415266868084784) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1351813) (lf 109962706640968) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 136350985551912) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 1008918479602712640) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 7674737328758622568468) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 128655075369014) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 13691617332) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 1053965472737525850) (lf 1728707) (lf 1728707)) (node (lf 3227927) (lf 7674611231267590848538) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 981901273039798283) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 128655074705460) (lf 136352328261814) (lf 136352328261814)) (node (lf 1576312652513787934) (lf 828759097586614280) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3227975) (lf 936838888352776228) (lf 3227975) (lf 3227975))) (node (node (lf 6936696433977169445004) (lf 1116978477548339228) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235342531) (lf 8265042165009354391606) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 7305658327697637818380) (lf 128108608643271) (lf 128108608643271)) (node (lf 85764591550475) (lf 111063023157322) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 13490004101) (lf 100064618266676) (lf 13490004101) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 954863182198259752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990906280989769868) (lf 1053968769527627840) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105533) (lf 828753600967917590) (lf 2105533) (lf 2105533))) (node (node (lf 3288604689) (lf 981886979388424203) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622121) (lf 1116992774689718326) (lf 35737416622121) (lf 35737416622121)) (node (lf 14161600663) (lf 630578720528236552) (lf 14161600663) (lf 14161600663)) (node (lf 3244321) (lf 8560199061995336056858) (lf 3244321) (lf 3244321))) (node (node (lf 12416360585) (lf 128657491320922) (lf 12416360585) (lf 12416360585)) (node (lf 12685107357) (lf 1035933474257109044) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 7674755336560062316552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490133) (lf 999900283486847014) (lf 3490133) (lf 3490133))) (node (node (lf 14966595743) (lf 8264979100320919928860) (lf 14966595743) (lf 14966595743)) (node (lf 954875284611940484) (lf 8486484158687564480566) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 57731273269289) (lf 8191246158425383026700) (lf 57731273269289) (lf 57731273269289)) (node (lf 954848891969896476) (lf 8191291228506517274698) (lf 954848891969896476) (lf 954848891969896476)))))) (node (node (node (node (node (lf 155653) (lf 981870490002604060) (lf 999913472794493008) (lf 155653)) (node (lf 14966579351) (lf 7822284264148849655836) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 9150593966940080570422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 8560199054298754662412) (lf 16712016103) (lf 16712016103))) (node (node (lf 221195) (lf 105562176487476) (lf 221195) (lf 221195)) (node (lf 57727649128487) (lf 1116992771199516712) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747535) (lf 128656552296520) (lf 7449747535) (lf 7449747535)) (node (lf 2105567) (lf 7453250300183650320406) (lf 2105567) (lf 2105567))) (node (node (lf 11879456909) (lf 128655343837242) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 1008908582655885370) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14899789974) (lf 6493920521460625080328) (lf 14899789974) (lf 14899789974)) (node (lf 3309861) (lf 7305649331493499338784) (lf 3309861) (lf 3309861))) (node (node (lf 101165137297544) (lf 1035951066443415563) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953542831) (lf 981894675969933364) (lf 12953542831) (lf 12953542831)) (node (lf 1585320401457315872) (lf 8560226073697495678984) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359067) (lf 891803991590617126) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138823) (lf 100064886702120) (lf 1138823) (lf 1138823)) (node (lf 106113677893777) (lf 128656551936028) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852041) (lf 954875283671515194) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927727) (lf 6051252713483388846100) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552868493) (lf 126453166161972) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 954873077803057192) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 1117021363871088712) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 936831191771381782) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 1116998269764829248) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1117002670294368328) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 7453178234893030866952) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309873) (lf 792721501253402656) (lf 3309873) (lf 3309873))) (node (node (lf 8043618172539944263818) (lf 112160655343644) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 21475368992) (lf 1008926169741606964) (lf 21475368992) (lf 21475368992)) (node (lf 1153045214430625952) (lf 8191020978444014092300) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3457383) (lf 7674755355251759988778) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 15704612904) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 11543150632) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 9150620990736868098106) (lf 1663051) (lf 1663051)) (node (lf 663601) (lf 747678907909849108) (lf 663601) (lf 663601))) (node (node (lf 385055) (lf 954863185621057590) (lf 385055) (lf 385055)) (node (lf 103915728511141) (lf 1008926169741606952) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 8265123246295321624660) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162383) (lf 7453223280784909303834) (lf 3162383) (lf 3162383))) (node (node (lf 10182981059645083369476) (lf 119860458741850) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639143) (lf 1117015864433901664) (lf 12416639143) (lf 12416639143)) (node (lf 15101305037) (lf 828753600028393480) (lf 15101305037) (lf 15101305037)) (node (lf 3522875) (lf 8191102056431446442020) (lf 3522875) (lf 3522875))) (node (node (lf 121506840682651) (lf 1116987276057837596) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197695649) (lf 9150422830154240180278) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908901) (lf 8781343810401557757964) (lf 1908901) (lf 1908901)) (node (lf 3473785) (lf 909823887658270768) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 116559776407636) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 13690634280) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 8265096213702441074752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2039929) (lf 8781559987581718446100) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 864793392096739386) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 15704883252) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 9150621011627589025888) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195163) (lf 792718202718519322) (lf 3195163) (lf 3195163))) (node (node (lf 10671546515) (lf 1035944469373550603) (lf 10671546515) (lf 10671546515)) (node (lf 172627285327898) (lf 954865381221548084) (lf 172627285327898) (lf 172627285327898)) (node (lf 1843423) (lf 8560081958509419560968) (lf 1843423) (lf 1843423)) (node (lf 3490121) (lf 7453250308979743342630) (lf 3490121) (lf 3490121))) (node (node (lf 8117414157133615890572) (lf 7822239228152575868956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295867587) (lf 981896881167351862) (lf 14295867587) (lf 14295867587)) (node (lf 131407143526567) (lf 7453250294686092181516) (lf 131407143526567) (lf 131407143526567)) (node (lf 85765396856843) (lf 1044949475108126800) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 155659) (lf 1035913683047514123) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 1053947876390469660) (lf 53330676293661) (lf 53330676293661)) (node (lf 13893181639) (lf 918839889582620730) (lf 13893181639) (lf 13893181639)) (node (lf 136355080093896) (lf 7305586274501646270484) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1269899) (lf 109960491499572) (lf 1269899) (lf 1269899)) (node (lf 57727112224777) (lf 954865381221548072) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 8486457146985404858440) (lf 6375989319) (lf 6375989319)) (node (lf 2105569) (lf 792716003695263766) (lf 2105569) (lf 2105569))) (node (node (lf 14026940553) (lf 900825487650652224) (lf 14026940553) (lf 14026940553)) (node (lf 105564995961004) (lf 954868685662224448) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865737) (lf 8559955857719852957704) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 8560027928508030550048) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 1117015862219309152) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581231) (lf 1117002666804314164) (lf 1581231) (lf 1581231)) (node (lf 123710025212113) (lf 5534689831825006821388) (lf 123710025212113) (lf 123710025212113)) (node (lf 3539291) (lf 8191264187117543702566) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 105562444922920) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 8486457122796149047324) (lf 15100813457) (lf 15100813457)) (node (lf 12101532535098593320968) (lf 1117004870257147962) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 131407411994799) (lf 7453205263087864905748) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6346382602072256233604) (lf 136347495333899) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 1117002666804314152) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510223439) (lf 128657089200212) (lf 6510223439) (lf 6510223439)) (node (lf 3178761) (lf 1044917583902081046) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 954873077803057163) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 15705145516) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 6125039683181291503624) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 7453376406470775062560) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236565) (lf 1035913683047612444) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559201) (lf 1035951066443415604) (lf 12953559201) (lf 12953559201)) (node (lf 1892579) (lf 7453160222693544607756) (lf 1892579) (lf 1892579)) (node (lf 3441009) (lf 8781559999676346351658) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074084997) (lf 100067101294603) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 109962706092072) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 8043681241621995257920) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 7674638249566820237332) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 981884783653765174) (lf 1187979) (lf 1187979)) (node (lf 846773498580123812) (lf 128657893621800) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 7674593216869081333786) (lf 3293455) (lf 3293455))) (node (node (lf 14295408773) (lf 126457528238091) (lf 14295408773) (lf 14295408773)) (node (lf 12282388631) (lf 864791188308672564) (lf 12282388631) (lf 12282388631)) (node (lf 14832738461) (lf 747672310840082440) (lf 14832738461) (lf 14832738461)) (node (lf 3440961) (lf 7453277329477995986980) (lf 3440961) (lf 3440961))) (node (node (lf 103914386186381) (lf 900805692213329948) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 8043645207327418089526) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 7305631306099873546252) (lf 61029942616103) (lf 61029942616103)) (node (lf 3219847) (lf 936845485422542896) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 123156846174304) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 126450682724392) (lf 100617059360931) (lf 100617059360931)) (node (lf 14832738507) (lf 8265123235300205346880) (lf 14832738507) (lf 14832738507)) (node (lf 206716307046488) (lf 6272586621870053474326) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1140957193) (lf 900822189384204346) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 900819992575541302) (lf 11745452199) (lf 11745452199)) (node (lf 186922882998292) (lf 5682227753418909384712) (lf 186922882998292) (lf 186922882998292)) (node (lf 3375389) (lf 999900282681540634) (lf 3375389) (lf 3375389))) (node (node (lf 10134659209) (lf 1117009263874179083) (lf 10134659209) (lf 10134659209)) (node (lf 12550824107) (lf 128655343173684) (lf 12550824107) (lf 12550824107)) (node (lf 14967070927) (lf 101164197281800) (lf 14967070927) (lf 14967070927)) (node (lf 3211601) (lf 7674638259462424887334) (lf 3211601) (lf 3211601))) (node (node (lf 6375612447) (lf 1053942378832248860) (lf 6375612447) (lf 6375612447)) (node (lf 1679561) (lf 1117004869988712502) (lf 1679561) (lf 1679561)) (node (lf 1071984270166999206) (lf 792710506137124876) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 819740903416971292) (lf 8560199086184591867974) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 548883) (lf 1116978477548142603) (lf 548883) (lf 548883)) (node (lf 10625756967207516225552) (lf 8043681221830785957916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 8486367067296275890234) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 6051225691885624573972) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9887580933094851559428) (lf 116553870114827) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 1116994970222805032) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 8486484168583169130568) (lf 14027448519) (lf 14027448519)) (node (lf 17248821441) (lf 1044936278686892054) (lf 17248821441) (lf 17248821441))) (node (node (lf 7674638256168252833928) (lf 954868679756480523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105564995944592) (lf 128655746760768) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 675614716802023432) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 7453232291282698944544) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 136355146301451) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532087) (lf 126457528238132) (lf 1532087) (lf 1532087)) (node (lf 141302345490593) (lf 6124985642184786214924) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 8560226090190170095654) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 13691314216) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 8486484144393913319452) (lf 1335331) (lf 1335331)) (node (lf 128107132035271) (lf 1053958873520177210) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911023) (lf 6493992585651732906004) (lf 16040911023) (lf 16040911023))) (node (node (lf 139275) (lf 864791188308672523) (lf 139275) (lf 139275)) (node (lf 8633913990596238000266) (lf 126457528238120) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573325) (lf 128657491853402) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293449) (lf 6272613645666841002010) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 1008916276754251848) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347742228) (lf 128657088938068) (lf 169328347742228) (lf 169328347742228)) (node (lf 999920078253801626) (lf 7674566185375712411656) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408183) (lf 8560199065293870940192) (lf 3408183) (lf 3408183))) (node (node (lf 10477894764999764770828) (lf 819749700650844188) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953460897) (lf 1117019159478976564) (lf 12953460897) (lf 12953460897)) (node (lf 15772475619) (lf 6125012663782550487052) (lf 15772475619) (lf 15772475619)) (node (lf 3359091) (lf 936849889374634032) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155205) (lf 105564659515403) (lf 1155205) (lf 1155205)) (node (lf 11611185315) (lf 123156845821992) (lf 11611185315) (lf 11611185315)) (node (lf 129207314784459) (lf 9150485886046581620800) (lf 129207314784459) (lf 129207314784459)) (node (lf 1666396739890462770) (lf 101165002588180) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 1695889) (lf 1695889)) (node (lf 846773498580074636) (lf 102266124582964) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 828755800259641370) (lf 3227925) (lf 3227925))) (node (node (lf 1252017190627065862) (lf 136353133035531) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953526455) (lf 981884780365135924) (lf 12953526455) (lf 12953526455)) (node (lf 12913153249393756454942) (lf 7453250292487068925960) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 1044936279626416164) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682637) (lf 1008892084880834588) (lf 121506840682637) (lf 121506840682637)) (node (lf 1859779) (lf 918844287360761910) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798886) (lf 8560009903114404757516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 126452897726475) (lf 1044943977549987910) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 79791760605864921497911300) (lf 15704883339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 864791188308672552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027432077) (lf 8486511185782886891584) (lf 14027432077) (lf 14027432077)) (node (lf 16712007864) (lf 8559982887014198624278) (lf 16712007864) (lf 16712007864))) (node (node (lf 2214731785) (lf 954865384644313146) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1008906383632629814) (lf 16040452263) (lf 16040452263)) (node (lf 120960574963860) (lf 6493884492663606050824) (lf 120960574963860) (lf 120960574963860)) (node (lf 3522845) (lf 7674755346455666966554) (lf 3522845) (lf 3522845))) (node (node (lf 12416376969) (lf 1035947770391609434) (lf 12416376969) (lf 12416376969)) (node (lf 846779546229620890) (lf 954868679756480564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827023) (lf 891787498916200456) (lf 1827023) (lf 1827023)) (node (lf 3375445) (lf 909828290939273254) (lf 3375445) (lf 3375445))) (node (node (lf 10805829787) (lf 918836589034422300) (lf 10805829787) (lf 10805829787)) (node (lf 14295867525) (lf 1053958873251741750) (lf 14295867525) (lf 14295867525)) (node (lf 8121032807) (lf 7453376395475658784780) (lf 8121032807) (lf 8121032807)) (node (lf 864776894657298443) (lf 1044943972181147718) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 1138821) (lf 11543863336) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 9150485866255372320796) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745223) (lf 8043681238323460374586) (lf 57730333745223) (lf 57730333745223)) (node (lf 129207784521898) (lf 7305604288900155785236) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1206980094170578948) (lf 119856096297012) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 96218878664867) (lf 981890277923356712) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 1053965471529566280) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 7674755344256643710998) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 1008911876090232843) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 981894681473007688) (lf 3557187603) (lf 3557187603)) (node (lf 1558297154224275482) (lf 6125012661583527231496) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260715) (lf 7453250305681208459296) (lf 3260715) (lf 3260715))) (node (node (lf 120409073885339) (lf 819740897712603164) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499295) (lf 1008922871206674484) (lf 1499295) (lf 1499295)) (node (lf 1013431976714698912) (lf 7305577262904345001996) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490145) (lf 7453277332776530870314) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 123154362794024) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1053965468576776220) (lf 11208532131) (lf 11208532131)) (node (lf 14027399305) (lf 9150566947541339553850) (lf 14027399305) (lf 14027399305)) (node (lf 7449944113) (lf 6494001592850987663380) (lf 7449944113) (lf 7449944113))) (node (node (lf 253963) (lf 900819990360948790) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 1008922871206674472) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 1117015866581385312) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 720660608680460314) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 128656283328584) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396180759362289702) (lf 128657491591258) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832853205) (lf 7453223270889304653832) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305586188) (lf 981879287236476956) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557171361) (lf 918836590779252790) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772442787) (lf 7453178237092054122508) (lf 15772442787) (lf 15772442787)) (node (lf 3375481) (lf 7674737344151785357360) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 13691617291) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 100059182432296) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043708269824413548682) (lf 1035940077366984768) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15168323762) (lf 8560181044298291658772) (lf 15168323762) (lf 15168323762))) (node (node (lf 1302663) (lf 128655074705419) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 116559775957044) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 9150593986731289870426) (lf 1728659) (lf 1728659)) (node (lf 3277079) (lf 765696604954247194) (lf 3277079) (lf 3277079))) (node (node (lf 12282159251) (lf 981901276328181844) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1116992771199516724) (lf 1531963) (lf 1531963)) (node (lf 1576312102422429726) (lf 7305703361494888349704) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3260743) (lf 8560226089090658467876) (lf 3260743) (lf 3260743))) (node (node (lf 8117288054694580748428) (lf 6863008536317934354460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 8486403093894271664182) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 7453232280287582666764) (lf 131407277777095) (lf 131407277777095)) (node (lf 85771235426332) (lf 999910180299456586) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 13490069641) (lf 100059182432267) (lf 13490069641) (lf 13490069641)) (node (lf 26940786663461) (lf 981884780365135912) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 9150620994035402981440) (lf 1695823) (lf 1695823)) (node (lf 1810621) (lf 7305658333195195957270) (lf 1810621) (lf 1810621))) (node (node (lf 5436088337) (lf 981886982677020730) (lf 5436088337) (lf 5436088337)) (node (lf 3288719401) (lf 900822191598796858) (lf 3288719401) (lf 3288719401)) (node (lf 14966907031) (lf 5682263782215928414216) (lf 14966907031) (lf 14966907031)) (node (lf 3277089) (lf 936833390794637338) (lf 3277089) (lf 3277089))) (node (node (lf 12416458889) (lf 1117012563415990362) (lf 12416458889) (lf 12416458889)) (node (lf 12953559213) (lf 128655745876020) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 8191264170624869285896) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539285) (lf 1044936279760633894) (lf 3539285) (lf 3539285))) (node (node (lf 10671579287) (lf 8486340029205837201436) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1053962171786674230) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 8560181039900245147660) (lf 8121032777) (lf 8121032777)) (node (lf 954848888546885643) (lf 8560226109981379395658) (lf 954848888546885643) (lf 954848888546885643)))))) (node (node (node (node (node (lf 286725) (lf 1008892084880637959) (lf 1044949469739286608) (lf 286725)) (node (lf 1826975) (lf 8043645193033766928412) (lf 1826975) (lf 1826975)) (node (lf 12027736542807803314182) (lf 9150620988537844842550) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 8781559983183671934988) (lf 15638257865) (lf 15638257865))) (node (node (lf 352267) (lf 105557411659787) (lf 352267) (lf 352267)) (node (lf 57727112241161) (lf 864793387331960872) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 1117004871196672072) (lf 5302214727) (lf 5302214727)) (node (lf 1958111) (lf 8560054944608236683286) (lf 1958111) (lf 1958111))) (node (node (lf 14026940557) (lf 1116994971229945914) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 1035930180420157498) (lf 106114751783085) (lf 106114751783085)) (node (lf 122059885166742) (lf 7453151213295266594824) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162407) (lf 7453223284083444187168) (lf 3162407) (lf 3162407))) (node (node (lf 101165808402568) (lf 128657893621771) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953542815) (lf 1008916274136809524) (lf 12953542815) (lf 12953542815)) (node (lf 1585320401457250336) (lf 999873890375893000) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391835) (lf 8560181054193896308774) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204359) (lf 102258474024971) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 1117004868243882012) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729796874249) (lf 981896881435787322) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493358686254) (lf 6125039689778361270292) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 95118293049477) (lf 15704580148) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 1008916274136809512) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 981901280690258004) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 8560226081394077073430) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 1116998268757737483) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 116561924161620) (lf 12550824099) (lf 12550824099)) (node (lf 121510733373595) (lf 693629115311538184) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375413) (lf 909828290536620064) (lf 3375413) (lf 3375413))) (node (node (lf 8043618171440365453450) (lf 954848888546983964) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222913568) (lf 1035947767908483124) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 8559955859918876213260) (lf 1859683) (lf 1859683)) (node (lf 3539303) (lf 909820589123387434) (lf 3539303) (lf 3539303)))) (node (node (node (lf 2483200005) (lf 136348502523944) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 100067101294632) (lf 12013854883) (lf 12013854883)) (node (lf 1486230763019452426) (lf 1117021362931564602) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7047094321) (lf 8560036929110215540756) (lf 7047094321) (lf 7047094321))) (node (node (lf 647199) (lf 954863182198259723) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 1035947767908483112) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 8486484175180238897236) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211535) (lf 6272640667264605274138) (lf 3211535) (lf 3211535))) (node (node (lf 10537312403) (lf 119860458373131) (lf 10537312403) (lf 10537312403)) (node (lf 12416639127) (lf 1117019162968784998) (lf 12416639127) (lf 12416639127)) (node (lf 15101304989) (lf 7305658325498614562824) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 819740897712701468) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 7379562420672666271798) (lf 141300197630113) (lf 141300197630113)) (node (lf 15571108004) (lf 6051252709085342334988) (lf 15571108004) (lf 15571108004)) (node (lf 3506553) (lf 8191264192615101841456) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 119858310889483) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 116553870114856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027432139) (lf 8486457142587358347328) (lf 14027432139) (lf 14027432139)) (node (lf 1693419988264484952) (lf 936830092259754004) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695919) (lf 864793387331960843) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 136350985551924) (lf 11879702695) (lf 11879702695)) (node (lf 186922882998354) (lf 1117021365481701472) (lf 186922882998354) (lf 186922882998354)) (node (lf 3244315) (lf 8560081968405024210970) (lf 3244315) (lf 3244315))) (node (node (lf 12282159251) (lf 128657088217099) (lf 12282159251) (lf 12282159251)) (node (lf 1414162721943142426) (lf 981886979388424244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321375) (lf 891813890416492552) (lf 15101321375) (lf 15101321375)) (node (lf 3195211) (lf 828759099599880230) (lf 3195211) (lf 3195211))) (node (node (lf 1302559) (lf 8043600157037493141532) (lf 1302559) (lf 1302559)) (node (lf 1679555) (lf 1008918478931623990) (lf 1679555) (lf 1679555)) (node (lf 127008828350631) (lf 7305703363693911605260) (lf 127008828350631) (lf 127008828350631)) (node (lf 85771235524636) (lf 127555697705048) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 286731) (lf 128653329661963) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 9150449837458353291292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15503794375) (lf 7822284280641524072506) (lf 15503794375) (lf 15503794375)) (node (lf 131407411962059) (lf 7453160227091591118868) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 13690634251) (lf 1400971) (lf 1400971)) (node (lf 57727649128457) (lf 981886979388424232) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1053958874459701320) (lf 7449731143) (lf 7449731143)) (node (lf 2105537) (lf 8560081966206000955414) (lf 2105537) (lf 2105537))) (node (node (lf 11879587985) (lf 900825487919087680) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409680) (lf 981890283426496576) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 7305586267904576503816) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 6494001599448057430048) (lf 3309863) (lf 3309863))) (node (node (lf 50031738740763) (lf 128658296324107) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581215) (lf 116561923440692) (lf 1581215) (lf 1581215)) (node (lf 123710025212065) (lf 5682263784414951669772) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162463) (lf 8560199068592405823526) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335435) (lf 109960223064104) (lf 1335435) (lf 1335435)) (node (lf 15101075617) (lf 1053958871506911260) (lf 15101075617) (lf 15101075617)) (node (lf 14027399367) (lf 8043735281518988918842) (lf 14027399367) (lf 14027399367)) (node (lf 16040943823) (lf 7674566191972782178324) (lf 16040943823) (lf 16040943823))) (node (node (lf 7526974222789667537028) (lf 136348770959412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 116561923440680) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223433) (lf 1117009269511618644) (lf 6510223433) (lf 6510223433)) (node (lf 3211529) (lf 8560289131788860375062) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 981894678989979720) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 136353133461624) (lf 169328347856932) (lf 169328347856932)) (node (lf 120410684874907) (lf 6493974564656153624584) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 7674737335355692335136) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 128653329760284) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526449) (lf 128657893621812) (lf 12953526449) (lf 12953526449)) (node (lf 1925347) (lf 7674521151578461880332) (lf 1925347) (lf 1925347)) (node (lf 3457393) (lf 1044928579018358826) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122437) (lf 100067101990966) (lf 1122437) (lf 1122437)) (node (lf 8338730055520019054755) (lf 13691617320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 8265042170506912530496) (lf 129206509478091) (lf 129206509478091)) (node (lf 811091) (lf 792714904183635988) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 1117019159478976552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933443) (lf 1053965472334872660) (lf 5704933443) (lf 5704933443)) (node (lf 3326223) (lf 747682206444732442) (lf 3326223) (lf 3326223))) (node (node (lf 954848892909928580) (lf 15705145355) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 900819985864507444) (lf 100617327796375) (lf 100617327796375)) (node (lf 8265136760400524181660) (lf 8191102041038283653128) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473729) (lf 792723700276658212) (lf 3473729) (lf 3473729))) (node (node (lf 121506572230797) (lf 112160655441948) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 57731273252903) (lf 7453205258689818394636) (lf 57731273252903) (lf 57731273252903)) (node (lf 3416479) (lf 999895880608448560) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 126455380754443) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 15703900200) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980237) (lf 8486484164185122619456) (lf 13758980237) (lf 13758980237)) (node (lf 141303956185273) (lf 828747003898052630) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214731789) (lf 112162669387834) (lf 2214731789) (lf 2214731789)) (node (lf 1433771) (lf 112162401255478) (lf 1433771) (lf 1433771)) (node (lf 14832804051) (lf 5903588682303826657288) (lf 14832804051) (lf 14832804051)) (node (lf 3391773) (lf 1044936278955327514) (lf 3391773) (lf 3391773))) (node (node (lf 12416376981) (lf 1008926172627337306) (lf 12416376981) (lf 12416376981)) (node (lf 12550824091) (lf 1116994970222805044) (lf 12550824091) (lf 12550824091)) (node (lf 1827035) (lf 1044936277747367944) (lf 1827035) (lf 1827035)) (node (lf 3244369) (lf 792724799788285990) (lf 3244369) (lf 3244369))) (node (node (lf 2080595991) (lf 9150404801462079504412) (lf 2080595991) (lf 2080595991)) (node (lf 1745097) (lf 8043735279319965663286) (lf 1745097) (lf 1745097)) (node (lf 1044962122311188646) (lf 909828289194442764) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 837755301658050588) (lf 936857580050448454) (lf 837755301658050588) (lf 837755301658050588))))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 548899) (lf 548899)) (node (lf 10625756967207516209168) (lf 8265042150715703230492) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933703852103) (lf 9150449853951027707962) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857656139978) (lf 6125012668180596998164) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9887580933094851559428) (lf 116557561364532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994520702000933650442) (lf 900825483422728232) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 1053962172994633800) (lf 14966989007) (lf 14966989007)) (node (lf 3162371) (lf 7674737329858134196246) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 954868683447631936) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1116998272247857216) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 8559964864919107715080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 7674593220167616217120) (lf 3162411) (lf 3162411))) (node (node (lf 120407194837147) (lf 136355146457208) (lf 120407194837147) (lf 120407194837147)) (node (lf 1532079) (lf 15705145396) (lf 1532079) (lf 1532079)) (node (lf 123709890896033) (lf 6272559594774731063308) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342687) (lf 999890383050309670) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597603) (lf 13691346984) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 1053962170041843740) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614601) (lf 9150539925943575281722) (lf 114912455614601) (lf 114912455614601)) (node (lf 1076488969238724782) (lf 828752501322055700) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 253969) (lf 864791193341919286) (lf 253969) (lf 253969)) (node (lf 8633913991695749628042) (lf 15705145384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573321) (lf 1117012568046501978) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326217) (lf 828750302701420570) (lf 3326217) (lf 3326217))) (node (node (lf 46731190509587) (lf 1008916274136809483) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 1117009267364134996) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 8560009900915381501960) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424567) (lf 8781559994178788212768) (lf 3424567) (lf 3424567))) (node (node (lf 1279039888305635348) (lf 864785696924631068) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 17248559281) (lf 136355146301492) (lf 17248559281) (lf 17248559281)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (node (lf 3391859) (lf 101166881636400) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 109962706608200) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 126455380754472) (lf 11611185285) (lf 11611185285)) (node (lf 129206509461699) (lf 954875284074168384) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859795) (lf 1044936278552674324) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 1035927976698888203) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 105564659515444) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1117021364676395092) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 7305676349792728727578) (lf 3162391) (lf 3162391))) (node (node (lf 1252030384766599174) (lf 136353133191288) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 16711622839) (lf 1008906378532012084) (lf 16711622839) (lf 16711622839)) (node (lf 1576312652513886238) (lf 765686709349597192) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3162439) (lf 7674737337554715590692) (lf 3162439) (lf 3162439))) (node (node (lf 103914386137229) (lf 1035913683047710748) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 7822320307239519846454) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118569510) (lf 7453223273088327909388) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 85764591550471) (lf 1071965575314260038) (lf 85764591550471) (lf 85764591550471)))) (node (node (node (lf 9740205152082650513412) (lf 136350985551883) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1035927981061849222) (lf 900819985864507432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301325) (lf 1053965470992695360) (lf 121510062301325) (lf 121510062301325)) (node (lf 140754200363192) (lf 7453205264187376533526) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 3288473609) (lf 954865381221548043) (lf 3288473609) (lf 3288473609)) (node (lf 1958063) (lf 1035927981396901942) (lf 1958063) (lf 1958063)) (node (lf 14967005383) (lf 7305541231908302716936) (lf 14967005383) (lf 14967005383)) (node (lf 3178785) (lf 909811793030365210) (lf 3178785) (lf 3178785))) (node (node (lf 10805747849) (lf 128657491288154) (lf 10805747849) (lf 10805747849)) (node (lf 12953559227) (lf 981890277923356724) (lf 12953559227) (lf 12953559227)) (node (lf 1826975) (lf 8191246156226359771144) (lf 1826975) (lf 1826975)) (node (lf 3391829) (lf 936849888703545382) (lf 3391829) (lf 3391829))) (node (node (lf 10805829783) (lf 7822257242551085383708) (lf 10805829783) (lf 10805829783)) (node (lf 1679493) (lf 9150539923744552026166) (lf 1679493) (lf 1679493)) (node (lf 7047274537) (lf 7674737324360576057356) (lf 7047274537) (lf 7047274537)) (node (lf 900805696441352220) (lf 8560289158177139441734) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1204357) (lf 3489988619) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 954875281658249244) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 8265042167208377647162) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 7453178241490100633620) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95117487743109) (lf 123154631229492) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082665643) (lf 1035933474257109032) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 9150593976835685220424) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 8191264178321450680342) (lf 3293443) (lf 3293443))) (node (node (lf 10134659219) (lf 1035933474257109003) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 1008916279237279816) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 6272586614173472079880) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 7305703374689027883040) (lf 3309867) (lf 3309867))) (node (node (lf 120409073868947) (lf 837755296490520604) (lf 120409073868947) (lf 120409073868947)) (node (lf 864793395251757214) (lf 1035944469373550644) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1153045214564941984) (lf 7453151215494289850380) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3514795) (lf 8560081977201117233194) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 123151745089547) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 9150593952646429409308) (lf 11476967587) (lf 11476967587)) (node (lf 15638012041) (lf 8486511182484352008250) (lf 15638012041) (lf 15638012041)) (node (lf 7449747505) (lf 828753600833699860) (lf 7449747505) (lf 7449747505))) (node (node (lf 385035) (lf 112162400952374) (lf 385035) (lf 385035)) (node (lf 103915460059301) (lf 1035944469373550632) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322191048) (lf 128658297159782) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260685) (lf 8560009910810986151962) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122309) (lf 1117002667811340360) (lf 46732801122309) (lf 46732801122309)) (node (lf 1396180759362289686) (lf 1117012565899018330) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832853197) (lf 7674584199774221926408) (lf 14832853197) (lf 14832853197)) (node (lf 3440955) (lf 7453232293481722200100) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397525) (lf 1008900885000749084) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557105825) (lf 7822257256844736544822) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908963) (lf 7674539165976971395084) (lf 1908963) (lf 1908963)) (node (lf 3408249) (lf 891809489148756016) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 13691617419) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 102258474123304) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634004080183119200394) (lf 128656552230976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147495) (lf 7674755343157132083220) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 128655075401782) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 119858310889524) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1053968771272458330) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 8191120065332397817882) (lf 3293463) (lf 3293463))) (node (node (lf 1237139) (lf 1008922873824018516) (lf 1237139) (lf 1237139)) (node (lf 32439015923739) (lf 864793387331960884) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321435) (lf 7453277314084833198088) (lf 15101321435) (lf 15101321435)) (node (lf 3293511) (lf 999889283538681892) (lf 3293511) (lf 3293511))) (node (node (lf 8117414157133615939732) (lf 7084369465202851627036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 1053952276181876790) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 7674593209172499939340) (lf 131407277777063) (lf 131407277777063)) (node (lf 94568469200907) (lf 1044946176573243466) (lf 94568469200907) (lf 94568469200907)))) (node (node (node (lf 900799099506311300) (lf 100064886702132) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 1008906378532012072) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 1117021363334217792) (lf 5436465227) (lf 5436465227)) (node (lf 17181671612) (lf 7453232285785140805654) (lf 17181671612) (lf 17181671612))) (node (node (lf 5436219409) (lf 1008908580441292858) (lf 5436219409) (lf 5436219409)) (node (lf 4362477615) (lf 112162669690938) (lf 4362477615) (lf 4362477615)) (node (lf 14899888326) (lf 5903624711100845686792) (lf 14899888326) (lf 14899888326)) (node (lf 3326241) (lf 1044919782925336602) (lf 3326241) (lf 3326241))) (node (node (lf 828750302433935496) (lf 1117012562409111563) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559197) (lf 1116998268757737524) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 8560199052099731406856) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178841) (lf 1071957877524906022) (lf 3178841) (lf 3178841))) (node (node (lf 1302683) (lf 1053944577855537180) (lf 1302683) (lf 1302683)) (node (lf 56629748359235) (lf 9150566945342316298294) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121032745) (lf 7674755338759085572108) (lf 8121032745) (lf 8121032745)) (node (lf 954848892238331932) (lf 999910174259609674) (lf 954848892238331932) (lf 954848892238331932)))))))
set_option maxRecDepth 524288 in
private def p35627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2248798581217e1b128b8c11902a545be169916d820a0c4a8b5c08d040245823c9c12100711b2e20785028197032c36587a90f2615528b4c067009a01fa8b3c6cb019543ce23f90f2a2cb10e403f51638226125407451618226457e24b80e8a2bb0bac189515b8eae1ab28acc6e50eb1455e08e81ef02b545561e6844aa2a70b7c8545151822645328a7c7590ecf1f343b3514d811e0b940744461812211823adc05f01961b143e586ad00ea001c85646c981961b1436487cb0f761ab43ad80730012100a232c09108c9452e03582e701d1452603c90f90429451e06a80e7061d451601e8098a28703541895141a1ee1c6a34ec0f7090e1a7289fc05f08361022367c6cf0195055602f81548d3b0a3c210805f0d39445636280caa15b42b413447b78f9e1edc32a470f812a4454387513d80be09fc0208070a197432c356513b81ea0a0c16d90b4a1bf0e8418950b580be437c3ca870f04ce004c00390b4a1bf017c35a86df21bd44e606880e3062544de36d86e68e3f1e5438f50c5811e431289ac0e7098d44ce11f82d08ec31d1c3b05131875e0c4a897c053058244b611f82588d8f1b1c0654599819612cc2cc86c4a257442c1d35129820a0c2a869c23d21a5449e02f80ed012a01cc892d0f70d791ebe03587ae852f021c14b429185221c543e251238952160a39ec7cf0e79448636d86faa23f1ea438e511d820a442288dc10f062544663b987470d85445e38f91158f2a1b02889c0eb0625444608282c70615443e1738312a1c7022c08282c721c5443611785a4a2171f043a65109858e0c3a883c2e704e5441639687158f621c52353c6a70ef51ebe17387aea20713242c250b7a16e1c6a3c3c7cf0f0d1d263308669067a0a141d1473b8e761f443a4910186060e8a847d08f0e751f063e187c08d9b1b3406547778f9e1dda87fc31b06611c8638b872106091aae1d186ab0e7543f618d832ea1e3126407450c1863643c238cc2990196430438c50fb8f961c5a385c7bb0e1543e637d90f78f761ac2875c063050643aa87ac06102a9056e030815aa1e703fc06550f1865e42041b150ef8fa21cea876d0970cd143ae01f80708d771f3435d50e380a602b286cc08700c608ec87182990e121c1e3e687188d43018c87146998e0e1c3c34c86a10d5a1d7c86c50e98d92032a34ec0cb0d8a1b2434c869d0d5a1d6c86cd0d900e9439e3dd875aa1cb1c3c3ca875ea1c708ec13450e1879a102a86fc071000a054a86ec04d2081436e048849301d11b6e3dd86da82b7032c364869d0db6056a392c6a10e4943660048404a1af1f2c36b50bb80c242ea86ac061008203d4853c0710196429c35650d385e601ac1a28272a1a31ea437450cf8eae1bda858d0b10e0d43360f78152a1971a6436b8154a1931f2c38346e58f9a1b92863c08f05de431611f82b68eaf1f2c3ab50c381961b2434e875b080543063e686c6a17f1a6485ec6f70421069604681a4a177047485cc0cb0d9242de34e86db02a91b7636e87a90e1942d60a9807121671b5c858c7cb0d591b4e3e686d2a157023c855504b8122412a857c6a10e1d42b638780cb0d421b32855c2ef056506a604681a8a15308ec13341a9824e06a2853c7cb0d89429603582f30f5f08f413946a58d4a1eba851c023006e0962817c04f205d428604681a8a0cf0ff428147398a1e12bc2fe90668d531aa439c5081a1021cea84fc24704921972112c37f0a9a0892304c6090ce14276274877b0cd61a9e35387c6a13706340db50998aa212bc2c15075a0ea1cea84bc7bf0e531f3c39446a38f821a8c3a683a2a12b1e7435390938ea20e92848c24300711aae3558748a11f1aac3a483a4a11b0e9419f908b8e921cce3e88732a113160c3bb87cf0f31421e10683a4a10b1344841c54b029613d2395c72b074a1a8c3a650818fa21c9a83fc31904c20cf23bcc7c30ef11e163c287d10dd941f6096865ca0f71e2c3cf8742a0f31f443c250778f0a41d63e887bca0e71a8c39b833ea0e31bc4837c7c30e5541b62a680a3044e0782112c22501460782835c37f0cfd41a617782aea0cf199c832c58309931f043e1879a897f12fc06a84c8a0c7007c01a83faa0c3090411f8374a0bf0dd4047823f05de0ac215fc23f057e0aba2cbc3d70b2d4176048849b07ae119220ec41d1b0610646ba441d9af2361420e8d728e431f2c390505b86f20dd282cc68f20af0df433f4d798846105c6bc4001801200140008481082e100c0aa90558eba414e3d486dca0a3104c827c5db0cb9413606d80e10071090e12082430cb9412e24e8464a093129407450478cae140233bc6930ced1e3e3e5878ea08b033c06e8232a0872c5c1bc8c16a083019c220807ea07f164c81ec497098d40ee18980e3046540e6033810b00fd40de033843f00fd40d608783c1062540ce25987570b331f2c3b545978122126c22e45918b32165c33f458d8b22163433f502b81220f448155031892a01b421783cf082540be033810d087a01fa816c067092a10dc209502b88ce124c22e50298a9a409e1c0867ea04b153433f5023848a0aba810c5450cfd407e2f49010a03b049409781dea03704bc0d150198cae17bc2f582f504e5405e301850f0cd9135e330866a89ab135426b8038a02b19ac326832ea0270c7c1b05011848a0bb413d500f84c20a42806c4af1979) (ReplayFast.packedGroup 6 0x18c04381e7040e1b1c7998483091a3cc4796843722d1470e36681ef1cee05d479351b788fa188c07482f71e6d46168c282988e0708ec16c8703053112a600591b7095235a28e0c76b096546fe02981030596074c05644a98952341a8dec483090a46ee6be86871b01454e82990f48953046c11d82d905321c6c36d817309523442381c23b0e361c0c8a951b985ee03a28dbc00b236b08ec16c82990e361b6c0be8e53023605c42548e90a2a7011c12944a983de43d2005d1531e2a002c2544f3f823a46d2005c00b1a920a3c7c782891e7d466e1d9919a9e7f171479f51b58db605528d4c475015d18e6092865c80173dd431c817b001545ee08e81e90d7a1ae435f86db0dc61bf40a98191041e0cdc7c5c35d0dd30e841cf400b85b203ec6ee81af235e07a40438e410dd2046c02180970d7a1ae435f86d50dc643ec37e81430282064c14c8211099a43f400587270eaa41e42a9851a8c73022c080917a8953454c78a84a90c72352273fc0970e4739fc35e46398c723dd2390c2d9010e0c143908723000e39fe87b80708c7303ec16c86391c8205bc73f8f8b232e3cfc8da86ad00f210a48d451b5823a435c0aa51b3820e46c623a80b0a32f08e4020914185324504038463980be03ec0f482d9010e06b408d803f00e21ab435986e30eaa1bf40c982110aa63e3434386391f2112a68a98f1501f607a416c8087232e37740d78f7502ea05ec73f8e4103b6018402187dd012e45ec35c86bf021a01f43aa86fd1f12268c2548210a35f011411c9117812e445c14c51979e2a022c0808f7522f703ec0f482d9010e05d473f8061023a465c79f916922f642e28cbc2d9047245f685b8298a2f745ec1038f8d090645f28a9d1971bba03c48a98d49007a3dd40b981791cfe39040f7811d235b06c404b86bd23571b6c87a51a78d7602628cbd1971eea469c79f817d1a920a3c8d4c5c51f1d469e1448f7502fa35228cfc1791ee9465e8cb919f1ee946962a2823287ab0f548d1c3d30cb946860f88754a33f0cdc1a381791cfe39040be8d4901ee00fc8cec071216643328cbd1531a92465c144828f1e7e3dd47c783b1233e074c0ea919ca33f0ec4029810303f202b40578233059615148cec67f233719bc1ad5197a32e3dd28ccc68b0ce5465e8a98d4901ee465c0bc8e40a32f05cc8c98e7ea32b1a342b28688a32700fc08d81ef00e245c63569165a1ae43d28b1c33d22ab1ccc393515382fa3dd28a4c1751d09451611b8252a2771abc35d8096a24f164426351158e1243963838298a1c3454c86cc70d20a6433286ad0e5080942b60f890baa0a3017c8a4472185b21c82387c0830e1d40ee03190ac9af301b4828469d81121a7234cc0650d311f460f590d48f9f02248aa47cd891243823e5c083224d10762f9841c8f87043c81d47bb83d645c23dcc06d22c91ed6036916282ab07ac0aa47b183d644ea3d5c08322891ea616f90d88f4b015c12c47a3884a35e203ac05f00e901c602f807080ef017c03b407380be01ca03cc05f00f10646042819084cf018c13340998106026204ec08301390a660438298832702140c94195810a0652203c065080d10160328404888f0224223440380ca100a205c06508151026032840884d7018c135426980c609a20abc06102ad0566030815882a701840a944498112112204bc083012d026e041809a88970224225479f8f861e8a39bc7c30e6d1c4e3e187128ddf1f3c377469b8f761a6a3c0c7bb0f011c0e3dd87028dab1eec36a47558f96445234bc7cb0d2d1d4e3aa87528e8b1d543a247318eaa1cc237ac7550de91e763cf879c8f171e7c3c5477b8f3e1dea3b2c79f0ec91bce3cf86f28f2f1ec43d247638f621d8a34fc7d10d3d1d1e3a387968ee71d1c3b947958f2a1eaa382c7950e091e0e3d487828dfb1ea437e47018f9a1c0232ac7b90ca91a7e3da865480331a7c00c469b8d36006234bc6970031454e0319152a19b047403090cca31307a48c4510780d6441a834c08f20d10afe04782bea323016c81b503f822240fa22ec09108b902ce04580b28163022c058501f80d6407a139c06b04e5117e048845e88c70244231427b80d609ea13bc06b04ed09d6035827484f301ac13c42b7811e0ada157c08f055d0ac604782b08567023c1595023811e408a15ac08f0569104e0368412815f022c05740ad811602b203fc06700fd406e046901a834702340d141a1811a06820d3c08d034d40e60269038a1bb043486e501180d640428c7c68d0cfd463617b90f0a2f7019c23e80e905ee3e44242848f22f51c8639082988e2f03ec11d808505b61c5a8c5cd07036233e2374c0871bba390408d81b10dd14626042811b035a06428a4c581084a45228c3c5bb007143ae23a84c28d631ac43dd872306091c5e87586ad0f961c5c14c41dd81ee43aa0edc1dd0cfa076a8c2d0bf0e35460e8c181af035a367a8c1cdcf036238b28c0c5531fb945fe34a837d20411ba63748190a2fb12348bdcf89086e3e028bcc17d1f41447e043911ea2ef05ec70f517582fa3ba285bc061216d1b5e08e81ef0d5a1f2c36b8154a2e70474865c1ef01ee018c86590ea8537021c14d46e98dd21ea438e829aa23f1c6c14c50f3a23e1ba2854cfb3050635a2371c7cb0dc51c3e16d80f10e1e42a204ac08301e2011404a50bf8f761c0c12946c581f6)) (q (ReplayFast.packedGroup 6 0x1e2c28d4d7d9db2046c0b990cb1d0934f68b2848100da3e8a21bce63010e0b648c08063047635f4083843704fa0a0c1428d3d1a4a35fc029872101f6399473882991a4a05bc688811d00a61c6c36d90cd066e466c16580ad03563fea165c2cb0cfd39c608381d908ee02ba732c2d91a4a341c0d6811b01f6021c38544379afa460473184371cca34948e18e1f02de39c40f58ea29ccb35f421b91811cca07a4751c0fb020e08ec03182d9010e0a6438d870721ee1b1c03c847d082a43aa74ec209030135f68c0823b00c6398c6be80eb02063a741418d251af63a8c69943b3876619fa751c1e91d4541468288425074201e48ee86aca3af170c32e5115879e0fea79fc7550d9e1ab43b091d69afb460411d806305b2398c74e82831a4a35ec39081e901fe35f274ed1810476018c731843701f6478421b91811cca44540b781e901f608ec03182d90532476c38d8f3f1d3944560f480fb0476018c8ed87171cbd10de8c08e63086e349488a8ebaa3c3349477a91c31c3e05bc73881eb23b5470e11d82d92385476e16c808705321c6c38390f70d8e12ac03c51d780ea471e0048402a37743040a051b7887a01fa8c8c57d0422448689090f49cc740bc731518180163b2a731c10100ce022c7318f6b1dc63e747e1806305be02147e3817d02f63c847258fc503d203f48c04fc7890646441038fc6a32311f424280e905ee3f2a731c10100ce022c7318f651db23e9403182db010a03fc8b2817d02f63c747248fa703d246060d68581217b1d5485e5165890645941038fa8a2cb11f424280e905ee3eb2731c0490202398c7658ef500c608ec03f817d02ea3aec73881eb01fe0b6404382990e0e191c3638efb090210e47784e6385b2021c08080670116002c3908063047603ec0bd8175053207a438d871d0e0e1b6c86886fd1cc61b1a7f0c721001603ec0f4823b00c60b6404387a905321c7438390d10dfa1b1c7298623035a046c7f0821103261a1c8c05137895a0842830d06104b142a60d5814e9ccb002c3908e6503d205ec0b78d111e6b047411d82d922f935f604580871afa1c626c0c0870e3135f623e8483090212146be8d711b02081c03691b89ccb07a411d82d91cca04040838d071af606b408d91d71e69399607d823b00c60b640438e651a0e06b408d870b9ff60a62267c2110df61b54385869b0d4216a42675003a1ea44dc0c94ffb83d21c6c38e87070db6434437e86c7032608442a98d7d0d0e360424790f51ae213f46884ea385b2021c14c8707237a1b1a732c08b04760b640ba8e6505313a7e8b286d09ccb019c07d81e900c60b64043871b0e3a1c1c36d870b21a21bf436386a108fa398c73281ad023608440c985530e063a8c10390f51d3d3a8e03380e905ee43d473c8ea321ba17347504e65a392383a731c1e91cc606b408d82110326154c73282071ff616047ff4e6588fa03a417b8e65090a16048014e65a1ea3a72731c47d1cbe120c2428e631cca081c8dc4f3581a2034c07d81e900c60b640438f35073e0e8410786f70eaa18fc24191ba9e6b0cdc1a390e11a211ba619b86e88e43002c11d82d9086e0a0c3908f351b9e34cc79380f105321c7c360817b236d3cd6142828304fa08ec79a817702f242a279ac2d91e6a37bc72980f1036242de02191169e6b0b6414c871f0d8242dc07f80f11e6a33e46eb90dd1c0942de0be91c69e6b05f46bd4721850a0a0c13e87211a663c1c79a810123211c863908103050a09f48548e599ea246447ef472182f20a0c11d817d02e63444683811b05b20a640f790b6886f002c11d82d9086e03dc3908e591b9e0a6438f86c10f55380e241848523b6380a8efc071007a37ba8eec23b219243ec1338297066e45061ae839e9cb31c8421b80f7001608ec16c8e5902f237bc01e9140a3b71a1c7034e59886e002c11d82d91cb138b60d580968e431c840058e2d1e4e0b640b78e7703de476608e823b22f9475e1ae90f3832243cc14b4e2d8e4210dc005823b05b2470c71651d59e6212142418f370d0e3cca390c4370e42002a8e9d0f700e938e625183cf08251c860fc80f704760b6471c91bf222a474c0e8872105320e8438d90f700f2040c7ed91d1084a3f628e9d11504760b6472991c3a2e60772267c141099e050a88ac23b05b205e472cd11504760b6435085c91cb245ce3568e61a1f60a6272cc0f703ba01e47308425083e397c8188e589c731a7c7a8869f02f205cc71c91731cf11a7e07b82d9232d133e87e84cf0d3e1c9a8dac39f20030bdc34444a9a002173c7f54437886e02dc00584a91a6608ec16c82990e363c9c36d817b02ea38b48da8e768953002c8e184a8a3a3164411944a9847647442548d06a3a30b6414c871b0db602dc08d8d6902e643d468851cf86ba039c1cf51c382ee470c00551cd8d063f828e1c23b05b20a6438d86db016e05c40be8e531d2246d608d90f4886f002c11d82d9086e46d469982990e3e1b048e191b79b9e460c8db8e2ca36b08ec16c91b505321c6c38f86db0d82471c0b58d11239707bc8e4c11d21e9471e67c918b236e341a8dac1772369471625180e8a36f010c04b4437886e46dc69991c382f63c9a8dbc177095305e46b44437801612a4699823b020238b404582d90e063c1c8db90e5086d46de033823b00c60b6404387a9053246dc38f91c2886f) (q (ReplayFast.packedGroup 6 0x24c0bd91831d113c560d881771ca51c6616f823b1e2a3e0438c8dcf03d205b48c18d9f023643cc1ae8def1f13080c17483af068e0e7a38cc20305d20b7c11d806302ea3c9c0f487189f0337a479a82df1ed708ec14c871b0db647247484f3583d207bc73b4f1582e23c52790c1f9076a0ba416f823b03de0474879835d073e0cdc70090cc9e2b07e4174817d1d220b7c11d806303de37bc38cc067010e022c074847d0e3139060bd8ee89c03439436c4d4980163b2c7b28e011a923cd46ee803d05d239047e18f1505c23e4418980d502263e243e58415084e106c7c78f81079e17742094f1580163b2c7008d491e6a37747d98f1503d2390479081131ed63e227c6d13b00e53dae076803d00be3e347b54f219e42002a7e1c3af1ee93ece7d9800a9f1b02143aa848509063e443438f8c9f670ed4174911a9f3b0b848744f6b8d72025a720c1af03623c548cf8e409e9b164c1194f3580160414790c2e922623dd273fc2e91ce30ed41894e59840e0e7a725c5490cfd38161da82e9222138060058f75021637a61d78dd785d20c4a1c3c38701d135fe174820722c11ea6174810b22111c8610386228e3f08e48c247178b6a1872374c20f0dd243320a0c5810965002e0a0800b1f651c2e101806923191b06108869f812e1aec37c400b8282002c7d0462385ee412221bc5af0c390d7e36a86bc80170504774800b04760b6c1af82990e3e1b040788721035e026a1afc1411dd205046f787210016050421b8d6903d21c2c1af828301f60b6c74882030c46034c38b462385061a7c7a8805101f608ec0318d7f1fb239c48d8823b010e0b6c03182cb05321ea438386c70c4647326bfc0fb23b5357e212858100f243e41084717820e3f648288fda8e171c5c729443782821c2c21b800b06be1c82385c101001605047f0827d050a396221bc16d1d210d7e0f48f34828310dc0a08f6b1dc63e746f482df04761c2c79081af06be06446af435f82f637a47b582df1dc63c840d780ef235e392c0218f6b05be07a411d811b21e60d7c7308fc68e173e747718de902fa357c38581791c951c2e16f823b0362064601e80ed222d050621b800b05b635fc07d81411db236f411d82990e3643dc0c88d2505060cee01e807083230b6c76c8dbd047645dc07d81b3216d05060a081911bca00f40d7828301f639fa19cc31b06c1064616d823b032200f419d419185061c5c6cf816f0d3e375c2e280fb050636b470286d700f210a47004141867235548a483391bca35540a0804302f639220a0c11d067237940d78d5503d203ec031870b04fa0a147a38fab21ba3e940bd8e491f4e160410886fb0df21b5436d86e502821eec0c883191cbf43f484083608e17047419c8de5035e35540f480fb04120b6c031817b03b63e9c3ee91911f52081c3858f471a7a45a4069917b012d34f60f4808500fa10f47d285811a7a42f2385c251059e2662267c16f1b3d12ae19b839e867308ec07d82db067209f414284cf1cbe1c2c25581af1d130a6438f86c10135398e08690409cbf0b6c11d827d050a133c00281e922f91c0e2a484f4899f03ec19d8cf91c0a375c25590dd1bfe07a4104811d1c021604890817b2306084219cc23b05b6018c19c87030e1640bc267470b99f23444021816f1a0d133e0bd84cf008612aa381c33904760b6c19d8cf9095705d46d6433984760b6c03183390e0640bc2554703823a021407d8cf9035e1c2a255c17b047607a404280fb04120b6c031918303b6133c0218dff1c02160400082111bea1bdc21987550956268a267c209230607a404280fb1cbe0a6438e87070dfa44dc363433984760b6c19d8cf902f640bc19c433b81f606bc88b4339a1c20cec19c811d047607a404280fb04120b6c031918321e6445c6ff8d9f0e0638042c084ce9aff002c16d84371afe3b646de8ebb047603c414c871f0d8205f43d58d249aff002c21b87211bca3c740be8d55050603c46bf81731d0935fe01e80711afb1ab486b91ca80173b2c0058f64886f398c21b8f6b1dc63e746af8d7f1e4235f47e18e8904fe0a1c7e485c51e993f1e36886f70282083c7e2c32f0e523eee3a583a29d1303d40f4808505be08ec03182990f521c6c38385c921ee1b1c818807908023eea6bec0f503d23f1c744816f1c9600fc0d68d7d00e61acc37e8fc51f9716041084fc785be47626bfcee3010a3e7416f823b03f2040c1d8817302f23a2472581ef023a00fc6bf8fc704fe0a1c7a68fc9237e47440d590f306ba10ec75180e7092a12641cf8fbb1f960cdc2e88ffba1ea1b741354fc7810a07bc6bf811d05be08ec87083371f8e45c403b4fc7876207e420a8fc70356074c87991cf1d453f1e02a810323513e8e24a84c09d47040c8934d7f82060b7c031808b1f8603e46bf80730d5a1d547e3848100da3eea6bfcfc31afb10947e244379cc610dc7b28ed91aaa018c16d828301ee35f4724805102de3a140f7811d02f23c743d883371afe3e940838e711cca3d1c7518fab23360b2c05681d70cfd3a8e0b78e8501ee0a0c8b8807908523e9a732d171227935fe0b78e851db207bc0428d7f090a120c7d686871f5135fe3aa86ad00f210947d34d7d81ee3b6404282db00c6046c01f8d7d1e3a07a40d681dd0d5a1abc35986e30eaa1b4c37e9189032605040a1821106360d8426685530e86) (ReplayFast.packedGroup 6 0x3cc688583a49e4f0bdc31b4227914626147938f3112e6089c4a64f47827a06ea113c8a3130a158c34482f7044e11542268636844f228c4c285630d120bdc3ea80810a6a089c31b8f378932166a113c1ff0d120bdc317867f01d20dac25d8d49044e1682798c8a3130a3c9c04280890a3e14842a884cb09fe40c42cd4f27810a022429d85431e61228e042808911463c9c3a1878b1e6d3c9e4518f27101a15344a64f27914602140448f27123e3c1c37690791e6f253429f85491e6325cc77d896491473cdc4808f31101a0214043886f20b2228c48f831b1e0e0d9c87786ec9e6f19fc1bc886e9e6b0a9c30c4f338f16147a798c67f070221ba796c36712013c9e042808706ca0e244804f219202228c78ec31b06cd3c5611f82b09e0f0214041820d03713bee26685208ebf018c3af90e7215e43a400782689dd3022c08180e89d230cac744c01f04b108962a6822506fe03a404581e09cff14fc29b4e7980aa02ba73bc1111e9939c635d87589ccb1014729d15b00e939260fd811122bd390603087cd20aa054a35cc04300c203bc70f87bb21ae1ae270fc1b3012d383e2da86169c0f456c0394e059c0e17446fa4e03809202ba2b6c56d1bdf13642984de983fa049c0d045a38a56406a2cec5a30cf216726e7c10b1b5b013c81b4d8189a2090a6b4c4d90a76157c2984d55824207d40df81a09a9306840d2812f0a6134f6089830e9a6716f48c34d078bc619723d4c54b0cfd12a6348867e87b315942cd419187b60f6432e400b801606442548d071aaa03d407c8f1d0f523e92688d0b104d1341e254819101d6341c78e80ef01fa37947d28049236d341e25491788f530ed4174862289530644254800b01f203d43d48f311e4e33e617483af0c451ea60758e7e8e3b0f541fd43bf83aa1c741e383bf0cfd1c760e9859106260c5407380ab0989133e24a8412895306440758d49001612a469284cf1b7a03bc7e144cf9c821ea4762804901d645d475d80fd1dea133c14090411df5133e3d48ec51c3e011c3d48ec501721c7a254c1911a92002c25484cf1ad205bc688811d047602dc38e44cf82da02e405b817b1ed512a611d80b90952133c8c58cf901de34cc7908fb2899f133c6838def01de3c9a683c4cf02e237bc78a8f211d2112a62548d071ad202e405b811b04763a24688871da35602e488f44a981160ba411d80bb016e02e40758067009239fc2678f2700fe10540c182031a7a35fc3da84411fba394c18981ad05320e8438d871d21ce1bf4109857d1fd612a42044d3d9e4e03f47ec44cf875e0ba488941919a92002c0c884cf1a7a3e826bdc4cd0a3534f669e827f1e8e0a1c2e28faa9a7b3b646bd8e491b02379401e80710d5e1aec69e80969b0339240b78e85023a07bc1d782e9222239947a34d7b807e01c435686e31db2464c74281731f123c741ae91889a7b06bc0bc8f1c8dd308dc89e90b104cd133e0c88ed91a92002c6aa8fa102ea05ec2678e851c9237940f7811d008646b2267c17b1c92042c7e38f1d035a05d4742811d03de019c031808b009201fc7d38d3d23220b8c7d487211f5906466a4800b04760b7c37482e90322133c6de803d1dd20ebc7c0862382260c4a267c19105d2133c13f8ec51dd20ebc88844cf83223ba417483af22223b1416f919683230ba46bd81e903223c9c0878e70832335ec0f481ef099e09fc31182df047636046e78e77032136066bd81e903de133c13f862302e608ec16f8dad209206440d88e0e8c4736047a88e051e4d133e6bd81f103d20b7c31184cf1e6a373c799803d00e21ab486486a10d0e3cdc2e884fd1e59133e31184cf1af6079c17482df076a4382311c4cf1af637a48288105011607c40f480c703ce0ba416f8f351e6601a486586231afe128479b8f311e5a174420d86990d4137a60f481e705d20b7c89e86ad23ba0ed479344cf9af607bc0f481e705d20b7c1d791dd0d5a44f4038803d007e36042678dac9b030ebc17491111cf205cc7834d7b85be08ec03190b71b0237bc6f4810f1af537fe21884129bd30ba418983b51af735ec7934d819b0237a40898dff1af6044c08791d49bff380c6ff50e589061d52870d1dd0d5a477a85bc2df216e1ab411d8e60a19701a410180e8a16f0414174913d22da0ebc8848f50a15b0ba48b650519c0a3d427c0cf811dea109477b4f81a2e601ca1ddc3bb0cfd39de8c18f811b5a06bc73b4f8182de3e046f7504982f23a427f0d08b07453f6e0d880969af706bc0c846e99a92002c3748d7b1a493f2631786889f8f042c73f4d7b82160ba46bd83129f8739fc75d4d7b875e3ba2374c2df04761ba4068810b020a043c0898cf91a6635ec0d781e91f8634446b4816f1f12341c1ae811b21e53f0e0f482e905be08ec0438063023a43cc1ae8fc3073e0cdc8669053237a459a7e1c3af1ad11c661d7839e8dd31ba438c4fb39a2235a4744c16f1f12341c1ae82970e3a43448c481731a651c666f48d688dd30ba438c80931cfe1ba410181751d1205b40ed8fb303d23c9a7d9c2df00ce08ec0438063086e0a64408870701d211f43634e8982ea3e02374ce7f05be08ec79a8e891f021ba41038e91023a3c9c7ed91911fb93e4624690ac8dd339fc11d82df1e6a3a247c08e9105d20b7c11d811d21e60d7479382990e361c7436d86fd0dd13e060d78f269d13)))) (q (q (ReplayFast.packedGroup 6 0x14744c985510d1218a44cb48919052009400591e71baa205c471831f0a3222444c04d698aa214724a8c313059d17662ec865c91fb022c0468eb31c2e06cc6da48cd85a203640668312911b16b432e47ed8122023c21b89508a33024404691e4844b02444348d6910d9002e1128829111a19f40a880910116023c04688cd05a221d430e861b0cae169c343853901b200bc1398091011a023c0058661063e1fb439a873d0f6e0d8c28c8868919b20a4112888d063e19f40a880d9019a0244045808f061e0b4c12884370fda1cd4394832f11512236048808f086e237a3f6c661067d08966e1882902a208944c287ed119a0c7c8f3888d11fa234e330909c91931cf439a47ed81ae03641cf87ed111b1a541178f288fdb08944c2802510520544045808d111a05cc3f688d311923952469c151130a234c3f64891831a054444847ed8fda202c3ff850b0cc20c7c84e488d844a2614012882923da1fb4464818d111947b64c291ed11a70544469488d811602344468e20a3db202c3ff9155899a142c26b91258f7e1ddc273509d867e19ac839c6a90f9137c681c83c891a7198418f818d11230d8c839873e911b3af40d98dc0844b035c012882902a20364099816f02d60e7c3478f29211a0894446895d1be21f9a446d059109d089644688d30a1e0892446c95d113e143c44683eb11214236016801d029d3ca62b2859e9d7f131c23d4dc38122023426c8536918700f4459c073224a1eaa112c8bd07d6230a012c8b301ae20a40a880db01b20094045808d073e088411281db0266230c448895d8cc20c7c19888ffa2aa0cfa47ec95d0a1625ba464c8c90a16234a479c661063e4232459c8fd116619ec1c088f291fb022c046817302de076a479c67310f122ce045808d11e605ac0b988b303c523ce045808d03b607840b788b38cf2153433989569053022c04688290fe623cc0b7816b1166242c33986790cf60782459c8290fe623cc0b58133210a23e4459808b011a19846e181e10a82151c47e88ff099a142c84e4dc390521fcc06b80d906fe0e7a479c8290fe623cc1c0885291e7022c04681e30a9a23ca441c13d110520a64598dc323ce3754485866102a220a42ff86690f7a1ccc19f8319110537c6045808d1dd637c40d78f289bab1a4c3394dc381ae03646e1890b06b20e7a6e1c8b30cc2220c18c816f02ea05cc06c802f011a20a41398dc31baa47b40d88d191d6609fc1438eb10b8a3afa8f6ccff066247b47134dd59052022c6778dc904fe0a1c6e385c51ba9370e41488830116370c0d681af066233ac8f68d949b8720a4441808b011a47bc0d98db519da09fc1438db30b8a370a8f7c08d19fa0cc470b91ed8e620a1c3e48668a3d706c46e951e987d623ca8f3c0d701b20e7a8f2c4d90ade14e272ace551dd606c46f851e385da091413a51e185ce47528efc0550161476e0b184d10a02140c2508dfea3b3092c126865ca3ab08f413a4fa79f4e0e0405751d1890e0f34205914f0895473e1e984d10c0e0fea34bc063046e1a5a6ffc3cf1bfd0c2e08783c10615473624583cd0ba2102a8e4c5d10811470e04484890ea946fe1478f7ca37b15ec2ad51b7820a0af405851b183fe0dc40d051af821e46b60fc80e8a357043c8d4c1fb01d1467e172830ea3371254261519785ca0ae48c9c23f055d46460fc82e9076a0e7a8c6c4cd0a39460e0349182a3174594074808d06e9461e1e68487083e46167038402a30701b4282518189461a228bec11102063682729c4810836394c20451798bd209ea04ec1b1013945de174839ea2eb10943e54fdb81da00f404b4e778db21aec7ed4e2d81da00f47168e76a2e703e423f90b8a2cb023c17780e8a2c308ec14c5149a056367a89dc2f304e544de0e9867ea26304b41b791278ade428288fc119023a363a88bc5650a01444e09690a0a2231d2c1d250b980c242e2884c05b007143ce3468688a1c316dc32e50b786120df405282d0a1630b6411c82989f53126c7d4505583fe0dc4177839ea0a30dc48344315820a02c2186c31501a60c32824d06f0e9941062a680ab03c940de2a3859e9fbb1a4c33f4fd9824206827e3c60b0ce10afe17882be9f87041c2624fb38d263eb61ac86729f530f5c2094fa7820e02c27d0c05508de3dae1e883fa9e5b14f426984f49323058c283498f8cae171c02d83d307f5261626884f492e71cfc83790fe92cb0a9c82d494d8b5e185a48fc53f08aa14c246bc7990b0521be0b18500901b16cc01c47d58f121de4274479b8f321e6c3bb87c109d2192c3354227929a089c347891f0d1a261446b87430de63c1c40687d501020214044808310de263c055896512e6115421b8dbd054a0f9c1fb819b0071259646b87430f1602140448efb07e62592480c5b30b6200e246bc8d7120215bc4b94901844e235c3408085010e3e84437898f0b5e197430c8317054e3cb246bc2270d1626443468985010a02247b589731202259477d850b0f121f0446b490187e6253246bc2270d16264426b88d71f4e0e544804fa7810a021c1b38fa58c9a19aa7d0c2270d1a26143458991010a022426585210f121de47c084d112c93e0628584e69ed7263c26c82270cf214c422a894c9ea30674790c4d90a65228e3108688844f2534113878d0e8a228c4c2854510de19fc042808706f23c827a6c3790cfd) (ReplayFast.packedGroup 6 0x9fc41e52518b260602925c75d21ce414c874800d21e949262bc9249082a038406784c72495493e2d685c6a49b195c28147658eca1f1a925c4af0f46019c9268d82a49349242f984af2496107c75c924b083e492425784150f460384067806b098e3e4c2e28f5b04fe211a925c4af082a1e8c925924d8a1e14244c1896aa4970384067806d24994926257841501c2033c0369249249610a4926c4c71fdd492e20a80e1019e01b42638ff0a493107c21084af082a03840679247898e401a832c72906693ae6832866c9ce31054911435f83660d7a732ce651d7206c46e64e65836606b46dd4d8789a21c0a68cc4550c2d33fe0f790ba99df1efc394832e99db33b467f8ceb035e33f2676cced19de06c468c4ced836606b4676435f812e0d7c0a1490d802e001c73248cf8d5a1d5c20148439ce2025a41cc06d00ce361c20d8ff28f471e8c421919906b20d5c3458671107220f430584af105d20e6036806b1072243420d88cf1f0924360358067119e353241cc0df019e01ac467860b121a0c4c1818f6e8f4720e47d987a324870d5c8cc47a39086129c036806724861e8a42bc3191f891e8e42b87a310854916394874b24570c0c1d347a380da019c46787a3117209849138938919f181491584af119d215e42184a700da019c921923901be033c035890d126a16043458313060624a478790452052215a921c60b08854906036806b00ce351c91fcf3d05123da291cc06d00d6019c20b84251a8d210e8cc8fb30d1619c41ab8843107248fc06f80cf00da01ac03392390c16352c7c18313083e3db4181890c90731a2c338883d1072182c41748398a12260c41c523fa45648fc30288cf0a12260c4b1523f8b920984467850913062312915c6050c1648aa421d1830d1619c47d9860b108548f613e827f1ac548ee0368fef0ba21a1c80448438d1619c407080df019e01b403580670626131c6c18f931fde3f34141868720121744421523981c2033c91c498380da01a42688502919f233c1308982a473182c2634fcf8c463f3a820c381208148de3948330a46b046485c52338d1619c2918c0df019e0c4a917c5410cfd39467288d05050e38f2916c98121fd3d067a082871a7d3d26141827f1e9148ae45c8261127148a613f8d84a44f01b403592258b5a17ba421c6051085488e07080cf098d4886359875d0836100c0048072a43f184c30a85eaa43b0b6c81d46998d3209a290dd08b0749486632b865b049d485e2a081e4a42b0b8c13451d38966474c3b75213a09a104a908c4a30825483e2da861ea41b17848ea520b8c5616d42f5520988de480e1e8845c8a5714ac85051278712449a8ffd09f04e547f61bd9024832b145c0ca51f98206070405643df89b60f7c32e51f785be09aa801c1ef023a06b480151ed820201fa8f3cf310cd9427611884bb0b41415e24f860f07be117a427c68d23ea3ca40b5884e845f01a4033822f03013dae0358275005e03a272ac785037138a632f86669c37134432e4e198d2a415a6eac64b0c9a3952688c1f922c90afe2d78437057e185a46cc5c700b63daa452c5af0542186243fc38101560b4238bc3e307e200e238ac055016519de048808f0e2d08961128dd50cee214c3f0837d0122022c047843705a20b4c17c8251132e236433487bf0f8a1ca438a90fd10fe22948078820920b09847be48e38b5a21b620785ee8cef024404786770bfe10dc4224677844a17cc33b851890a70244047843712091f863f0885290cb344403a47e18fc221e434982250ce5217e195865c909f134488b484b8122023c21b46558caa1dec273481d8a9a11ea3f0c225109e207443288e30fc20c7c330808b005a0074046885f10da212c0a7813d045e23f67148e1b035e366a434c53b23cd217e048808f0a1619ac3df885f10d21edc2d3861d10e921a6048808d0996133473f886891c719841bf909d10da238c2668e190a8221a2471c50b0116023433587bf0eee13a409981e30a9a217a40ec08b011a238c434881d240623f4427831f0cc206348f6508d8f7e1ca487f48fd8fc20dfc8fb422586b214648ff91fd109e03640178273075e47e43f0822507520c7c47e886d0d2a19fa70cc091011a132c266853710d123f633080db019a0244045857910be11ec47e88650a16482247ec3eb098d089618f8661044a480c43242258fc2207400e802f011a138c84692090a1621b4117822504b2212c0c6813d11fa386413e8e14a413212c09e920786621cc43e4866aa40b1e6c2c251f9909e19841bf909d23f221b4432850b0cd61efc3bb8221011602340f081db0a8204cc7c48868a407152442f52018116023c16851ff90a647f61be808b011e0ebc16851fb86320cc28fcc08b011a152c8fbc14b03c542761bf808b011a42728fac543130947ce71281af1b2547b68f6836291b3198432f88d8a3e31efc39490fca3df1f248f251ed8e7e1f048f251e7812202342b18534a3cb17fc334509d8a8e08a40f04f89899a13a2471c091011a14f44714e5589d2370e19889818e621df2471c4d30a6d224600e8829805e096228cc091011e10dc4cb40258116023c169400b8116023c41480250016479c28c88911f120d644578817130206348608251059e21e2448d1e710520094005868f0a32375440b88e313020c7c0c683630e861e2c448864b0cc6)) (q (ReplayFast.packedGroup 6 0x3f3c04183cd03ba1ab434b85c51ebd0386930805d01c247e4015841f2472106c67b813300d2019c3d18181041216243d087531ce207141d28924838b01ac7c983c11f9a0a0c42340e1882a038406784c700560174210841b083e01b4034841d0a0a154475c806b1f26171441e402ba47204cc0e29247082a00ac00d83d913060fea258d2751aa6105407080cf09820f666c387a312be14242868988838b48e4099806900ce07140c043bb81f642e20e2cd71038a105492b81d38d1a0f620e2ccf700ba35c425892390232019c6c1848107620374067823319f60eec85c80dd00ce33dc02e8d711b060ec4067823303a607cc0f788391a4e1a140e2867e896301ac0338d4d01be0b6c81a8d628777019c25880ff1296358c69183ba99f7020c0428cfb0382349a6abc3a70b161e743a843bd877a19fa0e9c48100d6019c6a680df01ba00a40e981c307020dec67d8d27055e020c0798d5705be12ac8ab4d3181c2033c8754d0f8e0a094a67bcd891ae233da3ddc1eb0e47046487a430b83e643d204ed10b0cd9017604e806d00ba0c2c20a8d851aa6488a02ec30b013a48e420a806d1a6201747df842508523ef47e0806d1ae6379c076806b1ed21c8c357913d0b8a3d2a391c0ed007e469a02ec415061648e404e803f00da01743918d731eb20a0c0ee86af0e0217148a28f568e4701b420a80e1019e006c687925509823e9c2c8405d9aea03dc099841501ba01b4035805d0e4649543dd8df91bf610a47c38fed05b6077435686af0d760ec47168d771fed37ee07b80dd00da01ac02e8f851fd60b6c0ee83b10d5a1abc35d8e2d1aee3fca6fcc02b003637de233902b1beb3cb41fd47bb9bfa10a46fc47239aea03dc698803f082a01b43918f5903ba1abc35d80991bee10946fc472382660384067802b00361c8c26091f507f51c8e39185c50f751c8e23380f7007e01c435686af0d76171439182db013240fc036805d1bf637d46bbc1f3238535d607b803f00da105403580691cfa3a6414184251d2e01c435786bb1ae602646d54d7381c2033c00d8ea308ea3e9a6b8ce711aa7164c8c14d31878248c2691c0dd019e15348d24d0f88ea495267bd239026601a4033817e90c3153440047bba4be01b4920859584fe3d2a185d2752471027603680672472359c04e8d74859306cc0778096813b105406e80cf0056006c43084e30a1214341fd830b24ea02742a2823306b2262204ec09d0cfe0f14822859523050276033806d24da027492e8d22813b019c03680691a1e046487a86d90d7600ac00d83fb00d6351c0678085013a33dc7d08475015a35c46b982c3059211fc6ae8d5301fe42ea04ec04301390c2e20a886109c600ac00d806d00ce0fec286850900d2343c08c813301be06ac2a68e9f19ee010c3dd8d771a46078c0f7838121ea1b6435d809701e20c2a3ddc06700da33dc0998d3103ca03bc3dd4d77838619fc930806d00ce35dc2ca91f98f46262274fc4150056006c1fd854d00d601b40338d4700d2343c7d08475015635c46b9808908fe0eec6ae82db01fe42e40f581ef1a6247e4691486180ce01b4034813301ba009c9388e9f19ee218469181a303820602430c06700da04cc9388e9f19ee1054067801b10c202bc056927524ee11e403680690a0a361c4ac818d11ea0de433f83c50b2a411293bcd870ff549d6033806924e704cc0c0486180ce01b40348e9f19ee04cc4308180a4df152c4c248618056006c0ea898507f602ac4304e9f80ce01b40348d0f023249cc69181ef1d3e49ba939c04300ce01b40348d0f0232037401381a30356050c36886d521ae1af487a80b7012d0c2e1858d5ca4e301b40348f2d0a0a157c3d1895f92be143c4b5526f808606c40a1525d81ba009c92e526d80ce01b40348d0f01ba009c0f78d2324bb070c1b581a0a4af00ac00d854324b91eee033806d00d2343c0f580df01ba017492b82110df61be436d86e50f760cdc1d4839f06ba0dac8c48d22a4af01b403381b319ee0374067806d00ce009c00d81ab035a495c056435f808603bc1af526b80da01ac2f74d5385b60b7c6a952698aaa1d1c37043c380d2141a1ddd23107860eea933c7c90cd91d963b2842aa4cb43d437087470ab5498e32d8506a47348e4930c5512305425e33490970661496e07b828305b63f4e3aa90b90d5a00140384f3d8d2a19fc1de859e9b1301b492d8d859b0a107c20d8fe29b0b3f4c2128fd0883b01b40338f3d083a362420b8d849e7b107c79e4d8980da019c20e8d889e7b106c21090069bb708ec81d46a185be1a82374c27f0dd11c8e92f80f700da01ac79e8ddb00821c8c3d5525f85f20a0c9204fcf9f9e401292ec54507f5496e03680671ace35b420b8d6aa4af348c1bc81a0a43b09f490e525383d60852924d0ed23f548e691c92478aca460a91cc98324921e8c4c4895f0a1a019c91c841500da488c20e92530cd948e692487a31312257c2869239082a0384067841b0842491c07080cf00d617142638f93107b20f47ad5239a49248e44c184a70f462624036806712be143492b8f58a473492407080cf082a131c91c52598f7e1ca48fd523980da01ac0338f83247235ca92bcd75247349542e2883d1ead3d66036806b1f0a48e47c14f579eb210947ab5255a4aa10942138ff4a4ab3fbc2148ff0a4a71efc3bb84ec907b) (q (ReplayFast.packedGroup 6 0x1540f143c387861a2c8fe8b2ca60f0d5c33a52a9862e4aa2982cb1106062952981c4d90cb94bae2d692eaa5f70bd413952eb881e17aa436c5ad0c0e21b2058c1df03c6040c0584f51804200dc1fd43c387862cb2651c56f1ea10f0e1f68b49260a15341e18dc107ee0dec97590610b8e4c24482c50b0a1a2c7a1e1d1fd07ee0f9c48286570b5a1a141e14905969247f434783f7072a4c141ad9085260e171c1288259047a090c34184cb0bda241497d90150a1a328a80ac4e70efa1dec39887c720294bee97d9302a60f153430685f301b60fdc1f38199260d4c262f9866d0f7e1ddc34b8b3ca5f7194c32683190cd21efc3bb92fb09cd4c1e49e927f25b219b42659124a60b421459a5303a4fe49b2980c6610cbe2fca97fcc050a122f8297ec3190cc20cf297dc50b1d7d4bae32c85b32591455e9758c6497072e0c5c68bb10a122e8a5c1d2fb22ae143c5c152fb970e14345ce52eb8a1e312a75fcbf10a1a2f6a1e1c199011a4b5c90983c325d5036e0458091019a036c75f52f9811a00bc96452f7895e2e0297ac46125e7127424f92d2a5e317f42ff8a62a5df17f45c552ed8d1e19fa975c37b25ce00e40cc92c8a5d315fc7e652e7864e0ca401c5173811245ca972c21f03ca04040c052e387a2117a970c5fd0cd94b7e3028674a5bb090c12c52db899a4a5296cc039064e348a96bc3270b66197296ac3d108c54b4e3458688a5a3134427f52cf841a1612966c1331e594b2e2dc865ca5930dd417782b0976708345d95103a20619aa963c3211c354b1609991fa8d471a8c33452b985f24ae26e1cdc309d94b0e1fe85d296b3197c5ac52c18a162eb295fcc8b0c062af2406c5c707ee203295ec50d0a16285a95dc52f0cb933be67784d6a57308241d352b786320cba95ac13324ed4ace28592b1827a49da957c053015d4ab617c82cca557142c93bcdd524ed4aa6128832ea34b469427550e18642438283bd0771df54a9e82d81ff034533be18c8ceea507034c06a92828f27024427a83d10f254a9601a8464a5470df47ee52a1841a12bc2c5493f805624fa49ec02b12794a7e83d8366a53b063478e529b85ca0ada46bc78711ad4a66086807ea52f062c78e52958a163e04336529380664282948c50b0cd94a3e26d8038a25744ac335528d843203a27c0c7bf0eee3e02945c68f0d114a268408338a50f127c17892829dd706347755285849a08fc2e35283856e00dc232528182c6141293fc50b0a1a3272714c5f51c5149f60af8038a4f717f4333527983fa049c0d152778cd6469e3df87290eee469a938c111098d49b6677866ca0cb41943df5251827a494292fc0390652497626e865ca4af059c92ac4dd02614946106910ba3f6412682483a697670e9c8858668920b29bc5d98b5b120a2eda920d06f0f1148fe28584eca4770c2416a44c98b16132433652399e3a420487e52318c8a0e9a25cc4b90b35488e92c84d6a4433cc426b521d83ea03a290ad06f23f547e602d82d4911700ac44551f78a12142c50e51f185ca0c4a8f6d1f10cd547ae83883348fef00ac3fb492b805624aa8e9c24505da0ada8e4c0d301a20adc01981a0a37b04840a751af83ea08ca8d3c4e9234b194c19851799bd2141a8abc5090a162e328a2c0f923a5449e07786c09abf03e46af470f80c61c3a875c0f9244142ee26c886e920b17e448250b381ea084282fc4832379394e07c8e52a06f081c8984e4183e63902811c045013106560f88194a017088c81b5005891e47227ffc2e9235d3fce3468f288f9f121c3e747cd80ca1f327b4c03d0f953aae2a08f68848f091c7554feb84020eea164c04305913f6617590349f9f0bd48bc4fa7820e3e9a7a8c5411ea11ee608587b88f5703b43d54fc18ba2089a295c2010a553efe3488672809301248f645a38402168a7dec2ed20453e5e073845e9f0f174434c4f69833a14d27afc5330cb60dd27acc085010e3c727abc5f50cd13d2e30286709e7b08f41394eb985ce09e2364c6c9000600448c24eab868609da751c23d04ed3a7e0c884ce9d3300442014e718b5e171a716c0f70d31382e32d83529c071ab40394dfba16601ca486c49f05e2184c31b4699921a1a626fcc23b23ed379e26c856f09fd37062b78f2087b30f648f58ebc9b13150c27a4d858226043c2ce4d778b5a17aa651cca31aeb17d42ff8aa899472ab42fb8ca29ae7042c1894d7186ea0ae482f452b825e14aa6b1c1011c05354e26985329a6308047ec4d238cba0f5468ac5b90071344e2ee921099f704bc29790a099ef07fc1b882ef068e049c1cf90a109b2449c27f4595a47e0a0c2ca49898b76114c30b495f807e03dc0384847854e0b3241ec055015912c6873840280bb174490a402b80d2105491c805d005612c420f841b1d4a488c034802b00ba48e4258841f00ce106c752813324c2494475544b180d2019c0998d15082e12c46894839a17e1af234bc4cd09cd16263ce858a883b08dc90e43bb8a5a068a117c1eb0775071619b905481c31334892402ba472046402e813300d600ac20f841b01c2071420e8f93045e48c47e681dd05060b6c35690d7219217147ad823704d20c2c91d9004838b038491c802b023249842b281c487b306cc0d68dc0838b105467b9239026637e469892571e7a0174210841b247200fc20f80df00d6402c7cb8e0b1ffe) (ReplayFast.packedGroup 6 0xb648b35425a7ea0a24358542389a2058c28154218a7a19faa0fc67d05a150760b78984a8371344437541780b247d295dd2bb06e93ade33091e49b97505c75b8dcaa8331c2435d80f091bf023c17888dea82f06cc6e55415836606b46da4ee1810e02147705413847a0d4489d4f87891e3e1a1e0c3c122b950460768074a81f0bc415b540d8cc6502e130894a8d571aac8094e318b3604442cf4e279c4e367270bce171b29220e44188f89c57368c71081af1c61389e71581af1c39385e70b81af1c4d372e6e581ad1b713ade0d88eb69073011441c80f0a7eb01049fa5409851e01e2a03c04100e5501617991fea8070a0c3865401a13e09d29ffd1d9055d35260ff83711a914ff624e9202a7f709142ef8274a7f314540d153f7a3b241a29fac28900e14fce01e8072a7e3034407284c2a5c7124c97153ef8a8616929f6c31f06c54fae10081a0a7d3016c1f48038a7cf021c0428db6a7cb1b9437c5337806e00d499b44a9870212a29f1c6910b493f2e07e8fcaa7c327a44d5826114754f7e2d686050b8d0bb612282ed04e5443e085910ea7bb004400b903aa7b713442804141882e05029ecc4551cfd4f5e17a8278a7ab4e8c4dc53d38a7a37029e8c49d08b94f3e32d8500a79b15540c986e50f211d963b28666a797116c29853c989ba140a7e1c05b26d911ae2358fc2a78f1a443384e2d8ade4d02155c2db1c590a7e155829f078544de0ea9136a78b427c13b53c38bc237fa9e0c03f023606b407a8193270a01ca9dfc1f30e45457e0868067040e457a9dec08f05da03a29ddc487079a100a9dcc11b03d2064a9dbc2b3055e093430b53b58afa07b485953b3824e3faa9d8c3b9075a19fa9d7c5af0c314eb69d2874a9aa714f46a953ab81ee01d29d4c6b300e54e9e2da8f34a33b03b401e919ca74b1cf49d053a3827a47ea9d0c31b06c5440e2859102a50f01b403484d90ade141a4a5c31f067924d6015893507da252a25cc545097143ae24090eaa047184c943484786f2211a078c0f1204540063459000a6f714ec9bd506d8a8241b2925c691263d0efe08383bea3bb0b7c8ee50d580c2492a02ec5d121aa0172386c70d0d6601c40038268a30b43ac20d905302aa00540029184a73f021467f5049a09243fa183c309060e03a2427c543109d4e762b2859c91b72fac2a288db1fe54e6e0c6851ca72f04f487f4f3780b20fea46fc11121e1236e2b281f90d1a1a2417b939711be236c1168f3701d14e6632183a6a0e341c487f4f319e6219a29cbc54517d54e5617591aaa7270e3c1c680e8a4ff49fc647850f199d48ee050923aa72318647de85f0a71f059c9c6c50326c214029c5d34724b94dfe9738039028e066426e937ea713002c0c352ff8a824bfa9c3c5c70b620fea9c2c6e50d5d4cc626684eaa5ff4cc429b856d040203a275fcebf25fd4e0e2d982550b8d4a1694282b6a70307e40ed537f82be04c29bec92b0056142c49a537b8abe3c829bcc07f03014dde33d81e4a5274a4c157536d81224db29bad347260541b60cd906ca6e70b941758618a6e3034c15753518b5e171c02d9350a5d34ba4792531984824c629b7c1ff21413a260198e88a6db0f4401c4c1b9836307c2868c309837142c60d536b957a0984666527d830201a493e535b85de0ada947c3dd08b904ae034812b251d3afe75f850f26b54da6395832ea6cf35b47db82831ef14d961798274a6c707040e38188a6c31284209535f832e14ca9aec02b1ab620ba9adcbd717b6142c5f05359a68e19729abc03f00e53d2608c81eb2171356e6ad8d391e923cea60dc50f18354d56095865ca6a7081c2824d678832109c6b34b1f963e142c58d53518b5e187489685c6a69f1a5c59c534786464d1a8d9c05523654d365928b450a122cda9a5c35b03114d260af817ea68313649984d5ba682356a9a3c3250071130624b84c0a68b00ac417534385ea09d292dc06324b54d06144827d1a894cfe6b78fb905063df299ec71726771374192865ca673058c437850509b6104a40ec0ab10394bfe97f8bf6a2af455c62a8c6b0a1231e28abd1570a1a142c6274d5b9ece3d246ad533786560f52364c0650d9112a62a384a88c73048c31c5335825e1972946c21f25194cce7af8f67050e356a998c5410a614cbe18d831917854c5660085f714fd4be63a592310b0d4b2632e81290a05441698a8648a0db1384299500f82d2141a7afc285051e35125b5cb6b14be09845a54f29870216bc15386191e5206742a086871ebd3ca62d782a70c32187424f8f292405402e882900e9f5b0e0468a4f29871216bc153861d012218641c080ab0a9a0fdc43f845305a60bac12a8313019e043c01c819903c134562a3918e870f153482c4385870a0e1a3eac38101420c2416842298d2a08a479445618a8e088c7f943938d2215948054391899a1f5428e402987220e4c014444d8d223eb2014c37b25f20f0c0ce92c920da00a4074844d0ac23aaa2dbc5b71a294cb6329851ca6572dcc1f58b70914715444515329a23212ca993d07923194c962ba8688a647260427553218316077a98fc3570ce5175613085d4a63b15d42068504a38b01b48e2531b84c23dba98cc05b04b14c5e3059232a62b1a943a753138be648ca988c6210aa24b4a987c8d70a35118624e8460a113422434b530d8606294a985c0b12613))))) (q (q (q (ReplayFast.packedGroup 6 0x3a746ca81e701c61234185925b19fe414c6cc82df0d66365c89e8d3d1b2553be1eb8d12a9cf365c6cc8d3d857234f2a70d4e701ea5382a73cda31d3a3654143842929cd219614382e310c953b68ec82b6a9d7119c26154e7a9ce53a63568078a9cf435c0fc820303fe36446c6911f02a9539607d80f729c73644a598cea9d3b080c74e54bb8bc209d274ed4bb1d3a53860fc8d90a97752cc0c18345040e038c13994bb02c21412a6fc1ff223d53766cc902f2849536ea558278a9b30c3c6cc535384064d4aa6bc6e10ec21022a6ac2b9061d5276036883701d20ba4a4e40778b96108403b8408a9a70bd42518636a98f0f34202549d8c7a3662a12c6471b413fee006800f1ff5436686c826aa07b36a40698485091e12442458da11b3a36946cf943f081e41742af903c8fa3177c6d380d501a2034c06687d119d60434a688e53a96e36823e8c5e91b3a177c6d380eb0082108414680750d5a43ec3e890b11b311f460898da10fa212042428d9d0bd236a23e8c1131b4201042e487d11ca636723e8c10f1b2203ac02f80870bd236a417087d10eaa36340f6949ca32f044c6d08481090652746ce4f8b85b250947c582968e3307cc0f68d8d1b2205c4a638cea8dd31d5ca55901f202236742e485df081210846d346c5885203dc356940886970dc4295806d040e12848b280eb05de1b146cc810b232e33ac6c9834b1b2a1ba419b87191b350d2e17691e306964a0e2f3865ca1a7366c8698d92a39304346d0810b1b3210e4a6646c586e214ac250820722ca1b146cf852d2506428430a907c8d8b534c1b8852b0942081c8b28da301d6018423f808922ce1bf41b8808f0b021b1410a81ab074246c48e49055003e00d42da9358a9a701847d493611b3e00d46d191b103561b12a68c067021603a2a67c1731b35454616d82df1b3245446cb510987aa4422a66c6471b4d532e6d294c98c7e381a86fd0df04294fee16b82d905b60b746cb8d9527f636a2a63d4b11b3203fc144804100ea1ab43ab94c51b52127c9dd8d9ea98b18fc6cc54c3821245f467594b105120104a5a510f848a08f488794c186fa0b4aa5fc3af1b35443e122823d221e0b3aa5dc23d1b2652ec01094bd886601faa5dc24504a20354084810d0216366416784331b4636846c88581006e104c84f85e10b3a369c1458a54a2bf12348af8da4a97318fc6d054b78c8e3662a5ac0f900e952ce0be8d9aa963105c6d154af891e1022a56cf3d1b2552ae1a28d9aa95310cca3c4ddb810e376aa53cd9720aa363aa52d0dd294718f46d354a1850a09f41418da71b2633ac31f90dd1b41527e07f82e30506106c7c352e388ce4b8a8afc4870902367c6d0809122bd5206296905c90cb17344329480a93b13f46d248658006003c432549b82ea52666759497883e368a02ec05d292d5016343917d19ef18fc6d4405d83d207b46c78da509f20174a028d9480bb13f467b8d971b3a05d46758da3083e0174703c6871b51017602e90050012381a02ec48f0ba208ec04382e300d2018c02e840504fe439c3b08d930d6e5264874817300e6364401d81e903da363c6d2808d024e13e4121903707aa00e2a4cc0f5292f05cc6c8549582ea366aa49c9732741524616391b2a91f10c46894dcb870202840f248fd9b9623f284fc4f7213d52362858b792917142c09e8a08a91331ac507813d16fd4d7e2a0935e92d320444b4813d115105660f58158918703b4461548780a2053aa42c767088d520e02c814ea9030b8c143875aa8ff42e486a8f55802a100a69ccd391eaa3df413f8d6e9a7351fc14382811a7151fe79d828d1a89416e0ff905aa67f4ccc99f507b9e020a1c6954e51851a0a046964e479ca241ec68682831c8d51f609681a0a0f741ec1428d02a8f7042ca3cc04f00fd51de236852327f9265e106909a906f265c1f68836932f265ca3b85ff106151de2fe8996a8eb135c83a90129c570f64715520f9096211241bc9970bfe20da8f9c08b011e19ec169507b850e0a3c71e4eb1a0f61482712c091011e483a70ad1f31c29371e6e38eb103623892a39d0e727754c4e1f680da9ccb023c046832120b537260d88dc8932f212c98989969c4f399471354719e7a493aa37c5f30ce151b60d78210a2b3172420547cd8f9a45640ca54358b6a50d229cc4d90a7151ae7d484cf08f551a601b80350655519e2d69436a8cb05240af8184a8c700d426f8e7f27d614c2a30c5af006a0a9c1948f35086e416c24f819f08b9517e1538379108e5176169945b820a02ba18ec56f0d1104d618e81350661516609e899ca8af04640ab545589021022a29c66121da4adaa28c16303011e9e35487a6a89f03d4039544d8db604f437d8fcaa8971d5c3bf5449a2b64eeaa23c3fd09fd05a60b48500a88b0b6c13454438d760b22645cc8b027a285a03bd15b00ed510623a8e788acf03cc42193ba8437086c2b3859e9e631984798543f8b6a1862a1ec5491fb9175633185d4a87716d4a1cc6290c314ab680983a3052a4ab23d4c3810f51397e18d8e5ea2f345e429c543785da17c21eec3dd0a521192a19c65d0be2427ca1954358c5217aaa19c2f3069609caa18c059130950be3458f4aa7174e2c01c5395894a4e52755c4551d5550b631485eca85713649474eaf83de07c47575429860629426a8c28b04fa3542a13c05f01ee) (ReplayFast.packedGroup 6 0x4b9c38682871b4e176c2ee865d1b5204bc6c780850dcd1c3601a802d004e007c0af8267018606542e480bb051e33ac1b4833700c6366c1ee8d99075e0e7c97387b51b4253846ed8d9720aa49521eec15f1b1a0a3c67581950b92030c08b94e50506454c386436985d20bbc6cc8d9729ca0a0c6ed434b832a099c19b80330bd21784883911e851f0654207815f0696137428040bb817633ac23e8195004e00b4031828f01d2459417b903c851f4724086834b1b42120c6d240bb817611f40ca8267066e00b4019806307ba034c1b48da7051e0a1c6cc914b1b290da62f085dd1b2a36a414184851b320da46d043dd80c609cc6ca82870506369c6cc85dd29f236a205dc3dd0176031c0ca85c902be3634061811700f243d4829870d1b2a17843ad43dd818e057c6c6811722e1065601a83dd082606542178da0832b0f740af8d8d004e00b46b88da5032a07ac6c88fff299236620cac03507ba057c74e8ceb29c2104c20a8d8d0186045c87a8d0722e6414c2428d9f0d6636a40ca80791b2a0a1ca478da69d3b00d41ee84130872369c31d8da90f7253dc6cc4d7189ba057c2a885009a0f00d41ee8413082a057c6c680c3022e43d485c905300064ea21eec15f1b1a030c08b847d0942126c24a8da51b3e36840f9808929c242e2133c15f1b1a030c08b826708fa128424d84951b4a367c6d081f3011253840ad4267803e099c1ee8da11a0e4a646754d079a0e3664a72803504ce104c2e480c31b463a7482986b3280636542f08da708525022683c3dd1b4200d41338413004e00b40318d7102261ed4878914d20790f7601a82670826172406194e11f9e36946d1834b19d60f7474e84251b321b7c8298d07215e1acc6ca8073000e09aa1eecda301863a7436f9053215e109435983dd227a36527e7d4e1006a099c20985c909ba057c6c680c3022e07cc241815b010a3fec6c78d95025a4a0a133c4151d3a414c359843319d6099c6ca8d071b320f76a7294092786369a0cac15f006612142418da91b4a3f3c0ca832529020f740984d078066018c6b882e71a0d099e2198ceb1d3a414c35986df215e1054061913d04ce366405d8d7084cf10540618267050e427a133c26700e944f614193ab04cf001c1334e9d82be363408b81569ae30ba40af8d8d0186045c01a8027005a018c07487b529a203ac0878da119d636440f5815302b6414c04280030d66363c039812d025e10542138d791b4d341ea7c8da90bd209d220ed4e50ba210746c9863f294a3682432c4151af21d6e6d384291b451bae3ad88650b9237fc6d346e78d9a1e543134559868e366a1b4ccf91b350b8e0318285050e3664a688cea8573183c32e42b1804e00b403180eb29c203a424c8da0832b00cc7e7860f2675030e06194ab01860b5c0198272818b179432e40c381720b5c08b8035003e009c01680631b2a0b8c16d82df1b5236646cb91511b42030c7ff94d11b2233ac062835d25ce0dc41b48d8f056235c46c986870c6e010413f8da50afe0ae427084651b3e44f49c28194857303246838d9d08364512158cd9505be365c0628035005a009c00f82e31b5200cc308925e818b365416d8d9900c600b416b80c3004e03a416f8d9705c636a401982b720d21844184933b073d030e6ca82e31b52127c6cf84a31b3a0f342528da5004e45446d082df1b2e0b6c6cc80c9018a030c05f82d7022e00cc31782b1056e0ae41ae83711b26363c11b8517032a1b9c375869b0e8e01042ac8ceb0afe3a728a8c2e31b52018c24c9150a3c3184432e461f868e0172206cfa919d610942bd840d1b32187c84fc4311b4d187ea70861f280e01e46c9828723c2365230fc48329c2038e07186b6881b126c6ff94cc8493427c6d282491b46091401093c301aa126c206861f29f601fc67554fb8af610948ca8c9ca9f31214247848b1b4236746cf80910f694eae14193aaa9ef533467b94f5894653ce2ee8dfea9e311fc25947b98946018c17594d1003a20dc3dc8da6a1e30bac87854ef84fa0a146c990dd1b4d539e2e48408a9c7478c13a8d97046a0a661708298a23f36646d3863d1b51417e86a840286970f3c9b0834b1b2a17a42f08da91b4e18ec703d02f1b410d2e25084fd1b1a13dc9b08063205e368470394e10696369c2ee8d791b520b8c9cf91311b1d0d2e703902f1b421284a598d9100c620dc82f834b05ae0b6ca688d9886974d842e484fd1b1a07aca708ddb273e365c1a58d8e9c0f40bc6d084851c0d417e14082851b2640e46cc406380c636840f3820303fe081c6c6911f1b4a368c87a86e10e8e417aa70c0f901fa538a74ed4b31b2134f62bf855a88831b84071c7730965018e0318d3d087a33aa031cd3d19d6034403f8023003e45a403180dd01ae20349f840639a7a33aca598d911d3a36540718d9905b603ec03140e38882039406880e3061e188c263917f27e1018e69e8ceb0882081c6d294df00c602140ff8d8ea9bf1234a778d9c80c734f46758e9d1b2a018c0f3916720a652546c694df03ce43d269ec1f9040607fc6c88d8d223e34f482981549a7b53846d382071b4a07fc0fc8d9101ea10ec69e8d9d29de363c0428e9d1b2a018c0f386b3227a364ca739166a9df12442448da929de367aa73ce9d1b2a038c16f82db29cd34f60ff8d8f010a07e46c880f5040e36941018d8d223e)) (q (ReplayFast.packedGroup 6 0x9242f0806309463daa30fc61f03e63632683cd071b31381e21d94ea9baf099ca4c4d07a97e375a47fc41b296921962e28d928e0b09fc11b8041296a094c38286b48f730bac8e24795847a442220cc4210d31099e20c85c91c821e541338d988f2b381c47f94cc883323fc6d38d070f72367447f8da71c9236542e794dd04cf1ee46ce87951b5223fc6d3883729663644033806304ce0bac4328da101d2367ca708481083212941e68da5080a15fc8194e538ede12ca724c7951b5223fc6d3883700ce018c17a93431c8203a424c8da1221e191ca6c4e4191fe369c683c10b021a394a3dcc8ff1b4e1e546d487b91b32341c08694249a0f1e546d484a311fe369c41b806700c646e23cac7951c0d33fe17294d4955308e414c47958f2a23fe5548da911fe367421c83cf1a2523fe6e78d9927f623fc6d094e129663644a4a8d8d1b461f3624081eb082e1f34008947e9553373c6cc88ff29711f3620b87cc91ff013c7314865893e0baca6847cd83d6417a3dacd9d1b2a0b6c03294e108fa18fc6d4849f094a367c6d28089079a52c486181ed1b2252cc67593bb0ec21adc03c471985f236a424f8d9f094a3694a5883cd01120194a70847d047a09146c98d9705b21c6486147958c76369a124c24929751d7ea558eb88eb71ab487d80d323aa364c0758063068a09ec80882351f16365a03ac04101d6513c03a8d910512043c6cc470d8506539487b80788dcf107c6ce84951bfd0ae602082dd29ca3e1c03a8d950d5a01ac87d806305ba42c47c38d97277a3652155c70d1b46369c2ee8d9d0b921d6c0868ceb0dce366424c875f1b2a0a0c3ca82ab05721072386c75b021a33ac3738d991b4e12646cd870d0ebe365414187b508762aa4306818106ae298c0a88a7706320cc433188fe8f6b1e546d1475f81a6177ca6d475b9b46369c3738d990eb640bc67584990f2a10ec24c806310624d148dc475b8932018c3ad8d95050653bc675470d8932018ca59811119d61c341418d950eb70bd42ef8f6a8e1b368c08894e509321d6c3da8d970d5a43ec3af8d9505ea1c323dad4b319d6126403c8795883e53cc6ce475f80c60bdc1d891dc8eb752cc675806311be01b40158d9d00f2456c9dd8d9f0c264b8a386c06300d6177c9de91d51b2e42c46c946e785d6044c6d384990c460c3c82c843b0d9b130c2a284c6832b43ec310806305e606546cb86cd1b3a17849068d932162366413a802f04921ed46d041958916478c3ab85c90bc206546ce46cd89160f343ab915905e643eca71455da142363a1b4c1ed23850ae62468d9d086a537a147c1510301099e08990f0818702ec017801d0062024441b8d9f1b4e121c6ce85dd086a484a05dc035017636741338d8f025a04bc061847d091e12342438da91b4a367c29682b908c9030e0618da91ae21072061cd711b4a0da436682671b1e02ec6ce815f1b1a030c08b8027005a018c1478d9922d636842ae8d9103d6461467594d1093a367c04490b88abb0da4147855d1b310a3e05d8d9d051e36542e88d711b4a0da4366815f1b1a030c013802d29420ac40f58d9129663924675949f1b410da61478d95017636741b482f71b52174417482ef1b32365ca50863f0d4236843888761239a45221b4c36904ce363c6b88da50a5a367c28a828f1b2a02ec6ce85d123a11b3e296902a8d9b009c016806301d6538407484971b41189e94590548abb40d46cd43dd8c26503a1a5c5d129420ac63af93dd0815099e133834b1b52057c6c68085017636740618027005a018c17582b107ba03a40898da1090233fa1eec34b1b52057c6c681ef010a02ec6ce8061018611f424f84990d9e367c6d0876107b9099e1a58da902be36340f780850176367403080c31b32539431386cf0ec2099c24f84991b3e36841eec3cd2962100a133cd9929ca057c6c681ef0186021403086270d9e1d1c363870704ce366c19b83dd069636a43438da50d9a365c1478d950476057c6c6834b1b5207bc061803500c61a0c2ae855b0a2a145c6cf845d052e0d741cf83b10752364433f857f08d23682366c15f1b1a0d2c6d48d990d0e3694a7281ef0186021403086270d9e1d1c01a855d0a2a145c6cf861308c9189e1a58da901763674246841d8d0e3692133cd9907ba0a3c6ca80bb1b3a057c6c68027005a018c133847d0902457c074917d19d61ec46c842679b32539413343dd86960da617b8da886970a3c6ca815f1b1a07bc04280bb1b3a030c2e8848f06960f746cc841d06d233aa1eec2e9069702ec6ce828f1b2a174408b8027005a018c1a583dd01d65384a7280e91b42366424b84931b3636946cf83af22821f321eec15f1b1a0a3c6ca80bb1b3a123c0f780c3010a018436687950ba2189a1a5c0bb1b3a123c1478d950ba2057c6c681ef010a030c08b833702b602ec6ce815f1b1a045c013802d00c603aca7080e91b42125c2498da51c82367a147c03305e652ac139426782be363404281ef022e030c0ad4195879a102a05dc28f19d606542e48267066e057c6c680c3006a009c016834b1b2a366c05d80b703e607ac0f78da51b22363c25083b1025a04bc82a8fff1b2e366411d828304d24324356886500f102ee0af8d8d04ce0d2c6ca8d9b051e33ac05d81950b920cdc03080c3006a007c013802d00c60da41ee8d990f6a0ebc6d0839f29c2) (q (ReplayFast.packedGroup 6 0x33ac038803100060922061c2471b3201d40e28249000e005c6c681eb1b22030c8be4031800e005c6c681eb1b2200c48be4249848e366400b8d8d04ce496c67541c5802e363400380eb04ce33ac0438085017a365c6c781c52169091e03a80171b1a001c075826719d6043c6c881eb216a366c19b83af032a021c04294a6832b005c6c68007021e36440f580eb04ce33ac02f8fd280eb001c06a80d3019a099c67582e30329017611e80070077034c13940178ab2005c03a8d94802f001c00b810f1b2201746ce84fd1b4a07b40898da10906368c2c0826719d610946c2803b01d6017c123825d081e2a9c5ed8937049109765658c01044e092612e8754848f001c00b810f1b22044c6d0805d1b3a368c2c084fd1b0a369401d80eb04ce33ac02f85c9081a367c1b4825f04ca29fa02ec03b0eae001c00b810f02263684075826719d6106c2409005277610246d48d9f0b9224346cb82df0d9201740c4407580761d5c003801702263684069826719d61d7c2e491ff09f636748cb913e8077368c003826719d6005c01d8d950d5a044c6d080cf019a02ec21280751b261ebc11e834f221100ee356826719d600ec143819584fe21946d3403b800e005c0898da1006303ac1338ceb1b46109403c401784ce33ac6cc80311b2a0a0c00b8d9d09f6368c0ca86ad0d8a369c01d94f71b4100ee00380eb019e03341338ceb017601e49fa80710dce364c01d8411212106566d1826719d6091c21281951b41091e00b8d9d09fa36946d1826719d636640188d95000e03ac386876f032a3684241857b096506563c780171b3a13f46d28da31b3200c46ca82db04ce33ac00380eb00be04446c881ed0afa0da46cf855b0aae124421785151b523ea4314905c802f36640188d9505b6099c6758283032a1ab43ab90c91bae091c1248269002e101a123c267000e533c08a419584ce33ac6cc80311b2a0a0c00380eb1b46107c03c4031800e034c0b180311b3a13ec8ff403182c6366400380eb01a6099c67580310d5a4fd4a56403182c6366400380eb01a6099c67587571b3605cca4d8f3d022a4eec6c98d9f27ea1d6c2e48409091e36a497187d10c26365a003c247000e368468380311b1a030e0f994ca8063001c6d080c3032a36740188d951a0e53941338ceb09fa368c6d284250af61c347294247848e365c04780071b4206546ce806d1a0e018c15580e905e233da155cd07032a36740038da1094633da123c0071b42030c0ca8d9d1a0e00c46ca82db04ce33ac14194e500be021c6ed90e90b920f3c123921119ed091e1338ceb1a0e00c46ca84150e19001e00381951b3a01b424a8063055620dc8dc4007832a367400385c92061063e0f58d90800f091c6cf81951b3a1254031806d000e45946cb80311b2a08ec0618d0705b6099c675828301761a8438487070ece0a5c1ae84490a2a063c2ae4007848e367c04480071a0e00c46ca82db29ca091c6cf808904ce33ac0618da9032a367424a82830dd60ae46d385c90dce368a003c0c31a0e00c46ca82db04ce33ac14194e500be40ec00390a6857336a431e8d06848f36a40ca8d9d092a018ca4e8e071b4d030e0ca8d9d048e36840619030848f091c6d281951b3a01b4242847f1b52367c04887208187018c0ca8d9d00da030c6d4848b1b3e436c23e91652079030e1238da5032a367403680c30e41091e0ca8d9d00da018c2418491091236846d48d9f05ee436a0cac195018e091a0cac0311b2a06546d082491a0e0b6c1338ceb05065394a4b86988563124c70342498ba20ae2123c24700d20ac424382491b3d0ac60ca8da11a0e00c46ca82db04ce33ac14194e505620d2c15cc5cf055636a2124c1951b42099c675806321b6525c0ca8da11a0e00c46ca82db04ce33ac14194e51f0e36a415582f10b9e365c350871121921d84356840700124eaa123c1951b420ff468380311b2a0b6c1338ceb0506539412385c9049236a415585f3106e10642468da50e42493493542499a0e00c46ca82db29ca0922123cd070062365416d94e5048e36a4124c48f0695091e0ca8da11a0e00c46ca82db04ce33ac14194e50556173c210869d1b3e24346cb86a1219253a20cac3fd1a0e00c46ca82db04ce33ac14194e500c6527c3da841b090236a41238d97011e0bc407480691b1a09243e98194848f00c46ca826719d6341c141949f1b520ff43da82f7048e09246c690cb011a363c0f8841c849307cc20e424780623654043848104ce33ac20d8d0705b60a0ca72819580be3cfa018cd0700620bd46d494b90062341c0ca82f51b5218f421d8da6832b00c417a8da91a0e528c0ca8d9d0bc2133c1ed91a3048e366a0cac03105ea36a40738d0704ce33ac0ca85c51b26375c15c419584ce33ac1448864806301ac683826719d6018c1248da121b6367c0188d9d032a0a248694031849236840358063092a03a401888371b4e178421a84ce832b09246d0806b1a0e099c6758063032a369424b80e9106e0aac6d4861f082a0ae46c991d51c4a211230fc26719d6525c418419584ce33aca4b82491b4201ac68394e50c3e369c1558da904ce33ac0ca94e88c3f341ca72826719d6018c41b80e9093236a42e582dd0d3a187c6cd42499a0e0be412494b71b4d092668382490bbe33da124c2491b3a341c17c8063298a09d438c8f6a8493) (ReplayFast.packedGroup 6 0x178c31b4d9983fe46d26cbc673283a140a6cac9851b27260c6a74d919e42363e6f4850084f7404413d82f5275d363616c871e9b174ac44f84d8589b2370432e81ff28f91b7632d94ec8d434fb41b091cb0dba1a826a8c57523011d962fe87649a9f05240a6803893b307a44ec47d182221f426a1c1e927811f3607e87cc9a6f1144a314d2f85123542696c087284d0f0608883c09a5703dca044d0786fe48ea675c283237d0ae625e82b885c715e417145e98bd2534a66fc5b528592ede07693f2975f00f4a08446b892611aa5d4c1ad27712df62a28b7c8ad31a342b4440783a2101a0fac1bf03e92e8604193e6835307f40d44b97820e51025c5c32325952df634a909c96db49a43914b5b820639e2572c42f1f4529be02b909093b303bca36497584ee09d419b82d702b521162f68412876f124ca7543ab87560edc33f47d38a5a412a179c2f304f11ed64228b7d0f6a1f243a9910114dd1ed63e98975176e1ed45d78ceb25222e824bdc20d1aad1f4e3e989758d162e5c4ba902915c925de29f8dc092eb21145be87b5175e276410689750ce229bc1818d57095e182c5c549758f6a2ebc3458fc7171614246758ba0908b21144bd8b8b12ea2e841f58b9692eb21143da8baf0a1625da422cb971a0e2edc4228d07176e25d44ec8b5b17522b943da8baf0d1e1ea496d8ba096b7341c5db897513b22e5c2a68ca309b215bc2998b6d0716062c5ad8cdf0f7e1cf49f64d0792ea27645cb8cf78a9a0dfc7ee4975972e33dc3df8fb3176e25d4330838b16b533de39e8ae520b214fc5d4838b07122d6c34c8b6c99d70fcc5cb4cdf8cc225d24bdc7b5175e143c4bbcfb3176d25d693d83ed171525c62d18502915309bc12748a78a8a463a3dac5650f6921962668f890a3a04cc99047b58d1a1ed23e9c7d3176d21161f692ee8fa717fc53747b59152229c3da8e310b3e166c34487d18932063a3dac545172d1eb60c791948f2b04f427641b7827a06da3afd2ff08b203a42b8c57126bd1d6e3148e0e8e3316d42dc82b68dcf04a419546c5a8d2064234ec2ad049d0cce18d833286a70d4c17994008d3306349f6429385261a6437386c50d3a46641ab86050c162b645768b210746098433183190e271d3439b833c8dcf1b9c285829316360fb459346e78af21c4a34cc2930d321b9c2bc850b0e274d341f68b2e8e23198c19e470d86961862375c56f21751ba6585830314991b9e34e83030d8b182c52646b18ade136448f469d9f66182c585469985262c6ca148b0d0c1629442f9869916662b7434e838b15e11a7659b865f0cd21ef4399826125f91a66149860716350a4e2bc84150a12143c9a68fb3161a50a428485790a1e10549a684af23323ecc1ab830d0c0a294457885f31666198c13082930c422cd42d7894d25a615bc8158698852719243d687130f3e0a4c20f85d68d3329445998af104c23db417693d70c322cd231ad31f18d5187e24091848bc307ac10845df8bbe4f5a2b4c5690c661a222aec73d0f0e4cb41b1455985e639622abc033006e20347a844bb891a15f4201944b0a2112ae9da90f9289d119602b805303c510d602f828305b6429a20ec1f90466034c1cf4419854e518479492a6881b04840d141f5824207d40d144078206014602880ae87b71874169849f24110ad601b82af056a0bc44c4436986d20f6c697827f1e1d0f6e144827d1a590da67818d2b05063c02146c3710a550a1e153837905a50a061b4828120f60a1c2bf8f40850f3d141438d428503394414682811a9e15fc6a5436986d23c347b0857f1eb90da61b483db04fe3c6c2bf8f9a87b734dc2bf8d8a86d348a47ca42918bfe47941818290869f13444c29423029a052420893471a4509a61718ac505c609a43308bf9071631b41ca8c390cbe336432683030746336c3a5943f0e7a0d2e14a836085c709a48ca42ab8702077a147c4db0822140a10dc67b0cfa086a134c269051e0aac66d42b9845a1672155c2ab0a8a32d2155c68d0c6618d4330897b12ee2ff42b2839d1c6203a2147c2690cbe337a134c65f0cc218a4318862f12ea2fec66c89710aca1a341ce80e904d232cc2a2859a84d3197c25d8cb284cf024424e91a884bf0804850425d8c321192124c5bb2345091e0358794848b04f491684ec838b0a9c30e419588aa18720c7c2f72359030e23792d4817719e49bb407583fe4e02031c0fd21c9017602a936c8063041415e919e802f11bc8ef400d86e246c482890a10a82372a003c01704ce06040068007021e366416c8d9705ba36a416d8d950192099c67580310dd21ab2018c007021e36640188d9d001a0b6c6ca94c321a500c600682d91b2e0b746d482db1b2a52ac80f400d800e003402e917d09061214018405d84ce005c1478d8c806310746d4400d8062365400694ab002e363400380eb01a6099c6758279214a364c144828d1b32369c089810f0bc236846c891851b39003600b8d8d00ba063c02e80171b1a07cc6d280311b2a00340ca8d99280a001a02ec0311b2a003400b8d8d000e03ac1338ceb00be429c002804102b6364c19b805c801b005c6c6800701d6034c1338ceb0176018c0438089010a02f4001800d1b2e367c6c78071048a0dc48d886ad20a2428486b852702a6372c9d884aa806301d400380eb048e366406183a10d6201d400380eb04ce)))) (q (q (ReplayFast.packedGroup 6 0xe041f68a208da3181c36847d19ea63edc13e8f7886c304fc28580fb013a0f041c087d10fba1f644ce88010be60d8436889ac86c30c6c32f866b0f7e1f24394873d0ea60d8487e48018a160c6c336926d0f7e1f2439e875306c30d846c683a28fa3142c07d809d06360f04099860f0702237c4f388010cda49b43e387c90fa21e743a985830c8a0e8a400c60f0702200440285f30bf21b4451a48df8bfe4b6a3e8c55104a2142c0b1886f2502411c26d840f0fa219b48f387c9041215fc3a9818303020e8c1a2902d04fa3e4a3e8c5f30b8d1b469c185ad267903ee1c080fb027a1f44307809d06361b4450a85fd0cda49b43df82510e7a237c30783810cca28dc4aec60d1ce1237e1c088df146d1b4607d813d0fa21b4446948df8c520d2ca1f46d18bfa0e042ff89a281f719f40998985070203ec50985fd0fa219b43e487530f7e1cf404e831b24da011c07d93a106c20e8c08d823905b2050c73086d081f703ec3e8860f0cfa04cc4c2820d11be3224479c5fd23cd237e04e870f01f719f40998985013a074c307838101f6237c662818d1455237e0e9867d026626141c08c8b0fa2183c09e8a330ab6234e070866c8f231ddc34b455b8c0626aa07dc1d30cfa04cc4c287d10c1e03ec04e428b886e333a07dd0c127421aa439f87430e7a1f04379878b0e9619b433583a30516192c13480fb0a3a14840f684890ab61e443a386bb0dfe0b241088f4715791f4633e8133130a02740e9860f07021f44645850d198a28ac0c693a10e7a1d2c1d1830315791f4633e8133130a183c1c0809d0a16143c5098c890e1f083436fc18d0d534eb41d246a18c8a162a267c67d13090276099867d130a0272264c5fd09910276267867d06fa0de41c084b90c1e074c04e8b6913922d9c5b2820d099a139c2f4c77d0ea60e9204ec3790702133c307809d027a27e4266899f0bfe4494336409d86f20e0433e837d0972133c1bc838113ee074c618820d151a17fc04e922a899f0de41c081330cfa26140e986a118360de41f68c248783074c1c083790782133c2f486a18a1627ec09e8b688bd3133c33e837d06f20e041e084b903a617a409e86a116d117a630783790702074c4fd915513f1133e33e837907020f0409984cf130a27da267c67d06fa0de41c083c10972198419b81330cca074c4c28c31041a1aa433485e902c2107426745e9866e0de41be867b0bd219f41be837907020f0425c86410b0e1e843a993988d530f040e9837906fa0e0433e84b918621f243a990868d43083491045e98aa246d225cc13313e22d7c09e8985181d0f061be838103a60f0425c948d0c1e198433587bf0eee17a409e869716ed17a61c0837d0d2e281a25cc60f06fa0e041e081330cfa12e44c286610cd61efc39e8c630d32281225cc67d06fa19940e9898522ae0fb462b43c1863e19841be84b90e7a404c9f683c1074a23cc3a691cb0e6e1b6419e870705be45821e0c31f0cc219942f4833f0d521cdc3e4874d078117a6104833702660544267c35b030512e6330874b0f7e0f061d186430cd10d4e18f84d72442234c3df87c903da04643dd873d0ea61b6c80993ed07461bec04382d9035a400c07d822f0aa6084211dc661063e257419890970e4e1cc4394873321de1f243a592fd0e9217d4350421b96de381c50041d383a60de41be867d0cf615947f981dd83f246d20e9c84f06f2183c1c0821b034a058c1a983370af219f433d84b90aca46540e98ff3073638c48c1886f0a0a411c46f84a30fa23ba486d861d003a20dc31b85e90b9217742078e0b078201fc1678251047607748608d291da20a0c41041dd9d5e046c0ee81571a2e36c47438e83007e0a0c0d8870e83bb1b7c3709053215e1d1c35984cf03ba37e46ac44cf9f36133c7c7423b9ee23b9c7478f9f05be08ea3d6c3031361166e0c68ccb027a2eaa25cc56506f2183c1c0821b034a058c33d837d0cfa166c718859f230621bc2829047092a12e426e8163066e46541cd87ad22ca3ba400e88370c3a053c31b85e9000e103c2ee807f1c46343470983131c8e467274ec643212d214e7e389f286a70de4429856506a53a2e4808ec686a70d4c33e867b0b3638c42cf91831d3a3a2c2824353870219f40b183530b6e376e00d802700ce376a2dbcda923290d4e0b184d1282e47d44c181491d8e16dc1a94f03862e386a763ce1b1d8e4d1a780c98309a20fbc480811f0a023b4e9b0924c9d8f0f3ca114e9d82e6167a745c4950f59368e0c6813d1b45398e9c187169baf375c37d4e5197724e8c5af4e498b2e4a3c2814e418c6a2dfc63994891b49381e09e8c369bd72d2c4ee813d177d376e0a781848c5b15948da44cf8a2e12242aa44b98cf6436c1eb859720ba12e415086190c5a133a6ebc6db23950cee076833a847708ec86c4da983a61f447f94da79f1206343ba877b21de1f1c7d283629b4b48b47c44d9b81de02626c7c4d926f6157c6c74d999406142450443538cb20d4a307c38106f2183c6cc4d1f864a1c5a3d8ced31d6a3b1c73687b11a3d1ae67458e4d1bd61ae47914d85848a26ba307c4d90cfa19ec2b7831d1b8236141cd8531093e37a43078d9b0a0d36661bc837d0cfa19ec2b78d991b81368e83881b6986b30d43da4da182be49326cfc4310b8d30d64ff813d1869367690a86f09b2313642b78d909b37) (ReplayFast.packedGroup 6 0x2740ab83d90602142c4fb820d09ca2efc33083191d3a442a272c3d907020de40ab809d026e0c0428589f709ca30cc32f8a8d0bf20c0c5d944e586f2055c04e813703a60f64180850b11ea23e43688c1a86030e041bc927713ee083418043d982ae0de409b809d06fa4aac6074391879e4d820abc379026e02741be815707220f649118bb887b30de404e81370cfa0df40ab839111d223941ec8c150cbe481c78189850292053448043d98cfa0df41bc815711d223941a743c1930a508c1e78d4e8723143c60583eb1819055e1bc8381026e027433e81570722143c4f983eb13e90e463f787f3130a05240a683910f7e1ca419883191d1627721c8c7ef0fe619ac26b865f13ba0d3c4fe4157826e0274106815706030c041d3912b0e96193491b43018c86083433687c70f3a1a820abc50f02ae19f44c283790a1e05244c18059026e0274843874b0e5247ec1f78e8b1775055e1bc91e911d905160de813b812605241bc933714de353c8ec82ce826f02740e9860f06f20df409b814516d22d7c5b3813b16ca055c2878b6107d62d8a0abc20d074a48843a88b4b0f3a506c2a892ce827708342f4813a828b04dc0e9860f070202741bc867d028a055c5d28b9d099a063433284eb0eea1df483c86f51df614740dd84450aa2024c5c9847b06020e440d38e2117061434461843d19f90e4626e815f0a010c06a4184dd023e14020abc13703a6183c0a28ba5031a227c1be8b79126a19f42688985029205340ab87350e961efc1808ec716ae0c7c3a48a6a8603227c49a890082af1cf43c393ed06c62d5c3298d6910dd05160e9860f07020df40a2815706022e1428784e486030fac5c84157826e183c1be814516ee08340e9809d1736234c3cd858b0c82479a0a2c13706fa02741bc867b031a055c1068301028a2dd42858390828b0df404e813702ae083433e8985029205341be8889110a05147458b4c828b0df409b818d0cc24fb439f87c10cd205149784301841a15442be8da716ea1344a0d8501050b05848da4157831a426c37886ed0dea1bcc3bc90ef0f421d4409d83a516ea055c2a8941b27da2d320abc5850a1e4caa0a2c3eb16e504ee2858f88826f074c1c089d5026e143c28589cd13a20fac4e7413787020de44e4837d03a627544cd87e30fce04dc0a287bf202e322c09d89cc828b19f41be8381013a0de44e4860f13a604dc3f187e70eee3e244e8898528460d3c0a683cf1e023b1a09bc9cb133619944e3835b0cc2135c3de87c90e661d4c4a583a304fa0a147a985c51fcd03ee0849168813b0d840e9838101f60df404e8837113e222444b87e7041a142c8f3409d86f20e043078cd3026e237c0e9866506c203ec5c1837d0266058c04e82090302139402483d913a227344ea899b01c2405a04eccd302c60de41c0860f11be074c332836101f62e0c1be809d078223cc2728eeb031a3af4739817d0232055c69386d920a600fc36986b3028a257c180860316e10c060c683010c062e1a180c18d060201cc301c6031a190c0607c830112f5257e01f8a6114d6257c03880f912f523ce07d81d30cca0d845c1838106fa272c47989cc89cb2ddc5d289d3170a29a4106860323cd04de09981d307020df409b806700d241140c0413799a60d840e9860f070203ec1be809d0cf604dc4698d17173a275453584e5031a34a464586d1175934a63df87c50e7a1e1c3cb851d0aa24a0434483fd081e18845d683630cbe17e432885d29a2f142c5ba89d114ce08340c683a50e961d3439e87c106c619348f248d3974a142c5cd413786c2074c07d860f0702234c5ce89d5026e2e92469ccd306c20e0407d837d1a2e234c5ba89d114ce08348f385f90da22e7a68bccd30c1e0e0407d837d16ee274c534820d23ce17e43688ba691a704dc46980fb0702266c66985f902771b444eb413799a6058c98e860f070202741e08379027604dc0c6841507360e7407481a501d601f47398d271bf6055a686c4cd0cda1efc39e87870a3a3bec2a88445208e0d9414a861d0f69334e07d83c10702271c1b08b5306fa074c5a68b57041a142c8f385ff14b9237e0ff81a4899f4d1c01c85bd1c3503ee099867d130a074c307837d070203ec04e83c10cca133c6318913122e28145e5818d11be455c3688a9b18ce17e432f8669274a1efa46fc37d01f60f042678bcb013a183c6318381140a063448b891306f2237c265864b18d216bc669865d07a24d1c1fb93d10b2e2642669c437057e39c414a85f31e3a41d433348df86fa03ec1c084cf013a183c6318a05031a19ec9d287bf0fb21d0c3c5851d0aa21a2463486291c52319a3ecc18d2741133e1be860f070203ec09e8a07099a074ca46809d0636133c12887d90be6234a3ecd24f0b8e282c2d3865f0ca9133e1be860f070203ec09e8a0703a6523404e90fd0e5e1dec34b43618266133a07dc361027a074c33e813301f6261404e83c10fb2094487e87310e521f243a588df210e074c49a8961157a1b446668c8b8cbe17e433448df827a2fc453d8805841a48aa3ecc0fb0fb22006303924e8fb30d8409e813301f619f44c287d90be639c456085f919a51f6633e898503a61f641f68aae8fb31f643a687c10cd2197c1f68caa8fbb0a9421b47d9a45608341f68ca886c30e0433e813301f626141b083ed143d0d8607d836103a6)) (q (ReplayFast.packedGroup 6 0x1d3495b90130b5616a434d871b21620e8a2cdc67b031a086c666931f17e24e8439f8abd0e6e50320d3c13b026e02740e9860f07020de41be867d0cf6069c6098c6d141231e415d8c6504374e5c09e84cd2645069e0d3860f06fa19ec33e8379070204dc04e8c730576318c6088c6f140e04ec54e931f179a198c9cb87270e66502a0d3c37d013a069c10d8c6b07e6318210dc67b0cfa0df41bc809d026e069c15d86350cf619f41be83790702027409b81a704360aec607818d18ce04ec5e5866327421cfc39b940b153512e631c94828437283c15d8a04834f074c1be838102760de433d81a70a12086c2cd84b91f8e36622cdcfc7181512e60c68da3272e15f4993872684370df404e904302760e04507818d09c652240db93a0834f04ec09b809d0c1e0e041bc837d034e086c821818d141d086e33d837d070204dc09d867d06f212e498f86970eea1ccc10d44b9a63e12e20d3c4e30cfa19ec0d387350b364c7c72090428b37086c25cc9f1097239442aec9811f11086e6d2813d1416277c331940b1341069e39e87771f124e8425c413b826e074c307838106f20df433e867b02760aec10d8b7516ee2de41b0931f1f8e2dc42578509034e235c8c641a7969a2dec530826106c215440d38ecf200209e210dc67b0cfa0de41c0813702760aec0e9860f06fa086c2ae42bb857619c210dc67b04364c7c52e8a6b14d2297c106818d0475086e33d931f28de086a15dd31f09a2365c15d93370b35086e18186091f761cf410d8ba50d322d5a10dc303041a0e9c3a787510d4a1e747e3821b095e190632493110b0d086e5c2818d043518265b48b65041a3f1c5b083d98a120f622cdc43126c115761bc8381139204dc4eb813b0cf6266c181931f138e11ee7f0940c86c7486ca06436196ee272c0c68b5e84372734106821a8577134415d434fa7da2324a0641a7834e069493c812f006a0394209850684372d845b8823b169d04ee1be81d3013a183c5d58bb10702276c5bf820d027644420abc3f3170504ee1bc8b6f0702276c0c6873d0f0e0d8c1b28653052a148422284370f6904de33d813b026e154410d8688826f02740ab837902762dbc09b860f175606341be8b7f03a62ec4106855d2221086e31487b4836f1cfc3a187790de61e2c7c481b70afa463209dc37d013a055c09d9043026e183c639818d0cf64e843a18c7f0c521a247078551088a3cca09dc1d3013a055c09b83790cfa086c1b084d108f6310c483890b041a0d3c5e291fb22161cbc17c86f3037a04ec4c2434f82ae02741bc847b06c2241c485834e88f70d8410d81d3013a183c0ab81370c8224d44c68cdd031a0f041a78c04878347ec84093ec86c3086c0e9809d0c1e055c09b837906c2310c61e8c37041a0f043a583a706062a521e0c4cd0eee13aa1b0d0ff0e4e43bc9d0818d0c82337210dc1d3013a0e043078157026e0de433e8133027a0b1410683610436166c35442c5930a334215dc673283a140211dd08f27d904de3078381026e02740ab8a38826f02740e983810cf60f0433d8381013a08ec09b8609102e204c36841378cf60df41bc8381013a183c09b823b0c861fdc3a48a01102e28742578163069e28c48fb8da5026616b44d887ad26760f641048a43144e0fdc16182bb07ce40ac3ee8038857716b41fb83370cfa1ae423d82bb058a0f9c9b6935904de4862161c2c31f4218723cdc18100fe042c0868fcc8e9319ec98f823a869f19f41a74643a63e276a1ecc303095e355a11dc67b0702074c04e823b07833d2c51f423b8cf60e0404e823b1e96276a11dc67b06fa0e0404e813702ae27bc11d89ef0f5a215c128924e84770e0404e85f30cf60df41bc813714021eb435583a3052a1d3c3038a43287e1a9450e8621095e19220abc67b1e9504de7a58a0e813b074c1c0837d013a04dc0ab83c104760f6450486a113410f661e0813702ae02741ec86428d43423480b46438476055c09b809d03a6183c1be8c6d031a524a301c661212d16161e78d510825156ea118391283508ee1e0813702ae0c6c04e860f21fe1c9c877823b07b2156c84b8269031a0d8a2adc5fd07810f6687f87310f920f6211dc137013a055c87f87310f920f040e983810476156c80b92ab134d156e2ad8a2b0a1a19b211dc137013a055c1e0802b04760c6c0e983810cfa1614405855b13d2425c32f834f1475161609b809d02ae43fc39887c907820f6628792e0878304dc0ab809d070219f41ec85850476180c32083ef09a21fdc3fc83c113c1190687f87290e96421a301c137013a055c2c290ff0e5e1bcc1ec860f070219044cb86028c83027409b83d90b0a0e049558157047643fc39887c90ffe1fec50989e50da228b464589a68c074aac87f87290e96421c51443c1a846506c1e083cf17164d822c2c60f06fa0e041ec813702ae02742c283ef07e631222c2d2ab21fe1c9c8778c630fb228121ecc13702ae02740e9860f06fa0f646278c6d07de319428ec4cd264643fa1ecc1d3126a04dc0ab809d0c1e43fc39887c907b214740c68c9312de08ec5fc86d119b2322c562451d826e02740ab90ff0e621f240e989350702285c405823b13d21b4451d8c8b13550f6609b809d2926055e1ec837903a6055c272c3f318510f6609b837903a6055c04e8c3124ee306c180c3ed1851055e1bc8381026e) (q (ReplayFast.packedGroup 6 0x1ebe96b925e8f5b18e42788a6e8f23161428147758b6608f42e34749a81641cc645404b809601fa38dc71b1c291cae046921c8e37371c0d981ad1b651b2e6f981b31e55179e04e82d4818b4a2c1cf403b80ce013411e80c500fe00ec06680d323aa1b2c2f383cf27151b2e11e804d018a00ec03f80cd00ce067c02680c5047a058c01d45eb810602246de45e58cba0d46294849d251d0bd6a6b90f4833f140c926865b02b105760438083011237920adc303133105668d1938a82a702147c840ff83563faa06bc65d0193138426f8038818b10fc0628837047a019c06483511d45032611e8067087e031441b80c9086635dc2f28716819310cc06b823d087e019c06440d7887e031441b8433047a019c06b82731d460bd40ad40d782ba1c5a064d0190a05031681780d7018a3a9c81781751fc9031611e819f268617240ac80c5082a10cc06480d702a612042f5808d01161b2c7098ea11d1e39d46d894c701fe010c0d888428d970bd40b18f3c8bd7067c17a8f3d047a019c38b93430bcb179499d419f847a019c0cf871b04ea03641a8c5c32679067e751843302b7170c2f540c5818a0f4411e871b23c609d407383ed275e117a062c3d1009a019c11e936d01220bd479e934707da03120acc0c905ce35cc1da87af05ce35cc1aa94130305054e74d81751fa9035e85280c9086640bc20a804d047a019c19b80d71cd23fc4a2b86e107c60fb43b093bb1ffa02449b68d1f033e03146bb93af1f2e09d206bc23d26ca10542e480d702a61b843b0945482a71c6c2f283370192013411e8067219a515c0a98e2281af1c6c2f28271019210cc026823d00ce39741f183ed02a63bcc0ac81ef1fda11fc06b41598122127c22e8d1f06a1035e7fa8fed01ae1a1c7fb415387c6023438b812f26b1035e28b857b16d9032681780c902f63f92064c0c90242045c395874903d61b2c19b8433082a054c36d86fb01ae3fd477985811f9627640d58dfd02020fb402840d7822e07ac19b81530dc21d8407e8121047a1204a7391e31dc225d2064c067047a3f0c3a486cb066e1cac219902f082a1c5c06c91d50b9203247f88ffd090e0562064c0c9010202340bd87490d960cdc395843301fa056c7ea40c981b247542e480d7011602343a486cb066e1cac219841501921dd40acc4090eba414c0ac4775817237f477981af22f6026a0adc1eb09021f340ad811d1dfd1d260b6817b1d291b2e219823d00ce3a8c0b690190d951cae0bb817b1e551c6e2198d768e2711e473c470f838a127c79a46df97524e142a946d18b7a0a9430c446386f20a9c168435180d600e413a84e11119031624f934324061384062419f81220bb48f19347243e474c23183510263067c27081308d7302148d046a983fe0dbca3e464381a2039426346359da6411a307d34d120a098a01dc03b00fd17a60a381da8b37136428043c18782076a2a9c03f01ea01c21ecc30d1f690f0690b81a884cb021c16c90e884c70a4c59841d38f9e453c9dd4145854e4eba09fc49f240504ee0c586a8826f0a942de824e813b0e041bc867d013a04dc09d813f028a2804520831b03a628c44c2813321fe1c9c39990ef07b227bc33193ed20260cfc4a591cb04c6099470041d38c1e04fc1c0809d028a28e426681d3147e0f043bd8a2707da47dc27343c18e5e04ec09f8379070202740a28a01063604dc5138a43065e0b1612882bb9ce2069e1f6860c828b074c04e860f027e04ec09b8379028a310c33e81a719a20aec09982c4857733740c683c107b230120d3c21b19b9051604e860f027e069c09d8379041a05142a982bb248a2b222a9c13b034e051409e820d0bd24cc21b1c6f321250aee9cb8c3c828b0aec1b18379027e027409d8137028a0c641ec8bc4828b19f44c2813309a20de409f809d1216241c0d3820d027604dc1ec8331178a1cbc88586f305f205121b1c137027e069c106809d0c1e04ec18d836319c22b241ec863517fd0f661f7855a86c704ec38781a68577069c106809d0c1e04fc09d837919961b7c61b413f834e04ec09b83790cfa19ec15d813f06c6154c10683d90b3630cc546931f177e0c6431ac66304c21c4c1d2459b8276069c09f83630e1e154a1ecc20d1b4604f42669323027a08348fd931f14e63f1c1ec8bba8aa7069c1c0867b06f204dc98f85530b363f1c4f0459b8c6a190c2cd88528c873f1c50c46359f8e268a2a9c67b263e0d8c0d3813f070219f41bc8137057604ec31a899f0fb6269c4d6899d0636142432186631b4a1cd43a5879912960cfc09c83a3074a09941178553224518d633d931f034e0e0433e8379026e0aec31a86430d331d2c8804643827e14243c883628c6b28b44fb859b13c90d8e0d3860f070219ec1bc813706c627e451a89a9263e279c2cdd40d0e6e1d348804363827e19ec33e8379026e0aec0d3860f0b3630bc6638abb041a19ec98f836317dd166e09f81a7041a183c33d837902764c7c2cd86098e564e5a2cdcbc1151e0c0c928413f8c1e074c1c0867b0cfa0de409b82bb034e04ec09f8cd918722b145198cc5272e1c9c399940d263e2fe209fc67b0cfa0aec09f89fb1862133409e931f265e4c8c198413f8cf6166c5158a3b099a04fc98f89e921fe26ac3938733281904fe4048807063604fc09c931f13d2198c4d5940d0e6a1cdc394873d0f6e) (ReplayFast.packedGroup 6 0x14ec33f49918a162afa2b8c4d90ae126369db861a8a734d046f4853893070e6c0744981813a0b4a3c9d4310f250fd62a483f509ea0f946c943f587ea13522f7c65709f617ba4bec20701d125d625282eb01d1059e0b3819e92531a34494496b84de17ba4b1c8d502b1244e26d891292bf116c30b49598702254e055854d03c118ae09e9096893718ac905849b1c1d251672a8520925324a4344493f8aea03a249ec11511d924e61bf854b25d924ae128892a926b4adc8fd8251026624aa497c4550eb524ae82092b9102d210e1c0884280eb01d48da47ffa2de0b3200dc01b0ffd1eb600d87ac8e57006c395419f8036067a06bc01b01ad032600d80c89253006c6d44159803605623d7c01b0f5d133e00d84ce924b006c537491f8036398a48cc01b1a3d1d7e00d875e84cf006c13345578036155a489c01b1a45242e00d90da80bb006c02e490780364422480c01b1f85063e00d818e91f3006c9ac48f580362402479c01b24bd23be00d93e8860f006c18348ed80364e4a475c01b272923a600d937e91cb006c94648e180364db246bc01b26e90e1600d838491ab006c9a348d380364b9a464c01b25b1203600d880c8f27006c3c9471780361c5a462c01b1a2122fe00d91aa9173006c8b248ab8036462a450c01b1ffd226600d8ee88e43006c3904897803635fa074c01b01d100e600d803889ab006c26a48938a8a16de00d85b691170ef479a488587460a5417c887e90f7088c9f1486989ee4ffa432c5b527212186314870c908702ac1694835a18a0b42417d4350b2e1d6a415d28f06a23f22409c09d0cfd202e32c86870c3104c6194815f02611fee9b991288fef1fdc1b893d88fef1154343861a8fdf247c75586570a7e11540ca8d490a691fa630685c68f47183446c44d7803603249e5803886ab14ec1aa43bd803634ca1aac01b10d236a403642178ade166a06fc629274d01b62b190f280d714fc33f40698c521a22033d0950b1500ae08791f08037491c3d1802b0036037a015d3450037006c49f92471306006c035802b00ce0e2c45c406792564df48c1806b11164ac43fb822106fe135c3df87870eee00ac2a89287125e21942a6892880374a1c923821700d60d5449a8983003622ac449887b22aa226200dc06b00d2019c00d896b12fa01b4397877b077a04cc09e8813044206021ded33112d501b6035801b00da43fc1c4890680db006c10b806b06aa23844b593a31026088493a401b842e01ac1aa801b248e24d41de8eb700da25644a2850b256221821dec8c5117e142c958854d0fd101b6923801b042e01ac1aa89350f7e1ca440583bd21fa01b412886610cbe200446a43bd91ea23bc28592b10a9a1fba036c7bf0f0e1ca40359261126a01b4034806721fe04cc0c0850304120884265910327361fea10bc98300d601a442182211bb5006e4c1801a804f352c69f827d1ac1006e10b806b00d2019c013801b0d1e20ac0a783bd030120ae03482171bb5202e1c4806a842f01ac347906a842738f4682827f1c6902de10b80b704250e9e30593c68327120420140dd8a2a1172067c515032501ae40580dd074e0d5c067883500d617cc41783a7105601a4033888511420c0c44b88c90f7e1f243a9922b04121ca49398330919301b4034866d0a0a508c2b288c912c5221641588350606234a41ac0df101501ae405806b01bf0fb441a406b874e01ac06e83571016033e1f6895280d720ac417806b1142322c3e48753110a0e8a035c82b060620ac1d1874b0e5220ac06f80cf00d6019c2ff83131aca3dc444b827f065d23262858934905f01b403580690a0a493434385f0901720bc405893c905f03741d38357127e00ac41788c90c1a00ac128882b00d6019c697924f1272234e2fc865f0d45232606e83a711160d5c49f802b105e2324913893919161efc39490fd072a23aa464c5f3105603741d3888b06ae24fc015882f06063f1444bc64d0d45180e18c8602902f0e0405582d4874f205c1d34885860620aa429c0b700e51f9e6be8bb6874f0d6c06ec85301ba24d444b8885074e01b4035806900ce141442187e70aa2082409988930a06382c4628661063247ec84b872f0be61e7422184a70b0d037606e80cf00d2019c3f38187029608ca429c98310a5225e442919912d6019c03481870fce052c4279044910b466444288ab112e24d42718852912f225c285806d00d214143f385510266481244bc209108522160348067110a04cc0c2485380d2019c429488590564664271806d00d601a403391830aa222140c38ddb0412088c49a85031c1623848fd872f0e521e7497c4885a3064aac2b2893490a723240c343a7874e210e0348067030d0e9e8cc893f00d2019c442892b074e4df444592b503090e9e421802b1172491c8cc893f110a0824415937d1116135c3e4875319de0e9c12882f910a52216104802b112e22e444287e69193088c6ed489780da508a442c133233224fc330882b00d6019c4458319212e442c7af934490a701ac033935c908701a40358e0b00da15944c8482b9056205c49285ff250e24648c18565126a260c96d8912902f491c3d1480b80da01ac2da88098c5217c2403c2891a991ffe32d80c9055a0dd23fcc05926110dce32e837327fd1f9e033806903091f8e30b861d05e24ffa36ec2ef0db91f7618f831b16ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe740744e73a00218da731c61d0c2e18c48c94e6198f20f4421b4c33986618722b5c56b073d39769e886888047008c01086310c5e0abc22e861c9cab0bbc6c8c6190c3616ec22e445788ae23fe31786168083010447f4d11863e34424afcbc1011e0ef44af803897e7197c3308bf2850b15bc6c882170cf20a12728c53d1b21006e0ce801b0cb9391e34b8b289c83143c5954e358b6a18647de85ec9c6307fc1ba4e239f5238e430b4233846649c2710c55f09ad369e0ce854109be116c29b42b58b760ad46d34e198076108270bd45d05990bc630e82f10c2d38568068c869c274d849e74e0b882648447d480e71319381e31793249be307cc7764da788a618722b6c4590ad9368e24e928a9b1b15d42834d7588a610da6b7c6771a81353610085048e371c6c6764d4ba32a126469f4d418b6a244e92e89130071340e7d4921112993406680827d1a05328e2578ab298ef128c945471b8e3609fc6974bf585da177c9d745cd97ea35122e5c5cb0b9a173c7eb45cb9ee6172c7bf4c5f91c210da5facf7308363dda178c2f1055d2f0630c861b01220ef2403c807247a35041418f4e900f3dbc4038f4297672ecc6a584171a8d2ece20f84251f052be66a68f8508363e4a51bc0f5042910862108d6f1fca106c7ea49ff85d618da4b4c1771be1236e47a8a0e826304c446d89690262300c49589ed17a61ed49598bf513fe143c1f58bde93ff083468291e692d304c45f5492b925604c446d492b82622be40988beb180642145fa850b17a634143da866d252a49dc3e4865302661d4c495926c8d4f1a9c334493fa1fa2f02491cbd50a1e2f9a466c9c3027a2cd2098c1310f6a198468286690f7e1ca43de87331b462c52351c3f3165918ae047845181162332098c92308a2198468287b506320fcc315909702621a8c49f8c348d47198433487c90ea61ef439987bf0e7a1ca4a298319212e011c80983a30d46363249fc379114d04c63308d050c5619a43e487530f6a0c6484b892307e604c409e8935a10e333a098c6611a0a18ac33487bd0e661efc39e87b50632114484b892307e628bc51e850b026227fc9f6922122aa35d2098c45112461ed41f98a2f147a0c646828661212e25a40999155026228da315c9230f6a11441f983190cc23414506862b18d1248e22889350cc2341433487bf0e52248c3da4935926a198468286690f7e1ca46d3493588a202745128cbb0cc2317c68286690f7e1ed4a2982510e5247ec09984510cca2ecc17c82d51ac62d6c9a54923944a4e8c65644518cc2341422886690f7e1f243948753124624d43da49238ac211443308d050cd21efc3e487530e7a0e048428cbb195a1ed4a298251255a455465a8ca3185511462288547124616da228cd05210a31a463b850b0cc2199c7c084cd18e21ef4399893e8263136429f8131180a4b5c2288dbc9c0326ec8438b309bfb01246a24dfb84a2514a6fcc53f1b2137be0ba8504927f328c49f856f09b214046edc151067d238e30388e29b9304ac2824dc78b5a035a6dec3f7007136ce07c80729b6301246e782d49b534fb40d68f309b4f47d496287b4927f0c6449f4da39a0a1a8c52c4d998b5a386a351c661256e1a8c13e92fc9b2f41046bfc8170056210a6bec2d325360b526bbc26116f535d6801833e927f0c7c5af47018aee24fa129c70104a535ae05080e893df16b44f747498cbe1d222abc02f0aad358605f8d609a7b120c69e414181fa050230fc0f50c3d35a630392ea90f7151c43d4d378a7e34da2f5c0850bd51b761b686dc87b70f6c30c4d6780be429a21ac0f7086900360ff800c80ef123c03b4d6583e24f323afc4d90ebd358605e8ffa80c707b40314d3d83da34f20a0c48102812c7e9a68905963e24142878b3087ab19741ea84f11e6d22ae1cc8397115535662ba88ec8cab133432a48e391c64bec9754315858e0c521d8c565076216726a4c5f50bfe26b2682cd0507da35226abc6952219353e535850b14cd35262ff8ab6896f12dc25e88ec818b125c24c80c49a7f3c9c8ca4d3381d2432c2bb85009a5f385ca0a8dc91d652d663308b5887830f040c04b9fa5822e7a5f9cc010a162fca693c3811a4d34a60af89ee946728cc1664d27902e0b5405393869a47091c2fa8bdc9a3f150c70c4d1782060b42688c18d06cd10866b38d6b08423f42686c107255d34162fe85ff155533f62a385b696fb15945be88ec99a72bb46778ad8998f04140284c79a75e10dc619c62f08b90b9e8f182e6981b00e4536c8f5234516862ff8a6c848f091c1f6883707e20f8c46a8c0d0be61682606cc0d048e0fb46194a9f8bfe2a7a619c5f5197d303612388370be616b4207933b244a09bc38b49fd89ba4e3a123c3b30bfa17fc2d6933b154620dc2f983f707ce27f446a824719be2aaa602c56f1bdd2d9e2a38228952b032429845a1952a39c225ac4b50b4129b62fa8a6c959700dc5b349918bfe17d44c88aca953f17d454f4b7f8b8605625b3c03516cd0b9e13a82e705990ece2fe8d7487530ea41d94b6d8b5e4cea5b3c8370e2d2a5641b85f30b5e4cec48f865d07e24d44896942b093e1862537c2752686229252fc639030928ce95782d094530fe4507c8d51c3527ce32c89f293fb20dc2f9880d87ce20324f9d3190b8d27c60c280fb030527be2d88634846703540728232932f) (ReplayFast.packedGroup 6 0x388405d816d1d8d0d7e1ad8e7117ea0c343e8428180460a0449c8b8e8503008c2718b6706fe19847768b930cd2142c3df87770d1e48bc1404245827a37548d38666826b1334018402380462fac0118135195a3bb433086690f7e1ca4122802327462892122c7b5004704d4011835f048a2f8c4f192b317cd09161af8135004609145f18aef06fa3c6c779842d027a278a216cbe50a3a2ef21afc02316a100c609e93232745008e738802308620fc42d7884b048a00c41be8f311c2d00c63308eed0cd210b409a835f1dda198433487bf0eee1cf473880230c0e10fc1f88bf5048a2b6c1be8f1b1c2e0a545c98b8f14ca273c5ca8b630a1648fc4038261063e0d9c01881b11bc10d7e77686610cd239c4011860707e204d4122835f0bca0df478d8e171de60a543de87330f7e1cf439486a1274627d4511940d13491a866538c25253a287a2f2c35f1dda1984334842d8f7e1ca409a93d5164d0d7e77686610cd21efc39e802307e2091456d837d1e36385c7798295139e2d8c6888b9080db15a4314875b00da480a011c6651ce2183409a824506be008c745854f20b10d7e3328e710c1a04d48318f51048a1a540118f1b06561792011c245026a008a140cb8f02fb1a5c5c8413587de213c09a8923026a05f4122837d07f2385c1768281109e3bb433086690f7e1ca43328e4123f616bc73881330c1a3cb4774413582fa09141be83f91c2e0bb442784bf050204d4776866d0f7e1f143e387290ec61e741af8be717aa278c2578beb054e2ef4350871521f90d7e0be824506fa0fe470b82ed109e0a0409a835f06323bb433687bf0e7a0df433283f91c2e0a542168a11190a39c4153860d18320d9c0c68e8b190110b6776866d0f7e1ca495b87c50ec612fc257842b085a0ff4037827f15f11c562c5842d03660a2413f8ddf28b63db21afc28106323bb433687bf0e7a05f4122837d0cca0fe470b884f144232ec14a8e71054e18346148367031a3a2c658428196a2213c58c817d048a0df433283f91c2e0bb442784bf06be3bb433086690f8e1e743e28763026a2e0497b87390eca162c216855107fa082403782810c1a16fc40487b486bf213c5c941358e2a2a8c2878a7902fa299438a884f048a211c1848eed0cc219a43e3879d0f7e1ca425f84e323f62a8c4d284af026a162c1af8e791c11211e77686610cd229940be8715048a0df416682950f8e1e743df873d0e520c648fd8ab71546269425788470b162a2c0d683668e2b213c559417d909e26f45778eed0cc2199c3df872915b647ec099817d0cca2cb48a385af1ce24dcc79683f90c1a480c21b86171d1e13449ff417d909e26f45278665165a39c430683f90e2a2fd440387d100fe05f40bd80d301a203547969203129a10dc74792931c5626e2763cf010a053906642850f19752c665c9850f170126f67208b188047418c7a885af07123b1c01142458cca04c412289bd06b639c41f6809d1b620f9c2d783f7109603241ed8ed3054200e431c860d0eb611bc16a8313021e4d2273fc379054e0f6a064c455032a0a9401c80c920fa39fa42fcf5120c6217a4dec131048a3c6c14281311ce226f421882450b5e212c7308f31854a1c5c793c4dd25913c8633e82d4937b04c41228f1b050a26f40984f1ba8be01541434d6d9ada39c2786cf5120c63b1e19593028e3f0b7c38f4eaf89a60fe4a1d86291d4e3b3c152895f025a4f4a4dece710cca1834307c5af1d5d091609882451ce22fd43078795a8761364767836d1d8d183e0988f0d048a0fcc738830d17ea19941ad86071dda18a48ca87950c1e1f423cac6650c1e19b43df8777137a1e545284f0d848a04c47388bf51dff16bc774cf0110113a3e1f48e710b5e212c4698e0109aa1762700c3271dfd1e5634b879514d126f64d48697134d1ffea3c8109030509163ff8ee90cb604c42d7884b1dda3a3c1f683e707ee234c1c187e3114e1154482866d0f7e1f243bb8753048a380458642458d2e2c0c4de824515bd3a3e78d8e8e9dd33ba47868f2107da04c4425889312093c867868ee91e1e3c6e0988e710cca0d6c5fa8eeb149d3c3e593850d16313c360988f038b5e386a774c1311ce219947478d6d882a10ec21f835b17ea3f8c6b68f530e0a3de2747c66512ba04c2011c5af1ea2418c774863100460abc62f47ff826239c43328e8e84db478c13687fe9e0317742cb894c9dff39c45fa869c9de71a544cb4eed8be639c46824eeb9ce210fc1868d5a9dd34ebc4a682af01ce480a40ec6230a5e2072769c2a507b5296e7698a5a8bb7176c926495182ee110a06cc08f0116033406c8950834f069c2e3482b905610da773c84b1d79260e1ce89829dc33ea4908861a9b93406c93c85009abb372427f4d478b2a351c13e8d5c9da70c0c58b4ecf8b6a18a466f904f0be1189ea1d86290c4d3b1e9fb943a9d671504759922e9d7b18c431780e89d67135c340895e862b014c18a4eaf8c523a9c3ad85970be13aae8ec935a893f1ac426c856f063a0bdc31b8d51093e45e2753c62905da50fa750c3671df63a7614a8445086d3a2e314875b1d16416274dc4550a7e4f6429a86570d0234623bac7170c1908ee106823a84ef09dc5fa87749d1f0fbc3064e8b8a464a2a743c38d232515ae3468629287e01a4150856a8bcb16d403485e50eb53a0e42585b69ceb)) (q (ReplayFast.packedGroup 6 0x2a5634a9020945313dc1214a2580a63e9c2c64a2381a603441cf4a21a10a361c73c436f86de444a50fd0d70eae12347aa830a88d311a433f4a11a27245da507c303136d27f66be90ad059915662ac92d293eb039c8a149e384c227024dcc3df08b9257624c88e892573dcc2468f7a924708342c5491985460dca474ce7325a5236e1f48d9291570f9c1fb85bf12c520369c1803904ae203226ac3f909a922a668b8a328e2b090c38a485f8a7e4a8a423c5af07ee0322405c68b20512026a4186a090030c9492b44d389a6016c96e47ff80b600e23fbc5af1a311fbe1f383f711a91f4666a813d14811ede59b813d13891e563148864822b029408a475f831a2eaa2ddc5bb0c691c568ec8e168d4f113c4c646a18ffe061234ec65b02b1199e152884288a7114c01c46278a9a0dec33f819d1d35006e2a0906d00350bb695290a083e307c46f88e6e83e307bc0f88e92850f50ec1768cde81530de41538287015202946ba808b11a638c44558ebd089e186a307c6291c6917962da86292876103ca1b45a79096224a2d2c6951c0e2df22cac9c3048a2cd21e2c455038a195c1e24535864e14d22c4c09d070515b62da88f88ad7037c2b5455b8f8e143c2c445358b7a1a72275c03513f90dce2dc837288af16ec22b42c38b5e0b0a26bc5ad1a510f561b6880a8037006c26b43c58fee1fba0dbc13d036d0c8e1918918863f1a3c70342e7860e0b3214ec50d048909c6314919484430714387845c81b351a41ef401b811a024429a400d8ada088414e80d90b5a006c18f800c8057423c19c400d844216b414e856d1002006c1738271100216b47a890630c5250e43ad88a507a23e8479b809d001a0b548a19202801b18a418e809d09b215bc33c82d50a660c4c015800c84e302747a88d7d00aa0f141fd8e17059a0f3c050831322ba09c42f8435f870248ba173c2210b5a0a7440085c7003615b419083790e3a0f546d8805505a60b540159450853b006c14e802316590a7659682211002006c7a885ad28720e54834426d91c22a52110c22107de006c2ad85a7070215b4173859504da00cc1af426d8036156c2d383810ada09b411083f107c6165406c88d51dda1c5c47a824f053a0f4c32e84cb02c64c744728181026632fc656865f0d4e13aa1afc39b26b60b4c16680a106250b9e1ca801a8443156c842855b05ce088400d86651ea20e541c0860d06be349c94d82d285cf0884596426d84da0b9a2adc5a507de006c2ad85a58b4e006c33285a50bca0274375854f0cfe183c1ca8163013a0fc470b839b0d0a4a1421885048c1f058c4f787e88bcb027430745a58b4e006c33285a5013a39c442585af1e362db42f24617827a280a2f2cd8f0bc9183e738884b0b5e2db437585e59da61dd22d3c595165916963468d3f0aca354494045958b5e212c738801b0cca257421883f107c6235432e92810d0e0d4430b45718b2a351c69d456d8716006a1e9c43f0b8d0f1e1fc83e911b50f167a883fb07a60f3c87091d3281e17c21b9c32311510d7e3068055270d0c7e1f48a288453353485042218cca2572011c5af07f2212c1f48a0e8037008c842822117d6006c01183c7063d006e1148e710442008c332801b06be169433285711d7d0d7e2168022803715042d7884b06f606746d387f911a6006a18fcaef0443088455b866500460c7c1af85af07023b4c42583c51ce10d7e01185411ce2379c2b6856f1b82189c6ff431f8442293a114c0230a8e0c7c114892a863f008c2a38e8285030c7c1b342218442008c140892b0a9641645964281844219947388bf507de183477f8665044239c41f7860d1d5e08841f786651ce218345fa879484431794656837300461794495835f05022d9c30783190a1624ac33091e50f7a1ccc3df87771a0e336c26682210f6e13ac2d381330b8e36b46ed81808c1f179465685e506e63bb433086670f7e1ddc34b8cb48bcb0dcc1af8023078f0e043328e71109616bc76983c58c1e183438b84311e4d0dce1af80230a820dcc82c892a86e70d7c776866100460e04917866906e61f243a991f30502199473883c5078e496409985e5041248ac2b891568bcb15041c082ab0176372c0cd8197014e3af43688eb28ae310c46f343c7870248bc8f98571078d0f16011835f1e5239c45fa8eed0cc20e0491786690f7e1ca42a082810cca16946838dad078a179496282aa8bcb47cc0cb83c79a0e15041c083c68b4b16bc6b68f0c878f15b43af830705420b321e2c3c7078a356a1b9cfad00450d7e59686651ce22fd41af837306b60c347758d5b20c63d44027947926e2317a1b9c66500460dcc7388eed085a1694131850b165510b61bf868f245d0d7e332802306e616bc7388bf510963bb470085e50b4a10b41af45e58cca2c7c1f883e311d1169633086670f7e1ddc7238b26885b0dec2a08da7033a4c2c79b83a9075610fc6ad43738b5e39c45fa884b0a8e2d9c1ad830d1dd6356c8318f51009e40bc0249479021200e462f80d30b4a0f4c33d837303c10a063da8281210a008a140c66505020d6c7388bf50cc2008c776842d171e19a43df87770bca142c5c188011dd62eb4794874916d1179633285af0046139c2658adb1ada3ca442f442d80463eb433280230a8e0d6c7388bf510963bac186860d20c63d446ad8223009e40bc02485a5239e) (q (ReplayFast.packedGroup 6 0x64c9dd841d0d0e0f2c7ba836d1bce0972020c2d91bb202547bb81051ece0104182c63f0d0e3dfa16cc725060a3dcc0858f67008202547bb80d5079e10cc59382d8860b02547bb848102123c447bc8041084605043b7876d21ce1d9c35d91c7020237640848f11059238fc07580d1012e0c140d581af0a2a0f762068ec8860b03ac06882c9012e1f3c35a4041812a3ddc7bd806300810b663238f7c80c715ec7bc40419ef612447b980411bb2018c78880f18212351404a8f770906108c07584b30eda1aec3d540638106019404a8f770906108c07580f100c64702078c305012a3ddc241842308be35140858f6705b23d8c459876f0eda439c35d80f127763dd2078c0eb01e23cec11f83dd06e2249404d445f812a3ddc241842301d6394c01e842321ee513a182cf7f060a3d9c085810f00ca117c04a8f770906108c07586250962394a2ccc515240512c621190e7295d117e6a2803d1e22020c04a8f770846018c356944e808312447b98f7b08be3dec7ba83cd02063c440f681051ece019404a8f770906108c07580411ec612c413240419eea041408080951eee034c2cc804105823c542e29350808335146ad80411e7516661e680951eee120c21188ce88bf02547bb8483084603ac25981031e22019404a8f770906108c3b7876b21ce117c74c806288bf04147b380d505ba0b647bf8f630c2611bc1ef845e89233dec2488598924b06bc7644491812a3ddc241842311661dbc3b690f70d7612447b38105021e042c6ec8f111a8a00f4a27449188460b7416c8f7f1ec624946ec80f11e7608fca7a805b12663514084895309223c424a9c0d5019a0f3c21980390826178c31c493399d62eba492c423020235144928d2b1ef92496a7a8f7e8b3302547bb8f7b090616646ec8101020622cc6a28f11012a3ddc21180eb0ffd22ce21180951eee03ac25947ff80be1dbc3b590f700c6000c03945998b323c4408487259a8a00f421180eb116516667bd81ed010602547bb8483084603ac2cc82090846025402f8d4500fa16744994423812a3ddc7bc8425082e108c6a28f731efa042ca7a8f670c7e3dfa35ace3f01963dd22afc10b091f191c7b343bb8f1e34f2182c095022718fc7bb4095812a3dfc0868d4502263de4105c429083e3df4a7a8f72822704346a2810711863762065c1ab035e3b2409083ba813300f40758098812b044c7b382dd021a351402f81071bb200f404181111e2203ac0658f73091e3de420f944f0d5a1abc35a87570eaa1aec39281ed03d207ac7bd8ec91cf6157c79d80950416356c182455f821a04440c48127019a13e420183cb124912461648e3e819710bc0898f6705ba04346a281071bb200f404181111e22032c27e8e7b0922122c7ba84672056157c25f449183d60f3c07580cd1ace08bc6ad811714521ffa065c10d1a8a04447888f7902263d9c16e805f020e376404180eb01a23dec2be849103da42f406581ab035e14546e48ec8910b3964969481d8d1647f20f1c1e3052a4a5a40bc62707851f469c1860b1ea11cee05382d48ccf094477643879dce18da172c73b20820e044a98121011a0b941c3884285cb1cec820838112a6048404682e5070f0f9c68842e58e7641041c08953024202341c3881705ca0fdc1f3803905461f42172c81705ca0e0439d8953208204843338387033a2074a7647d1a272428239dc7d10e76199c2d786388ccf0f9c1fb884b1a22199c01c473b87ce1cea423d11326691cee1c0854d0156078c3e8884b0b5e1cec097907c8fa30f9c3e882230a9a4c4c0558381270620340a381e3033204b409791d71af91f461c385c51afd1cee1c38d111afd158e9cb872720f243bc77d8e9d1e3901ae5a3856300d631144c98cc115f233a22b1c06b188a2d1c7948ce880d72d1c2b1806b18fa2ed409d8cc08ac701ac63e873b180e2ed4520856319ca083411d83a5031a1d2c670872921fe04cc79687d08ac7290439d8c07176a376c9f6818b031a33842b18d531b1e335239dc73b19d104ee09d813321fe1c9c39490ef0e96221419c413b8a9a02ac1c0904103c6082409d473b908e0e6c5da806b18fa369c14a873b159d211e5208bb5108e376c3ec8ce0908f2d1c1ae8993198234dc4234ddb976a1cfc83790ff19820fcc3e84da7968e0e040358993198216bc6ba884310fe0fdc2a688d51a22197488d901c9b1f4e5c39390ef2742062c0c6937b19c101ae0358389188901ae6c78a41168e0df43478bb519d233042d7806b114e392c6708ce519aa063419981b71e3a094414a83da9b1f0dfc6604d8781ea42f26a3c6910b3a48cc6a391991adb05cc2824d519f263f341418d829a9b32245c2813d1429351e689867309b605cc2804d3f8a5a4f424bec49712f934ee0438f9c9a53145c6b24d27835e37ca68cc3e700190dfe1bf868f2049345e94490fe832b16bc79482a71cfe065478d4cf58c0a4f1a3d4c68b0f511cee39d833899e704246d64cf199e233d413e8cf29a23095c12a80388dcf09043734cbf80b6477c9578255003532ee07a8078995b08dca0c827d288915662ef855898bf016c02a8d7c964f13dc6bc436792ca19640e243338636063419981b7088a0d9c14a843696334aa470d4333827a063419992411df51ebe26883e907f21eba57cc3c50b5e0a9c1fb8d7511a6259482d901b0cb9) (ReplayFast.packedGroup 6 0x39ec000848108fe3dcc7ba843101223df402b848e8003032c02c80f1061e3dcc00081ef1d9206fc8de430f828e3dec0fd8f7700960104218843309423df46a2883701f203a416b939f1d9206fc6aa8385235d00067bc8f7700961054000814b0d5a0c3c6d98d44861f05dc065cf791eee012c20a8f1101fa032c219843f02da3dcc7be8e7b09021f340f582d702961bdc92986470742061e6b98f6682971d5c86b8403002a43d2065cf771e2203f40a38f7b009610546a2814b061e37645db82d9030e1adc102877301960d36a788f74861f03f4020805108de3dd423f84b30ede1db487b8767289e08b60048446829735147bb8f111ef2012c20a81ab05b237640e38ec903d23f2c37d86db029608b216cc0fd007a3e320a5c1ab1a8a051c7bd8f791eee071c76481e91f961bf427e90eb1ee5051e7bc8f770096051c0d5814b1cf605b46a282d904ba3c4216cc14b069909762bd841503da4ed46af86fb0dfa1e0487585131ee617fc1dd414b828e06ac7bb84831ef215ec025841503e6052c6a2825d21ae0c3c87a8f11000a12aa0a5c1510aa2052c02541479eee120c7bc857b0aa2012c0a38f1102d639ec187825d0296351212ec41504ba0b647b983bb88623df2187c1f321ae1e3c8e585551d9214540fa42d981f215ec356877f00f217fc289425d81f207cc0008a1f1c05051e0258147041215440c3814b886614120a3cf7701fa120c7bc857b009610540b68d45096607b407e876f0ee21ffc87b86fd176e01e4a038a371bb20bec79d90e31ecd044e88e8d388097044c7b98f790096351416c814720a60c147bb830f1e2203c40a5825c869b05ac73d430f8902107c0a0876f21ce43dc2018009289d0c1623a84671bb2026c7ba42d982263dcc20f80f100823cdc1e88f7501364eec6ec875d080e39e40e386fd1e2206ac76493b503d23dec7e584c11eed099686793ba828f1acc20f90eb176e3ddc23a8dd8822703c416c8ec90226520c091811f1cf6051c2d6925c828f0f3c7d4841326c23dd423e8f7b2396145c36c87670891044e0788059079e0fec2a69313028e03c402c83cf07f6010401c88f500fe0b94182855729ea3dfc11a81130aae3de4020830f01ce09946ff41139e763d9c6ad88391bb211d408943059ef20f3c02085c51efa51e46a28429060a4cfc5528aa70a1619d45564305861e039c175884485b33de40788121290603c402c83cf07f615340e382e528d6099696f8b1e836b51e40c3414b824206fca4140f18266138c0788f771ef20fbc16c8e7b060a0d346a280f904ca052c0c38b87142e0824288877f0f06435c35991cb176e501c8f581b484cb09947b983cf09e613c40788f77069a351407c8f7907de0b6473d83050b0215ec7888f7b26c20eec76491cb20a61acc5db94071bb23cec0458a291b290eee02c808d037e04844648d30869b0fbc025c04100950c1602084250096351216ccf7901e23ddc16c842502da351216ccf7901e23ddc1328f7309c613f47bd857b0a2205ac3bf83bb1e2109967bc80f11eee0b64132858102d63c4216cc4d120cd0abe875861f20a63c448e581f51d9109967bc80f11eee105c271851102da1e0c8758d4484bb3b240b5822da39639ea0aac04101fd03c61f9804101e203fe24984c481e303c421e8d45082a0fcc0208ae51ee63de42718f7501fe3dec24b84c481ff0f3425d809b1e22101c6ec40f187e612fa063d1cb1d91026e20f8099879a121c4678bb6812b05dc78840638c763dfa02bc48509063dfc4758f7a808302646ec81011a8a017c0828f67018e3dec0318f1103da02547bb857f00ae120c020842301d603440788f6301360b046ad8cbb0d5a1acc37e836f042a3b2417f86b881e3017c0f6857f090634b413286fd21ee08541818cba81370104069824b06da0aba04cc0c71ef6018c78880951eee15fc241842301d612cc3b686bb0136026471f80631e22015c06881ab035e0f7204cc0951eee031c7bd80631e2215fc241842301d6010c0d99329012d018e03186bd01a2034c06a88991bb2042404c8d4480c7034406980d5113237640848d45084643dc5db4057818e010432d851500c603c476485330cfa14fc07f8dd9035e06c47888e3f0212043c0aa80571ab60b5452741558082145403180f11d9203fc6ec81b11c7e048c0638d53215103fe06380410a2a03c46a98ec900c606ac0818f11035a38fc091948681e3018c0d586a90081018e04a8f77018e3dec03180ff1e2205546ec80c701e23dea07fc0951eee031c7bd848301d603fa0aac0951eee031c7bd848301d6040c78880ff8afe07b42aa87470dfe0842063c0951eee08b40638485090211fc7bf8f731eea53d427e8f7d1ef239ec07f80950abe3dda07fcf7d012a3ddc06a80d3019a03fc78888bf091d03fe6a280951eee160412e86ad0d66435c37e8155239642cc08b80ff1d9109766a28423176e32ec6ec8105267d08b67bc822d012a3ddc08583051ecd08b60208423012a3ddc0688d45045a3c442c082d91cf604a427e81891ee6016487586fd0f061444271834d03d209721a6d0a91f950b6604a8f77045a3c442c0842301d6110402091cb206e3b22116c0410846035406880d3113237645db86ad0eae435c1168e7b239609768988ec8845b010432c8423012a3ddc06a834d09fa3dcc116822b043e)))) (q (q (ReplayFast.packedGroup 6 0x1b0c87386d50ee6050c259814109c615ec7888f7b0812099c0bb843f1efa191c2e582eb1ecd054e20b81531ee5060e7bc8f77000238fc021804122ea35140c1841528f1060e0008e3f00863ddc7bc8f7522ea3514020856729523dca02ec0410002061c7bb81831ef211bc73c81ab00ba07542a094771e22030c09f8f7b04ba16bc9d78d45225e0f4a02ec0410002060c02a846f07a2024473c91df035e06fc0618597027e16bc3688f2700b906fe00084d920da14cc68888f503820f4c0c441af88de0f4469f8dc127f9061e0c1846f092640ac971843b1ce213145128cbe830711bc73c926f1f4105de7d08dd901e60f447b98481000238fc7bc817702e23c441649119028105de0488001008239ec282924d0306127413382d7273e3b243e988c5031e18620b5c4171ef1054e20a804102d651e40a9416b882a0f44020816b0b2e149c0bb83b71eed05de2538415000203fc4c2804f07f505ae20a804108ce51e407f41558106000471f8041023207cc85c872305ae1b6439586bb05923c420a9cd4502a610540aa846701fd05567d483d10082165c9bd8d5315ca0fec7bb805b27be003470a4153882a01047bc84251eee40ac233852d26f61302092c6af0d76000471f81b11fb5048e3dd94430db1045e0008e3f035a3de408b8d45023b0f44027843d1bed045e0008e3f03d23f2c7bb8113276a3dec27e902b1ee6145420f8d42822708240008182818f04649324095892615e40488041012a3c4439582ef031e4ebc97140958106123403280011c7e01040f680ef036642f410882d70df6242c36d81fd0e4639ea037c0011c7e15e40d880011c7e046c2468d650a2a40aa028c8370082191c31d8f670f723dfa01ecdd713b1000601e80010082014438985450a7637640378f73018e02547ba902b28ee04fc7bb8f7b0b3a24ac7bf80f303ea05ac76481f11cf6054c08e862505e9031e0378f731ef2105c20f81b51eed025601e804100a21c4c6ec80010a7615e424380951a8a05b473d81771e2203bc0aa81af1d9207fc2064095807a010402887131bb2026c7bc405180a23ddc0378f731ef240bc6a2841f00a23ddc8178d45007a2e5c6ec8059176e1ab435990d70f060254271814f023e04840638e7a812b3de400085790a2101460378f731ef200f40208481082e044c3b7876b21ee02547ba80511bb22edc6a2816d02ee39ec78881eb029501462378050822701bc7b98f79082e12040008579022e044c6a2411780de3dcc7bc84170902129c000857902da05dc73d8d571e221f340f580fd05ae052c37b925305fe061a089c0f9096502567bc841728e501be03781131a8901be037803d012a3ddca4183f3085e125402084c2812b02546ec8f79084a230a04acf79007a01040288b9708de3ddc7ba847f0226351407c8425012a1dbc3b690f70ece08b4039411380b20104a5e406f807a00042bc8041022e047c0908e7b1d92018404281ef00de37640288b971eee01e487a86e10ee60254a3c8d44812b00f45cb8f77008201447bc80010af203e421280f080f311bc7ba847f082a10cc2188d451efa03e4078876f0ed643dc3aa807905ae044c999406f823e39ec0908ec9079e01bc20a84330fce3512037c11f1cf6048476481ef024a048c08b8f79000215e487a86db20a61bec35989d91e2205dc6a28bb7084a10a47bb8f7d092a35e201ec03d1bb2074478881c71d9207a40d58001008201bc23a81d3012a06d68178d44812b3dcc2bc80f504221bec37e90f7012a3ceca038147883e3de204ad1b308ea52441608a251ece3d8c4958d2c80df00f46ec81d11e22071c76481e9010a06ac00085791eee03f410886fb0dfe43dc3b9806f1ee6019424090bd012a35142e68cbb280e03c417e8f3b062a3d9a04acf7700de3dcc240803d1bb2074478880010af206ac07e8f79082e06d2037c04100de52a46a2406f807a37640e88f11038e3b240f480010af206ac7bb80fd04221bfc3b986fb21ee01bc04a8cbb280e3cec07883150b8a4cfa078c46f069902560788f76807b06ac04a8d45028e3c4401e8f7701e20b6201ec1bf1d9207240a38f11012a35140008f79035600f20e9c42f233500f601e80ed012e163435f8f7b0dfa4ed20dfc1471e2202546a2803d01da00040d585790d3e27620a3c223000103fe7bb8d4501e310947bc4095812a03fc7bb800101e201047bc81ab0af208242ce81471ee6105c24081b582aa05b473d415583d617840a586f6828f10cc27e81b481ff010421e816d02ee06d2078c0ef04463c42065c59709fd015e37b82fb0429012e16b80e8800300040258415087a10bc6a28f7300ae39ec0658f7501324eec6ec875d172e414c0e380c6819735147b98f79060a055202bc0010082015c23380fe80af012c000842f1ee610f46a284151eea015c07881c70195015e7ba804b000210bc7b9843d1a8a105402b80f1972e032e04c8dd880af0104025800108763df441b816b1e223b240f4842f1ee63dd4243843d1a8a03d47bc84150356015c7bd8497040a03a416b86c880af09949da40019eee3de400085811e2205ac73d8f77028e3dec025841500ae3dcc065843f1a8a0abc875851520a6472c764852d03a63dd2065ce7b1ef2015c0258f77000216044a88f1080af3ddc0008f790b023c44256830e80033ddc02580cb02d6) (ReplayFast.packedGroup 6 0x18c6ec8113000238fc08c8f7d106e013c6a2804300822edc35690d721ea07cc7bd8721112e4cfc7078aaa80c711d48cd405d802a40c47be804f1a8a044c00a84951efa20dc02780131e22010438588a10bda4cfc2da8aaa80a33df400a80131e22017473d81f700a101760278d451efa109c0008e3f007e03e403986ad21ae129c00a80131e22010439191cb03e63b247bd84a100c61caa027c077002b004c788801502e23dcc6a28147000238fc02e804f00863dd47b980131e2202649dd8dd90ec21adc9ab80f7077e3d9a02ec05d00263c4400a81710b9901760098f111eee005403780f900b901be0218f751ee64eec3b086b700263c4400a80011c7e4d5c02e404f802a3dcc0098f1100863dd40008e3f00de3ddc0b88d450b9a00fc07c804e80df004c788801500863dd47b981711a8a3de404d80ce802b010c7ba8f73079a121c00a94850db1017e1b8935a802b010c7ba8f731cf6017c9dd8415079a121c00a80011c7e046403280131e220224020872328ae0c2c8e581e7066e3dec76491691e76011c22387690d3608d411c8f6320aa23141b89051076a0eb41dc8573034a44dc16a405f80863dd41e68487290a1d6200ace7b1ee6010c7ba80011c7e351401f805f002a4eea02fcd45028e3dca025c013207e3c4200ac75d0ec2414c35b88530e45004e02580151bb201e4009805f1bf9004e009804b1eee15fc07e80431eea12240f68089000238fc04690e90d8e42f438381ab035a3b24071804b1eee03f40218f75002612240f68089000238fc1e7806f246a39ea037c04b002a376402a808b024e37a401c835d06e208d4037408d809600546ec805500f2022c009855100820b5c0468e7b015a038c05c8f7f05ba025c7b340e380963ddc7b9816b00863dd41e690e70096064c7bb40b9879e38e4a7a84a30bc603a427d865d02d2059492788d304820caa056c04b002a376402a808b00263ddc2bf80fd03da154402180011c7e010437d8211042a06ac0d682ff015a1c4c7648f67057a0b1c093927904da4864298408d85ae012c0098f770afe03f40f68041011a3d9c05c86db0df6437a05cc0010f7638fa04bc2d7009600546ec805500820b847b191b7057a11e41d58310811b000471f81190026012c7bb857f01fa07b417f82150df61b6c1854079812e3dcc20a804b002a37640098f770afe07b40218f750112000471f80410866351402f80ef00f2023204bc41500863dd41e6801300963ddc2bf80fd091212cc3b790e7032502360d58e788097004c0f680011c7e038c0258e7b0f761b6c82986fb0d66023416b80b9041e0e848178d4501e6154a046c013009639ec0008e3f023203c420a80431eea12240f68089217208bc07a8f6728f63512025c0e3205e351407f8ec9011a07f47bc80f500be010c7ba8013091207b404480410afa025c0258d86822710a47bc40ff9a8a03d40008e3f00be038c0218f75002612240f680890a2e1b7c5d490d10dc6459c37b82d7041e0e84079c2fb0c463d9a078cf7901c6004c0f680011c7e15f40da80ef807e513c87c90b281c7000471f81ab0366033e5cb8dd880273dec0218f750026121c7b984fd0225004e06781b51ef6081c02080cf092e22e47b18f7900863dd404480011c7e03d4009841f04163dcc7bf84fd05c23d2473d401381ea000471f803f1ef6033ca2786af0d76004c70f8dd880271abc36986ad21f643dc07a80011c7e00fc02f82070082125c45c8f6301162e5c390897d112e06ac7bf82d71ece0a6469d829b2162004c0f491ba819f3de47bd80011c7e01047bb801501fa16046ec808b0e423dfc0678d45007e1094a2786ad0d6e18fc02a90fb0ee63d9c07891b7062a3d8c5548f3a819f3ddc0208f7b002a376404587211efe18ec7be843f002a01246ec4015800238fc0d9801480e320dc02086470c763d9c4ba8f7e80c73df47bb82f700c501760b88d448087010c02e8dd880df0a5c7b14043800238fc0378f110366010c00a8f7b00e21b3c764407180de3c440008e3f0366005408d81e9022e1be481586e5019d01be7bc80711a8a038c7b9841f176e01bc0928ec880df01c4222806f1ef614b4815844500e201bc7bd852d01c607ec00a81ab20364ecc28140e3888a01c40378f7b0002031e27e818480e301dc0384095812a3fac2cd81a2812b3ea40488033003e04bc09685011a82520203bc041295101c6000811d1ee63de40008e3f1eee00540d581b11d9205c473d89711ef615ec24081f3018d010e0008e3f00863de407781ed036615f4360406f9a8a03b47ba8f7900de3ddc2bd8d45084a120c0008e3f007e038c039406f8082124c0378467098901be23380011c7e351401f806f00e21ab486b93bf1cf6351404880011c7e00fc02082b1076e3df42178f7300ee1c2c7bf406f80820ac41db933f1a7210bc18a8f731bb202540378ec8812f000471f803f092612547ba91871ee5013ea248072802b3ddc07980011c7e010c04b86bd21ce054c7be80ff009e050408d8ec9011a046473d8015008201fc0b8841508663c447bc8f730b02449c240840503da172c3908f7a82a703fc0208dac81ff351407f8f6882833ddc0008e3f00863de40c1815302821f2c6a24141808252a40a0414387a237d42cb41419eee3dcc2408f790306054c07980011c7e010c02080970d7a)) (q (ReplayFast.packedGroup 6 0x16ea062c0e5018906be2dc896a835b07fc1b741a3887e36c20c9c17b12d1061677f8cde82ef04bc9b740c581ce0312076c0ed151205a47d98a970126298c551813b149903b60b48093103a2a8a049c1691f66024c55283f31545024e0bb816914c60d5c53b80ed154e268c54b820d030a4e8c928813d0e5e0be452686f3037a024c2f340ed82d2061441893c70aca224c8ca860501e2351c9f880ed1e3629320c2c9a3106209445318177030a2a9c4498aa2830b061453b831902d2061c1ac8a96830f08349b4418586ae05a20c1c3d111e505de8cc816882e3261433c867082d305a4551416b81be44b4a1d416982d22a9c453809d149905a62bc8169154e2ab44d18a6325660fcc552416985ca29320b3cc9d191e4acc50d4165964a0b9464341578b5e212c0e28f2912022be4a304147853a0172039c1470f6a055c3a08073175a16d41c5838902cd01ce0a3838b02ca2ec40a387b50b9209dc5358b5704c201ca0b2c1570f8a197c7ab415794d605ac08e8157176205a45d681650e922d5a0b5c157176205a45d685f502ca2d5c33087970f6a2b840a2862114d6098464585d50f7a1944399833c82d31ed45d8816516ae2b845358eb70f7e1cf406f85af02cf04743ee886082cb0e2c0a34157828e1ed4570837d172650f402e8cf713aa217c5d292a307162d5ca17838907da29ac5d68277023a237c5c385f704c206343ee8ed101361de42e285af1c4611cc6d88bb30d2d051e0a38b92823318a4a1d80df0231051e3da8b79028e2eb45708a6b06060b944ea943b0eb624bc06f942f052a11145d2811d1762063435583f316ae017483b8156828f059c0b48b9302ca0fcc5d88ae105ca2e1c44f805d170638a43df87770f6a16bc1fb80c9028e2e920b2c16916f21a2c535830302ca4c7c5ab416997262b8444f82e515f21ed20b3c3ed172505960b28b7880f30e2403c4157913e16b412386650cda4cec0ab800d1a220f8c20894231705055e1f6815682cb11ec08e40c99a6e03220aad4690491054e0468194828f143434b4141855a0dca09fc3e71019047618084e500ba307c08e8c43183617f45b48245028227ea08ecb05285e04747d98c12823b2a441818c3f028e0474272805d02a6055461482e513f62da409e813f1c6d05562e28a91060630fc0a3811d0cea054e1ab8b691786402c95b4147983e1804548411d823a050658282e5185104b6345922e823b2da412889fb025a310c27293df160a0474275835702c6202209fcc41026b16bc25c412d89ca017460d8eed048a2da2093c2771f250496268803509ae057c32e8e13279104765e1805d285e30a434582e5093e27ec09a8c38823737ec08941198542221208bcebd1115044e1f9800c81ff128463b40fd8aca4b4a07cc5451e9903de9b9916c81eb16bc0ca83f704aa0a9c6ba88f281e70f8c47940f1a5a625746a340ef8a0a4f3c2ee8e9e81db1a4498f844d0c590076017801d24020962071c8830fe5033e02d85c681973bbc6938f2a818f151440940b9831a158a056c231043a0e342b480e881371e2439f8ea080f31a3c314838d00f201a204cc6650576003204bc3ed001902362d781c504aa095ca30845b007100a6172881716ce04c4190802880f709840004079a87621a443240778a9a0e0405581e3108501bea1580ca80bb0174921806f199d01c68088eb9059901be02e806f17e201c49b5827700e70d64000407180ba01bc3498f4a80df2fc455e8c6506062e7402e8857063209441d193df0e9a33349b587370e21018e12b8c0c80bb33440288bf10cc22cc45ce805d186232a41728a2b00c6514c924866904a21efc39e8da918ca0df482c853f198a063478e829505a611c4145406387da4afa02ecb9d00a22fc46688b3100ba0944a298abd1a0a17e406f8ccc80bb2cc40ca8cce80a3333c5ce8cd1048e0e5461880510c52333432f8ca90cd21efc39482c521f901461ca8c31173a32a44a68445275e0a542d78b3112c20b943fb898907ee28ac66288d5031a197478e84cb1d61013e2a2800c8097346c76082831d85010e1f6800d1ce248cc6614041a46601041f6800d0086023c045898110f1010e020807b0b8e10cc6d088f4808300ec436804d0082023c414809d08a20e2c1c482248083170c1f1843300fa010401d886d24661c5c688823f00961864027804325020e6c380404f9ab24a2a025c04b00821c5c1f183ed1a22170c2198241047e1a3c6f3865d10562cb2025c03b07da0f8c0208d11086621b4919804b26a2379c09f404b80861a1c9404043861a04c41ad806b14b6013c7dc85cf1f61010621985c31e4d0056016803302cd004e2fb8ac28003013c6a28041082a000471f803f002a10bc7bb80f900e61adc3b980431eea11fc2188f7d1ef2004c78884b30af63dec0fd80708083013c6a280411eee03e40218f75002a0144a7a8f7f0916000471f803f1ef2109403986b70ee612cc2bd80c71ef5010600a8041092a130c020801500c6376424a80431eea0144a7a8f7f0916004c78880011c7e11cc0258e7b09fa13ec7bd8531098e15e42c8805d1d92070c93c405d823606c4694404b808200540318dd9092a010c7ba805129ea3dfc245805d00963dea02ec04f1a8a03b40008e3f007e07cc0aa87231cee3b22028c04f1a8a00540208f7d00a23ddc818805d1cf6) (q (ReplayFast.packedGroup 6 0xe74082412d8c2642aa082c08101d20cdc042808717423b5444c8101020a0d1c1a287b0824302ac02f811702422e84979856f24110486979808501063ef485586150c26081c9fb88b906a2028c6da8dc509ee17c47e08dba822f02ac02f81172156184c969828d27ed045e055812125e6045c29682010a56444c0df82ec822f40040ff81fd073d02ae345805f0156045c02f80850112021c76c90ab05de26340448085010e3b6402f9069047e3b141268fbd1d961a2c85580ab0d0e3be489b87fb1d763b8c13e8ef70afa20fa090c68b022f07340e7867e8157020c04480871bca17ac83481ff0066068202fc0890106021c055811700be04b40908de50bd64b4c800936f035a00cc09791e1056d0486979812d00be045c05581ef03f60e045d0820504be21fc89c812084bf0b645d04121a14200d4090911b20821172102c2eb05a107ee09692d283df04b402f811720464b4a096c117015604b4072820103f608142f589591c9104b608b805f01560214041880b025a11849e8803507be055412f83411b7104b60448083010e37942f590a1222614ac019865d025a1a2c9ad8611263e07ba096c0830112021c6f280e7094a128438c812d044d017e40e80ab0106022413a80871bca0a8c153805f0bd509d608b8f2925a907f6041808706ae378a096ce0504ea377208bc381025902ae1c0868b245e045c16b80a101560e0404280890f521f44170942f0b5e29bc17a82c11ce2182c0d184bf1f42388c69281fd1dea3b2c3828ec485eb1f4417085af010210dc14c861907be4bcc3188e7528d10b860428089010e4bd49ad8ed8822f0b5c05080a7015602044a7896506520e6408b42dd91ce3d6444342d78d160b5a16cc1a90b2e498c28389b901ca33ea16bc1cf204d0ac60408cfc824b3ecc0928876829b3bec3c28f46824b0534092869506fa347c4b68997102a0214044808312fe3bec3c686f503833d1c456414d96ce04967d981c1011202140a68fb312fe04944b68efb0f1a1d140f1cf59115904967d98085010622b449c8815024a06e437690ef1eb207061c48908824b04940a68fb312fe24e40428089010e0704290851f099615f404f838911be4fdc76e41c19f661a3c456878d0e8a3d6448483771c9625520dac9731eb1053604280831f6622b41c489091eb21d0c379842d102a3d1c4b6853d20b221da0a1c85d103a2142092cfb31315047e29f9058803f4214268809d029a036c0a18e510382007c14d815507de049408f81b48383090c2de8ed2836b055419582b1036a1972092c01f0536053406d83ef013a13443818715109604920a1c01f0536053406d815507de18a47128e0f0b6a1b4401c863907ea050c793401f829a0a6c06d8021003e0cac78141bf8b5e197204fc14d109608bc18481bf013e078a0dfc29b029a036c0aa809d0d1e50847258c79029a0274425868f1c965084150831f08ba00e44a684d10d0e478409493da81b7053442783ef09a206fc2a480a90486036c1fa41bfa10a13440a68f1b048606fc29e93d30f2630120dfc14d054e39820a4c2a71c0e36441cc86871b9201bc1b34119829a027434581491c96381ca108119054e1a1c6c84119813a05343458e4b28420a8414d8fb302320fbc31583f9024b049416b414d8536027426880551f661a2c72581490aee204c0a6854b013a3aac1cf80d322ee28ca0a6c05524663ecc04e862b038105260df923280ab0a6c02a8131029a0e240a4414d853601540a6813080ab08e402a414d8a96416202ac51900aa05341fa8cc283c702748fc414d89a24b5a02ac09d09a2015401083f30e2901560a4829b05b2053404583f503c64cdc02a8b5b1b2649f216cc4d11d5505361f7829b013a13444c082d1048640e42e1835b1c365194195414987de0a6c2688eab20b20b644c0941f04860b740a6814906560b5c446822485bb40e42e18e1b0dce0ed40c042d9813a1a3c72582d90612331c51042d9813a1a3c7258d6301160a6c26888a914660b3404f824305ae057c0a4818085af00e41958a6c858f1d7c5b742c5a2660b52150c03705410ac60af9279007223841b3800a854316f415042af845608ba150c2a505310a6e14d8e1b07de058c4f7429b864a02741e3838b0c5502460488452853330cc30c4297864a0c8412f900f21410a2e3f78b7e83434dbc71681a084db0fb43f6804284cf201c52c4265a6b602744fe425d98f22cb2124c29300e5090633c867b08c906be1f883e311aa103c30385ad035e244a021c3f107c6235498b83ed0086235c0ac824118f208fc152800d165d090602183f107c623540ac931707da090412a800d198509061f68b2c8087170c2df80428473330c1728b48845f0c7c476422d81a644d2111c4b7076108569eb90110c31084e268850307221402108cf271a21083e26d84dd1a221cec01c411f823e18d431c420b9fde40242e88f9283fb349477a841b1de107de83291e483eb084c6808289050638ca025c04b1a4209f468e41f3954226bc1068acc83e33a042e88e9683df395444241e7a1fa04720f1c08b07ea358a0ccc19923fa0ef4341861883ab0c648b191fa83a7091c33441d18cc241bc3e092b70cce19a20e3c547204d070e1288112838316fc3d741bfa5a253d496941bd8aba47ea0a9c84b02a500a63138028802b007c00a41b58b6a) (ReplayFast.packedGroup 6 0x22404287871df6003c39e8003010216bc01482e507ee0042014c003111e251c7ac812c802303d406480aa801f218c42e8849011202143c38efb10ce1cf4377800301063d647a388510c4e1f7a001c0030f7e1cf408b80030f7e1bbc014887306f205248c789871e0e203c172894e8007017c01483a1026234140e9866d0cbe089c05486eb00060c841368d9924fd000e02f8029074204c40e9865f044e02d400880c1017a02fc04280870242000c1b98143001e030c0828ed51dae0d2420590d51cd9041602f80290742041409840c380be3414044808720ba52ec7d5400f80be00a41d0813103a6197c19b8089010e030c0d4810520ba3a146b08f648007017c01483a10262000c1cd82b700664dba001d1d30242017c01483a10262074c32f8227066e050c15987190006417481185f08007003c00180bf010a02242f58ec51d960af41358ee30e1209f4129414380be00a41d0839b02610486863805f00520e8409881d30cbe089c68280810112021c06181a9020a104482e8fab02ba176c029817711f104160d480150451030e04280890106021c6db80c31db102a602f8029074204c40e9865f044e02041aa839d0b6e151c1ca839b0ad2069402790c7020900a602f80290152479433485fd0bea089c40f8d050be6050c04280871ce2094491c805f1a0a16d42f980cf1ce203b4565882707da0a64110912c8153017c054866102420e2c43e412180be1984054814d02420e24458414d82423d643a1878b00be19843258143010a022429088ca828702a402f81210286198432f82270ade1a3c03488dc8287017c0548029010a021c8f2866b0cd2207c2fe8eed01da09441f792391076209c28583771de620fa092cf59112902ae3c3873d010a022405581431eb204920a1c7870e7a23dc7ac80aa824b3bec47d40ab810a022409240298f7e1e1c39e80a9010a022409080290d1e0e240a180ab12720d7c7ac812482871cf40428087028621f4140888082931e1c0a489790a7e253a0a4c08501123bec00f896682871cf47ac87290dde017c042808311621fc495b8f4704a2044c47b413b91e20fcc47b4029810a017c3df87870e7a1bbc0448083109a04ec00681131092218c7ac8f471df621443ef802910cd04ee3df872904a24adc424412f80f20262092c8951df6226a090c38b0151045e3da8f59120502ae17288f08153215408b88e701561fd40548887036a04f414d8914822f0e5405440ab81561efc39e80a9072a0b72055c05f0152091c040866d19fa0a6c48e850b122902a64438855116a017c09880810152074439f82dd15f22442054c05f010a021c79482e511ce0484006405f80be0494054885480bf02a442480a91036017c05480ab028621aa055c0ab00be02a492583550276213c431405f8152017c3ef40a98156046408b812f00be04940428089010602a444d88870fca01cc44a84cd041a2512054c0ab0d164c7c0548117025e04940a4813b810a020c7a3813b0de2232c83793a28293017448a883b02873c1c10686f30ea248aa09dc0850112020c0a640a9822e02ac345812f00be021404488030ffa3bec3c4878d20de1d147ac87f11e9a153c92187eb256e0944054880e822f02ac345812f00be020404280890106050c2a18f4d1252154409d878d0a3e200c44d88fb1eb206d43a181330de606e410481168277050c055868b0a863d34097805f010a1bd43a2813b1eb24fb4925887c8277021404187f1037206ec104813a828702ac345812f00be0204042808902861bc4376906f20f243bc0c78efb112a3d6447b88930292259a0c7c12f00be200c44d895b1eb204f447d91fb072a232a0a1c12f00be021404181431006226c7a3895a828702ac02f80850112492c0a187e50ffa1fac77d87890f1a41bc3a292b71eb209443f88195101d050e055923324961a2c097805f024a02040428089010606e410481430a3e14842a884cb25a640042ce859f093234cc2a284ff222e01bc51184bd0bba49e41b380f0828702ac92587890f1a41bc3a28143112a231c95b8f5904a223dc0ca896682871e343a280850106021c7a3887d202622041bc88a7111d04ee0998116825f04bc02f812506aa1f9444381a100e504be09780ab024a0214041813b02861a2c0c788e706f2508448a8f47027a36720c7c13b031e0686783820d06c5063e1aa814302760214041818f0e5e1bcc7a3805d259a06ea0c7c35523f64e8c966805c828702ac345812f02864c7c458414381561a2c7a6853f072a230209dc12f00be1fc409d83950fd504ee18c80ab0d16017c2b7831d0ce2166c3108de70be61f6c0a883fd0bba089c3318261067e1e9c2eb412f8156017c092835d0d160a1498f80aa825b054c478412184a248e2055c877132a02ac09086ed21de078c48483c512a904860558125124e017c40a8f0706aa262a055c05f102a04944938085010625fc0558f07131606ec099812123ea25b2090c05f102a021404181c10157021404486ed20f23bec0558876822f150c9f78d89172e40ac2cf85a30bd502ae00f896c80bf017c456805f10ee017c4ca805f01563ca448440ab80be0494493813b12a9017e09282b10156017c1ae81428157017c0408085010e02ac979811702424b4c800812d1dbe0414511818f1d6a2e84042808708d63b6c2bf886a820b))))) (q (q (q (ReplayFast.packedGroup 6 0xa5419c8c0f01be2c320a9c153262e31aa0a9c09704a22f2c54d85ff28a62dd20a6c94d16da00341fb88e0820f041c231414b95361724635860d19161efc394832f04a239c463441498af248cc8cc8a05122e0d5c54d8bcb262e312c257860518ce0bcc1308c69161a16bc0a184b90c5e315c1fb80f50192303c63188df031a3b3411984c7014a34ba0a1c5af1e6a2294442413b9aee2d3209bcbdd14322e246468c9b24a23142096c3e91b2616cc3d685c6824b1c6c7138ced1c56107c0764121819e44b208bc3f715b5041612a891881df0de4153870f038a03d495d89b8819743f457f4015802a213c123866d002a09b41f9829b1379005607780cb017e02741c582470cda058c14785ad002a030c315933b00722354688826f026e49fa077c0cb017e02742b291950d1a4a04437840f0bba40844c740d98a1e0172065c0bf07161994136816313de030c3f484eb013a0954315819f079e00e2061c25701830fdc0064015881e02fc04e838b012e00541f1862b1a2102fe05f80c104e221d44498b2c8183091c3368665018102fe123866d0cca02fc060c26d163d02fe0e9865f0af20d541ca8269017e2ccc5838871043633f44e040bf83a6197c57140bd8c0e0102021c88900862dc2054c3891bf102262d685c71b9e0ed4044928b075e02a427984ef02fe13f4a1940a989720622044c5ad076a02a400688df27be18a404480bf097202f452140bf876a4f7c27980bd1389022631485ad0b8e19f40448d7d0bb213bc7a840a98b5a0fcc25c85c7075e02a205ec3af11f902a66e7818881133ecc04480a8816f418c7a8832a815319643f440898716021c36e80870cb60e348ff80890c660df401282cd012b0c24476408986fa009432c85f125161b741c784a105cd021e82c868f0eb63a2c703846d2405000e0018434810b000c874401980060062041c0731cbe0472038cea300e1020626a88db09e901de26d850280db3efc2b29195278e0d1c0778d4680af020c0428089012a01b402b808719020204794807681030034128808128a609b45f2408787da020c172806d1926285495983f31911015e03680950106021c172805719262854959801f1911021e041809500da32040068251010e02dc05e87310f92479433580a9158902f695b893e816f074c05ac7bf0e5243f461340878cc2021c303882f00ed015e03b809704a2020402b9453010e0fb4303882e810317fc1f780b5158901de136813080af025c12883ef00ad01b6040809501060b8c34680b700ee071c04b83ed04a20b8c05e83ef00ae17fc2fa806d158d015e33487bf0e5243f44fc8057185d02f668286690f7e1ca487e8c3a80ef30740b4831b0bfe479484b87bf02661ca439e832f04a200341f980771a9902de3468f4d009e09540ab80ab872a04c2054c50b003e2aea04ac0950712020c054811d01564acc00f8c2e815727e41728c268153020c04a837d0152025c128868f21fa1cc43e480ab15622b14725837f016b2aec95989a8815717fc8f2866d04d2142c1f783ed194d02a6041868f012a0df40408c9302d202a4128800d1c960dfc6448d4d255502a62ff808328a60e2c5ec409587120df404182e30152307482c8a95009e094404a40a99a3e0b8c1be8b67152a025c1288095151e27e461785ff00ad025687e873123de2ac2044c08119320fb465b40878cbe09b45fd4085963a0fb45944083970a0fb45c84081a62e1a2c98f80ed01021a2c5ec80831e963252041c303126211ec60e8c97163a03d464040819f663132030d30d161d015e09e92b3066a09a4876400981b21172002c04928f20344075810d021604247f28fb900ae02040b680031e563a540f580611fce16046f980050356032c20680950a2a3f7c23f80090df21b1c17f925280131d9c35d844b0012366a002c1eb224e17840029120810351e402b81091e5604340248df31cae1b2c16486bd0db602043dd8e94810337cc72b82c90d7e1bf47f28fe71f9607b427e8fe880af3f54a3c810d1fca12040848f2b02163ee407580491fce160420b80ed010205b474a87cd03d6052c02b40819e5616047dc8df31cae1b2c16486bf0dfa0c0c05b405f871e0c2442588ed1d7a368c30d40518eea171a014caef28a62b6a007ca850bea2a02001c0830006017c00787bf0052074c32f82270b6a0204a1d875b054a0144303832307da033c24d8dc71371014602f800f0f7e00a40e9865f044e0144123866d00060a6c138892d0a1624da028c00300be003c3df802903a6197c1138629232a017c014800f0f7e091c336850f0a1a199414d80508107017c00787bf0052074c32f8227000618a41388d6910d6216480b881a8053003c3df800300be00a404186610cd217cc2fa82270b6a3bb4067816a8107208c02f800f0f7e322c11380290006037c75b884c8053003c3df805f005222c433091e5104d00a600787bf0e6a000c02f80290cc2252c334825b0be6337c2fa82268053003c3df800300be0214043887d2472094401486690cda197c113827111a2143c04b88ba805321f4043808524720944776805e801f00a44248083001e1cf47ac84e30275020e041805f001e003439482510b864adc96388c081070fcc0074029803e003a008c19504a20cbc18b83f302a61062007c73d0006020400780111286049407a88f68023) (ReplayFast.packedGroup 6 0x26005800900de021c1ca8383114d02962d585a90033343c00c408780f2169c037c06f00122b6a037c06f072a01e4425800900f2021c346806f072e1594703839901d20ae47874087801a0944041406f8d1a00245968e070aca0034128800b06aa032c39887c9017e18b4101806f208e398a004c0870b4e0024043839506aa237c150800d001600543e487530f7e1ca40318a6522022dca031c251065e43f419a83170266038c4008062810f002400a87bf0e52021c052800d04a202a63da90fd1855029604e88a6810f002c055400980f216bc25c80090152029404389c68153002400580790ad609dc332835b0002026412885af0972514c043899b04c2275a043c00b00f215ac346866506b6026412a884b06aa021c2a283ed01ea0b2c30688df1be6395c0d88eee801301e42d784b900161994346835b0ad6026442583550be603146a4816d03de002473088df057e0b0447e867f0b1e0772052c00b00f215ac04c8251012a1cc43e480a5150217fc8f28be907da06e2052c6650cbe19a4645800e812b212c87e8335065e37ac18b80ee8113052c54f945313be2f4453a813d0cbe07da043c27b06b600045ca8b5104c22992041ccef15dd01e6005813080bf2b74027d45315e1010665180ec807707c4754402d8456212c117400b8d1e199403c9059007645fc2a1800b005a163c10e823100be3b9c2d780690f462532016c07920b200ec027825522fe02a4020838b22760614020807920b200ec2d685690016013c12b8255005a159448980cd0d9a1672016c07920b21a3c01d804f071201041c690c522fe15a41c58255038e0cac0168095036a507a020c389001601e482c803b0a8645fc05486650c1a0e2c0208d4b273901064c785af11b2398405b81ac8017010402f803b071215941c5800b1a96167202fc0790d1e00ec0e3917f06fa08c41c58389232a464405740418076212c0208231045d010601d884b044601e482c803b009e1a3c1be83c9061233fc02f403b80f20e2c1c48089007602f40208225087202b42d7808702aa084201dc03b00f20224024838906fa0e34061807f061220d416a403b8d1e01e40448049071603fc00f803b071241641be80a90b5e212c043822f02aa094407d8193014a0344688829503f6073c26e808311be4f24280866d1c56340c2a886870f7e1f1c70787870f3a11142c184af00ae35ec50940ff8be634141438041076501f69f29188807700ec0438251109602241c4807920b2199400f822f06120404a0f807d052a2e0c72f8c1a810f01e404380988077022403c837d007602b40d1924e815b0e2403c803b001a0fdc1be8025034e195c2d98eab015a0b3201dc08907120e2c03c905904aa095c01d935b014a21b40208439044a1704793832b234600e2052c0492072507a044c389071601e405283af076a022412a8257271202b6184838f071a0c1c38080ff1ab902261c480a5001a0dfc03c830920b202a438983ed298202240d380990b664d6a052c07920b20df4052800d08f20b52052c07906fa480482c80a903ce02b4052812b0a9e08bc23981148257027c03c40a5815a01e41be825524020e2482c80a926b60b4409588ed014a027c2a7412b80f20df412a82572402074a056c38b00f20df412b825524020e3c1c6838903fa4d6c05687d501d203fc0ff812b0dce1714221865d09ae06820ffcd8d2402083a0fec68f00f20dfc1be81e704aa48041c78389015216bc0f788ed014224f425f871703f7211c2f441ef8c5e115c72e88fe83cf01e41be9201055e01e412b825506fa48041c7838d07124d6c168889903a703fc2ba8d5c834f19940d3800c837f183409f4079871606fc1bf807907121f840e983f303de49fc0f341ef837e0e243f081d300f20dfc1f581e703db2d0c2858b3483cf34140d441e3967a1a5c59a41d38d1e40842a28b7d0aca0eb425a41cf8dce4d52097d2b3177d01e61c5838900f204ba0dcc6610cbe4c045ac89eb053a2f7203cc0790372198432f8af6837306fc42580a9039e16942d78079018a0dfc7318251056a19940dc805703a62b8c33487bd0e662914569940d15a9074ea298af515d22bc419989b483a3199458f8cd283731054681860d08ce11b41d481b8839f36042d781cf1cc6137448041cf8b5e3a4432e41c1a22a48920dfc0a9001a0e2474390a304b906ee8968298818b0fb41d940ad871a031486287d511d9002e2b2840f0a0a002c2b284b7015a16720dcc005084106d6686939c8197032c56d40a98d1e0e2c1c4831d042e15bc29c80a9001a415c373930281530dfc05441ada3c225320d4c5950f69069695b90fd177906862d885af2706317c01c419f83ce01ca09dc13b14c1063e3948777031e27745df82451695063e87e8b530d2e2d52057ca33281e008405782c482ef143c2848cca82db16bca3082a7086e247c46c4105820a16b41908e65018605620b5c25127bd03be2d780ee820f054c48b8b7518d2315c58685af05ca0fdc1ca8a050192303c631831b031a041c63580150f7e1ca439e832f1e3a094414a809d07b5041e921815281e31a2c96980f1236a041c773415d8aca055e6a3919482a7315c58682e5029631ac48b8149112601720a5cbcb16ea0c640a9815718ce19940a54157a85e31ac5e5866102a6312c2fe86690f7e1cf40988b752876)) (q (ReplayFast.packedGroup 6 0x43f4021804d00ba0e544fb880515190136021800100520264128800f002a1efc394801b066a43f43e48753027a0134880899e809b0e540004043801e00a404c82510016006c0008009020e00543df872921fa002c19a948b072a362a007c0290132000400a87c90ea61f0442585af003600240058073001e030c12a83950086041c5af8b7301922ddc1b080ad0135010e00d8001002a1f243a9800900e61f1c3ce80431336353c491820d2461010e00d800b000200543e48753001201cc00783950b5e030c3df8777109648ac10689d1139e142c064869713a5003e5228ad7100a26ca000c6650012002c014801b00860d6c04c827700020944026804f00a6003c04380830636031493640538cca0d6c00080890275013e08e8b6b19de04bc4ee400f8012006c0148043009a02641288665009e43f4677831b0e5249b43a58d49001e201498a404f8b5e030c004801b0052010c026809904a2212c03985a10cda1efc3e48753009e2d44064818e809f4404910820d1335013604c825117e6264433487bf0e52067c285805f009a2e7c6a78b530e922d92026d4530129010e02182ad275e18bc00d800b10960c9c077843725ae0024014942b0cca16bc10a835b013203140008251010e514c029804f048a26d2021c5af1096010c21b804d019e060a026c665005218342f98043005209ec33280090016006c04b825106b60004026830d010e0224029804f048a056c7db404d812e4ebc425801b00122be404683790a9e1a0c33f40438036002c153802904f61994004884b0b5e010c04b825100ea17cc031830d06b644b43368001009a1efc394808728a60cd4027813d26ce2672043cae315a609845224075819e03ca031c09704a217cc124805397e619a43df872928a60cd4027813d1369010e01482a70b5e199404c860d024100a600d8009001619942d680290c523894a1d894d0972014c021808728ce0f5c03182ad11e6030406782510be62fd41ad8075062e3b3c27d89f080c700a4314943b010e519c0298063003616b425c8009001641a4010824b259613ec20e8a2326f1021e031802900a6010ca1d8295001200543df873d0eee0e5403780b720d22e2c26583391836139a031c02900a6006c31480430b5a2534712814501861b44043801512c605640a687bf08b6104426d82970e52018a043c0290c521b442d680c3028a014c005801b0086199400484b9129a38940aa835b050e02746b780390be60c5c094807504a200340d1846f0bce1f0c0bf40758cca0cbca2987311d7e499a029c6291ad1010e3328029001201cc005801b0c5250ec5c1804328ce0ff402992f100ea2d345b88661095e1d9203ac20d23cd014e0048665170600a4a1d82950036271ca3a89c901be26ca021c07328760a5400580150f7e1f1c3e48b6d0e7a1e743a98043095e162c2c1855100d20e5433c91b11b82014c10691011335014e5af836106c9010e03989cd0086201404940298f6a002400d807904da059c00480ab001601e400a87c70f3a09b4682801b005202ac00a87c70f3a28f4257858b041228340b18a2f255604cc25788cd018626bc181879a8053051c95992a1020d006e043801b00a601e4425802900ea0fdc1b8819880eb01e403a837b07ee01e45fa884b0b5e418429a8d1911e500a6043801b00a60034128807900ea17cc0144075909616bc1bd8e71019e27cc9a88e89225a2f041ba92bb0c5e066490140539e5201e200dc0a90cca021c03c85af0036014c22a892f1cc60aea029c0a9010e01e42d7801b001a398c22c800b00a650ac12140539d121e9412c832b00a61974294852f048201d200dc07905ca030c00682550ade006a054c009010e01e405480bd05ca0034150827304a2061405f80cb019a19b433585a10c964052066c7bd0e6603345b18b51172a503453240cd8f7e1ca40d240cb984a4c048f68b8e817f26445f986690f7e1ca40cf850b184a43f45c740bd8012021c05e80bf0be6033433480cb04a2025c48240cd80f20024332866117e6179475f40cb8f7e1ca40cf850b00bd02fe00480bd0156021c03c80a91ce24cdc128919318f20fb40e840bd810e01e405480bd0be63bb4307825123264cdc63c83ed0bea2b8c67785fd1a4502f633680bd0f7e1ddc004934f00b902f633687c90ea61ef4399800b010e02f40a5805f16022bc456e86610c0651d44a59101008e1c7a05ec66d0f7e1ddc043800b01c2015c27384ed0c961ce45798b0306a62c3a054c08700f218c417793ae810f0e540048087002a1efc3bb80a905ca16bc42582b5016e02f4060809711aa1974265890509cd02f6054808705ca0ad442580150f7e1ca412880bd062e23541978116817b02a400a87bf0012094404385af05ca02dc394819f0a161ddc32e84cb09cd02de004805d0b5e199400a87c50ec61efc394824716022b7487e82510b8e025c1498b1b095e10ac1fe8795057502be31786a68153002404380a9001a094400a87bf0e52032c42585af002a1efc3948251033e142c3bb825704aa02bc0be835f01ae006c340832512bd02be00a87bf0e520cbc056c31702b102a600a87bf0e522e3c61290fd04a20032043c08705ca003412880150f7e1ca41ca80a88157143406c4087801200543df81ed0eee1bac0f140098ac20022037c0150f7e1ca400682510195) (q (ReplayFast.packedGroup 6 0x10c031405380360e4c0004043a486006e02f8b3d0086018400d8a7d14d2021c02b401b80860184029801b179a3adc3df872900a6010c0008b0f05ca3ca400682510101006e02185ff00c2000400d811304a2018c330945305222b7c12d826105ca06145d3406380022bcc1728be480c300040308f2900c502060298b7721fa3042031c00105ca2e44021800d04a202d400a4061808600543e4875300a601841d18b0e80bf013c02140538016010e0218cb6809b0d6c1ec404380020b9459f4011806e0ab463c40018002004459e884b11262ca2008c0010d1a0044000804301f232dc000924b008603e40268f4b17ca2ac4659800f172101360318c588087000403180431236224c62c40438086004400080c7196d010e0008043018e2ac2021c0011e96492c1818043005300a45f24043818e0002008c00907e60044006825500022524029401187e62ca2000c0110002018c0218b77140e304418d805700be31cc0268149027a14246e1404d80c6013202fc063001201361f98c588087004402189d3041a015c0468bab13a6083498b8023095e019c2848b9107e62e6a021c0010022010c4fc831b00ae013451c80090a1e17f40e1926c809b0004008804313520c0c00089f9285e26a43458a3508f64c7c4f34043841a015c257808d008601344bd858b06061e643948a8f272e2aec1f98ab0809b12bc28492330be60134106880506061d3c3a886a50f3a1902026cabb0232294a021cc3d196e017c106904906062b22008c07300c631b40088bf91672490c0278cdc8023015c0438cdd158a0c0c007885702d63362000c00112de2ce46588af919b5000600880010102018c02b868b095e010c5bb8a9d0c0201340a493a3027a14246ea872d0e5e1e5c3bd879d0b0613a42a886710996193c969860509fe18849618c6e809b018c02180db161d010e04080110086083488887292746013466483f319690136040801100ae010c10691110e524adc12893a3095e018c738819500c225ec59483f304c5010e44e87b5172203d456f401181020e540318b55179a2fe453e88050e961ca43bb8bfd0022010c5f7400181020e540318089009a00045aa8bcd17f22ffc959880517de1d2c394801180222bca000c089009a02040498095000201ca04aceb70f921d4c0318001100a2dda049c089009a018c0408c7317563374181880524a21d2c59f8ccb0e520042044c063072a04c4671404d81020e54031808916ee31cc5e68c6d2566054c026811a8113015c0448bf917fe0834046c4af0a1e1322044c05701122eac03986610bfa19a410684af0ab5022602b8ac9010f00242fe811a8107046c0044081872a018c4e989e7010228e409889a9000317fc08d800081030e544f389a913a6018c503942f001e28d203cc84b16da0fe426740638716018a03ac6d10121018e7d9800b167e3ecc0058cb71f66002c5d58a3900be45fc66e837d17fe0c6402b868f095e392c665817715920cc4300872d0e5e1e5c3bd879d09d2160c32785512516188467185d500d201aa02fc13d07e6332a026c5fd07de008a014cc2708f632ca011c0790052013403183550046323402f80748047008c026802906aa325449d8b210952320c6508a1901ea086c6104079804600a40268cf5171100a60119243005101d6011868b009a3d2c59040298052018ea178022805301340148c5101da0c0c031813707e6320a031c04d00462c844058c8280a7150c040404d80461a2c98f8023009a0464029405f8a860fcc64287ed05420202029c02916162bb4014804d01da1ba423d885b16462bf42d787ae809b0134576804d01da2b64014800f1615013602682e500a63ca46424053809a0b940768bd500a60c0c23d8c1880a700a4624404d81da00a4029804d16e2243c0838a0318a631242d780f507ee302c064821b00ad0136007830308f62d8402687b480a7008c3458b4f17ae27840298bdb06aa015c10d8bbb1e9a15145ea405397ae2d3c4f0813d178e0c0c45e8805041a2f543a590490e522eec07a87b514362f7c9d18c8e80533ecc011c02300be00a459180290046327464282e507e6286c0298c8e805300a42d78063004600543df872900122c6408940638046013c56c405f909e0022014c02915da008c027c01f001100a601480ed00463adc3e48753220100a60b48023005217fc0278b711616514c3018251026600340898d970c2e041a027c00b0045013642580f5170100a60058bc680472e3401181651439008e0148ca50046327c1aa8c990172213c6484023994a16bc014835d035625045928023190e0fdc0644023809a315465280291932063405c823b1922008c5f04029984600a4592404d964a321c1c48c230d1e0df45c6804d143a047c7258c9904363242026c37f190d00a64a08ca501ea321a007c6632202422c83f400980520024000800f009a014c566404d80520024000800f009a013c029d2b30f69013e00080791a0a00240058073028e09b4627404d80f200543e487530f7e1ddc394922b041a01cc021c13d234900a60008079002a1f243a980090016041c49a800f803600043da8a2f000201e41ca801b0012000403c826d257a00a4332860d001600543df87291a0a49dc61a90fd04a2155c13281a88003006c00080150f921d4c3df8729001200a404c8251001e) (ReplayFast.packedGroup 6 0x147c0c6804e80df03bc2a68029018e01bc9d784370c5e1662037c54d005202c40d5806f019a0a5402680950a9603bc2a6867d1a2e0ce439f87430e7a41bc3c5874b21fa0e8c1d2825105f2082416a80a101ae39c4099867d1af611144a68ee70406068c0c040b18aa2151c077804d0a96153433c86890196025406b80e1018a033401485af00d218bc051906f0ef243f41288e711bfe166434b84371e6204da051c0c70e9a05941d1404d809a045a047c115023e04aa026c15d06f634541e180cd23fa1a0c34293af129a0ab4828804d02ba0dec68a83c3055a0a7c047890d0c2a1a241cc836d0cf20f7c05180dd0ff202c2051c44f01d2028c47281e08163413431c80b0809b05741bd8d15078650ec156829f0c521d6c1c4839528ce059c026947119bd059e1eb83c30b6a19dc1fb88f2822f045c07780008117022c6b54165818e0c0c040415d9e520042028cd1100a1056e046833082b304f40604157827a035a036c12900860bc4095806d00664faa0a9c0c900d9000606480fd0001008e1ff8022829b1004011414b882e008a0a4c41f0045051e2fd8022828b12bc011413f8852008a09bc509004504c63008022825f14542a740018a660002095c537000104a622a8000824f11640004121832e000208fc45b0001046e29280008233148c0004117833a000208ac4df000103d6270800081df150400040db8a7a0002064c4d9000102de0c88b26816b212c07740af81ce02ba056cea704ed016e42580f4800b1ed4056862900d6032c03c80db01ea01bc0d585af07ee032400280b700b60aec1a78255016a2db40048962815b032c03c87b501b603d405b83f700de1fdc03a8005015a1e343a293ed022902b606580790f6a036c07a806f0fee2534222800500023bec00f80ac80df01bc03c82e5019504565b680b481e31ac4000404d8c0e12fc07880ed0099044e05e820d013104463628412820b05cc10940ff8d8a4842046c31b0632023207ec56f000103ee0d280ca81f3212c0b640f783360002002c005058d004e002801280d7001403540f3800a1eda078c0051c2903b60028a5a81c7001428c40e1800a255a06dc005115d03660028c1681af001465740cf800a2fb2066c005165d032e0028b98818f001463040c5800a32f2061c005136103060028a26817f001451f40bd800a271205bc00516dd02d60028b5c815b00145d140ab800a2fda054c005166d027e0028b448133001458b4097800a21e204ac0051859024e0028b08811b00145e24089800a30da043c00515f5020e0028a008103001455c4079800a2b9a037c00513b5016e0028a7080af0014561404f800a28c2014c00519850046002802918fe013c002802918fe004404f8b48802300143da80111486335c02b800500aa00a463f811f1985013e1c48c468053013c1ca8005009e00a4673868d198603e45a44029800a1ed40088a430052302466b93a30e521d2c4028ad080ab00145a4404f800a01540278ce680ab001462387b50022290c10680290c12335a014c0050051013e0028c47109e00141aa80010f6a0044521821b19ad00a602a8b488023001411c400b86421972004c84b07c206fa002c04f0016020400285ff0012212c04c83f31d1200a40418aef00de134c00888ee805300241f98ada80370c0c589401586062baa006c65d0e1e07149478379038a0a9c95d400b810209c4040884b001606bc01180150f7e1e1c5b68247066e16d42e4800d1ce2033c1e380ab00360f9c09f828b0ada235c9a8912d046a09bc26585ef000211147568faf1f32148416f90d88037006c38e83430381003603c800d00b601e40068081001616d40148089010e06ea014c00d04a2212c0d78023002a1f1c3ce87bf0e522db4082829b04aa34440cf80ab0052104484c84fe80eb01d44a640798102002c03c80088113428c68c407987ca01e2005c00b012e238c11e886c810f170444890a311ad0206004801f0d460022002c005009e2962002c0810b5e021c00492c70009021e1f78008810300241f783f3001a09440408005002a1efc39490fd15150206004801f148901f616680f705a501b6298800080c70944683822e80af086c000405392ee0002025d195074e008c919924b0bbe014c7d9830d00c6015c8cc83550d2215e42b285611ada14149a991b502ae37247f9817502de0d748d98545149e201c2b881f506d2107c678804b00fa2762031d23329ea03f2030d1052201017e4f189b480af17149194053a32a159402b86910b3e1514029919919f23ecc7a583a727e201b4078405780a6126434881f90b2604448008f4b070d014e1d3815c8053195c34e400b801200160298029004617f400585c50009002e332800b06b500a600581311096014c1f485c307f21994268835b0051014e0898008808714fc00040298cba090c469832b0dce297a00dc023038212fc88a8e1880030184014800100a631b2000c061005200042bc8057003612fc1728b0e8037015c011801b00c200a402f81070a1212bc0218bcd153a1804803860518de09840938c7080c33ecc00d4057882a015a02fd085000100a6000908500be0cdc029801b0d160e8403083030ce23d2c1798029061a2ce4149931b167500a619b801b0d163d2c03083030002202c00080291e5232d2030ca53003600044058ab080bf)))) (q (q (ReplayFast.packedGroup 6 0x1401a80251cd2399c0358e5b029234240ba8e1119e638bc0f58dad01d6012400383571b9e3934032806d1c860b6c2e28e3b008a09f411b8cad029a42fc042406d800a36b4069860504f101ae002806b006a0094734866f0b0901ae00280250c0a39a2034c0051b5a03543028dfe804b17cc0348e4d28f60092034c0690be60014341867080d318f47354067a62e001202bcf4b0009013e027805680c700444d3405780222792027cbe305ca2bc2025c01113a100e600f8262806b4664002402d80b6018a015c319030d00a60a58570802705144bd40118022001498b8009000a04c408383030d16012c02e820d100a05143a787510d4a1e7432488a30b0d00460088a7b000a4c5c1ab816325be13ac40440118012041c006805d041a0024002800d00ba041c19b9317028a1a2c9198a671e960c6455f8663074a019c9b4874d0ea2098c12887370f3a2b0419f85871c0e06540a8855102221412006c04b0009002e2df84b880133ecc002c01f01c60044005800d00560fdc0028075007218a4004400589ba004c071801100160034002815f0a02154402d85af26760234793803505ca00a4015802d07da04dc681804f01121d6ca1d818d088a0a5494f851e801300d4004402d8b5e0fdc0164013801a002c00885af01c60fdc0158013005b010c094802d07ce00e407a907c80270044005800505ca016c0148079002601bc041806d0efa1ddc3988799124603641c5815a802701e4071801100160014172802900d201ec39f87430f3e1e2c3ce80b10b161544043818d036e08340408521020e2534327875b0716188403580ab00ae004c2ea40878ef2002c1728697009d02060c681b7041a041c117928b0c2642da03dc00b000a0b9403d87d9009d01ee008800b07ee00a4015807b012201e403484cd1ae24c3a03dc011000a0c6c2d7834b0c3901a603c80110016001417280290b5e111430e829500d21d0c78e818d0a2e42240274069802216bc222861d052a01e400280290f3a160c28b8f1d0e7e41bc008800b000a0b9402d806904a21d6c15d407980520fb40a2406d811201bc7c44069a1fa01bc19a402b813a0152005c0050022033400580a906fe01b2005c0ed000a00ac005809280570264014802b022603cc824402b805202a404c835d019a15e400880e30a9a02bc015806b07da50ec3ad8b1f01b60a5422281291b4a1aac2668133010e4c3c0b1855100d219ec9728982805703341ae8011015e02a42d785c90056094473190fd10ae11140948727010e133483c851b0aa209b499c402b8b92033415d8010805300ac0148561013d00ae008802b019a02a4002806d817a16bc005809301720324036402b80560012031c11d00a3014405c804280ab16bc12a82a5016501462d783f7272e02e4393812921de187414a82a51e3a062c016c08f025603d401c402b8022003402d800d002203c4015805d017e02e408e402b801a151407185b680530b94006c0e3005203342d7802b001a025405a81c501be5184193811f00a1003601580cd00520014071807909c600b400680550266038404e8063043e0864773894d114a049c47240638556372c0f280f702423b9c053894d0da2047c01c4055805a031c040800506360cc43948698805b01e401580cd000a416402a80ef018100ae0148005005603040168095003e0372016c0cd00520e5406f8389019e0d6c056806b00f60202015c079005a031c066800502ba025401485af00c6082410f82191dce186414a802a80c700b4031906f0145018e01680cd07023454062800502ba025418d84cd0052003481385af21fe43f4099825103be02ec0c5809b0ef2139c09b826d07a60d6c9b1402d819a057401480e3071600b403180fa805b038c0028029019a057404a802d1272035c0508133063641bc04d818b012d0286066893901ae057404a851d0009025e0ed80a1045d01e600f80d680ab06ac18d84e3272e1c9c014821b20f243bc82c80c30b5e0d74064865d0e1a03f427f8501071603fc3738d9e809b0524797400b809a015400f807901e6025c07480cd0b5e002c26580f9066a094473888ab02820aea07cc01f264602a2074c08700f20e24074801f017a02a404f809901da4942074c0e9012e16da074c545001903860ac80d681b7051404f40cb828a01ca059c2d308de1872012cd091cce04fc734401f803e032c7d980251e9618142d6867b02e204b42e3862b1121009601283e909a226141f7938d02de4662012c4d121060fcc1f780e10cf219f406d86730ce24f1408283f907d216fc2e284f30426057c0b0817527f2009405980e925ae2cb470587e328ee4b42074d213007204944258810804b009438a803881c30384074860523b503a698380e18536032e1f980cc818719e43ad806901be11142a88119016235ec044406f810604f4044400d80de0334014800d052a0a9c04a80c30195037605c80d68197001406081571a2d030e00f80cc801b00a4066867d0186007c00640c38b5e01f2006c0290b5e01bc9d786310c5e50ec21b8005018e038c066825104ae030c04a800d01f20c5c46983d50732183408f936901d204bc10484bd0b39030e066825704a200a421b85af000a031c071806f0cfa0d74061811b023e197446a8a23142228ca061d0fd0e521d2c39390ef0fb2440406140b19af6) (q (ReplayFast.packedGroup 6 0x27c028805b010100ae006803f005601cc01d802d9356007c420805d156600b4566403b801a0b94559402b803e00fc022802b05ca018c01d899b041a42540218053124500ee00f803f00560b94031803b066e011418c92b70e5e1e740219369009215442c1805380d604da024c01f04120b9400680450052045403585af00b60fdc25c80e901fe080c9bc404380d60512015c0430076299401589a48087010c01f838100760cdc0228a65034a2a2c393872921de1d2c2e292ac808700fc7948ab6807f293c00f8045005200ec0068a55148a0a4c0158999007e4adc397879d0e4e43bc19b91fd1492404c52c8645052a015c15a806b0b063b842a8935301d100fe42b8a44807700ec03c8a46807b02bc81480b4807700ec03c8a5c8077007c03c8a7b104a2a0c53c82e500b626740288a72806f05142c1403580f2036407e804300a603a40a9836b08d100ce0a280b8806301e407380e5014d000e0018034805f3f6401a402981b600d2013c011137500966858e4f05063912010c2e901c5007617480e0803703ec4ff4017803e02ea005d45914b9002600d8a568007000c03a80691bdd001e074846301ed000e33d947b0006001c00e81750b864f3c92e8906800f036c0ba89ef0b8d000e0018037020e4d84005400381b200d402b800300ca0022001c045006a000c1a281048007001c010807f1ea200a402285c5004e00bc00182e5004a015416182a5059d000e003802100fe3d4402285c50052009c01780d9046a00c40a280011f26360c7f78fcd1eb600fc41c8e09002e20f489b8ff9204a012424381cd000607a477e402f8052171406c802f052600c60068a54805f0b9407985e70e2619fa014c2e90155009603187b51b0a2a4a004c045000e008403f85c505e616cc01b802f11a614d412782a9054602a40138a58800f01e40228031021604340148235000e00240128f230b8a01b478480771e2d00960048031021a007c07f80d1000e009405b804501a603ac06a81b3006a036c01b8021005e234c0198f510b8a01b447a809923fa14d412781230c6e0a8c01d8e8100be26b2004c031021a001c08080291ba203fc1ae80d1004a00cc01b8021005e234c0758daf0f761b6437291891b7e01142e2806d11ea037412740078062040400f80d101d6003405b803d0012001c02c814b0b0236ac039805d03d651343dd40b781fe00dc010802f11a6011406a8d13016e037a075c1750069034608d8030807b0024019803101fe00dc010802f11a6003400f80590b02052c0228f510b8a23d404c806d0d42093c06d91fd007a383473e81b327c100f601e812301ba3872004c0590066034401880ff006e008401788d3001a011400f8101021603ac06985c511ea01b429a824f05460f0c0a780091c9e37b474681b3059203748bd8ee4801305140044059808a00c4080810b005208d402c8f251ba617140368f0b1e3201de13e883880b308d40a58f1f1b9a1714782806d107209f47894031803e0364019802100623d448fe814f008a171406a81070052034c0c4818100ca4b5c13c84f90a6a03da018c07901fd00a60228099006a01940184027804e00a440340318212035402285c5006a003406c8103021e034c01782f302e623940bc801f0f22179c265803100b214d407f405985e601140068267026e098a026c011145900c6039805d009a00c44df404d94fe27a409e81f4804f35442b88149004d012669a804d1e71002e90880de8003003402480d900ea0164000801f00150006077867f0392000202cc0670092036403a805900de01cc00f805d00161474998811d0efa47f4398871d062e047a037c125003e019c03780350092036403a816f001601dc172826280df012401a80d900ea01bc0328120824b019c01a804901b201d40378065026e048601a817b1b0603b62e28f5b051209fc7e68f9301323ae2037c01f00de012406c800b00e901be00f8049006a05bc03280ed024229fc02e807323f61cbc3bd933100dd0486024803501b205bc0bd81211b063a94093867f03ae07240924127806a05bc75281d9039604967048efd0dae0cea090c06701b2007c09b8a5120522aba08fc33100e501de02c911500ee3cda08dc17b006900260049304802b002400a407d801201f200dc009003504660048a0e800b00240a18004822f002409d4115801207ca089c0090465041ea178004820b0014004855881ff002451140fb801227d207cc009142103de474800481eb002489c40f380121622076c87b000903a600491b481c700246b940e18012188a06fd2d300090376004905481b719bc00240d98d16001206bc00913bd033e0048a08819b002463a40c98012282a063c00918f503160048bd2818700245e440c1801220b205fc009116d02f600489208177002408340b98012316a05ac009153102ce0048c5c816300244e540af80122682056c009136d02ae00483128153002418840a780120e7a051c00916f502860048a60813f0024550409b8012283204cc6050009025e0048bd0812b0024575409380120c32048c00915ad023e0048a4a811b0024589408980122c42043c009162902160048bce810700245dc408180122a1a03dc009182901e6921800480eb19c4002406f81fa0324280406b8c160012032c357000901260029317004901169198004804b) (ReplayFast.packedGroup 5 0x188400291010e961ca43bb83310ca613a409b8c02803b007c02285f300ce06ac008813d00460cc43969323003a1e5c265864f0c96511c2e94023803e01142f981ab002219343298651060644043a5874d0e9e1ddc3cf86a509d2174c0a58648803b007c0d58011027a4c8c26680fc802b007c0d58011027a198c13081d48027001c0058079003e00540138007002602b409e8045012a098404385af17ea12e47228293001a0222009c01f008a024c00a85c90026046403c805f13862fd40068f6f052626fa009c079003e019c022800d0606007457a82930025007600f80070b920054013800d060604f4049826124a20bcc71e81351685005603c801f001a172417980450126006400e8af5002a0a4c03381451f9a40bc2e28806803b007c00c82610b920bcc0068093008a007405d808900ce03642e482f3001a04dc0a28f93045a12fc32191fd014d007600f80d904c20034181847b1ede0a4c59591fd0239001e00c8067001a001c0118303004a032c7e680210039001e00380450132008c1818025094e003403984bf12f6275c1728ae2803b01140128d8300f203b2003c007001a01ca003c5c9004a15e403380070c4205143da93af129a478c7d4820b08ce12fa003c00700ce051c03c8045005215e401280230606051432487b30f3a00dc2a880e901f2190c7e6400780ce051c03c8023004a0c0c0a286490f661e7401b858b0412172401282f3000e024c98d8ad2800f15441cc80df008a00a403385790b923d34015801d097e126423b80068057154406f85c905e6008c012897b1f264ba4130801b1e52271a012c067003e0114006807301b20a4c09b809d009640945c740238122007c006807300f2036405080bb00ce015c09b814501460bcc08b8f93003a3dbc04e801f008a00a417c85c9017601ac006807905e619fc0398117026e05147c984bf05ca11dc05881131e42378478c85c121ba06cc25c80248033002c52280450056094404c802900d6027403c88210f6a06542d7815500fa161453282a51e4e36f2005c079008a01ac01f800d00560944022809900760bcc0058ab7156a20cc55984bf0082065409b8f9300de00c40888237008e04e47f780230031002e022802b04a2003401f803b0132483c172800b005a00d44ce8a8300a206545394035801a051409b806f037a190c01a400b801a0cb4023813d0272002c4d589af0fae26b405281370cc600f201fc01f001a00ac0228a59149e291c528881914aa0a4c04c831914ae198c6e180470272029401ec65501e100ee00f806305ca2aba015c045005200ac01d803d011d00ee00f802b0182028405d808f016a))) (q (ReplayFast.packedGroup 4 0xc2a880370f421d4c0049101002e4e8c06482e50165002600091010119000e003800b0026011404c85f30002037c310801900060024030808c8007037c022809905e6001c00582e5097e000c6a8801b1e5203e200cc001000e00149d180c90606018200ac145008a02642f9800700160004396872f0d4a1e7401b855101be188432480090606005c05e80b3018e0b9402d80c900a201ea009c0450132001c0058001012e3004009814512f627ac57b82e517d1004e18180968007007c001400f803e32aa002c01f0099000603c8019000a004c00082e50186007c1728067070202ec2e4833704c201c47d68033097e3e4c09b80b88003007c2e48001066e0bcc00680190026019c13080050176001c00a80cf028a04dc7c9822d097e190c04d805b014d000600f80050176004c0038067001e04f40068079010a02fc0a28001097e0314028805b0105003e002807901ad001600c8013003a01e402280670be60084007800d060627a40a289ed000a1884030400f800e003c00c4021800e006400780130032007c18182e50702019c03c800d097e013c5f38beb026e05140028f2900023f34318862f005e04cc07a802101160f0200ec0070026006403c801c8023007c0d58011027a1ca43bb91a4803b007c03381ab002204f40068015003a) (q (ReplayFast.packedGroup 1 0x11404c8001000a0b9400740038006001e00080450132001c00580cd22022d043a5801114760b9465c400380f2004c0228099000e002c0008145002a) (ReplayFast.packedGroup 0 0x33800d008a000c00381370072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35627 : (runProg 6 (evenMask 217) (s35627,get4 s35627 0) p35627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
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
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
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
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s35627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4090,(R Z7838 u108 108),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4977,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨(R u56 Z2685 56),(R Z7023 u108 108),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z194,(R Z4259 u90 90),Z194,Z194⟩,⟨Z974,(R Z5097 u84 84),Z974,Z974⟩,⟨(R u7 Z1984 7),(R Z5655 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z3245 127),Z7222,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4403,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1199,(R Z5225 u22 22),Z1199,Z1199⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6734,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3489,Z7398,Z3489,Z3489⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4644,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u126 Z1546 126),(R (R Z5352 u38 38) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,Z6873,Z2472,Z2472⟩,⟨Z3727,Z7612,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4128 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z796 76),(R Z5005 u38 38),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1828,Z5527,Z1828,Z1828⟩,⟨Z2825,(R Z7064 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z287,(R Z4294 u90 90),Z287,Z287⟩,⟨Z1053,(R (R Z5123 u53 53) u84 84),Z1053,Z1053⟩,⟨(R u71 Z2021 71),(R Z5698 u53 53),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,Z7281,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),Z4452,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z5253 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6768,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,Z7438,Z3545,Z3545⟩⟩,⟨⟨Z646,(R Z4908 u84 84),Z646,Z646⟩,⟨Z1606,(R (R Z5378 u53 53) u90 90),Z1606,Z1606⟩,⟨Z2504,Z6896,Z2504,Z2504⟩,⟨Z3764,(R Z7646 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z5049,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,(R Z5568 u53 53),Z1863,Z1863⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7101,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4327 u38 38),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,(R (R Z5153 u53 53) u84 84),Z1108,Z1108⟩,⟨Z2078,(R Z5745 u38 38),Z2078,Z2078⟩,⟨Z3378,Z7307,Z3378,Z3378⟩⟩,⟨⟨(R Z461 u12 12),Z4508,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u95 Z1368 95),(R Z5293 u22 22),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u126 Z2384 126),(R Z6802 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3594,Z7496,Z3594,Z3594⟩⟩,⟨⟨Z680,(R Z4932 u22 22),Z680,Z680⟩,⟨Z1649,Z5423,Z1649,Z1649⟩,⟨(R u114 Z2590 114),(R Z6928 u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3860,Z7716,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4214 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R (R Z5075 u84 84) u90 90),Z926,Z926⟩,⟨Z1921,(R Z5606 u38 38),Z1921,Z1921⟩,⟨(R u57 Z3022 57),(R Z7159 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5201 u22 22) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,Z7341,Z3430,Z3430⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4564,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5328 u90 90),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2429,Z6834,Z2429,Z2429⟩,⟨Z3651,Z7564,Z3651,Z3651⟩⟩,⟨⟨Z702,Z4954,Z702,Z702⟩,⟨(R u98 Z1739 98),Z5452,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2649,(R Z6967 u108 108),Z2649,Z2649⟩,⟨(R Z4056 u22 22),(R Z7758 u28 28),(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4095,(R Z7845 u108 108),(R u1 Z7 1)⟩,⟨Z758,Z4984,Z758,Z758⟩,⟨(R Z1790 u43 43),(R Z5504 u53 53),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2700,(R Z7027 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4264 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R Z5103 u84 84),Z982,Z982⟩,⟨(R u7 Z1992 7),Z5664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7242,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4415,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R Z5233 u22 22),Z1222,Z1222⟩,⟨Z2253,Z6743,Z2253,Z2253⟩,⟨Z3500,Z7406,Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4666,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5358 u90 90),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R Z2479 u64 64),(R Z6879 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3737,Z7618,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4136 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z800,Z5013,Z800,Z800⟩,⟨Z1838,(R Z5535 u38 38),Z1838,Z1838⟩,⟨(R u127 Z2862 127),(R Z7072 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z292,(R (R Z4300 u53 53) u90 90),Z292,Z292⟩,⟨Z1060,(R Z5133 u84 84),Z1060,Z1060⟩,⟨Z2035,(R Z5710 u38 38),Z2035,Z2035⟩,⟨Z3339,Z7286,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z427 65),(R Z4470 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5260 u22 22) u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,Z6777,Z2332,Z2332⟩,⟨Z3564,(R (R Z7449 u28 28) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z651,(R Z4913 u84 84),Z651,Z651⟩,⟨(R u95 Z1633 95),(R (R Z5393 u53 53) u90 90),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u57 Z2521 57),Z6900,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3823,Z7675,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4191 u22 22) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R (R Z5059 u22 22) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5587 u38 38),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7112,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4332,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1116,(R Z5170 u84 84),Z1116,Z1116⟩,⟨(R Z2082 u120 120),(R Z5764 u53 53),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3385,(R Z7322 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z470 76),(R Z4524 u38 38),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1375,(R (R Z5308 u22 22) u53 53),Z1375,Z1375⟩,⟨(R u126 Z2391 126),Z6812,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3614,(R Z7512 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z684,(R Z4938 u90 90),Z684,Z684⟩,⟨Z1658,(R Z5432 u38 38),Z1658,Z1658⟩,⟨Z2613,Z6933,Z2613,Z2613⟩,⟨Z3864,Z7721,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4224 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R (R Z5080 u84 84) u90 90),Z940,Z940⟩,⟨Z1952,(R Z5613 u53 53),Z1952,Z1952⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7165,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4372,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5208 u22 22),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5864 u53 53),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3446,(R Z7356 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u107 Z538 107),(R Z4576 u53 53),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u95 Z1475 95),(R Z5333 u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u127 Z2435 127),(R Z6842 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3665,Z7581,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z707 7),Z4959,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 (R u98 Z1746 98) 114),(R Z5459 u38 38),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2658,Z6986,Z2658,Z2658⟩,⟨Z4062,(R Z7766 u28 28),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4108 u53 53),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),(R Z4991 u38 38),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u107 Z1805 107),Z5513,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2758,Z7048,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4272 u38 38) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z992 u28 28),(R Z5108 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1997 7),Z5670,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3302 126),(R Z7251 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4427 u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1232 u120 120),(R Z5240 u22 22),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6758,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3506,(R Z7413 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z620,Z4703,Z620,Z620⟩,⟨(R u95 Z1590 95),(R (R Z5365 u38 38) u90 90),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2488,Z6886,Z2488,Z2488⟩,⟨Z3752,Z7622,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4144 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z804,Z5019,Z804,Z804⟩,⟨(R u98 Z1847 98),Z5544,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u127 Z2866 127),(R Z7078 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z296,Z4315,Z296,Z296⟩,⟨Z1072,(R (R Z5140 u38 38) u84 84),Z1072,Z1072⟩,⟨Z2048,(R Z5725 u38 38),Z2048,Z2048⟩,⟨Z3353,Z7293,Z3353,Z3353⟩⟩,⟨⟨Z436,Z4484,Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5270 u22 22),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),Z6786,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3570,Z7474,Z3570,Z3570⟩⟩,⟨⟨Z657,(R Z4919 u84 84),Z657,Z657⟩,⟨(R u95 Z1638 95),(R Z5401 u90 90),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6915,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3830,(R Z7690 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4199 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R (R Z5063 u22 22) u84 84),Z864,Z864⟩,⟨Z1902,Z5593,Z1902,Z1902⟩,⟨(R u57 Z2946 57),Z7126,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4343,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),(R (R Z5188 u53 53) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5772,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3412,Z7330,Z3412,Z3412⟩⟩,⟨⟨Z493,(R (R Z4540 u38 38) u53 53),Z493,Z493⟩,⟨(R u95 Z1384 95),(R (R Z5316 u38 38) u90 90),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2401,Z6816,Z2401,Z2401⟩,⟨Z3618,(R Z7525 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z689,(R Z4942 u90 90),Z689,Z689⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5438,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2632,Z6941,Z2632,Z2632⟩,⟨Z3881,(R Z7749 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4236 u22 22),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z961,(R (R Z5086 u84 84) u90 90),Z961,Z961⟩,⟨Z1959,(R Z5628 u53 53),Z1959,Z1959⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),Z7182,(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4379 u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5212 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2171 98),Z6717,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3454,Z7377,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z577 76),Z4630,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u95 Z1487 95),(R Z5340 u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u107 Z2440 107),Z6863,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3692,Z7586,Z3692,Z3692⟩⟩,⟨⟨(R u7 Z720 7),Z4966,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5466,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R Z2665 u123 123),(R (R Z6997 u28 28) u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z4067,Z7825,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4121 u22 22) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),Z4997,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1824,(R Z5521 u38 38),Z1824,Z1824⟩,⟨(R (R Z2767 u118 118) u125 125),Z7057,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4282 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5116 u38 38) u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2013 71),Z5685,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3318,(R Z7274 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),Z4438,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5247 u22 22) u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,Z6764,Z2313,Z2313⟩,⟨Z3519,(R Z7419 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z631,(R (R Z4904 u22 22) u84 84),Z631,Z631⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R Z5371 u38 38) u90 90),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2500,Z6890,Z2500,Z2500⟩,⟨Z3759,(R Z7628 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4150 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z5034,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1854,Z5559,Z1854,Z1854⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7089,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4322,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z5146 u38 38) u84 84),Z1103,Z1103⟩,⟨Z2067,(R Z5733 u38 38),Z2067,Z2067⟩,⟨Z3372,Z7300,Z3372,Z3372⟩⟩,⟨⟨Z450,Z4494,Z450,Z450⟩,⟨Z1355,(R Z5285 u22 22),Z1355,Z1355⟩,⟨(R Z2347 u125 125),(R Z6796 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3579,(R Z7479 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4926 u22 22) u38 38),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u95 Z1642 95),Z5418,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u121 Z2548 121),(R Z6922 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3840,(R Z7695 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4207 u22 22),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5069 u22 22) u53 53) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1911,(R Z5600 u38 38),Z1911,Z1911⟩,⟨(R u121 Z2962 121),Z7152,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4352,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z5196 u22 22) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5818,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4558,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u76 Z1439 76),(R Z5322 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2425 u63 63),Z6827,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3644,(R Z7548 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z696,(R (R Z4948 u53 53) u90 90),Z696,Z696⟩,⟨(R u65 Z1700 65),Z5446,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,(R Z6961 u28 28),Z2640,Z2640⟩,⟨(R Z4050 u84 84),(R Z7754 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4248 u22 22),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z968 u84 84),(R (R Z5091 u38 38) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1968 98),Z5636,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u126 Z3202 126),Z7209,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4384,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5218 u22 22) u53 53),Z1182,Z1182⟩,⟨(R u107 Z2228 107),Z6725,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3470,Z7385,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z584 76),(R Z4635 u53 53),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1535 126),(R Z5345 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6867,Z2454,Z2454⟩,⟨Z3710,(R (R Z7593 u28 28) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4971,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5481,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨Z2675,(R Z7018 u108 108),Z2675,Z2675⟩,⟨Z4076,(R Z7833 u108 108),Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4091,(R Z7839 u108 108),(R u1 Z4 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4979,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1787 u43 43),(R Z5490 u53 53),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2686,Z7024,Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R (R Z5098 u53 53) u84 84),Z976,Z976⟩,⟨(R u7 Z1986 7),(R Z5658 u38 38),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u95 Z3246 95) 127),Z7225,(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4407 u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1200 56),(R Z5227 u22 22),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6735,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3491,Z7400,Z3491,Z3491⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4654,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1547 u90 90),(R Z5353 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6874 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3729,Z7613,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4131 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z797 76),(R Z5007 u38 38),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1835,Z5530,Z1835,Z1835⟩,⟨(R u56 Z2831 56),Z7066,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z288,(R Z4295 u90 90),Z288,Z288⟩,⟨Z1054,(R (R Z5127 u38 38) u84 84),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z5700,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,Z7282,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R Z4456 u53 53),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z5254 u22 22) u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2323,Z6772,Z2323,Z2323⟩,⟨Z3547,Z7439,Z3547,Z3547⟩⟩,⟨⟨Z647,(R Z4909 u84 84),Z647,Z647⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5380 u90 90),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2505 u108 108),(R Z6897 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3787,Z7667,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z5052 u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1869 u108 108),Z5570,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7102,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4328 u38 38),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1110,(R Z5155 u84 84),Z1110,Z1110⟩,⟨(R Z2079 u120 120),(R (R Z5748 u38 38) u53 53),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3380,Z7309,Z3380,Z3380⟩⟩,⟨⟨(R Z462 u12 12),(R Z4515 u38 38),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R (R Z5294 u22 22) u53 53),Z1369,Z1369⟩,⟨(R u126 Z2386 126),Z6803,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3595,(R Z7497 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z681,(R (R Z4933 u22 22) u53 53),Z681,Z681⟩,⟨Z1650,Z5424,Z1650,Z1650⟩,⟨(R u114 (R u98 Z2596 98) 114),Z6930,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,⟨Z3861,Z7718,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4215 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,(R (R Z5076 u84 84) u90 90),Z932,Z932⟩,⟨Z1922,Z5609,Z1922,Z1922⟩,⟨(R u57 Z3033 57),Z7160,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4364,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R Z5203 u22 22) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R Z5833 u53 53),Z2136,Z2136⟩,⟨Z3441,Z7347,Z3441,Z3441⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4570,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5329 u38 38) u90 90),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u127 Z2430 127),(R Z6835 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3656,(R Z7568 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z703,(R Z4955 u38 38),Z703,Z703⟩,⟨(R u114 (R u98 Z1741 98) 114),(R Z5454 u38 38),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2651,(R Z6972 u28 28),Z2651,Z2651⟩,⟨(R Z4058 u90 90),(R (R Z7759 u28 28) u108 108),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4096,(R Z7849 u108 108),(R u1 Z10 1)⟩,⟨Z761,Z4986,Z761,Z761⟩,⟨(R Z1791 u43 43),Z5509,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u114 Z2706 114),(R Z7031 u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z983,(R (R Z5104 u38 38) u84 84),Z983,Z983⟩,⟨(R u7 Z1993 7),Z5665,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7243,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4416,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R Z5235 u22 22),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R Z6744 u108 108),Z2254,Z2254⟩,⟨Z3501,(R Z7407 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5359 u53 53) u90 90),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6881,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3739,(R Z7619 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4138 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),Z5014,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1839 u34 34),(R (R Z5538 u38 38) u53 53),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2863,Z7075,Z2863,Z2863⟩⟩,⟨⟨Z293,(R Z4306 u90 90),Z293,Z293⟩,⟨Z1064,(R (R Z5134 u53 53) u84 84),Z1064,Z1064⟩,⟨(R u56 Z2036 56),(R Z5712 u38 38),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3341,(R Z7287 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),Z4474,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u90 90),(R (R Z5261 u22 22) u38 38),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2334,Z6779,Z2334,Z2334⟩,⟨Z3566,(R Z7451 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z652,(R Z4914 u84 84),Z652,Z652⟩,⟨(R u95 Z1634 95),(R Z5395 u90 90),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u57 Z2522 57),Z6910,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3824,Z7676,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4192 u22 22) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R (R Z5060 u22 22) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u53 53),Z5588,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2940 57),Z7122,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4339,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5173 u84 84),Z1119,Z1119⟩,⟨Z2083,Z5766,Z2083,Z2083⟩,⟨Z3386,Z7326,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z479 76),(R Z4526 u38 38),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u95 Z1378 95),(R Z5313 u90 90),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2393 126),Z6813,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3615,Z7515,Z3615,Z3615⟩⟩,⟨⟨Z685,(R Z4939 u90 90),Z685,Z685⟩,⟨Z1659,Z5433,Z1659,Z1659⟩,⟨Z2619,(R Z6936 u28 28),Z2619,Z2619⟩,⟨Z3866,Z7722,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4227 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z5081 u84 84) u90 90),Z943,Z943⟩,⟨Z1954,Z5615,Z1954,Z1954⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7166,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z334,Z4374,Z334,Z334⟩,⟨(R u71 Z1165 71),(R Z5209 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6713,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3449,(R (R Z7358 u28 28) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z573 76),Z4582,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u95 Z1476 95),(R Z5335 u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u127 Z2437 127),(R Z6843 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3689,Z7582,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z710 7),Z4961,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1749 98),(R (R Z5460 u38 38) u53 53),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2660 u123 123),Z6987,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z4063,(R Z7819 u108 108),Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4114,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z781 u12 12),Z4992,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1814,Z5514,Z1814,Z1814⟩,⟨Z2761,Z7051,Z2761,Z2761⟩⟩,⟨⟨Z247,(R Z4274 u90 90),Z247,Z247⟩,⟨(R Z995 u28 28),(R (R Z5111 u53 53) u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2007 71),Z5680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3303 126),(R Z7254 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4430,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5242 u22 22),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6759,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3510,Z7416,Z3510,Z3510⟩⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨(R u95 Z1591 95),(R (R Z5366 u38 38) u90 90),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2489,Z6887,Z2489,Z2489⟩,⟨Z3754,(R Z7623 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4145 u38 38) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,Z5029,Z808,Z808⟩,⟨(R u98 Z1848 98),Z5546,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2868 127),Z7082,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z298,Z4316,Z298,Z298⟩,⟨Z1073,(R (R Z5141 u38 38) u84 84),Z1073,Z1073⟩,⟨(R Z2052 u38 38),(R Z5727 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3355,Z7294,Z3355,Z3355⟩⟩,⟨⟨Z440,Z4485,Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5272 u22 22),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u125 125),Z6787,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3572,Z7476,Z3572,Z3572⟩⟩,⟨⟨Z663,(R (R Z4921 u22 22) u90 90),Z663,Z663⟩,⟨(R u95 Z1639 95),(R (R Z5408 u53 53) u90 90),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6918,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3831,(R Z7691 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4200 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z5065 u22 22) u84 84),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1903,(R Z5594 u53 53),Z1903,Z1903⟩,⟨(R u57 Z2947 57),(R Z7131 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4344,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),(R (R Z5193 u22 22) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2115 121),(R Z5779 u53 53),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,Z7332,Z3413,Z3413⟩⟩,⟨⟨(R Z514 u12 12),(R Z4546 u38 38),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1391 u123 123),(R Z5317 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2403,Z6818,Z2403,Z2403⟩,⟨Z3619,(R (R Z7527 u28 28) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z692,(R Z4944 u90 90),Z692,Z692⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5439 u53 53),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2634,(R Z6942 u108 108),Z2634,Z2634⟩,⟨(R Z3903 u84 84),(R (R Z7750 u28 28) u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4239 u22 22) u53 53),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z964 u84 84),(R Z5088 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1961 98),Z5630,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z7184 u108 108),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4380 u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5214 u22 22),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u98 Z2180 98),Z6718,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3456,Z7381,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z578 76),Z4631,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1490,(R (R Z5341 u38 38) u90 90),Z1490,Z1490⟩,⟨(R u127 Z2441 127),Z6864,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3696,(R Z7590 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z723 7),Z4967,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5468,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2666,(R Z6999 u28 28),Z2666,Z2666⟩,⟨Z4068,(R Z7827 u108 108),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4123 u22 22) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z791 76),(R Z4998 u53 53),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1825,Z5522,Z1825,Z1825⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7058 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4283 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5117 u84 84),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u71 Z2016 71),Z5688,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,Z7276,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),Z4440,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5248 u22 22),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6765,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,Z7421,Z3521,Z3521⟩⟩,⟨⟨Z632,(R (R Z4905 u84 84) u90 90),Z632,Z632⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5374 u90 90),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2501 u108 108),(R Z6891 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3760,Z7630,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R Z4151 u84 84),Z35,Z35⟩,⟨(R u1 Z823 1),Z5037,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1856 98),(R Z5562 u53 53),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u56 Z2884 56),Z7090,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4323,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1104,(R Z5149 u84 84),Z1104,Z1104⟩,⟨Z2071,(R (R Z5734 u38 38) u53 53),Z2071,Z2071⟩,⟨Z3373,Z7301,Z3373,Z3373⟩⟩,⟨⟨Z458,Z4496,Z458,Z458⟩,⟨Z1361,(R Z5287 u22 22),Z1361,Z1361⟩,⟨(R u126 Z2377 126),Z6799,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3589,(R Z7491 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4927 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1643,Z5419,Z1643,Z1643⟩,⟨(R u121 Z2550 121),Z6925,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3854,Z7712,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4208 u22 22),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z917,(R (R Z5071 u22 22) u84 84),Z917,Z917⟩,⟨Z1914,(R Z5601 u38 38),Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z7153,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4354 u53 53),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5197 u22 22) u38 38) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5819 u53 53),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3425,Z7338,Z3425,Z3425⟩⟩,⟨⟨(R Z519 u43 43),Z4559,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5323 u53 53) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6829 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3645,(R Z7557 u108 108),Z3645,Z3645⟩⟩,⟨⟨Z699,(R Z4950 u90 90),Z699,Z699⟩,⟨(R u65 Z1701 65),Z5447,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z6964,Z2642,Z2642⟩,⟨(R Z4051 u84 84),(R (R Z7755 u28 28) u108 108),(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4254 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z969,(R Z5092 u84 84),Z969,Z969⟩,⟨(R Z1974 u118 118),(R Z5643 u53 53),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3203 126),(R Z7217 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4391,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1187,(R Z5220 u22 22),Z1187,Z1187⟩,⟨(R u107 Z2230 107),(R Z6727 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3471,Z7386,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z586 76),(R Z4636 u53 53),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1536 126),(R Z5347 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,Z6869,Z2459,Z2459⟩,⟨Z3713,(R Z7594 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z740 71),Z4972,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1760 98),Z5483,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2676,Z7019,Z2676,Z2676⟩,⟨Z4082,Z7834,Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,(R Z7843 u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4981,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R u114 Z2694 114),Z7025,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4262 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z977,(R Z5100 u84 84),Z977,Z977⟩,⟨(R u7 Z1987 7),(R (R Z5659 u38 38) u53 53),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u95 Z3247 95) 127),Z7232,(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4408 u53 53),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u22 22),(R Z5228 u22 22),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6737,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3495,Z7404,Z3495,Z3495⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4655,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u95 Z1581 95),(R Z5355 u90 90),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6876,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3733,(R Z7614 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4132 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z798,(R (R Z5008 u38 38) u53 53),Z798,Z798⟩,⟨Z1836,(R Z5532 u38 38),Z1836,Z1836⟩,⟨(R u56 Z2832 56),Z7068,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z289,(R Z4296 u90 90),Z289,Z289⟩,⟨Z1056,(R Z5128 u84 84),Z1056,Z1056⟩,⟨(R u71 Z2023 71),(R Z5703 u53 53),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,(R Z7283 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),Z4462,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5256 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2326,Z6773,Z2326,Z2326⟩,⟨Z3550,(R Z7440 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z649,(R (R Z4910 u38 38) u84 84),Z649,Z649⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5390 u90 90),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2506 u108 108),Z6898,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3789,Z7673,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4176 u53 53) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5057 u22 22) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7103 u108 108),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4330,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1113,(R Z5165 u84 84),Z1113,Z1113⟩,⟨(R Z2080 u120 120),Z5761,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3382,Z7314,Z3382,Z3382⟩⟩,⟨⟨(R Z464 u12 12),(R Z4522 u38 38),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u95 Z1372 95),(R Z5296 u22 22),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u126 Z2388 126),(R Z6808 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3596,Z7498,Z3596,Z3596⟩⟩,⟨⟨Z682,(R Z4935 u22 22),Z682,Z682⟩,⟨Z1651,Z5429,Z1651,Z1651⟩,⟨(R u114 (R u98 Z2602 98) 114),Z6931,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3862,(R Z7719 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4216 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R (R (R Z5077 u38 38) u84 84) u90 90),Z935,Z935⟩,⟨Z1923,Z5610,Z1923,Z1923⟩,⟨Z3071,Z7162,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),Z4370,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5204 u22 22) u53 53) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,Z5845,Z2140,Z2140⟩,⟨Z3443,(R Z7349 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u107 Z532 107),Z4571,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5330 u90 90),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6837,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3658,Z7572,Z3658,Z3658⟩⟩,⟨⟨Z704,Z4956,Z704,Z704⟩,⟨(R u98 Z1743 98),(R Z5456 u38 38),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2652,Z6976,Z2652,Z2652⟩,⟨(R Z4059 u90 90),(R Z7761 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4103,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,(R Z4987 u53 53),Z774,Z774⟩,⟨(R u107 Z1796 107),(R Z5510 u38 38),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7046,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4268 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z986,(R Z5105 u84 84),Z986,Z986⟩,⟨(R u7 Z1995 7),Z5667,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7244 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4422,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5237 u22 22),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2256,Z6746,Z2256,Z2256⟩,⟨Z3503,Z7409,Z3503,Z3503⟩⟩,⟨⟨Z609,Z4668,Z609,Z609⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5361 u90 90),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2482,Z6884,Z2482,Z2482⟩,⟨Z3741,Z7620,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4140 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z802 76),Z5016,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1844 u34 34),(R Z5540 u38 38),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2864,Z7076,Z2864,Z2864⟩⟩,⟨⟨Z294,(R Z4307 u90 90),Z294,Z294⟩,⟨Z1067,(R Z5136 u84 84),Z1067,Z1067⟩,⟨(R u56 Z2038 56),(R (R Z5713 u38 38) u53 53),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3351,(R Z7288 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),Z4475,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R (R (R Z5264 u22 22) u38 38) u53 53),Z1296,Z1296⟩,⟨Z2336,Z6780,Z2336,Z2336⟩,⟨Z3568,Z7468,Z3568,Z3568⟩⟩,⟨⟨Z653,(R Z4916 u84 84),Z653,Z653⟩,⟨(R u95 Z1635 95),(R Z5398 u90 90),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6911,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3828,Z7677,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4195 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R (R Z5061 u22 22) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z5590,Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z7123,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4340,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),(R (R Z5174 u53 53) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,Z7327,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z481 76),(R Z4535 u38 38),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u95 Z1379 95),(R Z5314 u90 90),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 Z2394 126),(R Z6814 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3616,Z7516,Z3616,Z3616⟩⟩,⟨⟨Z686,(R Z4940 u90 90),Z686,Z686⟩,⟨(R u1 Z1672 1),Z5435,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6939,Z2620,Z2620⟩,⟨Z3868,(R Z7723 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4228 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,(R (R Z5083 u84 84) u90 90),Z954,Z954⟩,⟨(R u98 Z1955 98),Z5625,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7176,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4376,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5210 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z6715,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨Z3451,(R Z7359 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z574 76),Z4583,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u95 Z1484 95),(R (R Z5336 u53 53) u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u107 Z2438 107),(R (R Z6844 u28 28) u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3690,Z7583,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z714 7),(R Z4962 u53 53),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z5462 u38 38),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R Z2661 u123 123),(R Z6988 u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z4064,Z7821,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4115,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),Z4994,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,Z5516,Z1818,Z1818⟩,⟨Z2764,Z7054,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u22 22),(R Z4275 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1023,(R Z5113 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z5682,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3306 126),(R Z7255 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z386,Z4431,Z386,Z386⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5243 u22 22) u53 53),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2295,(R Z6760 u108 108),Z2295,Z2295⟩,⟨Z3512,Z7417,Z3512,Z3512⟩⟩,⟨⟨Z625,(R Z4715 u53 53),Z625,Z625⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R Z5368 u38 38) u90 90),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2490,Z6888,Z2490,Z2490⟩,⟨Z3756,Z7625,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4146 u38 38) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z5031,Z811,Z811⟩,⟨Z1850,(R Z5547 u53 53),Z1850,Z1850⟩,⟨(R u127 Z2869 127),Z7084,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4319,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1074,(R (R Z5143 u38 38) u84 84),Z1074,Z1074⟩,⟨Z2058,(R (R Z5728 u38 38) u53 53),Z2058,Z2058⟩,⟨Z3357,Z7295,Z3357,Z3357⟩⟩,⟨⟨Z446,Z4486,Z446,Z446⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5273 u22 22) u53 53),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),Z6788,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3574,Z7477,Z3574,Z3574⟩⟩,⟨⟨(R Z673 u30 30),(R Z4922 u22 22),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u95 Z1640 95),(R Z5410 u90 90),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u121 Z2544 121),Z6919,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3833,(R Z7692 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4203 u22 22),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u114 Z897 114),(R (R Z5066 u22 22) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1905,Z5596,Z1905,Z1905⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7133 u28 28) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),(R (R Z5194 u22 22) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R Z7333 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4547 u38 38),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u76 Z1426 76),(R Z5319 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2423 u43 43),Z6823,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3620,(R Z7529 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z693,(R Z4945 u90 90),Z693,Z693⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5443 u38 38),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2635,Z6944,Z2635,Z2635⟩,⟨Z3955,(R Z7752 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4240 u22 22) u53 53),Z164,Z164⟩,⟨(R Z966 u84 84),(R Z5089 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1963 98),Z5633,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7186,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),Z4382,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5215 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6720,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3458,Z7383,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z580 76),Z4632,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1498 u125 125),(R Z5342 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6865 u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3707,(R Z7591 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z733 71),(R Z4968 u38 38),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1756 98),(R Z5469 u53 53),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u56 Z2671 56),Z7016,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z4071,(R Z7828 u108 108),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4124 u22 22) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z794,Z5000,Z794,Z794⟩,⟨Z1826,Z5524,Z1826,Z1826⟩,⟨(R (R Z2770 u118 118) u125 125),Z7061,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4284 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1050,(R Z5119 u84 84),Z1050,Z1050⟩,⟨(R u71 Z2018 71),(R Z5689 u53 53),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,Z7278,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),Z4443,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R Z5250 u22 22),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6766,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3522,Z7428,Z3522,Z3522⟩⟩,⟨⟨Z635,(R Z4906 u84 84),Z635,Z635⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5375 u90 90),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2502 u108 108),Z6894,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3762,Z7637,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z5038 u53 53),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1857 98),Z5564,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2885 56),Z7096,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4324,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z5150 u84 84),Z1105,Z1105⟩,⟨Z2074,(R Z5736 u38 38),Z2074,Z2074⟩,⟨Z3375,(R Z7303 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z459,(R Z4498 u53 53),Z459,Z459⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5288 u22 22) u53 53),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2380 126),Z6800,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3591,Z7494,Z3591,Z3591⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4929 u22 22),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1644,(R Z5420 u38 38),Z1644,Z1644⟩,⟨(R u121 Z2551 121),Z6926,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3858,Z7713,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4211 u22 22) u38 38),Z88,Z88⟩,⟨Z922,(R (R Z5073 u84 84) u90 90),Z922,Z922⟩,⟨Z1919,(R Z5603 u38 38),Z1919,Z1919⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7156,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4355 u53 53),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5198 u22 22) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5821,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3427,(R Z7339 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z522 76),Z4560,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1447,(R Z5325 u90 90),Z1447,Z1447⟩,⟨(R (R Z2427 u43 43) u63 63),Z6832,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3647,Z7559,Z3647,Z3647⟩⟩,⟨⟨Z700,Z4952,Z700,Z700⟩,⟨(R u65 Z1703 65),Z5449,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,Z6965,Z2645,Z2645⟩,⟨(R Z4052 u84 84),(R Z7756 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4255 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z971,(R Z5094 u84 84),Z971,Z971⟩,⟨Z1977,Z5645,Z1977,Z1977⟩,⟨(R u126 Z3209 126),Z7220,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4392,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1189 56),(R Z5223 u22 22),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u107 Z2233 107),Z6732,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3472,(R Z7388 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z589 76),Z4642,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1541 126),(R (R Z5348 u53 53) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,Z6871,Z2461,Z2461⟩,⟨Z3715,(R Z7595 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z742 71),Z4974,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5484 u53 53),Z1765,Z1765⟩,⟨(R u56 Z2683 56),Z7020,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z4083,Z7835,Z4083,Z4083⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4093,(R Z7844 u108 108),(R u1 Z6 1)⟩,⟨(R u95 (R u71 Z751 71) 95),Z4983,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1789 u43 43),Z5501,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u114 Z2695 114),Z7026,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z980,(R Z5102 u84 84),Z980,Z980⟩,⟨(R u7 Z1990 7),(R Z5661 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7236,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4414,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,(R Z5230 u22 22),Z1210,Z1210⟩,⟨(R (R u107 Z2241 107) u123 123),Z6742,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3498,Z7405,Z3498,Z3498⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4659 u53 53),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u95 Z1582 95),(R Z5356 u90 90),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6878 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3735,Z7616,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4135 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,(R Z5010 u38 38),Z799,Z799⟩,⟨Z1837,(R Z5534 u38 38),Z1837,Z1837⟩,⟨(R (R Z2851 u53 53) u63 63),Z7069,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z290,(R (R Z4298 u53 53) u90 90),Z290,Z290⟩,⟨Z1058,(R Z5131 u84 84),Z1058,Z1058⟩,⟨Z2030,(R Z5709 u38 38),Z2030,Z2030⟩,⟨Z3337,Z7285,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),Z4463,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5258 u22 22) u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2330,(R Z6775 u108 108),Z2330,Z2330⟩,⟨Z3563,(R Z7447 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z650,(R Z4911 u84 84),Z650,Z650⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5392 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6899,Z2507,Z2507⟩,⟨Z3792,(R Z7674 u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4182 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R (R Z5058 u22 22) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5582 u53 53),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 Z2897 56),Z7105,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4331,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z5167 u84 84),Z1114,Z1114⟩,⟨(R Z2081 u120 120),Z5763,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3384,Z7320,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z467 76),(R Z4523 u38 38),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u95 Z1373 95),(R Z5305 u22 22),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 Z2390 126),Z6811,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,Z7506,Z3613,Z3613⟩⟩,⟨⟨Z683,(R Z4937 u90 90),Z683,Z683⟩,⟨Z1652,Z5431,Z1652,Z1652⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6932,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3863,Z7720,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4223 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,(R (R Z5078 u84 84) u90 90),Z938,Z938⟩,⟨(R u98 Z1951 98),Z5612,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7163 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4371,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5206 u22 22) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R Z5848 u53 53),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨Z3445,Z7351,Z3445,Z3445⟩⟩,⟨⟨(R u107 Z535 107),(R Z4575 u53 53),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5332 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),(R Z6841 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3663,(R Z7578 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z705,Z4958,Z705,Z705⟩,⟨(R u114 (R u98 Z1744 98) 114),(R Z5457 u38 38),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2655,Z6985,Z2655,Z2655⟩,⟨(R Z4060 u90 90),(R (R Z7764 u28 28) u108 108),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4107 u53 53),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),Z4989,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u107 Z1799 107),Z5511,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2757,Z7047,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4271 u38 38) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z989,(R Z5107 u84 84),Z989,Z989⟩,⟨(R u7 Z1996 7),(R Z5668 u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7246,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4424,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5239 u22 22),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2259,Z6757,Z2259,Z2259⟩,⟨Z3505,Z7412,Z3505,Z3505⟩⟩,⟨⟨Z615,(R Z4695 u53 53),Z615,Z615⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R Z5363 u38 38) u90 90),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2484,Z6885,Z2484,Z2484⟩,⟨Z3750,Z7621,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4142 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z803 76),(R Z5017 u53 53),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u98 Z1845 98),Z5543,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u127 Z2865 127),Z7077,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z295,(R Z4308 u90 90),Z295,Z295⟩,⟨Z1070,(R (R Z5138 u38 38) u84 84),Z1070,Z1070⟩,⟨(R u56 Z2047 56),(R Z5715 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3352,Z7290,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),Z4482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5266 u22 22) u38 38),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6782,Z2339,Z2339⟩,⟨Z3569,Z7469,Z3569,Z3569⟩⟩,⟨⟨Z654,(R (R Z4917 u53 53) u84 84),Z654,Z654⟩,⟨(R u95 Z1637 95),(R (R Z5399 u53 53) u90 90),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6912,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3829,(R Z7683 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4196 u22 22),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z859,(R (R (R Z5062 u22 22) u38 38) u84 84),Z859,Z859⟩,⟨Z1900,Z5591,Z1900,Z1900⟩,⟨(R u57 Z2945 57),(R Z7124 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),(R Z5185 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2091 57),(R Z5770 u53 53),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3390,(R Z7328 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4539 u38 38) u53 53),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1381,(R Z5315 u90 90),Z1381,Z1381⟩,⟨Z2396,Z6815,Z2396,Z2396⟩,⟨Z3617,(R Z7518 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z687,(R (R Z4941 u38 38) u90 90),Z687,Z687⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5436,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2623,Z6940,Z2623,Z2623⟩,⟨Z3875,(R Z7727 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R Z4235 u22 22),Z141,Z141⟩,⟨Z958,(R (R (R Z5084 u53 53) u84 84) u90 90),Z958,Z958⟩,⟨(R u98 Z1957 98),Z5627,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3115,(R Z7178 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z336 7),(R Z4378 u38 38),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5211 u22 22) u38 38),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u98 Z2167 98),Z6716,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3452,(R Z7360 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z575 76),Z4624,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u95 Z1485 95),(R Z5338 u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6846 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3691,(R Z7584 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z716 7),Z4964,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5465,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R Z2663 u123 123),(R Z6995 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z4066,(R Z7823 u108 108),Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z784 u12 12),Z4995,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1823,Z5519,Z1823,Z1823⟩,⟨(R (R Z2766 u118 118) u125 125),Z7055,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4276 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1044 u22 22),(R Z5115 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2012 71),(R Z5683 u53 53),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3317,Z7273,Z3317,Z3317⟩⟩,⟨⟨Z387,Z4432,Z387,Z387⟩,⟨Z1235,(R Z5245 u22 22),Z1235,Z1235⟩,⟨Z2310,Z6762,Z2310,Z2310⟩,⟨Z3517,Z7418,Z3517,Z3517⟩⟩,⟨⟨Z629,(R Z4716 u53 53),Z629,Z629⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R (R Z5369 u38 38) u53 53) u90 90),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2495,Z6889,Z2495,Z2495⟩,⟨Z3757,(R Z7627 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4148 u38 38) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z5032 u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1851,Z5549,Z1851,Z1851⟩,⟨(R Z2874 u120 120),(R Z7085 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4320,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1075,(R (R (R Z5144 u38 38) u53 53) u84 84),Z1075,Z1075⟩,⟨Z2061,(R Z5730 u38 38),Z2061,Z2061⟩,⟨Z3359,(R Z7297 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z447,Z4487,Z447,Z447⟩,⟨Z1341,(R Z5275 u22 22),Z1341,Z1341⟩,⟨(R Z2346 u125 125),Z6791,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3575,Z7478,Z3575,Z3575⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4924 u22 22),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u95 Z1641 95),(R (R Z5413 u53 53) u90 90),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3835,(R (R Z7693 u28 28) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4206 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u114 Z909 114),(R (R Z5068 u22 22) u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1909,(R Z5598 u38 38),Z1909,Z1909⟩,⟨(R u121 Z2961 121),(R Z7135 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4351,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R (R Z5195 u22 22) u90 90),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5784 u53 53),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,Z7336,Z3422,Z3422⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4548 u38 38),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u76 Z1430 76),(R Z5320 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6825 u108 108),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3642,Z7547,Z3642,Z3642⟩⟩,⟨⟨Z695,(R Z4947 u90 90),Z695,Z695⟩,⟨(R u65 Z1698 65),Z5444,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2638,Z6953,Z2638,Z2638⟩,⟨(R Z4049 u84 84),(R Z7753 u28 28),(R Z4049 u84 84),(R Z4049 u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4247 u22 22),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z967 u84 84),(R Z5090 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1965,(R Z5634 u53 53),Z1965,Z1965⟩,⟨(R (R Z3123 u108 108) u122 122),Z7196,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4383,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5217 u22 22),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u107 Z2226 107),Z6724,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3469,(R Z7384 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z583 76),(R Z4634 u53 53),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1530 126),(R Z5344 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6866,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3708,(R Z7592 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z736 71),Z4969,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 (R u98 Z1757 98) 114),Z5471,(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u56 Z2673 56),Z7017,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z4074,Z7830,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4127 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z795 76),(R Z5002 u38 38),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1827,Z5525,Z1827,Z1827⟩,⟨(R Z2771 u125 125),Z7062,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z285,(R Z4288 u90 90),Z285,Z285⟩,⟨Z1051,(R Z5122 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2019 71),Z5691,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,Z7280,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z415 65),Z4451,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5251 u22 22),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6767,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,Z7437,Z3524,Z3524⟩⟩,⟨⟨Z644,(R Z4907 u84 84),Z644,Z644⟩,⟨(R u95 Z1600 95),(R Z5377 u90 90),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2503 u108 108),Z6895,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3763,Z7641,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4163 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1860 98),Z5567,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u56 Z2888 56),(R Z7097 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4326 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1107,(R Z5152 u84 84),Z1107,Z1107⟩,⟨(R Z2077 u120 120),(R (R Z5743 u38 38) u53 53),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3376,Z7305,Z3376,Z3376⟩⟩,⟨⟨Z460,Z4506,Z460,Z460⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5290 u22 22),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2382 126),Z6801,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3593,Z7495,Z3593,Z3593⟩⟩,⟨⟨Z679,(R Z4930 u22 22),Z679,Z679⟩,⟨Z1646,Z5421,Z1646,Z1646⟩,⟨(R u114 (R u98 Z2589 98) 114),Z6927,(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,⟨Z3859,(R Z7714 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4212 u22 22) u38 38),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R (R Z5074 u84 84) u90 90),Z924,Z924⟩,⟨Z1920,(R (R Z5604 u38 38) u53 53),Z1920,Z1920⟩,⟨(R u57 Z3020 57),Z7158,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4356 u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5200 u22 22) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5828 u53 53),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,Z7340,Z3428,Z3428⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4562,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1464,(R Z5327 u90 90),Z1464,Z1464⟩,⟨(R u107 Z2428 107),Z6833,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3649,(R Z7561 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z701,Z4953,Z701,Z701⟩,⟨(R u65 Z1704 65),(R Z5450 u53 53),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,Z6966,Z2646,Z2646⟩,⟨(R Z4055 u22 22),(R Z7757 u28 28),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4256 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z973,(R Z5095 u84 84),Z973,Z973⟩,⟨(R u7 Z1981 7),(R Z5648 u53 53),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7221,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4396,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),(R (R Z5224 u22 22) u38 38),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6733,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3475,(R Z7393 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z593 76),Z4643,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1542 126),(R Z5350 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,Z6872,Z2463,Z2463⟩,⟨Z3725,(R Z7596 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4975 u53 53),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1768,Z5486,Z1768,Z1768⟩,⟨(R u56 Z2684 56),Z7022,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z4084,(R Z7837 u108 108),Z4084,Z4084⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35627 ok35627)
