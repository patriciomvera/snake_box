import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s40623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 7969885249331675054128) (lf 57349)) (node (lf 10805829783) (lf 126456319918104) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 136353670561876) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 7674701295563557027852) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 109960357789828) (lf 9060220952) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288653833) (lf 1053928081825726492) (lf 3288653833) (lf 3288653833)) (node (lf 972888033719779464) (lf 792710508083281932) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 893035) (lf 6493974572352735019030) (lf 893035) (lf 893035))) (node (node (lf 5435957257) (lf 126456052146230) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 125355868995628) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 6125039683181291503624) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315055288) (lf 828759098794573850) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 18143619751945) (lf 123151745466379) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 125357748863034) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 7305577262904345001996) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375389) (lf 7231979450987862016036) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204357) (lf 3277151) (lf 972886383511928902) (lf 1204357)) (node (lf 53330676293657) (lf 15436677144) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459212463857246212) (lf 1026937276963913804) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15772475619) (lf 7010438369321756573716) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000833945388945089052676) (lf 16644136984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 8634031075386093895708) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 101166881873968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909391) (lf 7969741119849947774998) (lf 909391) (lf 909391))) (node (node (lf 1543675923) (lf 136351925231674) (lf 1543675923) (lf 1543675923)) (node (lf 401455) (lf 1035930181090885686) (lf 401455) (lf 401455)) (node (lf 941365585509941392) (lf 8781388844198808289288) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 210014640521278) (lf 7969732118148251156512) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10537361555) (lf 136354475016203) (lf 10537361555) (lf 10537361555)) (node (lf 11584834534455804051482) (lf 1117015865373229114) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122059885199514) (lf 6051225687487578062860) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 7969930293024530235454) (lf 1409359877)) (node (lf 2886000675) (lf 1053965465221333016) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1053958868151484500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 7010501419716539875348) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 1053928081825431563) (lf 253969) (lf 253969)) (node (lf 59926403964965) (lf 900819992575393836) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315529777) (lf 7674701301061115166742) (lf 7315529777) (lf 7315529777))) (node (node (lf 46731190542357) (lf 16643522571) (lf 46731190542357) (lf 46731190542357)) (node (lf 1532083) (lf 918834385313693750) (lf 1532083) (lf 1532083)) (node (lf 102762974708232082422267924) (lf 7969786148149640167432) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260681) (lf 8781442900588476366880) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521677) (lf 837755296490422296) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362575917) (lf 126457528025152) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 7453205258689818394636) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 7969930279830390702118) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 819740898383806492) (lf 15369347237) (lf 15369347237)) (node (lf 1035937878814244998) (lf 128658162139222) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355929156955920744490) (lf 7969849205141493235732) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1433739) (lf 126455380279307) (lf 1433739) (lf 1433739)) (node (lf 130304007577741) (lf 1008900880973955116) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 5903633718300100444168) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 828750302701420570) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 112155958018059) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12349374612) (lf 8634085132875273601078) (lf 12349374612) (lf 12349374612)) (node (lf 52232775720983) (lf 8191246156226359771144) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 8781623044573571514400) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084564) (lf 136350984929304) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911309471) (lf 136354475016256) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332555735073) (lf 7453250294686092181516) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211591) (lf 855785096081817648) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3539285) (lf 8191327243009885143088) (lf 548869)) (node (lf 12819095707) (lf 116553870213144) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 128656283091030) (lf 14161584323) (lf 14161584323)) (node (lf 141302345375905) (lf 7674755338759085572108) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 106507) (lf 13422911512) (lf 106507) (lf 106507)) (node (lf 401445) (lf 109961632464924) (lf 401445) (lf 401445)) (node (lf 58829174317131) (lf 936831193717538838) (lf 58829174317131) (lf 58829174317131)) (node (lf 892973) (lf 7969714098252183502870) (lf 892973) (lf 892973))) (node (node (lf 9731940489) (lf 102258876825611) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 8634085127377715462188) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 7010483398720960593928) (lf 16040845519) (lf 16040845519)) (node (lf 892989) (lf 7674701303260138422298) (lf 892989) (lf 892989))) (node (node (lf 10330573015638421454868) (lf 15436177494) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7010591510958326464662) (lf 1117004870256787514) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007636) (lf 8191020978444014092300) (lf 136354476007636) (lf 136354476007636)) (node (lf 3490077) (lf 8781505953182282924068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3408225) (lf 972891881070067792) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 112155958018072) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311491) (lf 126457528107084) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 6272586620770541846548) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479126669) (lf 837755296490422283) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361715875) (lf 126454306881564) (lf 129204361715875) (lf 129204361715875)) (node (lf 42336231399437) (lf 1071961172771455038) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877774) (lf 828759098526138390) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 82814444134824463330082835) (lf 112155286831115) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362477613) (lf 954863182198341686) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 7010510420318724866056) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7674593220167616217120) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 128658162139147) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 112163608428608) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 828747003226963980) (lf 6510321693) (lf 6510321693)) (node (lf 3375405) (lf 972878685722574886) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 8781623061066245931070) (lf 2483134469)) (node (lf 15235063971) (lf 16644866072) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 8634085149367948017748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 7674593213570546450452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 837764092583575563) (lf 385035) (lf 385035)) (node (lf 90673421238059478307651620) (lf 8264961094718503436332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 7453115184498247565320) (lf 130306155323589) (lf 130306155323589)) (node (lf 958563) (lf 7453367393773962166294) (lf 958563) (lf 958563))) (node (node (lf 10537312403) (lf 116561655005195) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 1117004869988352054) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 891813890416492552) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 972878685319921696) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663780156267462668) (lf 954848888546885656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738356244535) (lf 125358553333824) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338127) (lf 8781370831999322030092) (lf 6510338127) (lf 6510338127)) (node (lf 3408193) (lf 7010555475006696325162) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1026920781068025884) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 126459139850336) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307900334283) (lf 7453376399873705295892) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1695879) (lf 837769590141796363) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907596) (lf 125357748748332) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 828744803935240200) (lf 7449747535) (lf 7449747535)) (node (lf 974935) (lf 828753601236353050) (lf 974935) (lf 974935))) (node (node (lf 100615985488019) (lf 126457528541260) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578646) (lf 1053968768856571958) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 8781587002582412951560) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211543) (lf 7674593222366639472676) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 954863182198259736) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 128658296356928) (lf 105015844126878) (lf 105015844126878)) (node (lf 12986944728738600452128) (lf 7305703363693911605260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162443) (lf 936849889374634032) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 936853188446388286) (lf 286731)) (node (lf 14966841503) (lf 15435563032) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 136354475868256) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005126304) (lf 8191291194421656813580) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1155211) (lf 9060401176) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 7822338307344378200092) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 1071941381562155034) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 6493992586751244533782) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715081) (lf 102260353220619) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 1117021361991925804) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 6125057697579801018376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105565) (lf 7674755346455666966554) (lf 2105565) (lf 2105565))) (node (node (lf 85231410240267290920763402) (lf 125359358738443) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 1035944475010695226) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005387) (lf 6051207673089068548108) (lf 14967005387) (lf 14967005387)) (node (lf 3244321) (lf 8191120071929467584550) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3539297) (lf 1071975470918910040) (lf 1335435)) (node (lf 1008894837821505680) (lf 126458064961560) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112713432342661) (lf 8634085144969901506636) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307497435301) (lf 6272613642368306118676) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835717) (lf 918820090991050763) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 8634085118581622439964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 999910175803162698) (lf 59928820162573) (lf 59928820162573)) (node (lf 1076488969238724782) (lf 7969786155846221561878) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161191059) (lf 5771886603) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 126456051531830) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 8781397851398063046664) (lf 14295916739) (lf 14295916739)) (node (lf 3326211) (lf 8191120068630932701216) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 128658296356875) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454634) (lf 15302459456) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843421) (lf 7674539165976971395084) (lf 1843421) (lf 1843421)) (node (lf 3506477) (lf 7453340380972290916390) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 8781560015069509140550) (lf 4630814725)) (node (lf 12013887651) (lf 6715389547731715719196) (lf 12013887651) (lf 12013887651)) (node (lf 1468216364241534982) (lf 136354744402004) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1108012517094375590) (lf 7305703368091958116372) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647215) (lf 918828887084204043) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 7822257251347178405932) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 5903624711100845686792) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 7674755344256643710998) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 15302459527) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416606373) (lf 1035944474742259766) (lf 12416606373) (lf 12416606373)) (node (lf 121510330671253) (lf 7453340364479616499720) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 7674728328156437577760) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 126454306406424) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592311) (lf 123151745466432) (lf 4362592311) (lf 4362592311)) (node (lf 15101321423) (lf 6494001588452941152268) (lf 15101321423) (lf 15101321423)) (node (lf 3522881) (lf 7305766430581369323562) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 85763786211339) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 1026922980091314204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 136354878718048) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 8191291198819703324692) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7600842271574581133446) (lf 100064886784054) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 7822338316140471222316) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 8191029983444245594120) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 6494019610548032061466) (lf 16712130743) (lf 16712130743))) (node (node (lf 100066162565254) (lf 136353133191244) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015777091751) (lf 918836583665762362) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603545) (lf 5903624713299868942348) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 7010528450110397169700) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 126456051449880) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047702576) (lf 1008918480139583564) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025179345) (lf 8781442889593360089100) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375437) (lf 7231979457584931782704) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 891820490707484740) (lf 548899)) (node (lf 53328528777241) (lf 116561655005208) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 128658297127018) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 6051207677487115059220) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 15436144664) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1117004868243521564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 999887086058979360) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 6494001593950499291158) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14027071633) (lf 126456319918091) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 7822257256844736544822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 7010501413119470108680) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986733119) (lf 8781650062872800903194) (lf 7986733119) (lf 7986733119))) (node (node (lf 87421711769747) (lf 126458870718560) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 126456320147514) (lf 1531963) (lf 1531963)) (node (lf 122060556353738) (lf 7231799293808627335180) (lf 122060556353738) (lf 122060556353738)) (node (lf 3227943) (lf 7969786164642314584102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3506539) (lf 7674737351848366751806) (lf 1597603)) (node (lf 123156108116112) (lf 15435743256) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377247941) (lf 136354878554188) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062975421309026468) (lf 7305631310497920057364) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7527046280383705464964) (lf 1008892084880637963) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 136354878160924) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 5460866824533992112136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909361) (lf 936849887629803542) (lf 909361) (lf 909361))) (node (node (lf 12013756563) (lf 15435563019) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 126457260458038) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 7453250292487068925960) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 7305703374689027883040) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 136355146186763) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 954875276826345536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 6493974566855176880140) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 8781505954281794551846) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 8781650092559614853200) (lf 13221568645)) (node (lf 11611185315) (lf 774704903586414620) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 125359358738518) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 855785094202769428) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 94567328825388) (lf 1302673) (lf 1302673)) (node (lf 130303739125925) (lf 1116994973712465964) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 828743704423596040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 8191327228716233981974) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 15436677131) (lf 1237015) (lf 1237015)) (node (lf 12349489316) (lf 125356540084278) (lf 12349489316) (lf 12349489316)) (node (lf 990909030104334484) (lf 8781505937789120135176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326223) (lf 7969930276531855818784) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682645) (lf 94562295316504) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341791) (lf 16643702848) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051105) (lf 6494019602851450667020) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227973) (lf 8191210146121038413866) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9739988966106397196292) (lf 100064618266648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 85767678853148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013001) (lf 136355147202666) (lf 119311039013001) (lf 119311039013001)) (node (lf 1071986469458493610) (lf 6272586621870053474326) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473613) (lf 100061329932299) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 7305604282303086018568) (lf 14027448519) (lf 14027448519)) (node (lf 136905775325369) (lf 7674611231267590848538) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48929945346069) (lf 126458064961547) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669479) (lf 125356808339514) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549287205854937112) (lf 6493920523659648335884) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3195163) (lf 7674638258362913259556) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 918836583665713176) (lf 4228112407) (lf 4228112407)) (node (lf 1441187618913386528) (lf 116561655021652) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025113761) (lf 999900281742016524) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211601) (lf 7969849220534656024624) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 8191246178216592326704) (lf 90117)) (node (lf 12819112095) (lf 1053944574500093976) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 123158724870230) (lf 6644359235) (lf 6644359235)) (node (lf 141302345441489) (lf 8781505939988143390732) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 109960827576454) (lf 4295163915) (lf 109960827576454) (lf 109960827576454)) (node (lf 401447) (lf 136349911351324) (lf 401447) (lf 401447)) (node (lf 972891882211819656) (lf 936825696159399948) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315742797) (lf 828750302432985110) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288604689) (lf 1053942375476805643) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 126455380623404) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 6272613635771236352008) (lf 16040714443) (lf 16040714443)) (node (lf 136905708208312) (lf 7674638252865355120666) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 48930482233365) (lf 15301525515) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642742935) (lf 136352865140794) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 7453151215494289850380) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391773) (lf 7305766427282834440228) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335429) (lf 3318163) (lf 1071965575314260038) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 128656283090968) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111478853827) (lf 1035944476218654796) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 7674521155976508391444) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 774704900767711243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 1117009266290098204) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 855780694075883568) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 8191102048734865047574) (lf 909359) (lf 909359))) (node (node (lf 1812111379) (lf 13422878784) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 1116994974383554614) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322190992) (lf 6272640657369000624136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018081) (lf 6494001599448057430048) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550643867) (lf 136354475368544) (lf 12550643867) (lf 12550643867)) (node (lf 11584834534455803985946) (lf 136354744188986) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1810525) (lf 6125012663782550487052) (lf 1810525) (lf 1810525)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 8191291221909447508030) (lf 2483101701)) (node (lf 11208532131) (lf 136354475016216) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 136353669627988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941383) (lf 6494001592850987663380) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 136349911056395) (lf 385041) (lf 385041)) (node (lf 33538124898317) (lf 7527091331768779194412) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 828739306377019400) (lf 121509793849485) (lf 121509793849485)) (node (lf 663601) (lf 7969849206241004863510) (lf 663601) (lf 663601))) (node (node (lf 10182728842672787832836) (lf 16644137024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466531) (lf 8265060179407863906358) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 8191147077034557440008) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326217) (lf 855785095008075808) (lf 3326217) (lf 3326217))) (node (node (lf 85835946946058649289785356) (lf 85766202163224) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575901) (lf 136353132675136) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 7674566187574735667212) (lf 14832738461) (lf 14832738461)) (node (lf 3309887) (lf 8191291208715307974694) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 7527091322972686172188) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 16644866134) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407546245347) (lf 8781505944386189901844) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695883) (lf 1053936877918584843) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 125355868815404) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 6051207670890045292552) (lf 5436465227) (lf 5436465227)) (node (lf 135255098540210) (lf 7010483408616565243930) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84023517546404981246148614) (lf 1008918473160097803) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 1117015865104793654) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 7674755336560062316552) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277077) (lf 6494001601647080685604) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084556) (lf 837769590141796376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 860289795624386718) (lf 15436906560) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287299617) (lf 8191120057635816423436) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 882806693846089776) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 8781623053369664536624) (lf 155655)) (node (lf 14966579355) (lf 5771886616) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 16644636758) (lf 15235326147) (lf 15235326147)) (node (lf 9445746397716005191888) (lf 7969903243938975268876) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 221195) (lf 112159246352408) (lf 221195) (lf 221195)) (node (lf 303113) (lf 125357748617244) (lf 303113) (lf 303113)) (node (lf 12175202411205714526218) (lf 765696606900404250) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315497005) (lf 8191075027137100775446) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 102263910039610) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 1117015864433705004) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 7674566185375712411656) (lf 1712209) (lf 1712209)) (node (lf 761917) (lf 8781505947684724785178) (lf 761917) (lf 761917))) (node (node (lf 10330573011789929414664) (lf 128649974693899) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 954865381355978810) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204616) (lf 8781316788803793485836) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522845) (lf 7969930278730879074340) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3440993) (lf 999913478834339920) (lf 1335431)) (node (lf 123705863954589) (lf 125358016397336) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182403) (lf 136353132757068) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 828747003763834900) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552868493) (lf 837755301926486044) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 136349911531548) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458688525) (lf 936857581996605510) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407344877742) (lf 7010555464011580047382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 116557292929088) (lf 10134659219) (lf 10134659219)) (node (lf 532529) (lf 100061330014262) (lf 532529) (lf 532529)) (node (lf 5839167571) (lf 7674593206973476683784) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 7969741125347505913888) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 16644866183) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 116561655005248) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 7010456379322219577356) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 999900283486847014) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 7674737355146901635140) (lf 4630618117)) (node (lf 11476983971) (lf 128658296356888) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 1117015867118059604) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846534) (lf 7969741118750436147220) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385031) (lf 94562295316491) (lf 385031) (lf 385031)) (node (lf 90673421238059478307651596) (lf 1026920782141767724) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 7674476113383164837896) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 7674728322658879438870) (lf 958515) (lf 958515))) (node (node (lf 117108525670547) (lf 13422878806) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 954863182332723254) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 972878683709308936) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260685) (lf 7674701306558673305632) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736230924) (lf 85767678558232) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738356244527) (lf 126458064961600) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376054863) (lf 7010501415318493364236) (lf 6376054863) (lf 6376054863)) (node (lf 3440961) (lf 7305703380186586021930) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 1116992773615435804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 1053967672163516512) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900137643) (lf 7674737328758622568468) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433759) (lf 837769595577647158) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 126457260376108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 7010438362724686807048) (lf 5302214727) (lf 5302214727)) (node (lf 974903) (lf 7010510430214329516058) (lf 974903) (lf 974903))) (node (node (lf 819742003734659206) (lf 1053954470104891403) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091763) (lf 136354878373942) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038389123694614) (lf 8191327221019652587528) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227927) (lf 7969741127546529169444) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 100061329932312) (lf 2214846491) (lf 2214846491)) (node (lf 105015575691422) (lf 16644882496) (lf 105015575691422) (lf 105015575691422)) (node (lf 12986944727638820388896) (lf 7453277316283856453644) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195211) (lf 972878686393663536) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3211609) (lf 972881985465417790) (lf 548875)) (node (lf 1318945) (lf 128649974513688) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 15436906696) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397715736690848) (lf 8781587004781436207116) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1269899) (lf 123154362794008) (lf 1269899) (lf 1269899)) (node (lf 58827831894059) (lf 8265060165114212745244) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893214411) (lf 792721503199559712) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 7010501420816051503126) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456905) (lf 102263910219834) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 837769590544482358) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 6272631650169745866760) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941725) (lf 8781559990880253329434) (lf 1941725) (lf 1941725))) (node (node (lf 10404098780955983101962) (lf 125359359090784) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653868811560468630) (lf 8634031091878768312378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967005339) (lf 6272568601973985820684) (lf 14967005339) (lf 14967005339)) (node (lf 3277089) (lf 828759099599880230) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3359083) (lf 1071978769453793374) (lf 1597579)) (node (lf 123156108132508) (lf 136353669611544) (lf 123156108132508) (lf 123156108132508)) (node (lf 125908377215173) (lf 1117015866581188684) (lf 125908377215173) (lf 125908377215173)) (node (lf 129757741859012) (lf 6493974571253223391252) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 112711552966797) (lf 954848888546885643) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 1117015863359963164) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 100344827939109294114947140) (lf 999913474338046032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 8191147084731138834454) (lf 909421) (lf 909421))) (node (node (lf 10403111059) (lf 123151745286155) (lf 10403111059) (lf 10403111059)) (node (lf 11879694480) (lf 136351656181814) (lf 11879694480) (lf 11879694480)) (node (lf 14295916691) (lf 6494019600652427411464) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 828759099197227040) (lf 3350935) (lf 3350935))) (node (node (lf 33537319477275) (lf 128658296627306) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466155454618) (lf 15436677184) (lf 104466155454618) (lf 104466155454618)) (node (lf 1810645) (lf 8191048000041778364428) (lf 1810645) (lf 1810645)) (node (lf 3522861) (lf 7674701309857208188966) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 8191291226307494019142) (lf 9463472261)) (node (lf 15235113123) (lf 6862963500321660567580) (lf 15235113123) (lf 15235113123)) (node (lf 1468220762288046086) (lf 1053968770869837908) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1108016365720617126) (lf 7674638249566820237332) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 837764094462738476) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 6051198663690790535176) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 7969930271034297679894) (lf 679987) (lf 679987))) (node (node (lf 14295474325) (lf 15302459403) (lf 14295474325) (lf 14295474325)) (node (lf 12416606357) (lf 8634031089679745056822) (lf 12416606357) (lf 12416606357)) (node (lf 990910679573217476) (lf 7674701293364533772296) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3244303) (lf 7453376406470775062560) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230805) (lf 1053928081825431576) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592303) (lf 15301525568) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 828753600296828940) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 7453340383171314171946) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 85771235328024) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 1116994972638724124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 1117021365481586784) (lf 119311039013061) (lf 119311039013061)) (node (lf 129207851638955) (lf 8781587009179482718228) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 109963377696822) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8265060173910305767468) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8781325793804024987656) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 828755800259641370) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 116557292945492) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 954865381221597242) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 6051198665889813790732) (lf 53332287348761) (lf 53332287348761)) (node (lf 3424537) (lf 7674611236765148987428) (lf 3424537) (lf 3424537))) (node (node (lf 2080595991) (lf 136351656099864) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047702560) (lf 125358017413196) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 141302345490649) (lf 855785093665898508) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457357) (lf 7305766433879904206896) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 936856486981271620) (lf 77978150488493595035746308)) (node (lf 35736342732817) (lf 13422477336) (lf 35736342732817) (lf 35736342732817)) (node (lf 11953868503918561476612) (lf 16644882632) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772459235) (lf 6124994653782087483412) (lf 15772459235) (lf 15772459235))) (node (node (lf 42333143932933) (lf 15435235339) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884532267569981440010) (lf 8265096193911231774748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198019) (lf 792723702222815268) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 828753600967917590) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 126456320581690) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 837769592020877366) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 7674584199774221926408) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449862207) (lf 6125057710773940551712) (lf 7449862207) (lf 7449862207))) (node (node (lf 102815008792731) (lf 1053965465221333003) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576115739) (lf 1026943872825819194) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060556353690) (lf 7453160222693544607756) (lf 122060556353690) (lf 122060556353690)) (node (lf 3260711) (lf 8191147093527231856678) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7969885257028256448574) (lf 7158066364012550996100)) (node (lf 1335331) (lf 16643702808) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1117021364139409484) (lf 117111747289221) (lf 117111747289221)) (node (lf 129757741613220) (lf 7453205263087864905748) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 7527046286980976582794) (lf 1008892087766876188) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 1117021360918183964) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 6051162634893771505672) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449747505) (lf 972878684648833046) (lf 7449747505) (lf 7449747505))) (node (node (lf 14161240211) (lf 15436177472) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 1053952276182155318) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 828759097586614280) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 7674638256163890004000) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477269) (lf 136355146457194) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362575931) (lf 112155958018112) (lf 4362575931) (lf 4362575931)) (node (lf 15101305037) (lf 828750301761896460) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 7674728331454972461094) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 8264916049926136627228) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 126458870366294) (lf 127007486189767) (lf 127007486189767)) (node (lf 13355938164705535475786) (lf 936849887495585812) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 130303739125901) (lf 109962706026540) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 7010429355525432049672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 6125039693076896153626) (lf 2023603) (lf 2023603))) (node (node (lf 47830836387863) (lf 128656283090955) (lf 47830836387863) (lf 47830836387863)) (node (lf 12349489300) (lf 126456051712054) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573102740) (lf 7453367386077380771848) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3424531) (lf 8191291205416773091360) (lf 3424531) (lf 3424531))) (node (node (lf 121506840682637) (lf 109962705862680) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228309039) (lf 125359358738496) (lf 4228309039) (lf 4228309039)) (node (lf 53332690018385) (lf 828755799320117260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260741) (lf 8781505956480817807402) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79174032212100) (lf 100059182202891) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288653861) (lf 1008892084880932892) (lf 3288653861) (lf 3288653861)) (node (lf 972891882211819716) (lf 792708309060026376) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1062978719843958954) (lf 7010456384819777716246) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 1026937274816430124) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 7674539163777948139528) (lf 14966989007) (lf 14966989007)) (node (lf 141303956054201) (lf 7969759136447480545306) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143619768329) (lf 136353669611531) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669463) (lf 126456319967290) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054346977304) (lf 828743704692031500) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3244315) (lf 7969786163542802956324) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 954865381221548056) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1008922878186094676) (lf 1597507) (lf 1597507)) (node (lf 141302345490593) (lf 1071957875780075532) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244369) (lf 8781505959779352690736) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 7969930285327948841008) (lf 155653)) (node (lf 14966595743) (lf 136351924568088) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 15302459478) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 7453376395475658784780) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 109960827576452) (lf 13422878744) (lf 109960827576452) (lf 109960827576452)) (node (lf 319497) (lf 918844285615964188) (lf 319497) (lf 319497)) (node (lf 972891882211803272) (lf 999876090942701580) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315742765) (lf 7010483406417541988374) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436088337) (lf 136351656099851) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 136350985273388) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 6493974564656153624584) (lf 14966972615) (lf 14966972615)) (node (lf 140754200232120) (lf 8191147086930162090010) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 48929945329673) (lf 15436144726) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322647) (lf 7822338323837052616762) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930377) (lf 7674512144379207122956) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440925) (lf 7674701308757696561188) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597573) (lf 3342687) (lf 936859785516154954) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 16644636696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571876035) (lf 8634031101774372962380) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 7969669061156398088212) (lf 15504007331) (lf 15504007331))) (node (node (lf 112709673787525) (lf 819740897712504843) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167038635) (lf 1008892084881113116) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 999895882152001584) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 6494019608349008805910) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 13422297099) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 109963377115190) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 6494001586253917896712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249009888) (lf 828753601639006240) (lf 17249009888) (lf 17249009888))) (node (node (lf 10671579283) (lf 15436906507) (lf 10671579283) (lf 10671579283)) (node (lf 11584825526706189451290) (lf 136354878406714) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321749) (lf 6272586616372495335436) (lf 6510321749) (lf 6510321749)) (node (lf 3260715) (lf 909828290939273254) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 8781587032269226901566) (lf 4630585349)) (node (lf 11476967587) (lf 15436906520) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1026943874570649684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 828753600833699860) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 136349911965724) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 7822239236948668891180) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 7010393326728413020168) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260282928) (lf 8191210135125922136086) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 83418980732527781374738436) (lf 112163608428555) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 1026932877440942134) (lf 1466515) (lf 1466515)) (node (lf 119311307530437) (lf 8781442887394336833544) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 891813892027105312) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 109961631989784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 116554004594752) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 7969714092754625363980) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8191327237512327004198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 7822239228152575868956) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 128658296356950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245323) (lf 7453367392674450538516) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1302663) (lf 136350984929291) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 136350985093164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 6124994647185017716744) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 7674566195271317061658) (lf 958549) (lf 958549))) (node (node (lf 84023517546408279848181766) (lf 125358016397323) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 126459139506230) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 7969930263337716285448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326229) (lf 828753601907441700) (lf 3326229) (lf 3326229))) (node (node (lf 990878240020267148) (lf 100059853537304) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015844192430) (lf 128658162139200) (lf 105015844192430) (lf 105015844192430)) (node (lf 12986944728738600517712) (lf 828759097855049740) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260743) (lf 891813893100847152) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3408215) (lf 882809992917844030) (lf 548871)) (node (lf 12819095703) (lf 123151745286168) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 125359359590496) (lf 13624729795) (lf 13624729795)) (node (lf 8302034753247350751392) (lf 8191264172823892541452) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 352267) (lf 112155286503435) (lf 352267) (lf 352267)) (node (lf 401417) (lf 126457260245020) (lf 401417) (lf 401417)) (node (lf 99740291179273090748661770) (lf 909811794976522266) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726117) (lf 6125057705276382412822) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456909) (lf 918836583665713163) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 136354744074284) (lf 11745452199) (lf 11745452199)) (node (lf 6510223439) (lf 7969714090555602108424) (lf 6510223439) (lf 6510223439)) (node (lf 1711431637323710524) (lf 7674737332057157451802) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10330573015638421438472) (lf 16643702795) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653869361651925142) (lf 8265096210403906191418) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967087259) (lf 5682272791614206427148) (lf 14967087259) (lf 14967087259)) (node (lf 3178785) (lf 828755801064947750) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3490145) (lf 1071971072872398928) (lf 1597575)) (node (lf 123705863938193) (lf 136353132675096) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747322053) (lf 1026943874033778764) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497681061) (lf 7010456383720266088468) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 95118293049477) (lf 85766202163211) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 1026943870812553244) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 999907976779907142) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344681134) (lf 7305703369191469744150) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10403094675) (lf 116553870213131) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 1008906378532094006) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151123) (lf 7969741112153366380552) (lf 5839151123) (lf 5839151123)) (node (lf 3260675) (lf 8191102054232423186464) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 16644866059) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 13422477376) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 7305604284502109274124) (lf 6241820701) (lf 6241820701)) (node (lf 3440941) (lf 1071957877524906022) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 7674755370644922777670) (lf 2483200005)) (node (lf 12013854883) (lf 16644882456) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 126459139752020) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 7453250299084138692628) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385055) (lf 94567328645164) (lf 385055) (lf 385055)) (node (lf 90673421238057828838834188) (lf 1116992774689177644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 7969624018563054534664) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 7674737329858134196246) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 13422911574) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 8265096208204882935862) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 999900281473581064) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326221) (lf 7969849211738563002400) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 1008892084880637976) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244511) (lf 1053958868151468096) (lf 35738356244511) (lf 35738356244511)) (node (lf 6376054815) (lf 7453223273088327909388) (lf 6376054815) (lf 6376054815)) (node (lf 3473729) (lf 7453277332776530870314) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 85771235328007) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 837755296893321244) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013063) (lf 136354744500320) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407411962059) (lf 7674755343157132083220) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 100064618348598) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 1053952275511066668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 7674521149379438624776) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 7674593216869081333786) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871553228934) (lf 136353132675079) (lf 86871553228934) (lf 86871553228934)) (node (lf 101717107957927) (lf 1117021362663014454) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 5534689831825006821388) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 8191102056431446442020) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1008906378532012056) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 136355146186816) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025212121) (lf 7674638245168773726220) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244363) (lf 999900284157935664) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 999903583229689918) (lf 286739)) (node (lf 53328528793629) (lf 16643522584) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235375299) (lf 128658162909290) (lf 15235375299) (lf 15235375299)) (node (lf 9445746396616225063072) (lf 5682272796012252938260) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1400971) (lf 123151744958475) (lf 1400971) (lf 1400971)) (node (lf 58827831861283) (lf 1026932875696111644) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758980291) (lf 936836691275677728) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 7674584207470803320854) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940553) (lf 1008908580441292858) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 900822192269770806) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 6493992579054663139336) (lf 123709085573321) (lf 123709085573321)) (node (lf 17181802716) (lf 8191291202118238208026) (lf 17181802716) (lf 17181802716))) (node (node (lf 10404224882845128286218) (lf 126458870685792) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16711622839) (lf 1117009268303364154) (lf 16711622839) (lf 16711622839)) (node (lf 14966939803) (lf 6493929530858903093260) (lf 14966939803) (lf 14966939803)) (node (lf 3326241) (lf 7010555472807673069606) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335443) (lf 3391851) (lf 7674728344649111994430) (lf 1335443)) (node (lf 1008894837821505680) (lf 123151745466392) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111478853765) (lf 126459139686476) (lf 117111478853765) (lf 117111478853765)) (node (lf 129757741858980) (lf 828750302298767380) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 6346382602072256233604) (lf 85767678558219) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 126459139293212) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947084) (lf 1071971068376105040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976913) (lf 8781442895090918227990) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013723795) (lf 15301345291) (lf 12013723795) (lf 12013723795)) (node (lf 11879678096) (lf 109963377295414) (lf 11879678096) (lf 11879678096)) (node (lf 1728707) (lf 7010528434717234380808) (lf 1728707) (lf 1728707)) (node (lf 3449251) (lf 7010555469509138186272) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 16644882443) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 128656283091008) (lf 104466155389082) (lf 104466155389082)) (node (lf 1810637) (lf 8781343810401557757964) (lf 1810637) (lf 1810637)) (node (lf 3359031) (lf 7969849215037097885734) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 8191327260602071187536) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 900814493943431196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468220762757849094) (lf 136354878619732) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9076870067985174806694) (lf 7969786154746709934100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 954857688331354156) (lf 1187979) (lf 1187979)) (node (lf 130304007577771) (lf 8264979109117012951084) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 6124985639985762959368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13651122103079349665842) (lf 8191291199919214952470) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14295408773) (lf 15302459531) (lf 14295408773) (lf 14295408773)) (node (lf 12013838485) (lf 1117009268034928694) (lf 12013838485) (lf 12013838485)) (node (lf 990910679573217428) (lf 7969849198544423469064) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3260687) (lf 7674737335355692335136) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 136349911056408) (lf 121506572230797) (lf 121506572230797)) (node (lf 34638576148527) (lf 15435743296) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269275294) (lf 7010510422517748121612) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178821) (lf 7674701312056231444522) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 94560952975371) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 109961632284700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 16644882660) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458690250) (lf 5903651740395191353366) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1140957193) (lf 918834384642424843) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 8633995055385167888428) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 6272586614173472079880) (lf 7449862223) (lf 7449862223)) (node (lf 141303956299993) (lf 7010528444612839030810) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 18143619768341) (lf 1008922873824018516) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505339063) (lf 102260353269818) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332377) (lf 6124985642184786214924) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522841) (lf 828759099465662500) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 102258876825624) (lf 4228112411) (lf 4228112411)) (node (lf 11806208975238779502624) (lf 126457529040972) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025179297) (lf 909828289194442764) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490125) (lf 7453340386469849055280) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1071964475802632260) (lf 1106053)) (node (lf 53328528777233) (lf 123158724870168) (lf 53328528777233) (lf 53328528777233)) (node (lf 1459208065340948484) (lf 136355146956906) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15369789635) (lf 6493929535256949604372) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 16644104216) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 1026937273742688284) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772278987) (lf 792724801734443046) (lf 15772278987) (lf 15772278987)) (node (lf 909419) (lf 7010510428015306260502) (lf 909419) (lf 909419))) (node (node (lf 7674638256168252833928) (lf 1053944574500093963) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719405) (lf 8264979114614571089974) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229322191048) (lf 7969732104954111623176) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 210014640652382) (lf 6493992592248802672672) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671595675) (lf 136354475016199) (lf 10671595675) (lf 10671595675)) (node (lf 34638576050203) (lf 1035951072080560186) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556288154) (lf 7674521151578461880332) (lf 122060556288154) (lf 122060556288154)) (node (lf 3309863) (lf 8781442903887011250214) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3285391) (lf 8191246185913173721150) (lf 1089541)) (node (lf 2617548835) (lf 125359358738456) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 125358553350228) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 7674566191972782178324) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 125354794778635) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 6863008545114027376684) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 6124949611188743929864) (lf 130306155323595) (lf 130306155323595)) (node (lf 893009) (lf 999900282413105174) (lf 893009) (lf 893009))) (node (node (lf 7748434236364146507923) (lf 128649974513675) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 136352865108022) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 7010555456314998652936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3211529) (lf 7969786161343779700768) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521685) (lf 774704900767711256) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124077) (lf 1008918473160097856) (lf 4094124077) (lf 4094124077)) (node (lf 15101304989) (lf 7010483400919983849484) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 7674737338654227218470) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 1116987276057215004) (lf 15369281699) (lf 15369281699)) (node (lf 927851487757353094) (lf 136354475016278) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355938164705535475754) (lf 972878684514615316) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695889) (lf 1008900883859898412) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 954857684640202796) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 7674512142180183867400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 6272613645666841002010) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 16644636807) (lf 47832447000599) (lf 47832447000599)) (node (lf 101167016476820) (lf 1026943872557383734) (lf 101167016476820) (lf 101167016476820)) (node (lf 48934106587207) (lf 7674728314962298044424) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178773) (lf 8781587015776552484896) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 918828887084204056) (lf 121506572181645) (lf 121506572181645)) (node (lf 96111964126363120197550110) (lf 126458870366272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 7010528436916257636364) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 7453367404769078444074) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900799099506311300) (lf 102258473893899) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2617548809) (lf 125354795073564) (lf 2617548809) (lf 2617548809)) (node (lf 7969930299079227113608) (lf 999873891919446024) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1071985919098699946) (lf 7674539171474529533974) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731785) (lf 1008906378532012043) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 8634031084182186917932) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 8191047997842755108872) (lf 16040730831) (lf 16040730831)) (node (lf 140754200477912) (lf 8191120065332397817882) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48930482233367) (lf 136353670062164) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841255) (lf 136351924617274) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549291054346960920) (lf 7010429357724455305228) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3277083) (lf 8781442902787499622436) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 102260353220632) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 125358554284116) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 7231979437793722482700) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260753) (lf 7453376415266868084784) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 8191291214212866113584) (lf 286725)) (node (lf 10671579287) (lf 13422297112) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 15436677206) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441441) (lf 7674737324360576057356) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1138699) (lf 13421969419) (lf 1138699) (lf 1138699)) (node (lf 3288637449) (lf 954873082634993692) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 936830094205911060) (lf 1663051) (lf 1663051)) (node (lf 893005) (lf 7674566193072293806102) (lf 893005) (lf 893005))) (node (node (lf 5436219409) (lf 136351656796214) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 1026943871886295084) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 828750301493461000) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 909828290133966874) (lf 893021) (lf 893021))) (node (node (lf 48930482233353) (lf 15435743243) (lf 48930482233353) (lf 48930482233353)) (node (lf 135801968320663) (lf 8265060181606887161914) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671304) (lf 7969660049559096819724) (lf 123159866671304) (lf 123159866671304)) (node (lf 3473693) (lf 7969849213937586257956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1138823) (lf 3375457) (lf 1071967774337515594) (lf 1138823)) (node (lf 87046201075363972919820304) (lf 954875276826345496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289283) (lf 1117009269511323724) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 6125012668180596998164) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 819740903416971292) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082649251) (lf 125354795253788) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 936853183950094398) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 7453250300183650320406) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3422740499) (lf 112155286831111) (lf 3422740499) (lf 3422740499)) (node (lf 401453) (lf 918834384642506806) (lf 401453) (lf 401453)) (node (lf 1008921229187940496) (lf 828753600028393480) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162371) (lf 7010510433512864399392) (lf 3162371) (lf 3162371))) (node (node (lf 12550660251) (lf 15436906635) (lf 12550660251) (lf 12550660251)) (node (lf 11584834533905444192282) (lf 1117021362931449914) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321741) (lf 6493947545257412608012) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 936849888703545382) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 8191327250706466537534) (lf 1409392645)) (node (lf 12013838499) (lf 128658162139160) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1035951073825390676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 7010510426915794632724) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 819749693805658123) (lf 253963) (lf 253963)) (node (lf 33538124849165) (lf 819749695953223724) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 7231754255613330292744) (lf 121510062301381) (lf 121510062301381)) (node (lf 974965) (lf 8781505945485701529622) (lf 974965) (lf 974965))) (node (node (lf 10182981044251920580612) (lf 116561655005191) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 1035940076695683126) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 855785093397463048) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 936849888300892192) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736280076) (lf 918820090991050776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 1008922871206674496) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8191075021639542636556) (lf 6510338135) (lf 6510338135)) (node (lf 3375425) (lf 828759099868315690) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 8264961085922410414108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 16644882518) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245291) (lf 7674728321559367811092) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433735) (lf 136350985707564) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907620) (lf 109962706206764) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 6493929528659879837704) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 6272640667264605274138) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 126457528025099) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 136354744156214) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 8191291192222633558024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 7010510435711887654948) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489035404) (lf 109963377033240) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015844192414) (lf 16644866112) (lf 105015844192414) (lf 105015844192414)) (node (lf 12986944728738600517664) (lf 7010555458514021908492) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3342663) (lf 909828291610361904) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 891817192172601406) (lf 155659)) (node (lf 14966579351) (lf 15301345304) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 126458871218272) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005191840) (lf 8781559983183671934988) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 614411) (lf 116557292929048) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 136352864895004) (lf 1400875) (lf 1400875)) (node (lf 12175328513094859710474) (lf 936833392740794394) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15906726093) (lf 6272631657866327261206) (lf 15906726093) (lf 15906726093))) (node (node (lf 14026940557) (lf 918836587893719098) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 136354878292012) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 8191075019440519381000) (lf 6510223437) (lf 6510223437)) (node (lf 2105581) (lf 8191246166121964421146) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 16644137046) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1026937275755954234) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832722075) (lf 5903633720499123699724) (lf 14832722075) (lf 14832722075)) (node (lf 3211553) (lf 7010528451209908797478) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3514795) (lf 999917876880851032) (lf 1204363)) (node (lf 88521290514576) (lf 125358553333784) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840344261) (lf 1035951073288519756) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 7674539170375017906196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479093893) (lf 85771235622940) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 1035951070067294236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 936859781019861066) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407076245678) (lf 7674638250666331865110) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013707411) (lf 9060401216) (lf 12013707411) (lf 12013707411)) (node (lf 11879694508) (lf 125356539904054) (lf 11879694508) (lf 11879694508)) (node (lf 1745107) (lf 8191102041038283653128) (lf 1745107) (lf 1745107)) (node (lf 3318163) (lf 7453250305681208459296) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 16644866187) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 123158724870208) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 7453178237092054122508) (lf 6241755165) (lf 6241755165)) (node (lf 3457325) (lf 7305766428382346068006) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 7969903275824812474438) (lf 4630683653)) (node (lf 15235080355) (lf 136355146186776) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 1053967671358210132) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1071983720075411622) (lf 7010555462912068419604) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 109962705862667) (lf 647199) (lf 647199)) (node (lf 90673421238059478307602444) (lf 837764092986343468) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 5534689829625983565832) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 8191246163922941165590) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 123158725189728) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 1026937275487518774) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 7305766411889671651336) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 8191210140623480274976) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 125354794778648) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 136353669611584) (lf 4362592315) (lf 4362592315)) (node (lf 12913153249393488019486) (lf 7674584201973245181964) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506497) (lf 7231979454286396899370) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 16644136967) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 900822190524940316) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 1053968771675144288) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962027) (lf 7969930269934786052116) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 100059853537291) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 136352865026092) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 8191102050933888303130) (lf 16712130791) (lf 16712130791))) (node (node (lf 100065692762246) (lf 136353132675083) (lf 100065692762246) (lf 100065692762246)) (node (lf 101717107957911) (lf 109963645550650) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 5682263784414951669772) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 8781397866791225835556) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 125356539822104) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 954875284611039308) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 7969786150348663422988) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342667) (lf 1071957878195994672) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 1071961177267748926) (lf 548883)) (node (lf 35736342732825) (lf 112163608428568) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 16644866248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 5903633724897170210836) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 15301926936) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1035940074950852636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 972865488294707232) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 7969732112650693017622) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 125356808290315) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 7527109351664846848054) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 828752500516749320) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986864191) (lf 8781587012478017601562) (lf 7986864191) (lf 7986864191))) (node (node (lf 10404224882845061103626) (lf 126458870366219) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16644513974) (lf 125356808519738) (lf 16644513974) (lf 16644513974)) (node (lf 14161633435) (lf 828744804203675660) (lf 14161633435) (lf 14161633435)) (node (lf 3211559) (lf 7674638259462424887334) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3457387) (lf 8781532989073698357310) (lf 1597587)) (node (lf 123156108132496) (lf 15301525528) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907571875973) (lf 136354744336460) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909249589412) (lf 7010483405318030360596) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7526974222789667537028) (lf 85771235803164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 136354743943196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939107644646129676) (lf 1071978764957499486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909393) (lf 855785094336987158) (lf 909393) (lf 909393))) (node (node (lf 14161207443) (lf 15436144704) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 125357748830262) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 7305676339897124077576) (lf 1728659) (lf 1728659)) (node (lf 3482023) (lf 7231916398394055458848) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069837) (lf 16644882571) (lf 51129237069837) (lf 51129237069837)) (node (lf 102816283967642) (lf 16644636736) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810589) (lf 6272613637970259607564) (lf 1810589) (lf 1810589)) (node (lf 3408183) (lf 8191210143922015158310) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 8781623070961850581072) (lf 11074084997)) (node (lf 1351717) (lf 7822194192156302082076) (lf 1351717) (lf 1351717)) (node (lf 12027664488512300269574) (lf 1117021364676280404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 8781442893991406600212) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 94563771711499) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1035930180419797036) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 6493920521460625080328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 8781587010278994346006) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 15436677255) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416491669) (lf 1008906378532274230) (lf 12416491669) (lf 12416491669)) (node (lf 972894631594852500) (lf 8191210127429340741640) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293455) (lf 7674755349754201849888) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 819749693805658136) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 128649974693952) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 7453232280287582666764) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 7969849217236121141290) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 94567328481304) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 954848888547180572) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 136355147186282) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071986469458690218) (lf 6125012669280108625942) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731789) (lf 954863185621057590) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 1117004869317263404) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 7010456377123196321800) (lf 14027448523) (lf 14027448523)) (node (lf 141303956299961) (lf 7453250302382673575962) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 13745439023113) (lf 125358553333771) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 1008908577555349562) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565912) (lf 6272559594774731063308) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162395) (lf 7010555471708161441828) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 109963645501464) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 136353133690956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490641) (lf 936849886958714892) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178833) (lf 7674701315354766327856) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3244383) (lf 936857586492899398) (lf 1138821)) (node (lf 53330676293661) (lf 15302459416) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459212463387459588) (lf 8265096220299510841420) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15369789603) (lf 828744804740546580) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 16643194891) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 1035944472997429276) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772246211) (lf 101166210785318) (lf 15772246211) (lf 15772246211)) (node (lf 7449960495) (lf 7674593214670058078230) (lf 7449960495) (lf 7449960495))) (node (node (lf 1204243) (lf 136351924568075) (lf 1204243) (lf 1204243)) (node (lf 4362477615) (lf 1026922981836144694) (lf 4362477615) (lf 4362477615)) (node (lf 8265082710607389065360) (lf 8191093033839028895752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 210014640652350) (lf 7674584212968361459744) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 102814874558611) (lf 136354475335776) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834534455804051498) (lf 8634085135074296856634) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 120960373571738) (lf 7969669056758351577100) (lf 120960373571738) (lf 120960373571738)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3375473) (lf 8781560010671462629438) (lf 872488965)) (node (lf 2885984291) (lf 126458870366232) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 126458064978004) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 7969714097152671875092) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139275) (lf 126454306406411) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 819749694476828716) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 6272523563778688778248) (lf 114912724082829) (lf 114912724082829)) (node (lf 892977) (lf 7305766419586253045782) (lf 892977) (lf 892977))) (node (node (lf 1220629) (lf 16644104256) (lf 1220629) (lf 1220629)) (node (lf 1499315) (lf 7822338321638029361206) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632852) (lf 7674638242969750470664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227913) (lf 8191147090228696973344) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 819740897712504856) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094124061) (lf 125358016397376) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 7305631306099873546252) (lf 14832804045) (lf 14832804045)) (node (lf 3473723) (lf 8191246172719034187814) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 6863008536317934354460) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 15436906582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164705535279146) (lf 7674701299961603538964) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1302667) (lf 125355868651531) (lf 1302667) (lf 1302667)) (node (lf 130304007577765) (lf 94563771875372) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 7969660047360073564168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 6493974574551758274586) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 16644636683) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11946721428) (lf 1035951071812124726) (lf 11946721428) (lf 11946721428)) (node (lf 52232775721031) (lf 7674737322161552801800) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 8191327234213792120864) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 125355868651544) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 1053965465221333056) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689952801) (lf 7305676342096147333132) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 7969903260431649685546) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900799099506311300) (lf 102263909990424) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 319525) (lf 126454306701340) (lf 319525) (lf 319525)) (node (lf 936859236700815496) (lf 693631316280950796) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 6125039690877872898070) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 126456052113462) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 1117009267363840044) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 6051252706886319079432) (lf 13893198023) (lf 13893198023)) (node (lf 140754200477880) (lf 8781415875692177211418) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48929945346057) (lf 123154362794070) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841239) (lf 1008916280176803898) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622493385) (lf 7231790286609372577804) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326235) (lf 855785095276511268) (lf 3326235) (lf 3326235))) (node (node (lf 10805829787) (lf 125356808290328) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 126458065911892) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961569) (lf 7453340366678639755276) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342673) (lf 7674737344151785357360) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p40623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e03380d300ce1d4c424876b2382057a8ffc3ef044547f606e91fb81de0cca8fcc7df0e751f8e033808f0fc547de3bc87e0a3eb128c290475181a61fac3a851f3a32a08a28f8c401238547be08d91eaa3db1f843f5c84f0fd547ae04a830501e147a606e8236a27f034c89f8160a3cf04348f247e381a61d4c42487e323a54796039830701e1478e8b48228a3b307d404591d8a3b714248ed4835906a21548f0c8630e39477e28491a6a3bb0fbc53a51db862a1ab28ecc12506ca458a8ebc0dd0665475601f80a2a3a7138c033840108a147468aa809ea39f140c35651cd862e1ab28e5c3110d591d663ac80d2a393019c0bd8160a38f03648e2c0eb0659470e32c8490a3830d8c13851bf8e7e1fea8dec4290c711d3e3a780d2a377019c22851b981d61ab258dc3d1163501e603380789303177c4c051b780ce011403c511781d6039488b51b581b20cca8d9c0d901d60cca8d8c3d7121146be8a0877aa263006c06991310e5146b6095835a8f4f208c3d35135812a44d28d5c071041e05b23ecc8490fb11f9e3e287e6a353043419951a786161ab28aad15501a546963a880d2a2670e7406991330321468e020806701fa06bc03c91a18ebe050a89dc2432275467e03380f5013e01e48cec73f0e91461e0399186852f023414b519b87820c941fc519987760f3c1f8519790c61ef642a87bca32b45043c8519380de01541f3518180de46028c8c7ff0f8a1d328c7c10d231b0b74196515b8122043416e915aa3170c1c138518981b203948a25187860e445a8c2c32b07e1441e8be87bb8f76218488347578eae034a8c1c80f105e21a2401c8551005460608991448e730fc439c87baa2ff1ba42e3872087db08241f6517d86720f5c1d0511b8216446a8bdc035004245e6133835ea2ef13f4356475f8ebe213c39e517589fa03c28b9c20907d1454e0849152a2e30444117516f85321e8606991310f411e7e426879ea2db0904135479990921e628b5c20d06e605c28b4c7910e7f212439f417180e205c28b3c10900f545960bd8222a2c701a4069913f02cd458643087baa2bf04643028236a2bb03b41f6407d80aa01f23a3c84f0e8d41d6390885f8e1a41d442f515b80ba02d28acc84f0f41455e0f581b101a602848aac74f109a1d128a9c09100a602d28a8c05300aa0792399c7e701a61ccc3ac514f8ea6034a8a6c0d308a21d4c8a5c8490fc54526200856508ad451e092913ca28b015403d5143812e13dc078513da27a034a8a0c8490ed544fe3b588490ea544f63aa90b702bd446e04881d722351d9e4268766a23b034c88e873aa2770c4c039837104e11df641e877ca2731f7c3c6513783e6057a3bcc84f0ef1444e06c9112a26b091415b47df909a1f7a899c7792263213c3a8512f86120fa2896c78d04491e6e095816a8edb1db441e879aa2571d9c426873aa253088c0a191278f1e4486427875e8f3b0254890472f8e5e1e72892c8551069448e0868330a2430c3c159511f88ee020288ec84d0e9d446e02d80b4a23301cc1899117848609c2040c06f010144561ca86fe908701cc189824304e51cde39b8842a227036c1f4508180b242021f3c11100f50f961f380eb07c94446216910f8b7e154a886c24d049e1b8a885c5830df944262d482190bcd441e3e383f2a20b02a426f5103867e0d6a880c21121d60fa2873c70d0bd2439c42950ff8de20e5438050fd8f9e0fca87dc22113bd43e6858803a8e731ce43e350f78bce1b94295882b100a14fa87ac7c70e72217c87850f3848a017413350f18dd61c82877c3f30e16179a876c7c70f6b21843da50eb81de1752874c80321cf215441450e581de0faa871c5b50e2943860ae8368a1bf1e14402c84b1009437609c86e2a1b7018413350d9822e0cb239ac7350f720da286bc5bd03c5202e430880aa1ab0ecc1da834d0561434e2e180a9045a078a868c25306220ac2867c30f055d433618682b0a197160439186fc907f1a3c2da849909a9149e42f8861107d147628e80dd0a4d432631987130aa50d9e37583d106cd431e0108037088543161d983b721870254122830f05614306037811300f542fe2dd8232a17b1c8c38250bb81ba03b4118445d80ea117203ec06f022201f2227c009000a00042728563089e058485cc7e5216f20f43b650b586820d62859c0e301d200ea858c24704921b8a857c07509fe1172856c0750dfa1bbc23250ab80de046423c807ca1530444100822ea14f142407850a58b76136a851c6ef0e05428608882010461427e088909d80de01ea84dc11100de11dc03e481b909a206a84cc12b02ad08e62dd84de846708e406c8232a12f161438250958d2e1c52849c5f9212313ec292508f81d608d2846c06f022601fa845c1170665422628887df109a1fda843c30b0d5d180630486010e2942162fb85ef0e29420e102822e88bf13e403a8467080a117a83ec4f920f94206037811508ea01f283fc4f908de117283ec46f0a4941ee38683f110a621543e4507984ca097401d50778b861c5283ac86110a141ce18882b2a0e3092c157506f8e1a1ebc4228858a0db1a5c835c5bb0e2941a6098813b03c1145628a851b01e1419e430885ea0cb1b7436c86510c960c5413850638a6214cc01d506186720f2482fc3bb073d4176125830d04f112ce34385a70965416e19486890591) (ReplayFast.packedGroup 6 0x57a979c12d03fe07340d552f1880a49da977c0fb009612b4051527f8d1a49fa976c1ab02761662975c203046d4ba623c8082a5cf04ac972c20d02d94b8e10885d4a5c3046c198522b8c5248aa96fc4fb0ba9190e01b812f0262119431ec63d0c861b8a96ec12b02d94b6e07592c68c5718ac37152d98122079296bc12b23554b5628b807e8823104420786e2a5a3446c0eb82e125a11e8604682fb0f421d6400c87e708ad44ce04682fb22651e8604682fb073a1e82969c6050a394b463008232a59f102422152cd8c020ccc19a80ef0166148a922c2e1248948e6029915b05ba48e2965c33f06b14b26238807ea58f046c19952c58a0a1192961c4e70e9d4b06038820d01e14afe2fc8236a57b00fc25692bb80f24ae68ce80a0a56f083c0b952b58d1e19ea959d0ed07e14ac6010909ca25b1d9c89652af803e4272956c61b0c654aae1858330a41f01c490752a988de01fa953c0eb045d4a96184908aa547045c11792a181d6422a94fc5bf0e294a761ce81f503214a6e1f483eb068e0eda94cc30906654a5e184821124094a5610890a6a5271abc35692918c4219ea947c5e30a214a361fe8456a46708340389232a51705b401b845ca513089405092878e8e1e3a942c409088d4a0e2d5870ca4ab142492a4385870a0dfc37150a7862e429a940c50508c549fe30d867aa4fb1d843a4527b8c42194293cd169044949de282845ca4eb1ddc0c9525da4ba050a939c4ad014149c608a909ca4df13e422e526d8bc60892935c3510dc549a60b090b70e59499e27c851ea28b042c8a2526585c61c520eec10f03ba133405b5263a2c2211a930c0390889497e8588266a4bb1d9c3ae525b8aca059a92cc74f2259495e29d8144a4ab0c5c357525382c246be8d78192a4a31e34113524f880a1192926c341076d492e02b909ca4930ff4228524789f21192922c4cf0171490e34882e6a48308343cd523f8fa21c3291ec50701e148ee101822ea47302e42e181e0a46f1fdc28852358d1e1c52913c20d02e148661cc83e2a40f043c26580b8a3e3101422351d98e1a102e3e883f28813102c20486e2a3ab017417184d3017147260fb874ea3870c5c1f551bb8bf61c528d1c0552139467e429882d0bc945b608c851ea2af1fd4429514982f644da8a2c525245214821c8c1d7244d0e261c486db07211d4e039875294db022453650bf81ee455a3f1c4eb0fc5416e080851090c3023c8e1485d811e47c242dc2ff23b12166036916c90af13b48a448558246468a428c089233d213e2e190be909b07b490c484b80ea481a424c1ed2391211627291ba907b02248ea419181160642051c08901450a6604682988327022c0c941978116065a229c06d08a511460368450813f022404f448d811e123222bc06d08ad11560368454832b022c0ca426b80d609aa0b3c06902cd0586034816082c701a40b1416580d205920afc06902bd122e047848a891f023c24740a181120282259c50f0965150637285408a871b942a1453f8dca14fa14dc08d0535124604784908a7b1b9429e48378782416a417c071228904a642581288f73212c3dc477390961dca40ac85510a11eae42a87aa8f0721543c1472b90921caa3f4c84910291d8642487608e9f21343a74727909a1c9a3e9c84d0fd11f463e987d08f831f4c3e047b38fa61eca3c5c7d30f151dd63e98774905b20bc416480f905e203a3fac82f0fe91e2641787889067211441b47f3908a1fca36ac8610da9209643088328f8b1f1441248198f8a20623ffc7c50ffd1f763e287dc904320f44104817907a205a3c9c83d0f251ca642787288faf213c3eb470d90ba1c32429c85b0e192146429870c908f2144386475b90b21c32398c8570e191b5642386d482531d6c094401b8e62006a396c72d00351cae395801a8e531ca400d47278e4e006a89bc12500d244da8c5c073231545c61019170a2171bbc88550d1812a4342866c0952199433e04a90cea0ff01d483f507d822a41f2849c119212502f604880bc8173024405c427180e609c2250c097094109e6039827884eb01cc13a427380e609ca13bc07304ed0ade04a82b6855f025415742b1812a0ac2159c095056541c604a9070856b025415a417380e205ca041c06f010502de04880b6816b024405a40bb812202ea0b6c07102d901fe037807e8357024c0d5446180ea1182231c07508c542be20690aea11b015c846509b80b2426a82ec07320b948ce18b917487cf01c41f35231830e0892917c2010f3701c43cd522d825605be038816ea457189c01d47af908a1eba914c4cf0c01489e085822e82d701c4100816aa44b48940d881af1b0548966e081b51c75480e038820124050f9e02983e6a4471a5c26a52218c0a08ca90fc2050bea08c290ec5f50465119603a8464a4371a441744823823214823e1c8230f851fbe3e287eea36b0c248da83e88eef21343bb5219824205d40af5217806e112290ac09304164812909c12d00754846238864aa41f080407851b98486099a3d0c7a1053541ce04a90728eab03b48dc40d38eaa034a8b3c05300de459a906c057213d482e02b90c0a413014c8605207823613e407852058236455627d80f080f700ac011807a94db45540514a5f94be0f44536520382d600841f35201822e4702042c0590109470618583328ed7050c3b1c83d0ec5)) (q (ReplayFast.packedGroup 6 0x26d6366871c93630fa41d5929a934b0b8419ac10d01710cbe19a80db065d265e148869d1fb5261e17181d706bd25e62e180b303cd259e833871c92b31c2c2b790f6927314ac2b7853e913714ac44d48e18b8e45fc2f388bf905a21a244dc56f22fe14fc40288648f5b16e42a9444b825a06aa166c44b117e4dc416644b58d3a1c7a166c2cd107224e41668839096a256441d878b0116022422588bf11c2072409f88331136265c2d887ad0eb61b944bc44b5859a20e44b389b4859b26d41668c91096a259e391889b132d12d616684b512b323843c48089089622fc04581c7042624e44ac889b132e16c430a85171e2524e647087890112112c45f808b038e072449c935b132d12d616687f50f12238422588bf0116023c04481c70426261c4ac889b132e16c430a850b0a2e12d44b3489b8f12226a4c3c8e1059a1e24044844b117e022c0e487f51272265c63f932b21c6259a49cc44b117e26d42c0939712f10b3647082cd12f21b9449c8c9110a524e69b7808f011a25649b48687136226944b3861b085e18ca44dc8e108964e1c45f42cd91c2112c45f89b5011602241668709127215b42c08997130e226c2e382192212071c3c1882892730b3449c85bf1e271a1c4b3493992722692166c8e11922214c9b787b1011e023436482cd26a1238622588bf136a16b42d785a912f2259c4cb85810a5e44444ac42cd9922022404689a50c3618d412b8261059a2382648c44b26e531fe33f932d267124e64ac936b086624662a986dd0c651eb64ac937b1349112e4d289b50b6e4cf438a89390e46265c789808f011202349c0844b11c21a2419482cb0f5a1ea43d88805104a1fd49b489b10c3624644ac93a5265618cc2178966923326d43918997027e15b431984190a9e32444bc444ba70226d42db933d0e2a1c8c4cb8c7f1232068c22585a70b4a4e944b38979016614bc21c858303c6166c84984de98ff26d449c8723132e022c0468c7e992316942a14c7f879e0e8c3de87c907e6088444d444b936a16dc99e87150e46265c7898c91011602240d18c7f08954e964ac85a70b4a259c4bc93658a5e4442225c1a3136a16dc99e87150e46265c789808b011e02240468c911b5e36949b282a508961d6a9c0c9b50b6e4cf438a89390e46265c789808b0112023438583c107763244470891903460d0413090b503c636941d9839504064df618783eaa67b0224046867f134a1a549b588e110761ecc193933d05954cbe29785529e273c4c99789970b4a25e49c089a4a65f3c4c2db89b50e464e7438a89790b564cba789c5b7011602349be87151e2624e40f281e70346084c48c87bb87760f3c3dd83a2a71b0cac1fa537da71a265c9be89a4a71b19fc4da808f011a4e344d8936910664e744bc86e50eb64cf4470869513494e762c09394a71b1a344d2536fa6d62692789c5b7136a022c047808d0e46265c49c8f1311c202cc4b3868726561fc48b0882526d226c49b781a312324e0e1dd938c9e2724e4044808d0d124cf419482cb0f661c3437289a5270625e2648c5b70116023c04681d126de26c434093690d3a20e441987f52656259c05988e11e26124c3548c9127393c4e77b8f1306221aaa9b7c08b011e02349b784990d1e167c2ce8ef70dba19d418885090d5d4dbe2eb808b011e02244b386870a1e12d43fa936f10a6323c64684f72733043c291536fa73224e41dd936f1231112e419936913611106220802508954e8e08780b8a7431bf436b8634a73f1b7c31c539da67a1d6a9cdc7230e294e6699e88e0a72f050444d53958b664e4e2978554a723068c92653698d024da29c7c52f0ab14e361e783a2a6d7023c046867f0d1a4daa9c5c26106bd4e261a0835ea70f022c044935b038d4e160d181e4a70714bc2d98559086625629c0c5a30b4e259c29784390ab14dfe3428847104a197a9bec08f011a19fc349868d12ce26c4995935d26d14dee219855aa6f31d6c4198660a6ef20943d45375887218e29b9c8bf26e30f0c49c536f86824db615283b6a6d726c49b4c69d0cbd4d96343868126c94d9e30d8674a6cb259c24c89b0a6c716d424c8598a6c316dc9ac535f8f12214a9aec8250fe14d6e10c889aa6b3068c2cd50c9886643229abc61f00754d5635b871ca6a7201429f53518cc226c29a7c30f07d14d36287868709694d2e0a88558a693187c30e803aa65316a49945347904a211a9a2c52f0b314d0e116822b01e14d060a9835ea67f0ca4165533d878224e299dc2a50ced4ce69958966a66f0a941d85335854a4cce1a083b0a6630914158532b811e0224995532f92ce4cb634989a4a657143c25a5329811602241e1821f038d0e9e19c83d7074d0fb618783ad07d94c9e3f98786a64b023c277874ea647024408580f0a64316d42cf531f880a11a422e528784464a1c04f531d80be02da98dc7470fc14c269848d3d060635128aac2050232455298cc0690aca215c85c8166a62f011c03480f7262a21343b38744a62b06e404f43dd85ea0fbc1ee53138c4219d2988c2f507de1d5c3e183dca61f03e4254804b01454c3607c930b8952012c536530985ee0bd46ac53078b7a079a982c04526071144980d1f900f14bfe02980b6a5fb081c09981aaa5f71a5c26e46138c421ab2306c6130e22183297cc09f250e089297bc139068206aa97ac1f906ca) (q (ReplayFast.packedGroup 6 0x3af674b8d1d02f63c82751cce702f2335a6b0cea102f63caa43cc8791d46415475e8d6100e63f140738281258e4022751c8791d7a01c47df8ea31da9414e3eb841a9d47358403880731d46039c14092c71d653efe03a8ebd0ac6414c43c8d6100e601d47df80e705024b1c8014d6180ea01c40378d6b19e2158c6b04ebd92fe3af44978891205f039406b806f044208dc6874ebd92fe24bc75e889101ca035c0388221046e3a2a75ec879125e25fc07280d7046e2244110817f1ebd353607480e500e23534817817f0baa3af2817c0e901ca17548174d4d81d2039403785d51a99526e6a5817d19d1508e135876d02cd3cb6676817519b9261607480e50ba923fe07280d7046d21e643c80e501d217540388f2d296652d447f942313093cb607280e90baa21e4796806f00e2526c1428cf0a937039407485d510f2526c07280e90baa3cb407380d700de08dc687839506660faca51549b81ca035c0bd823729353cb607280d700e601c40378d2f1d4605ec11b8f2c92cf259c41354b581d2039c03a80730dde52c632886130ca521e6a5894b310f203a407380e511020fac1e885d5202952ce07380e500e601c41c486f1071e0d1c1f454b1912615b4a58839510f152c644083d121e221a441685e506561c2c44094af87a243c4a56c3f129571f4443554a98b6e068c0f048ed91f60884476494f929e22141108922a94f05ec0c08e22a94b25fc110892e898f131c38a54a380e201bc13f82831a2a339c69e835706ca335c0ba8878a94334041418d04a93f039c06b8332a93b0a141468f22a93701cc0378f2d050a343aa4cc2d1065925d62db87149257335c1428e42911f223c4ba82211255525e7b482851a355256140827d1ee9524e34a8261273e0d62a48c07300e20cfc1c7548f8c321942a46d09d2917008c13854898e821f9422b800900f1521e33886730c950f760f783dca90b0adca41c34707655206103816ca8ff16dc0f3545d80a6517288fc059223d51f6012802d006600e48318556a8f7138c25294798916106ca3bc7d90fd947a607691e8a8eb1a94310864aa8e7048c0da8192a8e30bdc07c914ea8df4434138546d83e604940b3546b882a1b8aa34c0d701aa101c031803aa8cf0be4135546580c61114224854f0905518e0e8844aa8c307e40b3545f83e604940d7817524a55176084807ea8b720143e55459a6865132a2bc16d07255156038816d005e03c2a29c07304e600c407852478902491c242545180aa0202a27c531088951362de8610a897080c9b85449906a196a44dc5a51135511e389944583c6078402d80b8a887126426e54418c3218caa1fc345029a0d7a8abc5a722ae12caa1ec69701660ba2a1dc425086e00ea90bc021242d4ece1e893b2a873017c05e5291812e025494854379f1a3e9432c8faca86b4fd44d754339d523e4c1b28fe0a86320044058566a85f05746cc4e3581c6038404b80950dae1bbc71a542d8b5a0504a00542b8c6a1b7c1ac5429812e025433c80e301c2025c04a9292a84f025c04985b70b393666a138d9d094a3662a13c4a709523b2aa12c4012261508e0ae8ebca843038c06a8524a83f0384a0ec03104e1506e287919ea833038c06f809701261b642ea85a0a82f1b841ad5415a6e6179aa09c5170c29504636f826706b1503e2e184da9c6b1abc33e4e2b9c6a38ac0d88d7aa7eb024404a8dbd8d2a4fd26dbcdb71b7a0e746c6540d8afe154aa05c71305d1502604880930b82054c0f252af81aa4aba6c6c091012636346de5407857e0aec6f34e3181c6037c04b80930baa1672714cdcb057a3dda6dbc0951c5236dc0d881b51c6136de7148091012a35dc0d78db6a80b025c04985b31c4d500e37690e0a80314ac2b8853ea7ff00bc00f81569c4f14bc2cf4e158e26078a6c6ce2706ca385473a81b91b19389e04880931db6389c0dc8da2a7fb20cc3df4e29812202540498da51dba06e471453fb87ae0f3c47853f985d24fde07080d506654fd613082eaa68f4d1c32e53f3a52619e29f8c85f0e3d4f761de93dca7d31d6c39b86c49c5b1b7c1af4dbd8122024c432ce2d27d238dc0da8dbc8e6b1cd44324e2d9c5a3b8a9f7c52509b5467601f8079233a20f29f6c02f01be05ca9f5c1b9035e36c29a9d3530e6138b671681b91b554fa60d781b11af94f9e186824b04e54f968db93e3a256057a9f0c30727a94f7e02f80b8a7bb1a14148884722c20e7a9edc25104a61b8a9ecc6e304a60eda9ebc08d05e21d5a9eac24304e54f4e2ea80d90a454f468f68490a79f17d42ea53cd8236148a9e5c125227d4f2604784ed0e9d4f1e1bf8172a78b043416980b8a78708241d681aaa783045c9dfc20301e14ef608b93bb840a03c29dcc4f90a414ede18282d1276b091415753b387820fca9d8c06525094ebe25384a51afd4eb61e0832920f54c069808456a757361c0bf8d6ca75348341af53a78af620643a153a5850235d29cbc119021636129c3c03f094e02820c8c1f3024a06429c0c30907d54dce4168852a4af013c92b5371812a0c3c078536f862609c29b5c53b0aed1d7e29d875f00f14d6e09081251add1d7e3af8144a6a3133c291513f80d244fa99ec06500754ce6311932d8de61b8a888c0dd01b61ab287bc2f1047e0aec14c50cf89e61142789c207026605ca648c3ad219d31fe1e3828f0761) (ReplayFast.packedGroup 6 0x307a549c5ab0b4a16b4549558580ba02daac1caa30b5e309aac0c21f23b155fe1e883f2aafb0c6c174557b8d0630daabcc10f016d55de1e383f0aaeb14dc0d4859aaae713dc25048ed8b8e23b449c5571868e4ce2a0ac5c7282955be20684ff094155b623d80590905102e205886a9c271e0c3e44df19c261b0c6f8556b8b7e12ec997556989ee1492ab3c6ef0ca9559610f82171479558e45f85e4aa5f54bc53e556181da0faa4e9c21f13a5484e04b85530aaa101c909534b8b7e10ec9a5555f860a0adaa5ed4bd07f14de63409378aabb063c0f145198a3203c2aadc21303c5556637583d10e3d555e2179440aaab046429255538c325546377864a9fdb3fa479985df1fd953ee2ba94faaa9f06eca57554da13a11faaa5c6192a931bbc326554781d608daaa2c3cf1745550e1228638aa83171c2b783cf043e54fe8bf88bf111554f628b85850c1554ee28c95398862137aa9bd3690d3a20cc433871eaa6b10f41318638aa6707fc0785531860a0ccaa97c219141d54b610f81c4aa57092c18682b6aa5315bc60554fb8ade286a11ac1ff04694be607b92f8a26707d48995239821a48e2a44c04f29f542fe07b90bea8f70404a44540787fe51ea714d4071c5151c60449470a46303f491853d389f64f4a98cc1fb2631190e28386428fc704043f150a78122429aa6ac69129a9358e0248d62a91b0c1ca46552783ee065aa21c5b528854d460879350a4e703ec93953c186124f029e7c205279d4c560239314a6571a1c99552bd81f64af2430c4ef10c12176275885c90b30bf442c485780da215a42ac18110a9214601f8850a81b16e4a0655198b6e5462a84c5b32a1153e612694f8a9b3138ca6c54d1821a534247fc60711fd4c1602393049103170c4405525840205b2a91c133290154861e890f0aa3f08448e149398b4a24e2922c10f24892136034884c907b03d441e50978e46425a9b3c68d26cd077602d81dca1a319bc8685071861a41c2a8ec66b098a0b6ca8dd5132a3602e29acc4a10072104c9ac82b4aa37008c01282b101de1282a8cc1a30b39545e0d195158b361b841db551381b60374158803909415446284950f862203c2a86c505263d542e28785e491c7542c46f868d11c5542e34a8691135154260d194e0aa0f090c13849538b0a254aa82d06f0595540e1a3838aaa03160438054ff8f560b2aa7ec30704ed53ee29d8146a9f30db413a54f7848609d2a7ac61b0d1a18d2a79c3410765114e1fe8452a9e3043c05d54678482519aa77c5b90aa9306634e8c18a9db1bcc30c864aa9d7044c19954e9876e0b4486250a780de042485354e788f2517297fc10925fd539602a9098a9c7091413354e18a5e166aa6fc20b08955376312803aa9b7101493754d987fe129424550cd84964332a6bc20107211aae028841c870f193c325838702e51aa635480ef0d55535615282e6a9a70c1c13954d185a6017c05a54cf8ae215cc62554cd804a1172a65c2811d5d53262df8558a98f073c05b50bf808e42faa62c32b04514dce9b985eaa98707b4081913ea7af0a5c3d393d6a50f06e407b9286a98309f479454bf87f217aca5ec82d0f9d52ee3499076a9730d8c1f554b789761482a5ac6030bfa1c52a59c1fb294b15940b054a3897652469ca8442a863048497a53cb8b6a136a982c1b901ee028293ec7610ef542fe0dc9288a0ab12a40504543808e03dc2a1502f8c663b6e36e85589d1703a407386ae9ac70b140514d0f85023cea4c2c2811af125fe148906092e70a047f5494f84f634fa4a5cd630952332a47dc1a3290523de3f2914b216e453c007816091e7186431a4893811642fa329c7eb0f2d193e32986d70c9d223e0f68eda8a8706e42a14885893219d2440c6970166137a43cc40109151bb60f993ca8a87028493e81448a83221444086ed0a8605742a0858311e5150637688850a860574449817702f622042b688790a1601d4037858708fe10644478541292223da2a0c52b0a8223b640188291115223ea4888fa911716942f3454391262214376817702f622042b688790a1601d4037894b12fe160c23f8973083216942f390e90a851bb644980e501ae221411b88810ada21e4285807500de222c476894f0302160c23f888f08325294376852b28621502476c0e901ca01c4476488b81ca035c442823701d201c444588ed8baa3a2a449c89300e201bc07280e90baa33c2449c88511260574497897f130a40ba449c0e501ae08dc074806f112617546874893910a222ea4888ec910b21e4449888500ea01bc285847f111610bc44b488b8a1e222a7e2c04500f210743eb873c91e752444794d6ba63602826a6c6950e2922064c28d4d110201cc1428fc49a9b220403789851ad514f6295853c910322046a6828110f2142c03a806f20aa4c140bf848311095246378839529214c1607280d7046e039c03883331d0141562f181871125353643c850b01ca035c03a807100de08dc6a68ce10906253a6a6c87901ca035c03782371a9a224c2f189851a1d353607280d7046e2204073806f1a9a05e40be8cd106ae33fc13d83331a09220643c80e501ae01cc038806f046e220482a8ce502fa340282ac07300e205fc0c38e7e9103035c073833301ca08dc03988811126178c1958f229f7f0cac1fc4f2b87fa4c12790c27b04fa350243cc98510f1)))) (q (q (ReplayFast.packedGroup 6 0x5a2e1468d26aa2b186c34882a50cee068c2db9515076a0c5c108929aad131e7c3c656879756281c2b88bacad0b017405c5683a6c25464b40c535094159fe00e802d00de01d42248480acfb1414241567b980228942b88c0aabe30f7caf8556d890655b484e56798346167ab3bc0db01b20faab3ac40508c159ce1e0966f8dd60f44b3755f9833657e2b38c6e923061c72b37c69d0652572ab36c39706b159aea55871e88171c2c1e8840b2ab159a63f587f8accf1bbcb32c7230b0a1bf2a09c7230b0a504aaf8d5f107ea068cad690d3005603c424985d12a31598e2e0855487eb0d041fa815306be068c8624c7f98fe0fc2b30c6dd0a625722a6ec62329b9597ead9803aacb7068c1d95657884e1562b29c03904cd5866374815d2a42460e8c18566ab8b0f04b0c551387d60c5c189864e87eb0d04a8983f518da2f9c62886e518ee2c3434285a50782205443181a307660f1c8bf8c628a3314641f855918f561f22aadd1910a21515e3e98744a7af0bc49eb5359872e42d21fac3f526b1264e1ca965287eb5714a898bdb160e170c19483c118d61a140d18c592b2231144c9834728ae0edc1e3869d0dd20a3c38f886310d61eac3e882cb07ea0264aad55918346596a86ac3d10d3a56424c9d5c52a262d7462c81a317b62c1c2e183290782264c1a094f3218a0edc86a8a3d2cae0f1c866813f0ae205741f887cb065e1dcc7488e9904fa062aad8c0d31042173aa81c3472b62540ab2ec3952145596e2e0834102a657a2b2cc18f03c1595e789816f006a59561a795ac936b26d432e565382a60d6a91fc3c1247e4ecab28c3c72759593e0bb8eb092cf1ba434e89670bcd43560f095d501d6080c86a55c5ab8a4d629ecd3d92b5957160d1964f0dc20ecc1e3852f2b8a16dca8995e9027e2ff444d8c04ab8b57149acd6510dc24d62b28c5b703464d842cf95f92a514d660d183b7218a4d6485a95f9072a4df2b26c3292a0957160d195c5068e43141ca90b4ab8b59342db81a3068253ccaf895e92b5a0edc862937d007243341878253216a036407695c504061ab437b86fb234616740f1864d0982491ab26c5b72c9a1c52b27c1a326424d8424995f90ba959362db81a3068253ccaf8937d2b8a080c2ce84c503c5592e3ba8830ac9304440f3561382a6079a28cc7c90f560b22289c5130a3148f603a923c9c4f17040d18e26ac23104423255df862a51ba5fccbf90ae62862a89c1a30682544cad6802b2bbd57ee60185711439544e1a081a3076e16dcafd87250e2a4d64afc96132c2208da9acc5b70b3a4d64a8d951301da575aafdd4f306820edc18790c5216a0e541f580d90406511cafd5647864a58f6386907b0f660f1cb1e82c8ac8b04dc0b756438dca58dab20c119046e58fe0768522ac7b0a3c999563b86562b6ab1cc1750bcd4fa619483c127d158de1e082212b1b56343865635872a1c0aaefc3410d2657ec0cf962f2be2577c3198635085241e2b19d1210fc158c61ca9102ac5f053c132835eac5b143c9b9562bac0a58a602f81e4ac4f143c36256258d3a5562b11d0cd2c430dc41d8537d876e4df41d9561f886e18dab0ec6d90b3d586e1958ae0ac330c94a57561784861942b0ac6a91fdd584eafc94472c2303742ea51e1902a4782b07c50109415836387863aaba30914ae8560b8c3218dab04c4a70d89581e11083f8900f1fcc403560583c2079408580b8ac07008c01c8442abf757ec8628634a65b1864996560197de169c5fd55df8c3e1874aef55ff8dd61c7aafec327059157ee36f861f2b5957e606f95c4abef13ecafac49309a954a628085d4a7df024404b80d501c64fba608cc112a523002af9d5db076157c604980312b5925ce7d489731a9557be0b68388abdb1c3c31955eb80de01d406b80e90a4611faaf4d5d50766579e10181e0abcb0c1489155e387660ed404a95daabc3024c04a83b4abbf576c01d819f2b593d3eaef90430bc63d3aaefc5dd0bb63d2aaeecf4d2082177c82355db869a0d3c01d52d981264b62aecc61f04a9575e11b81e2abab07840f2810b046d574e19483f0aba30c1415850d187624344371541b8b4e506aae7c407094156e634095b8a28f01a48a355bb8d0256eaae6c70f0df9572ea56871eab93194432695c78a0e1172ae2c0eb04224352aabc6932aad570eaac83d12959515e378834707620ecc866819b033e515aae0c69d0cb61b3438f55bf902a1f241fc48ed8ade23b2aded15308fd56ee3448b10a213171c88455b98d0e1a2457a55b780b602d2a96c5a92a5956d61e8917eab671bcc31286e2ab6343341d855ab8dba1b64ad555af8876137aad6c3b707660c3c15855ab84da1952ad4cbe10b522a0aad3c2a105d543f63c490fcab4b0d1c1ef83b0ab47568c54c85a71565568e2d785a9186543d687a83f2ab4356842d385a91529568661685af1559567e2d9852f00ca01842ac559d87a241eaacdc3470de21b8aaa1d54305610ee61a383b8a20b170c882559983aa0baaaa1c61f2a85565e0328446839702740e5548d82265232acac5c70e39564e2d5875a94cf169453353578c7618d421e9356ab2352b4aac558f8de60e3aac6c7d1233554fe2e3953eab17165c371558980ba02f2ac3c69b2ab1545e2db9516a8d7128460fc41328d52a4e388951495232a4c60f8a910b4e2a6a60fc5a90b5e) (q (ReplayFast.packedGroup 6 0x1a9c1548676af7f4f6c15757bd84120eb497657bb82fa5ee62b189ca9cf707bc73d57b78ac615dabdac46729b55ece20084eb08a15ec601f8078af5f1a2457457ad81b203b429057ab8ac6286aae7c4f72b9d5ea604e89e0af430084bd057a786720e82bd2c20b03555d361078170ae4f5d34b938cd6af4702340458da4af4300dc22251f383da47cc0af579f895a4c1435587dd0e994ba608a92e8af3b1a54319579b8d225a8a53fcaaf13a2088453f57998e461852936c10524d957767a795dcaf2f092c1868270af2b04ac8c48172af27541c02b979181b64272bc7d5d504020782bc6c111046d5e2e27f840d08c95e262e38a0b9416088410f89ca9417282c10c8a78a3af0c2c8eb9086af0f5df42cf859b0c6e101cb07574b8d1a5d2abc2c70f05cd5e0e24c9320af030c5413b577f82a6440abbec6dd0b36167c20a960eaaff0f0cabf577b82a64e5240ec5cf03261de440e4993867e264abbcc49f0b315dde1df8814a73301946775355897e4e62403c82910c64d542f244b38b5615bc25988070a795dd603b968c8e6b1bac39a90f0aee719fcabd867518ed5dc6155829d07e95dbe0ff81aaaedb1004275806d011e07cc3ac87ef09155dae34b832e8e5b0ffc028872caed3443413a5767894a1aaabb2d4f908ca584401c837904e95d8e0fd85612dd55d86278928caebf13942b1928caebb13ac2008456aeb7119c9785759824607ac0c952bb89524aeababc5dd03e248c23afc0410ebd496e0fd925aaeab0ff4ba9c53b08355d4623c81150be23e6aba7c67123955d360c0817b1c393cfe79f8f390aca3a02ba5c61b0ced53862d994e09d2f05ec74b57498c424ceaba3c6e90e6a45fa8abc68722ad542ea5596dc9d1b19c42504e8b8b4e542a70dc0fd0446267e8b48078932b01cc038806f19ca39fc14581811d1a0d5c70d46138dc6151c1af40e99d16265407480e700ea01cc4cf86ef0c261942b4fc61900ea01ccb4f4e8b9d16265299dc691267526564ca807300ea193aba2c6472d8154b61e1952caa7b16eca9e547b89ca51ea980c17526015bee2db96faa5f702cc97d54138b76504ab3cc5b72cf154d634b9534a6eb1a4c9ba50a78422429a6b1c0f91ac5510e3479442a62b03dc98a532b8b4e4caab48c5b72d215c7634a971ca65f16cc9975743825654923d0c1f50f414c461a683b0a27b01a489e52cd83de4c4247bc10f2599136603488f689af136438984d6809b01341fe853b083d4c060f696ea909305eca3d90b71092005c00293008ddb022c376574180ae43e245fc5e5117e1c82b9fc063218e055ab9ec62308b95cee02a807eae730cac83d573780c6110ab9ac67f0e29397618593bc9a9739746a581771d75575e04980912bad5cce1e795caae63024404b84dcae5f0dd437156978126024406a80df2d2d5cb636c86db02795cae08480b8ae5318742158632ae4f06040ba8ce6ae4b1b7c36b838cae47191437149e3879e278ab00c21107d12fc6b0085a50b562fc2b90c6f30ca157a6aed95e8ad7f10fcb5f571fa69e080c10481e2abd31704af4803aae3b187c12d8634aa8f036caa3571b8406077ab8cc03b033e578a8cfc5c7233d5b4613296d0ae2f53cc101937cae23079c0f181492e215c5619f9338ae17063cb8542c985220b22b89c42b0a621562b88c09300755b9614796e4986730cc62585a7184d30ce2d285ab18655c3e7148fc91bba0b147b855d781aa037caeb4cef812e33bab86c21107655c2e1479382ae130f441e78abcae0f0f3c1d0570595ba16945705703a5be1672b80c5a50b4e2ee2b7fc0d501c20cb2b7ec117046d5bee0a481a103c95be636c95c8ad230684b4856f7860a0c2c33b56f585220e7ab79c05901015bc67f08df3058a3dfab77c74724e7012c93956ed848a0ad2712c34106b533be203803a99bf33bc71f8cdf02f63892b75c12102c133beb748cef03023a22b74c17502ee3432b73c65905314b961c792e50715574e1e095d2adcb1a6c33b4c678dd2319ab71c31304e55b86a94859e833306640f0820102795b7e2b286ecadbb0eec1e783f2adb70eec8be56d9877a45f2b6bc49509a95b562db853703425b54b07859eadab16dcb4c859b0942068485956d3833a166aaf4c14b033e57a2a7dd4fb1cc15b4683c96c32da15a9e37996b70dc52cceb538b32ada305241ad4b15879e2c52b67c04100f15ab634582cea92b5ab468b94951ec93f5e7fc8f8705763f5ab66cbcf079e2e52b65c38f2d9304dc37156c78c6a1b7c30e861f06be5b160a4803aad870d0c1a2803aad7f10acb5f56b786925b0a903c05f240d5ab6b5b96acad870d2c01d4f9b89f6147a6a1cd431f360a346974d4385060a146a156c1862a09cab5fc1532d712cce5be83d716655af61dd94aead770f3c1dd8721232e0e8ab5cd43f06be0d0c01d56b7850e09ec69356b58b82418c01d814b0aa95ace1b0835f067e0e5ab58c26105d95abe059940e96370f3c58d54fba9f63b0a82fc3cf20bd53ee0bb8d5497f353ec5fc56ad9f26525469d56ab83b61c52b54cb7307ae2ca2b53c3d1079e2c8ab52c6f12d395a8e2de939aad4304bc09886e2ad3f1bbc328569d86960e2ab4dc2050ba95a36b468f93050a34ea97dc5c325f55a662db8598ad2f08dc0ef5695865652bab49c0a703c55a4629b859aad1f16ac83d568d8506) (ReplayFast.packedGroup 6 0x16dcb8842938526038c01983cd08c921de38895d6879b038c0198293079a1172439c285051a390a1e6c2930dde06dc07180e101aa024404a80311a262334236858308e24c7c46a87130e221bfc1ca8271079a240409f835705d60cb443b829513650f3607080df07c6024401780d5046e007c049815710e6219443f83cd11d521fe04b809109ae037c017816d1b1a36dc912891310fe50bc487487381c2037c1f1802f02da035411b8873115e22dc45588bb114e08841e4815d1d0923560db8e30919b1bbc07180df012e024c37e85d50e22167243bc8cd11ba236446a8877044223b20dbc29301c600cc0db845d2cce11921dcc5b10e2906de07080df23ee23c44b48943012a024c1dc81b7124112ae34b9076836f0eec4dd893b01c6038404b8091012a024c356869d079e32a481f8e03132e3c2c473890710c620542d181b7095623144b8859d03c61a5c2fc90a4920f12d4374898e91e325a406f802f131e05cc48389bb01c6038406f89430d5a0fac34e83d11d8e057445043cd879a0f5c47849998db61b7c325493b8d0226bcc1c89ba92371a249d646b19e8605ec75b43cd879e507a149c6b105260f3448d86f101c203540488095072a0ccc69986fe92370f3437880e301c2035404b801f012a00c4196833f072a0d6437f977504ce1c3c139929329d92406048809303be037c06a82370b7a4b621e6cd1301c2037c146802701c60354a0e83cd0b8a5064a08890112765af448d43cd850a009c06f80e301aa0384a0e80970062024c1e685a10b3a41942d889890b8e26621e6c0e101be0fac04a80931f223edcc2a8eee852b0a14146828b1ec50a4e4b489bb0d620a1403380e301c2037c01380d5012e024404380950126250c1e6941d120e344c49093ed07c60f247c78eeb1baa3ec474e8faf052a0a4c07a803f03e6049465dc4eb28490f364a1896913761ac4146806701c2035404b8091010e025404989a707722484a1a832d11ce0a447e68fcb1bb23f24275840101ea0f341e5914c934f038406f91f692d360e44d746b199764fdc35889a7136e1bc44b48723222925a695786f112d232fc3889114997f1a4c65f496981c60354291893b133225a4195850f1a7d32fe9f7842f2e6132ee35889a729da60e4c2846b18d625bfc9fa89a68d631ac468980e101be0f8a4d9c091012a21be65f886f19760aec660486f857a0afc68a46b1934e60e404b8091010e025404992af0d6221bc48389bb128657849f6892119f20f2467b8d35198a354469e8ceb05260a5407c84eb080207cc092976d01a644c43be809b03251ac64d386b11a6e24ea358c9a7255e60e469b80e101c61ac448089b30d3a0f446ac4d37b072038c07086ad2aa533e604a80931a6e614c67c5419812e024c36c9857283161662ea98578b62167a8fbcd1307d1269e8fb89a6b0ab0e74485941f87a223aaa08c0e301c252c2926c1b1044947de4d791f70dde038c070941f296147de37780e301c2035404b8091003e025401883950dfe1c3c94983332aa20ba4a084d338e1e0ba2689c0950126493242bc85723ee549a65fccbf1a260b146995853873a353ac28c0e301c21ab29abc69326ad613e3498632b0171864c054edb8b7e10e476d9374b09b00dc29a93212f4b5e942cc50e58e4a175437890e4ab5f02ac34b82eb05da0a8408d95af0075612e5e385a914ed61261698309076e082407858479546169455958458b52169454e5843b07e0a84af958418a5e109c3d686032dad60fe01d81a92bc560f624985d10b3160ee152834f03520edac1cc095012e49fac1bc2a529aa60d61759833821a02dab35c3cf2cd65b72c18d0b51c4a0184c08582f85a6454ac16ca430a1e28b2c15d1e50c99058e0908162b0531f7c40851f9a3f25d72c13c4bf021e13dc29058258bae148ac11c7df0fa96086844975cb03f132c98e581d81f65d742538d6ab03707e4b755819822e0bb2c0bc101236d5d560279754b02b1a44c09c6210ced604615282ad04cd603e1dd907ab01b0c4c88c824d84e209341ac580baf2e1952c04d6a10075601e1c5838f041a5b2c0b642c9877a0b22c02c2a1076d49860119260b007016c05e580186860d62bffc32f2ffb1a5413088f2aff71a5431a57f9822208c2bfbc5bf0872154a72ec5091cb95fd624c9518ae1b082cb8657f381fe040c0838d0aafe3177c11357ef820203f479d57ed80ce03fc17880d2a30714ac374917f0b8e15bc8c157eb8372011c07b809f0d164c12a3bc3ff091a51dc20e572b80a65caabf4c05d27455f9e16a832eafcb018c2a957dd87ae0ce41cf57cf8d3a1972ac5d58b076d5f36bee97cd2f9d5f8e349863aafc304b4098859aafbf17042ac57dd83725f3abedc1b9035e368a5bdcb7b07ae2cc2becc1ef020a1d6242fc311056d196e34097d91066196cae086c910bd5f66433875b0d8e1c7a39cd06107921ce27bacf75051209fc7c94f759eea0a0c7b257d78b7e156a9d9d55929564ecabeac60b0232183abe9c6e50b5a205293dc6ad24f61ababe8d26f004a01fabe7cdbb035e36a2be6c1b51dc15076a0e80f0a937010c03c4ebba936061c0bd8ebaaf975f2c0c3817b1d615f2ebe68ce69d2f5f2c0c38e96af9b05f46a057cb9a3a05f467157c984ee09cc1bc910caf8f00cc22257c5807e027abe1c12502c15f0609281928553))) (q (ReplayFast.packedGroup 6 0x1ffc2884f0ba84a3614c2d807b1aea07a4785820103fe080c65c8d6d1ade4d6c6be808b05fe0d9489e82812e8a35e49008d8ab0b70404082985ab0bf01e4004845090b701ec6ba885b294b0a1465c485bb0d650946c284e510b635b41038d6f011607a403d8d7500d608046b88105041a35f417f914f2296083c6c498691b0e157c22a485ba84a3614272807b1aea01ac0f494a51b0e216c6b8810530be15946c48211041635f46b7935b05fe0d94045914f227a452c0bd8cb930d661a623b92491afd617ea128d8510b635c408284e500f635d403581e930be35f41048d6f011661a48a7914b08a961a6a128d8510b635c4c2f8d7d042236242ef84e5020a212465c94a51b0e01ec6ba80ed06020be41798d8b1aee35e4c34847708aa35fc8a587fb0a225d3c6545869a84a361442d8d7109ca041442488b71971617ea128d8510b635c4272810500f635d417f93ec90b750946c284e500f635d478581ff040a080c65c8d6f1b1235f4080856510b55296a128d8509ca01ec6ba8563294a35c478581ff040632e46b78d7d0202216aa52c563284a361427298592949509603d8d7530d25092a52c17d00f635d40b294a530bd61ae06c8082b0d303acc3492c71af161a603d93a4b0cf52d42925865850a35d239cc3bb0e71618e9ed82b6b0c31884338864cb0bf0d946be585d820603fcc2dcd711dd632e2a52c1e9041a08241088d6d26b652946c458579c2e35f2c29c0ed01b2533623894cd00fd01ee03d8d6d01b203acc298cb9213a008c7158270b0a701ec6b680eb1af658b41bb950680f7615c03d9852b0b31dc43f38454b0af03ac138802301b24274c29407b80f603641368159297a35e4c2ac289249635ca03dc0d901d601ec13958539972614606c80eb051a5f361998d78aedb361c06c80eb2eda32e47758d71213a05f40118d6d1af65f346ba837704e15f36bb694259972036484e805728495db66c393ab030e08046b85745ae8a05ec6b6820d1afa083c6c657678b721562ba2cd71040635f41028d8cae7732e4b88c28d1af15c261b18270ada7361408d82871af15b262838464ad7b08340b9562d851635caae7c24b2f2e38aca5e554585ea0c0c6bc8d8b023613f48f254bd82260c1c139909d0de635b47758d7126f6009401e80591af60dc46be94bd1afe36147758d71020a01a408980832a8a11c46c084e507fa11443f087e522961f5c410907f083a35dc2518ca9290e583c6c485df0aca173aaa2cd8508f6191c72154bd80b235fc7758d7102260d8c9748d8702fa020c2378d810ac6059485c8452a94309c401a816ea93b0a2c6b98d7b06ee461aa45c117241d507e27183ff09193bae785941f1afa009c088806f241a35cc1448eeb1af2361418391c122aa36346c554358e36362a785cd751e1650be6c88d78a84b09fc6b95423850635e2a0fcd7b06260dc4a45909ea8330ffcbb35411a7de36141868d77011a0c1c6bc83151b1601a4177874f0f1a03bc075871b1b1217542eb85f90be235c46c383ef02fa08a29f7c3071af20c5477753ed83f201a41b28011229e458c3cc801504d50046007801128454dee0f681ef1ada0e0c6be533d826a5b2296ccd832f163602912c28d197147de108867130b147be0898d7905060a246ba919d9af644ec6b9516580fe015c6b9827b116e35e2898c06f022603c288ac399035a06aa867c1ef05ea1d3a83fc08d05f6453a6eacdd51af140fe17982f91af247bc6bb4fcb882241fa7dbc40926793ec66bd83771ad93ebe06d80dd0d5d3e46088828719713e3e2748d8a9ec735cc7a4c2891af13c2e906827b1ae53bbe35d8d8a9dd70a2c1448cb91af2390c18581110665390e35b8d8a9c7f016484f4e2b86ee35ea70bc3711af5380e23580849bb312ecae74dd58c8e37461418d749b6f11ac03f4d95850e35ca6c8c27f241635ca6c6c71b1b11354616e92069a6f029c0f34d3580c2055a699d7cd1c553486aa28be696f72f241e78b8e96f32c7c59783d716f12c7e1e883cf163d2c865bd83d1079e2c8268bd709157e0f5c5674d159e92341c0bf8e829a232cb41eb8b7699f305fc0c281871c2d33de07e9164857733dc15f82bb1b2933de6c882bd1d2133162db96d299834ebc7334ca9995239b42548d84995312b42528d82962b0ff48674a898a0e5d14323803908c905960f6856302c929be090913c94ab019422449e381ea46724d9d13f09b2268e00b8456932f265c142827f1a2d265e7b2828b1a4d263e1db8209076125f64be8cc1050632f24bec285051a37424b8c9e313c925a6a4e94a0899b043c2668f9a927709fc1428d209257241c489cf1b050a33fa483c28b04fe340246cc3cf07a22c72439c8731255235609c81aa90e721cc1418cd4852b236414a88d511b20a5468a48f1822a5cea475ca890ae22a1a46ec3d116292366144828b04fe349246ac2831a2123361e183bb14dd231611094bd0bcd22ee1e083c314a922de0898082915f16b42d78c2291570f3cc0748a78f5e0b2a43fc5a72c590f3634985bf08725cc2149c5b90afe4dea0dbc57f29dd00ce38687d12db9009e06f80d5036e0a4c4d1887f004e08c42db8e30804f2284a02897d0aea0244049802703be229c10c88c4804f50140138091006600bc00f8031079a055a453c0910126077c71f8141118921fea028588879b) (q (ReplayFast.packedGroup 6 0x9ae3ab87590e5e1f9c00cc26b003211424c2c4611b0208f46b6811f005200bc03d80f330b603c46c284fb09ee362498c8d82848300d44c2824130ba534c6bc4241831e261494e803527de0c3418983071aee35f46bc8241236d4fbe4c2986ea53b11846c0823d006a13cc6c5831504f20d2c90ec537027947be70b8270a36f11846c0823d1ada022c0f9811f01a2458c2b18d870aca362403491a50ef24a741ce81ad259a48746b84985847a11840c78985062a18fc01b8021005200bc01a85372d4e09c24c2d72d1332192c36e813c8cdb04e409d864888c308f46b6866d236e35d41b28d7d08c232e41b1807b07d60c244c251b788c232e43368363006a462cb8844618cda0d8c11e8d6d006a11846be83651aea46dc138846f27de3612230d1b708c200a4017807b08b647bc078830906264bd66e88d78a36f00840404e2b847a35b4014802f00f638aa230c03708c21192721cd79060e6192715d297023635f48f283651ae911863368363047a35b4068811f006e00d407784e10a0a13fc27c82791b12360c6c28d7503f6023cc2d8e2b227e390c2304f8f82f635c2721cd6d25ea5292715c4f91b0a616c11e8d6d00d213842828d8903f6034427f8d83011e1d3c39d866d006e05742b084611b0e11a42388d7f236e32e2336c66d09f236142838e428cdb00dc22e8f8f197252146ba9711006a01ec33683071c555216a528f8f88de36143618d790cda53347c752f59dd611c4c348d708cdb08f46b6806901a2047c01b9485060e0c241828d751afa35dc0fc808d0cda453cc2d8d8508ba11b4a33872f08de1dbc65c93ab25e91db63b69466a90b08f46b680d1023e00a4017807b01e244c40798117197235c40bd81ed02be44f485b80030e8201e2715d8511b16191c1394799860e00d4b84466d8f32519a120c36304e908f611e82411af20c1c6ba8d9129490906912823d01b64ac211ec02f005201ec12080f1047a35f46bd83732ced0dee33687a4848303747158d7505065f3211ece2b1aea01ac0998d6f011604d4068811f006a0f1c0fa823d05360dec3be948509c2141c28485030eb236046c48d830fde549c200839d04821242a42ce2b1aea00bc96cc07b05060a146bc913119711e9625085b50b350dee11e829b026635bc0fa8e2b1aea01ac0458137026a0344069837b09ca138c6c08d830c7a5e2a1bdc23d026635bc0fa808b01a238ac6ba806b0536034c017802900f61384078837b1b12361490281151af20a0465c437b89ce5cea14dc029005e01ec079985b01e213f46c2423d805200bc03d8d8b047a03ccc2d80f11b0a13ec6c642418cae61ac6bb423d9b1609046c6829b1af65d347158d7500d604cc6b7808b01a207d43ab872f078e04dc09a8021006a0d8c1bd946704d61b8c6bb823d050652146b98d790c3660449db429b89e613bc96c424180f6090437981708483362c0998d6f03ea0f1c7158d7500d6022c09b813501a2047c01a86e30c4261ac6bb8241073a1e9414d86591b0661c4c3680d2b0e300dc014802f00f6138427484f3094236146c0851324dd1e9608f87a530db1df40cb586b87660ada715ce2b30d5192632086490dc50346177803501a261b4138573b9b0a046c08a973ab0db61b46c580d1069661c4c39c537060161c606882ef30df00d4139586d81a20bbc01a8271060635f470b80d0b0d700d4138585382ce42e685c975cae470d2c0998383076540fe98c8d6c891f09cc180c63f2e4503461778d750602362cc2986ad1aea0be46bb82ff1afa61ac1d698530602362c0688d890a6e47da068cd7505f235dc1808d8b0ce2360c32b82ff1afa61ac1d68d6f07320bcc6bc807b005e0bbcc299131197200a49e08d71207e3614068811f2a4e1dec3bf873f0fde1244247800908024ebc6c0931f22ca361ac35cd7500f60bfc6be82f9269e35dac29cd7505fe35f4177807b07d20c046c585031b06141c6c084010a12362417c8d7705fe35f4068811f07320eb46b795270ef6452c228503f8602362c03d84fd207d56ae1a495ab2b65614627484f309de36146c08d83012e212a544c1f900d2616c0bd985130a61cec39f87df0ece057c00780172eda362c54488451b01614ec2d8078b0a307e4034985b00060024002804302be35cc3b8914127c21f9c4228d810c8e362cbb6c4e90606453aba2c07b02d95b9e8458d70a99b141c03d830b004e44c2a12c07b07d545d61859174a2cb03f4785c18700f1216e17e96e689b3136422b407b80f635d4a5294251b0a3c2c2718d8310b636048b28d8726b711c4857516580f635d4a128d851e16139c6c482111afa083c6b68365040a35c4105935b30b6178c0be986d23e53c2ea128d8503d23c2c6b89851197253346be820d041208446b6935b1b12177c8b297451b0e15840b08771103215eaba2d8511972216cc298d80a2cb216c6c0807b1aea03640be8d8708e24592a66d4251b0a616cc288cb92e8a3c2c6b8885b1b0201ec6ba806b03d203b406c82ff01a61e4cc358d6d041e36242ef986d04525334bb6586d81b203ac1f797ccb0d701ec6ba806b284a3614c2d974503d20bfc8a7879910b636041b2826b002a614c89e986982fa361aba2d4251b0a616c42d8d8100f635d4076808f011603246c18d6f081a081c104820b1ada35f46c493ed0ac211742388d86a403) (ReplayFast.packedGroup 6 0x474c3f387430a123624c2d830b0e5e35d43228857293a01e46b6908b1f1d215e1c38cb90032001402280431afe35cc8c382431f6e0d8c1c0903e8e5f52941c3c72f10ae0e1c6bc4857b0aa1cbe08981151af21b0c6c243878e5e36041c38d8b004e3bac6b8806f00f6056c18587971b0a03c46c1985b09ca14242008d8908a2177c8a587fb0a224ebc3ccc05921391cbe1c38d8b299a35e43978857070e362ca668d790f32036c9ea8dd090af0e1c6c594cd1ba91e661c38d8b299a35e4283802700de01ec07883151ba10e1e1c38d75050650ba324c30529310e1e1c382cd0c92360427986b71b0a42046bf83fd08a21f9c0368eeb1ae24f9c6bb82fd10ae4dec3ac985d1af24f843cc4857a9fa53dc7b143878c92360427986b71b0a42046bf83fd08a2452c036869b004e3bac6b8806f003201ec327885700ae090c01d86230c960e1c3798d6d230e5e5c88c81ed1af235dc6be985d20fd215e34d86490c9e35cc3cc95cf1e911f8e17b914e8f331adc6c290811ae619246c084f31afe0ff422887e122b20454013807b1aee3d8c11f91e5060e13dc6c183310572216a324c64909f21adc6c24649804e01bc00c87991af20a0c1448d751ae635ec02b82430076103c1a886492ec91e66013807b022647946c88d7489b313940f6817d0ac6136400989b289b305f426c47978a060c2c898476d80325d1226cc1ed0ac613623a9c4e524911cbe1448d72891f01ec282872f060e123ca29472f8a0a35e423280392d823bba329c17b1f61123ea7e81171ae2046c6c284619af60d8c1bb83711ada2a246be430d8c3618e213cc30d1ada009cc2e8d7930b6361403d807704f2212c6c080fd1ae203cc95f82371b121594448851514350c3607e8d7130b6361403d915f275509e665c985d1c8509ae34882ec848307c49e4415b823645d2014ccb900520346068949f1af100a6013807b00520c2c90240d180e64e92014cd71197235e40bd80c5019e0a046ba80d11afa0fbc014836302b6175c2f891f30452361c002823d8f221cfc8b2415b89c201ec2ea4029997200a4a838d9481a332e41408d7509c201ec01485d51ae232e40bd807b0be214546c392550c8e5eac6c04029862a4e9200cc4611b0200646b7802909e213ac42b8d8880531cbc6c480d10f2e090400c8d6f08c2360411e8d6d004200a40ad8d79242a36141358d711092430465c426b81a2056c8458d7882b7056c6e840d18482056c6ba823d1ada034413593ed061a35f2135c0ef0482056c6ba872f1b1208f46b6811f0182616cc2e8d851af238ac18281670eda35da120c15b1aea1cbc6c4826b30b661743cb8d851af203bc715830b060a362c6bb94670ca60902135c4611b0208f46b685631b0e056c6ba872f1b1200a4017826b03da35c477585f5197209e41408d7923d24ef213cc0ef279d09ae0ad8d7504f235f4135830d8612508a135c26b06c609e4a128d7c84f308f46b6815b1aea0d94135c15b1aea11846c0823d1ada01a4068885904d5056e3978d8902b60c346bb83151b16023406883071af2617411e8d6d00d20c4c6be81f90eb21fbc120c0191ade11846c0859510ba360a0adc15b08c2360411e8d6d023e00d422a87e5216e09c41b1946130ad056e3cc872f1b1200646b784611b0208f46b680d10482056c13c8d8b22aa32e42ca87e31b0509e600c8d6f027604e401a848e84831e643978d890f2e00646b7813b027208f46b680d1023e00d43a98cb91dd635c40f691551b160c04120827906c644f28aac23d006a09c4a5e86bb1af11d4e11e8d6d0e5e36243cb80d1023e00d442c875303f235f401a91ee930b14249e748598e5e362400c8d6f011e215e2ca8d828f331cbc6c48797003235bc11e8d6d01a2047c014802f006a01ec6c2915509f635c407881ed022a32e40bd85951b06023c3a94797805200bc03d80f330b603c427d8d848e5f00d43978d750f2e0c4cb84872f1aea1e5c189823d1ada07ec2308d810aca034408f925b0ee21f9c4c291630026115a3cbc72f1aea35f43cb879930ba35e418389848f3335f42308d81023e08f46b6879724b645043978d7503f6159403480d122c641fc6bb830d048250d23cbc72f1aea1e646bc985d06c608f46b681fb006a5044138472f847a35b439783650f2e35f2397c2831af211846c0872f047a35b40fd856501a2047c4c2801122c51e5e1418d790e5e01eca5c472f88c2360411e8d6d023e0c141848d771afa0d943b6925a848300646b78035011a023c6bb82411b050a6e338885e848319c40d482b6803309046ba94230032362c1208d75047a35b40f9808b08c23604068811f005200bc03d830b05361cbc0789131022e046c65c8d711b0a05ec27296df227a36241b183652a3e35f2397c0191b1608f46b681f3011611846c0806901a2138428185090eb2360c6c487e70802159422b4019848235d4a11801908c236041208d75047a35b40f9811f060a0c246bb8d7d073a0d9442c87970ef2065a00cc4611b0209046ba823d1ada047c014802f00f646dc00c80f330b626140788d8506ca13ec27b8d7d1b12360c90c8856803308f46b682411aea00641b28d7d236e509200cc4611b0213cc11e8d6d03e6034404580690eb21f9c3ab872f048200646ba51b788c2360427982411aea08f46b681f3011601a40688363130a))))) (q (q (q (ReplayFast.packedGroup 6 0x45b68b683a4917f171c45f557987925332ab9c4ab07e955162e3949eaa7f171c1eb907490bf091442f55298dde554ca4788f3062a541aa93c6bb07f1547e242924f0905534e2c19364a99f03642ea4ebb840a3aea3b5c76b01a5527e10f949ea3b71864a4791db0c95222e11085751115533619c9402a6a71b949a954c98dd20f3c8cc94ab0e4152f685792228a4f1c7c29386c49ec71b947b154b988325102a52c3c32e71527ea9094ab2afd5276297959f24bd526634495fca90b5f54290860aa8cf1a7463c46b18d62351aa30c4fd0a4941be1e2809d0b5e41bc16754538b6e068cb0254358dca2ff28b7c6210c4a0ada5fdc67b0cea0c443574bf997f257ec5fd516d811a45ba747c60522d90aee74782bb1b250956156825490af0e341c7831310ad50be0ae8ec2a84b3c9474d817b1a4d508ebcb9333076e0c4c10483eaa8230f947f04e9193b64fbc56d9451065e3a429f7c39525953a461958ac115ce48b40ae8e910516339a9f6c58121790fdea5583f6a7c71a3c83b430d8d1a0c329f0c56f2a7d4f266ba86dd2f054f0e0368732a77f324432648358d3a20d29ddc3cf22fd4ebe2d59074a7570c5c10885b703c6068c1f44d0381ee03d46814ccd82f605f4666484989ca21229d2c1ed04494e7e0c1926ca3a7060c92b4d6f8c3635d4349830d2886091402e82d71add357621797e29ab735742538d5a9d4b36647644e8f81320aec74782c51d4935ae07d803f1ad6474a9cbc41108b94dee011803502ad4a9e06d92a6a5eb00d401c960326ae111a96cc14f02925372964c06325094b0eb339450a53b017c942526b8b6a137a92dc11128951fa62bb88110fd21f7c3c88457019e0314112525389e217742af8457305215da924c4ed0bba173a11ec23d2ead449e0c1926d224e495a91ec1230ebd4896276848aa433078c02d81e0a42b018402e81e49977023c65d465d8cba4ff41cf5205867e5c54b2f51efa6925e728f5c2612d71479602d9578a36f042c8cec05b016d374613087131ba24e7c1af5175a4d61bfa7b7c5370a6a41e2680d6c30dc52cae58d8b2a910b1a3c4424cff99fe3404682827d1e453406143827b1a0133fe78e8cff05023c6a399cb1509e61cca7b6c0350042099a698c057010134be9a486369a3f1a4415282ea927709949c44913927634c41458f6e920f241c4898d1f0bbe525a68fcf6d050a347a483c907051609fc69785df1a553e3e0a78f8ea2c7053c9c45155ad860d7a716ce2d0c6d452621d94c8a22b1864b0f50c184be40fe0a7835e9f63085c1f987d10b5e1c327c8c41929253e3e12f93889ec716b40a093529ddf025c28093ba98bb533c7778c5c9e93145c11c4eefa99e15d46214cf38d6e33ca775c6b71c3f1ae48034d4b83fe5fe2674ca43146615bc51d4cd99a96336470f818519d133660bf817919b13aee85d85d49c875b0433b4e2b81d609ca70bc6970a4137560398a889a2b3aec68a4dd1885610fc2a896b89b2b0d140a4938a9afb0d1c6be4d91885a5f5a6c6c6950c71362e34d974a9b1353d4bc34d878d1a0ab4a1d92ac9b0b04949294d8387a2574a6c0c72520ed35fe2e0855508e65f7a6bed3612cf25c34a944d7b80420524b024d798d220a9433d4d7782aa567c9c44d7589324ad26b9c2592b4d35c612f815506bd35be05a80db021e20fc1584d6db08e16b42d48c4a99ef043c05a4cb98d2e5aba648c6df0dae0e2a4b8c4e703fa1d3a42cc317277d1f8e08187e28eff25c41e883d713e91db602a92c88e5f139c07d84a703261dfc3be87ef0e96122c00480a08c8b1c440f3448f84125c6a230c4bf27460094ab94387820a4b0a17cc05f19dd0bce35486af0a0619ea068c68f262501ee26093de80534f0c64885b71a6d006600c8387197200a46ba82f305f209f46bc8d77136635ca014c0291ae2006406880d5070e32e403d86451afa0bd4aa28d791b0a118442c402981a2045c6bc801905ea35f41798d751f22467200cc48f0032034406e80db01aa046c6c2802925b235d2247c01925ea03441c38cb90e5e35ccb698029805236041c38cb909ce13a46c48d8b0c8e123a014c76d1ada03441c384e509e613c46c293971b1600a46c4472f8486034406d8387197209ccb8880d101b601ec08d98511b0a362c27286471b01006600c872f1aea191670b838719724464b164019870e32e4c3286451af2006442cc3871972461cb16464580320e1c65c8287050219146b982431ae9191606880db070e32e414082711ae900666be872f1aea0064007800306c61db46b681f901a203cc1c38cb910b235e408b8d7102f64f8c03c401986c61db46b681f901a203cc1c38cb900ce1d3c8a7878d22820064322971080331db46b681f901a203cc1c38cb900ce006403d8d85272e046c6b88d7922920fbc9668d6f222a33da544c2431f6d191606883871972045c32249b385a20cba448c4fb279d21761a88fb681a3034442cc387244903460688d788ca7527c8f5464588c235c213cc30b247903461c38cb901a2009c1c38cb9003201ec3228285051635d46b98d7b23ca0c1c8c3824306f20ddc89d84e106da09e47db8d7f10b2360479586532dcd21666be8d8b0a0a363242bd10d04e51916013807b061603c4322838719720a141458d7527c235ca322c07b004e056c6c283871972140c6c185071b02) (q (ReplayFast.packedGroup 6 0xf760fc8175109a272c3b78def0f860f726f4c0691c7236fc6f48e05011e4b3271cc1f900d2394479c8e391ea60bd402397ec9ca3022403492cd262e39427abd487219a61ac2cb984330c539a602b909d01b64f541bc8ed32f261bcc0378027067e102454481f906c6459c906847708d6560c27184e51cd238148278f5303724e7c8ca884c9da75e4c02b909d078e036c9ea86f3004e01bc19f8a8908d611dc905916702b261cc72dc6f3133253b4325838d151246e436e8357281615541748697242d272ec3a815e86fb139427484e320a10de61bc847708d6420402b920d24165e4c84e916706c603cc0ef8e5b1cda3b4c1be8e751eae21340ba93eb22821e4411189cb1eb241041f790049eb361ec2b183ef1ffd3d5e7728f591eaa370c0da81792f710df6235847706f2396c840920d2416459c0138e6d1da604840ef97930de60d8c037913b06fa428c544813d0dba192cb6097bb1dca3d647aa8f5703e661babddc17527d62752769ce7d1da63abc6ce8e8703d6060cc3b83ef1d8244ec75c4e6daf2661b48814e5ba41a459c0ef90811c5e38f400c81b11cda388cc368e5a9cdb39acbdd8e6e86f311dc235908130f20de47118e6f1cd6158c90697931c7a0d8c0b287710fce5d7422a8e6d09e65b04739579180ae5e42c3dcec10ac640e21bcd87b30f2009c23b846b2102015c037920d24165e4c84e91671d0e3d647aa8dc31e760d8c19f910301b603cc03481790ac6022489d837927aa058c7a58a89228207e417a813b229e0c042798f5cb0f761ecb9d824300de009ca1d813b084a18bc02b9793213a036cb5393d4b0f761e4013908100ae01bc15c9793241661f484e916701b64f54379987f0c7e0cfcc3d587f86c60ae435c8df1262e3b5ac3ec3632102459c75793171bd961ee371813b151161e6235824330da440c1ad827129ee0c544cc5877835e048c07b804722515b06203805700de090c67780972d820c5431f95070a6e5a9abc8d79104e561d62b19858b0e304ac8c4816cb0df158cc29586d86ee5e4ac04c6f329da1864208925aa99f1854102860a9dc7186cbfc8bfa89a3134498e4e7f81ba533a73bc1ed1dc9223e44781eb03e639fa447c88f1ced39ee3488629054619da73ace7503e607b40fc8ee29ceb39d40f581f51d0939d673d8e74ae470a9490d479da0e21e741c54e8d8a063a32ac1c0972f2e4f9c37996b7290e54acb9195118352487294dc0952a21472604591c89ee71584b1643ab84120eac46a4dcf9ee6373c15e8f78a4b701bc02a9808950f16bc2d58a86a377016422451718b5e289a8a8d5830b5a16ac54c40e381c645c2334c52f0a6e055a071c11100de063c2db925b2792038c94d809710b219a42cd86dd22a119a60c7925b253661b433485b7040646ecbc6586d831e01bc088925b253616dc071809710b24f248a8d1510ced415e82b86b9200961a61f295db26f95cbeb5b972ea53716dc101859f0dba19f418b929a81c7038c24e859d0b3e4a5436e867ca4b716dc088806f012a496c24e859d0b3e4a5436e88850cea4546348915123265812c32c5b10ba21672c2ed15b06c1616e04682f1229d377e04680891bbd47b643c91ed2eb959ae10b966a9d7f157c2b08ebeb0af1b6c36f864cb0ab30dc3458b0cb0a31a1c423584d89320342c25d7f70dba4dd2883c3c9220d611e21792acaf8f007cbe3583d99b605fc7104ccf82fa333ac0fc68123b15fe63539312afdf5fe43c850f587a243d252fd7ef14bd5fe68a0962cafdf0f3c1eb8a60afdb129c2718a6cafab5f54117860eab0316a4ac057cf827a5372be6c3cf108e41d48b086cf2bed5f1610f957eaf870884b6e57b1843e5b727a0cf411e761ae47ae4f418d861adc7a05017a0223f8435d9016af57612c2d685a514f5291e17293e70529290672c8f4302ea3ada17fc681148d0bee17f82fb1f19274e4e98bdf1562085c520436b86d60f92bd2c6db0dc2618ab5ec1352d795e8ebd2859eaf0f0f5c8bf557387ae43c2926c1eb24994f8e9f19572847b011411e44d9820a13620b2c17d02c956563749594aec71254c2657618d025f3a164c68505915d6604697eca57f081495f56d3806a5b4ab5cc6dd2d7121e62758878ae9f1294a0f57458236518292dc06f24b55d06272928ca1c71a5c87150f385ae43cab9dc057237117be28293ce899b17bc2664797812e1e5ab9cc11b25555cb6100915eacaf16fcb2b571b8b6260f28f3c09123cd0aa631282a8ae2303fcbf7570981ea5ec29aac4f726a95c1e281974eadf305e4bb156e98abe5d82b73c1af2eb154f6391953ca68b16cc9a251b783ae46da478c47911e14ab634692acadbf0224bd156d7821e607ab6ac06f2e811e8603687a0ad970d2cb6555c18d0257029f4c68927d14b3608192ccada70084b6a56b98a6a5be2b57c1792dd157de1dd9706ab6716d4b6b534d8b4e4d32a9dc5b52bed0d261a495b2814b0294a9d54dba15e536c26d550f8cea19ec283950eacbf042c98e526788ce499aa63c10b298d43e603090f8a49b03dc926562d83e65f0ab0fc4ed094a177ca6c966920b557f615e97c48eaf01a40fc8756a96f13dca5b451580e2024c1038514abf708249b855cf862219c499855a78b721604391860a950316ec3498517085e1352509c31304ed274e4e9821904422a024e9c9d31425) (ReplayFast.packedGroup 6 0x37406a8363231211e4037869b0c96188431194dd109a49ac250811f02ce175454490191bda1aec7f24a898aca1adc81541679b5a13cc3f290b728da059c54481ed0d863b7a6d6d0191bda37a43a6877125de51b46d64ded80d23ffc703904d1eaa0bdc27781ed261937a63f794d90d763ff23e1c0570486059431f9793213a036c9ea835506ae1bcc1be8159071a1ccc8dc82d90f860edc88944f389e61152544d46d1cee059a399c0d52882602434691108c831964ba7463f84865e4471d824324161ccc1a8913b241a0df402b806f0c7e578499983b32f2e19b48b386410de637b2320d79706c653b48dc82b90a161b0c7a086b71cae4c5c6f8463faf261bcc71d824300ae427406a835100de272c71d8165241a0df40ac913b22ce0e54399850b0c8211ec379826f00ae427406a920b1cb6162498380dd01b20d4403786190c7e28ac8b791b9031e37a454482e91ce6171433f91511d4a2f9c75a83c32f9a2e8a75ac6e518a13a965558a8314e60caca644e5b9c76090c0b2920b06a2015c03790631cce1b8c8b78e5a8c83015c71d8243213a0354379835100de1902739c69702ca482cbc9916705d21bcc26b94872a55028e27184a70a2246440514e6d811a02240478de09cd715fc734c5b90ab5399e83185589cb70594389940b28825cea674c687301d1cce02b909d022a03cc06a8e3b04860594bc983950de6459c9058351227648341be806f19d211c4399858920c616cc2ac47338de6090c2eb87331bdb18fc4e547338de60d8c034864b29da53748dc811f0572396c0f68ded1ca6399c72f8e6b1ce6006417a80890e65396e0348f511b863d747a58f551e76022417b81f90e6537b60ba931723e638041f78dec99d311ec320c6411395317662e8ce89ca3158c2b090029c770d6c19f97929c7338e42b28561207538e681e8563208d37be03684f32299366629d9252952b14ec027841e93971b8c1c0c53715290df61be9793070261b4c38835a86fb5e4c02b909d01b64f54379811522ce482c0b2837d067e0e541c690a30dfe11c4889870f0e22510426f91b92e460ba488883ad2efa192a1bed79306fa0db489d8057213a036c9ea811501ba03548b3920b02ca090c03789cb1bd2135c1ee8d9920c64cb461b4d99a2ce015c84e806f24165e4c06a80db01ba4f541be913b06da272c6cc8de9848619b437984131eae37a4aab91b90d2e0ba2209c4132e2937a601d84a1027618843714d9993960df41ab8057213a036c9ea811501aa459c905920d02ca090c037866d08f60f7426b8589260e2f0c5168a990656085c740466d88b219b401d4a898de611ec32594ed0b1245bc8dc930728164bb24e5d79306fa0db402b909d01b64f5406a824300de272c1808a89152b14d401d4a8982ca015c84e811501b64f544e5864701aa090c037920b2f260df41b6830120c61a6c1ab9167241a44eca79911108f616240ef8037255a46e41bc921b2b060f746158bc3171228b454c86e92cd5272e0378057213a035406d93d52f260df41b6835714561bcc08a8165048648444e54a2b8dba5f3a4e5c47b08b2487401d43dd9b323a941ee8d9a86fb0df43e1d793067e015c84e80db27aa035403787c3109b5374096835a8f87015c84e979301b64f5437980d504861b8c1ad853524b50df6bc98057213a036c9ea86f3022a03548b3920d02ca090c037837d0c8e18fc23d833f0602418c1ad96a102ae435c2c443dd895a3b421bed79300ae427406d93d50de6045407980dd01aa459c905920d02ca01bc3b789990c960df41ad86210c4653743e1814907b91f0e2518d9909423b242568d9a8edf5e4c02b909d01b64f5437980d5048601bc32084592d6e496c1ad43ddaf26015c84e80db27aa04548b3920d02ca53b48dc83dd0d2e49aa1eece8314562a5410b8bbe86fb36740448e871dae3abc7668e7d1d960bdc03681eb0e650de634b8f4882cb015c0379081004e482cbc9909d01b64f54379833f151205941bc812b2d4218fc1ab8eb90d861adc75a4379af260cfc1ad802700ae427406d93d51cda5e4c379806f067e11ac9058a8922ce11dc840913b06f20df4c3994ed1cb646e490b82d927950df60138057213a036c9ea8e6d2f261bcc0378243067e11ac905840922ce11dcb608f571cb50de623b939482cb5e4c02b909d01b64f54379802700de090c19f846b24162a2408f840906c6459c9068477210205641ee816506f21f0c31f835b2276396c7ab837d1e8207b43b747c380ae427406d93d500de009cbc9833f0de62a2429b86e28edf1b0c7fc8ff30ede393a0b2c1592f26015c84e80db27aa1bcc1b1920b241a009c840806f1512102408f96a1025a04c431086190c7e0d5c0a69725242e05943e1901f09d2408a3e1c4e509e640b20b2c7c3109a158c22a87e5216e0594a368ee0909b40c47f586bb20511f0e25180f301ba4c843d292e30bae407c28887fb228240847a2815f83da05f40af43dd82b2015cbc9833f213a036c9ea86f3078e0e341ab806f00ae090c2358027213a036c9ea97930de60cfc1e384091da63d5c544811f08ee03cc8b3920b241a0de4734853700d20d8c01396a706024cb48b791b907320ae46f483dd01121f0c98b92cd0d6e395a3e1c1f90f86158c3b798531c751f0e7b086bb1e790f760fc801907ba37143b7c1791395))) (q (ReplayFast.packedGroup 6 0x744e5466d803a19b21c0c01d070128ae00e8a2aa1f3007487c530b803a5cba97ac01d30d14b6600e950ea59b0074afd4d87803a361a8f5c01d23d5374600e8dd09a5f00746975155803a45527b7c01d1edd47be00e91ee9ddf00747775297803a4bd294ac01d28b149ae00e94dca4b7007496c4d01803a3402902c01d2409450e00e914285f3007417c4fb7803a3eda42ec01d10b9495600e939882b700740ad4859803a2162915c01d3091486e00e9842a42f0074b535213803a60fa908c01d269147ce00e95aea32b0074af95191803a507272ec01d1cb945be00e9718a2bf0074b635153803a57a2677c01d19dd453600e96d0a28f0074b5a513b803a5b0a89ac01d2d7d44ae00e96b68a2700742895123803a576a887c01d2bc5435e00e9356a19300749095079803a50ea832c01d2895418e00e93bca0a300749b8504f803a4f02826c01d2645412e00e9342a08f007494a503d803a4a5a81dc01d20f103c600e80f08077007401d5033803a418a818c01d20c90fe61e1821707f13ec61e18fb095b737e499d4a75872e389245dc8bb14ea0f1456d502f87760efc53a4a858b5a16ac542502da5da1672815c221143d40a62738510a04f1a5c05982eaa04b02cc0f25023877a5bd2810d13505d1407e0878520a03b19cc1db501b869a0ab41d850198a5e068c71390190cd60ed280cc01d0b62068cb3c8975093e17ec90c95e2817b02f402d805d2711402eb7b91229ffb14242ea4f9d8d1e12646ba86790c4249527a3d3632fea1b747ce4ec98b6e00740d18f4726c2053c7644f9d8b6a12646ba97bd0b393d5e00e83812ef200ea7a3d3890682068cbfa921526da581274bc6e31bf300749154d5b9f1e35123f7c28f1b1512463f784909a8b0074a8b936105420e0267fc1ff039a08ba663c427221d26ae00e814f2d89265608b953092bb4cf40b649579ab6331a4a8c3fd083524fe295935291ff177c6fc48999ffa0d7a44bc15326821b84bef432d82a64d0437085548527175448340e9a16e51ea06bc41901ad039e348867680eb01d41af40e586ae337a06bc5710a7901d637094ee80e716cc9c74071ac9e3952037c18502fe3872016ccff2f96061c0be8e9704f63392015cd051d0205fc79e401d927e039c06b807300de0074015802d065a0a54074835704ce2264038807512ba0a4c7a3407180de035c073802d065a01cc49f829506ae21cc44b807112d25c9c0ba8283132901d64a8802d00e601bc06b80e7065a0a54015801d04ce03a4072807522be17fc47f847f0c621c524a8c95d113300ac00e802d00e601bc06b80e7065a0a5413380e92d3e22642c289569133035c073802d065a03a4015893f00e601bc14a8357273a0074133969f11323d1c4ab489980de035c073802d065a01cc49f829506ae21cc44b807112d2060c66f454192d206e44be40e9912e150407280d700e601bc0748237044225a2016c02d00e601bc07380d706660a541308541065601cc03780e701ae0ccc14a8897127e039403883572e4e25a411b822f2d4626aa016c07300de039c06b8333052a24fc38787130d2a1a5c1ab8951135600b436c86f90aaa59fa44bc899112d00b6016801d2cca1bf42c18f56913b3e7413e8d4491332274b4f8898a007139422b4ffd8dc215627f4c0b903bd3a260ae8e889fcb33840bc8cd09ec3054c6f64ec58d221c5271cce391d893d76059869705d93d6634a96a29eaf1124af54f5587a24f827a9c5651d613d4606080789e9344acb164f4780ea01bc016801d0906120428b86010c6211227a2c1f104493b861a0965a9dbf054ca0b97de9daf087c9f0493f81ce035c039806f06665a32497c5b90c15248e44286dd26c5150649180e9125e171c2a0893e9da70a1c69649379c723b0a491c93f1246599c49b4ec98dc20e0475cc2ad076d3a9603196289cef0a949b683b50dbe0d1c10891c3267539ce37183af2f7d266636f86db0dc21944aef89989cb70c3cbd24e578d2610e42df902e9c7742bc9b34e07885e613a48cc4330b061bf43878711123137c6b0686fd0dae18da6f6c5c10ab537a636b86d90b0643226e1c61f048618d26d7cdaf036a06c471e4daf803206bc6e14dad8d6e1b0c8054a89a5fe454c2dd9222909b024ca994443888e110c34988f28f870564698476f895a012c1fe875330461072399ce07209a12a4825465b83da07e47a5463f8112023c6d7437d8116451a1bcc0931395059ec2c816082cb1a7432d41598c7e0d5c02b909d022a05640b2876f08f5056602b824302ca18fc8c99793213a036c9ea835506ae11c490586f306fa1ccc8dc82b901e6037406a916708f2059c1bc87c302b21a6c325862309421adc0348fe905ee3d1c812901b1bee07b4277930a8f871bcc0378621139505661be81590c7e090c0b28057213a036c9ea83572f261bcc0b3835508e2482c1c687332372459c1bc82b901ba473432586230942409c81197b30fc21d1c80e8fef261e37ea0b3c0570486059431f9793213a036c9ea835506ae11c490586f306fa05641c687332372037406a83632312459c23c806f0f860ba40b38a89109a4734325862329ba047c6d6926b094136b62ea9027263240ca544d811269d21368e6902282cf18fc9058057048605948c99793213a036c9ea835506ae11c4379837d0e6646e48b387c30572) (q (ReplayFast.packedGroup 6 0x1b7c6b851eba7ea1a54b94971d0c7610fc8f549cf939e5594a978bdaa57703d495d51498dc245229dfc307277d2b6e6898ada9a8b509c6a24ec9a84e3b226add4271ab54a5e07a95fc819300c494b4011819200421bdc6dd06f561062d89840a51f041494757f1820a5fc2424c0fd1091435eb9d90d6a26b44d4bc9d4092f255e46a049790a70b16dc9c2432d8b820cb2bb1c5b52ec54afe08c92beada700dcb69573b8c3a5cea31fc08b0c7d396e1d48e5aad7b0dfcb5e56578a62595a8f9c0d523e532ee0368cbaa3ef14248fb522b812248aa95dc04b257520760fb881c9b0f02546c34d6b894e35aa94bc023252d49260f89248a47b061491e4011818e0042867c103219d0e1e0f883868e5f07dc397437b882a0deac20c70f3081439610890e4a427578490958378d2260da947c4e5251d5fc60f897f08e5b023c396475f830a1d7a6e8d3f51ba147be9fa91eea437578490d5195abc246528a6d14d2f71621e916930e939f29f44e7822115596216c428add077a2dcac42c3c107762b424fac9f507860eec4e0588393860f144ec588194c20f1455f587f95be0f1453c49f593860efc4fa5135a81244d2c3ecadd078a29dab4fc4170db21942a2ad455094203b4225969eb0f7018c2245879b0e65032c3bc35700392a8662485a9154161d65a785a516b945261a194ef229244eaa66c3d7299961ce21a842329de40cc0db50578aa6156c29894ee9b5b36b482b586fadee45dac36c653076161a634e9594b0b30534298903aaf27054c44b97df04ca5e4ac29c1a326f90cd616e8334b09304ec81d98458072103c81857bda4d659aa88ac26522292abe4cc84592275271e2d589c68037006c3ee841e952f2a5c2d285ad155d2a5e62385a9153d22bebde88af152d470e10491c2b0871b8436d946f30ad60fe999898f07d55dc6a79933303365dc407858098906121422c8448afdb069cbf2859d0dc25c32bf2c1a70b3d5f3eb86937cacff0974b634c2d97b616945e44c21984259fc61657bfaade376424057bd915e2a7aaded78b2b7959560d49654aa230d3ca8857bb877a2dda5b0c435084644ea5a1c15300e52cfe59f8b430b562d325a9cb610b4a2d4a59fc5a70b4a2cfabdcc35906c2053c89d57a793560d7a589c9ab22760d6a55ecb1307820eec55e4b1396260ef455f4a6794ce2d342d48a64af4b018401d4d3586b20d6c7b68d349ccf0d0c7335617ac2e40c2531ca63167e16bc5324a638b5a16ac531544bb08a512c62257a18afe4d92bc9c25d20655e462e081532e260cb42aa853320755de634b929eae331864b8c57478b625e8a533c5ad14cd06961c081a526415cf6935864cad831a54130863a8c5f18bcb60573b8852613ab97d6a102ad136e05584daae4b017403081e6ae471864a4784052b91593e215964eae3310e4c2754ada95a12d2b68d69925f954ce3879532ad4f5a9c61785ab188d476eb0591db08e65ade47987130e1e582ca7a86152da218428edc8f30e261c3cb0594f50c2a183c23391daad631a54b584c918c3a5ada42bd84f1cae1b5c36f86dd10ae04ac0b680eb041a3242b8ac32f05295bde06d80ef0a455bd6888864c82b3056431b56d1aa1a476ab27c619087e593ab5fc26f0d5951868889460a3d753bc8f54559ad7e5ca401386330dba1b5c2ac4e43a7ce390ab63c02720f248443194c918c3e09cc64856c588d61f0ca4756c394fe085c10f8a3ead83151437156bf804e18ec31a843f24215ade30f94eead6b54ec2ea4a978b562a5ab53c5a50b4e308ab4fd4e10a025152b3fc5ab1889515629785b32f4604b42cf41698de60e2c1c6826f02d25152b35c52f0dc5593e8199216ac5310d424280550ab505660ac847eac1b0f7cb0643e1868e069c1f083b2ac1b0f8407852c187160e3c1ef92c0abf70f0456a55f380c64e22af5d52329e557a619f8373235b46b40b650c9ab064322af3c6dd0c46578e2aa94ef82aa53baaefc4052b8d576e2ea95af8416167a94ec64f0c9a1414b9e44d589aa4a7426d502ba0563032ac1d7e50aa954ce38986148ab343e42ac553189f24e5aa87c509061603c2837c68b20dd53be0a6803aa9bb0c948cc4f638a563d8a9dfc6f306120c2c9df54bf880237baa43c26d2e41201e2d285c72802200c4034c218b4e1694610487f8d0e21fa35fc2f512e11af635e86bf297d51ee1c09204a8db04ac1c754598d12513e19488aaa89761142d68aac97df0f0cbe94a87825a055a542ca85150e2fbaa1dd79705292b6e1a08f8f26da067c56d541d83460d047708d5b04224df2a0bc25f00754f8624f8674a78302cc2e181e28e6b057419c83d70e6a500a5b7c3d720ce45845b790f08f6f0574ba347358f6e1cd43de8b6f8b8a5e9c0c794e0964b18844428bf28d4b1a9435380f091bb237459288dd07ae2dba9dec6a528ea13fc989539f9d8635540bd8f4ca7334f6c15a538f80ca40ca15dc2bb02fe21ba9b8d0330aa940be1978f329133156444c85330a62097c12c803a919b23348178b6ea6af5e847db5349840205c29a1c0dd01da08ba4abc68717e5252e4ab894b094a12b4664533d8b82054c1968ded29de0194a27532382a6389298cd7cb1e7946a68d482eaa62f548cbc7530f9e265e3a986c2092bcd399e9bd835e803b0074733529b803a4a6a426c01d10990de600e83789397) (ReplayFast.packedGroup 6 0x52769a0993d2939653690889cab297464c24159498d2618d2ca3d16724160ba2c9dc409327556061e19580b23364649c45939865664e228cc3c10a3118ae858862aac0b4854b0259458b6e06846bd5943a812054c44c843508466506b89803a95e3169c2d28af08807100c6f7433580ba0cd2c9fc6890d0e2bc2c9ed1351dbe5e44bc983510c5d441e1dd9106aaf755ec63b593bb0f629541af5939864e2b928f5c26123d564dea02932f32064e52557d115155d28ae36f8a2a92e725cc1a88d1cb00309d4a7b9800b26b1b7433a593387925292af5cd7106b20964af55931843e441ac97c68d1b8609d2c96cc6d156e087c5f3530da3264c3484e592b8d121a1c57b49dd8d121a1c4ee591db23a2a0c1df8b7c8c2749ac30959298d0231dac93cab70b5231b2c92c0230169648eb3e951eb2432ae42d78c38a94f53d4afe83f49e5b529c796591fa36e479430a591d87860eec539591b86824e249b681d11a3d6466c1b805b1a3d645eb938e331a0a05dc7404e1982f63862a42d48501da5f529f0c05b02ad45ce8b996010b3537e676980951bf24f8401d59158a122feac89d6db27924182c88c689160d643e2d28b9a96e72ddc2d28b72b21b16ac5c6590b842e0712688c68915c5236646c8d10b1cb049440e53c9851e063c9e44ab3b1ca642c1108ab2b1db34240bb8e84b1cf639cc768ae4b2172854c728a82b21327542d48a42931f03ac158898eb20f171434d8922af9f068cbe78ec8b20b3c4c9be820d076532a6998983e9297252c0c3817d19d5252e684817f1d0909ae056826a87bb32a44a5817707b9310e61585ab1885640e21194eeb203153c22358ff97da0f0c55d58fda96a17c425e8598999b333475e82c5263163ee34e8a4eb1f3246c50a58ef8d122c32c6ed8dd13a959862aa86d92cc15846c7b98ee888f62c4223530d8a3618525b8d4cf045e1852331c6290cc52c9e34489de887f10fc9864b17962e0f5c1e88b70962f2c5c1e78b26aad342ecaaa542789be55a426e46639bf2198c04a8ed29f9f104485996109bfb509c1c0859a857f3f3c7c082bf1bf963de1de83c116f963d650a83bb140963ce0d185b731e314d424f859eaac303bcab058ef95b20eec57258d5ad3e169434e8c6ead3f1a746294f7b8c463dec325466f91ba306482446638d5237e4337866301c26352595c6232d3d2c6e59583d716362dd2c76c3c107862972c1ad83505cd5aa6b5483cf07a22c62790c68f256a3c8433a587d91ce0a444905375a6ea61f2c75cff905063ed2c74c6e5145d639e1e283c11505639610c821717c1638e3438c36b1c340ccc3c58df82fa3adac6eca43043e2852c6dc7230e01620ec4a9882a4833c4c92083b2b1b35b0c50858d7855e0bcac6ac6271da642cc35758d3892e4ad2c68c1d709b95b86b70859ab0c70b94176869130c5633e34782f2af735ee412c825f1625633618a867cb1971854307811b09f61482c64cc19318f1aa448958c5a716098436f97fab187153cb9f56ad860e51ba732cc191225358604e96ac9a5b3af413e8d60998335041418d2c8a8315044394ca99952330473257c784ee0a529c7c3132f913716c5d84412f8e49840a9832d271e15526cfd67b1a3933366cf8ccd1b89630680d83f4b17f18dc716861f0c3a26aac5ec4f90a4962ee2e085c30881285e50b850f143962e621d851cb16f09d414a4d2f9c5a0554697449189221d62c5ac30925c162868dc968cabd744ecc504f7b8db2105a33bcfa902fe3a6a179c2f30ced3dae8b595ea9e430c441574ed38cee19e404b8df89a3b3b4c7908d1d05023dea769cf991da63daa725c0632e5d111e031844680e3392c14080709c97392c0bb8ea0b1673d946e982bf1f19594eb298446b16300dc0128156a11f036c84754218a3a508473555d185a257428e2d1c5046162be20890b3272d0066020803f003162b607e8228b157018c0328360b15313ec30756178dba1b64b0b58a78d3250ec172587784ba0994c3b58a5a8a234c41b058a386be1b842ab529f89924a7ac50d4ef06b5627e3aa8ffca2bb03bc8ae589d8232148ac4dc35906b6018484c564bac960632c4cd04b2431620699c926b242d30c67ae9027060a618a558cac50b4a2b22528ca5131012a8655085a50b5a2ac2612cc250b56169461853f9812a02449fc57bb812a024417553f5a8ba349a8dec2610d2e0d7c9fa86df23794fd613093f506be455436f9534abf75eec1dd95fab12f1b7c1a283430c7210a421e803aa5eb45bc97a803a803b16fc21c825d04ca0072579c5ab15e561660808078970b169c5c2549384c24fd4a498359084a10dc89d571384b245526e8cdd127ea09848f7938b2e2610fc89d4e6bae7640ec86b40759cd661cc12c8074af775eec570584ba0f23632bfbc3cd30965fdc21c98592fad62561e183c11379624e130843323dd62461959198b11f0f248c2588d8d2610a4ad9588b864e2b7ac44c9792e533d744ca9026a4a3433c9284edf9dbe5024215914caabf0bacaaf82eca61b10ac89d52f5833e4c3497a4cefa2325e5c9994881910233bc65c4c25984a169c62455fda7ea1a5431a86df1fd15596953904caa5f029c07849c78b5a271a9bac3c30782295a7f4d62f22bd3b6e0b88f13245a03641008fe894a30f0c1e08a5099234dd41e68c911db547bea1f91ef1b1a)))) (q (q (ReplayFast.packedGroup 6 0x4e2c13086951ba246f473383412abe017cc1999849db7131c3168397272a3b6ca7b863106a24124a10866f87ca1aa4337542184ca0cbccc5504997f23f9639183b89db718b4263939516e30cbcb7980c9316d131e354862d2de60d5c26391eb26f61d7e13a8e64898f18b41ab96f3072e0cbc5b884c70e46508401a98b6898f1d7cb9f8693098d1d7e19796f30872154428e948509f61d7c2904b71865e0d5c31696f3072e2dc438786f70c6a1b74cc04b7186ae0e5c5b8973f0d264e825b8c32f2de610ac21c85490aa251545b88d89034e659407797c696e32dc43afc0db2f8d18b61cb99872f261d7c37c8587317e5a8c132825d06a218b23afd2ad330e5e4ccbf8fe5072e1aa4cc4875f1db61c8c1fa8bf907ca19ba76dcfe529761474bf485bd03ce4afc41186fd09ee1b64b4c475f8d523f941979793072e30643af872333051d7e6988265035a3f94a5d8edb28a60f9446e90452092398c7fd90371ab23b1c08381210ebd6626cbf8fe5065e661c9c4861f0c721c4cb249984b30f65fc1cb99870df61be4716835100e666242c3462d8c5a272acc4ce2d04ba09944e5862d0771661e95686a932fe3f94197998704ca0974cc483511a6253dc60c998b07ca23747fd828d1ab1662e69899051952036c95388eb138a02d42a05989a066155acc3d97f1c59661635483e5183223747fd8f89050e3562cc1c3f517f20f9446e9048b2ff0d5ca28839732fe1be431d86370d2a1b741979981aed20a52cbfc39706ae37c2835c69320d559268b3964901053f969c582610dbe3632475ccdf2d0e33e447582171fc965f6a288d312de638b2cbdd91710e625a4146828302ea3392cbcc3dd17e965de71e8d0b02ee3a1a5d7c219042e2ebac98c9e7143a281c4fb99311389636e37898da9a93019c0368d48b2a31c44322987d83ca07fcbc656ff89fa1aba87dcae321f62c1aa6dc6d929b518ae762862a92873e8c2788faa92435bfc04a89431242239cc3e83cf32a161f6c3e89baa25f4d3c89782e8b2e714143084159a2ee0562772c261259538ae378833f220638ac12e92ca9c5f1714cb9435d867e1bc41ae9103029a210c9654daf9b5e3b946d793eb1c5d65d634a830d2abd5b8e9f396e3076165668589958b00f07fcb7e55bd8de21c8c37f52e58de24b9211cd55704712a062d685af18a25e8461b42398a2e2a04349842f2b7a08e2a80c4952a0156ce34d958f8c362212721c2431c852a9610b8aa4885310a421e912aaa0314d4ad985b525be16629eac6f32b1d31ce62b85a518e54b963919500a1d309b4c03435d867e0d748818e2b04b24b2a49cc93921d244221aec33f32ee65d41ae8f6d10874b9442193d5071a03ac0b65977867e4b2c881814f029246e497257898bd65e242f25975a6f638ae71596e328db51b49724e2b871a0e2c71592dca62f4b7498b597398ce1c82cb8cebb32e165aea9196e0b00f1bc4a6dc6dd0dc2601a8a3c0af09ad2f866639147087605442ad4af3979e16945f044dda15e536c26e4af195e22bcc57c4f218b663c82cacd3db306959e69b188851aea5e0c73f820b25353c8629796e099ef1a3c9b184992cf120fe24c883f28863c840118cf6b22b1a94326558fab1e04ac9724bdf979a16945ef57f9b0462542bb1c2a32be95ad6888973caa730a8498852b58b562f1a852c5c3015e54e2054c68f214a19d495a80a9253559e6c8a8674a8d302cc34785c32e52409c7ae897903c60a7c15192c7025a0ccca07946909bd3ff691586dd1ff9125e34785c32e624bec24b97b8abeb16dcb488f5681cb039468a4cb98eaa056c8e78cb8a9ab03c428995f4a4571264b3c4ffd8b86126444297f52fda3ff20d2c1a522dd3e769b2857f1f3937a615294d51a3e37a404880b122464654ab0922a89b75564c839520855b0a94c1f41a5855a4652068c6210d1e16d47a396b509325d8cbfc80d11aea0a8c01d81a50d4a144c26d58d380ba0d7a20bcc1f082d5ad6058843128853e7624c868f0a5e10b49a2978304165ad27a3c2a5266a3e747a35749854a5d24353983e84ab0d3412a57cdb2b2557a8b8c621242d4066147905e938f271c8b889c88c534064a8442558c5209526fec5b71bf95c4e0119712834b00840d25227841a489a771c68d1dc557f613095fca3df09848f7437b8a060dea6f4c62731a5331e2988cc6923337a448c43798dc20de242bc43910ad201e2b9880682d30d2c0b4541b8d0e506a336c0930cd957a61dd97ccaa7f1ba4a9f541d9a2650727b1c5711ec547ce2df91f2834b037c0d25227abd2489aaf3c6252bcd4cf6bc8933c9eaf65ac7ab437d83e60df2771c0ef1dc522fe37488bea4570434915597183fe5382837c32720dd65beb8685d4b2db00dc0a49154b1cb13d4c72596b8126025c2ce5969932a1912051c0fb014562a6c548614b2b3016ccac59678a5e01cc97996e0b2cb17542509344ad3b5a748d58388b2c710dc212916eb2c30a3cba5595f8866582acaec11305d940b624c88850b6a35e45fd850901da40b2c1bd83700be347a25bc5af096d4d9e243869b26cd656e3418fb0b2b360d48ce80db056d187e36f861d0c3e5e9acabc58b2cf6588c68e5621a7ce5882caac5b10b3544262b99108b2a7309c04e8afeb2a30c947e4594f82920cfc12c89ab1f6e104c97d4f99850a3e62b1fc0d92c7d) (q (ReplayFast.packedGroup 6 0x194a7b96f3072e0cbc7b69653143e099c0b785ff0492151218cc409098e0c64072462f83ce601c0f24319b1765bcc1cb831906be53e4b8a98891b8a1bec76298c8863362ecb79839706a6054c964844101921bdc38a82750cdd093eb518605049e0b8c983424fad46181498384cf2fd103962638409049e0c6412c825f01ca3c4cba68dfc81cb1024263824f06ae0c64357835129ee0e5c07286fb0df2161c255862e8d5f170444c462fa9ee039412f82591a625a8c2de979b05c60b7c60c86a903ce25f430286af0c5e2882357c8dd07ca2fd481b84ad208918be97a8c1f32f1039669885570c5e2fe450f85ff01ca19f695096fc8c5f34c4b5182df0bfe287a18cc4c70812093c1ab83511a6253dc1cb832f1eda287c317816f0bfe1be418c949d0b0d0c66a7b832f0bfe1c8cb5185bd04561814c2988dd07ca0c6491a8c190d5235641428fb8863316f434c9605039e2fd41ee866b093a199418c904a8bff21cc2ff8179030a339c1418ce48bff01c4660455181de385a127c2bb112e0e5c12785ff27120d7ca7c85508bff0aec1278897072e0d4c2ff8bf90b0e507473245ff85765e6c3548c1912265e5ca7e8a13076223742ff45518aa218ae5fc85871cc91546bcd98c8857751442db9648849f0cbc127835f29f20a52127ca1f065e225c1cb922d1d220a54bcb8277142609d406d80eb2622237412782371296161c7eb424f865e0e5c748829504ea5e5c509931111ba09dc06d824f2f020d4cb5182bb0df21544bb485ff18321a3c33e8597288d17fe7c482891ff5154619781cd0456075c9be88dd07ca38a414a97970a9721bc1458f7085770e5c391922d143e0cbc37e86d905760a54bcb938f04ea4c4473288dd12950aee1cb8e91245a0d4c50f832f039a08ac0eb937d1cca50ec15d45458df61be42a29174888f1c8c83644098bfe5bcc26383970a961104223855100ca565c1a89653006e10240b786f70df241b411988eb143d154622384412de6032413a829523ae244c1af8c190dc21b7c67b454b8bfe5bcc26383970aa20d5c0328351273a08cc317825920664e5437d86f90a961024315462fa9ee0cbc7b68a1f02de65ea2a8c4c70bfe5bcc1cb8551273a08cc1af94f91256287c5d78a7e8aa3131c2ff96f3072e0d4cc808063029a15442a4862f0d5e1bdcbbc8ec524c21aa43af462f8bfe152491684c72de60e5c1978a1f1d2218bc14a97972f92036cadb82bb199918be95397c68bff131c317882312e60d441ab8587072e1be437d85ff1e265d340b7813732a917fe69894f70b0e291c51085ff32f60b7c1dc45ff8b0e41b469886050bfe4d0c762926528d665e2679c3b1061260fa523cd3129ee0cbc50f8873151a05045ff49738c5e208c523938912e6459c041808101b60364088802107c606ac46e8cf292e718bc4118a47072e1bec9c488dd07ca25cc13b827501b603ac9538023006a00e40d59713016a33ce4328a8c948f0e5c37d945126f609d44b9c5872e2a632434883b891774a9c84582949047208c1ab8072904701cc1cb862f0df20d4ca2881550a8e0534357d7691d2e6322337d76b052918be26383970c5e25cc69885570d5e1c8c1198bf91176287c4758f6b2e9a05bc09b93630cdd1abe1cb89731a620d442ab86fd0dae208c35790e311770e5c2ab82330a3a28844758f6b2e9a45ac46e95dd18191abe83686ae904734c47b688bb143e05bc11988ea8d5f34c4a7b8a21148e1abc475974d02e25eb430646af91ba0f945109343254e208c357908b31d64d24c1e8179030a33cc6764a47944234c4c8288eb254e60fc16c83b8917734c4a7b832f1eda05bca1a88bb2f5e287c4759343254e291c35793b507ca23746f498cf1832398c76381771ab137a61098a8531d64764b434a47a6864a9c3578ca9148e2b062dd9234948f4d0c10997af117650d41978a85104636b4b4391d90e1a0f443e8919b1581155e2ab855b0db21c4437e4973872e4e24c51897306be1b6c37e870f0e462fe4732916732ba020a4b9d8a327120e5c1978de917f2291c37e870f06be399c36f94f912e6020c06d98d70cdd37a639186fd148f1b6c1af462f872e0d5ca28862f265e4dec13a8a470e462fe4732906b1bd26322523d45126f609d45238bf91cca438c835d919319139961f288dd1f0e0a2c6aa4a47a6f609d473285b120da5144c8f98cb148d3996a2883b9254e4d0c35786911cc918be1ab932f065e51449bd98b68c5b276c4f395c5140d131e31696f3072e131c31786fb0df257f4a5d993d065e580c863827510ba0a52317c4c72bfa131c1cb906b0d1a5a8c30d862f0c5a53d4132825d06a246f438886f710ba102437192f50276635c07595d4a37b1a344ba506b898e57f431784c72f2218b41cb86350c625a8c1fa8bf90cdd2dc68f495548c6b187c1af86350db65732317c4c72f2218b41ab95fd16e1131e3168397098e1bec6e898c50c5a131c1cb86fb0df20cbc317858716e209941a8906b259d18beb79843f0a8a18bccc04dd18a9e630c8358586898f131c30d8dd104c25fea824c0d925ed3746263992f0d1a186c31696f3072e0cbc6e8826504ba0d441ab9049046646f4c6b80db01d602d40b88edaa37b08cc1979905237a544473551bdade650e476d50498d1a3f9276dc54132f627126e8d4f5098f18b4b7984c71db6) (ReplayFast.packedGroup 6 0x5d4749466f8cde3e1a509ca7f2d8608645ee49ed81060204a2880d9004205cc4e2c9c502ea05f473049c59c42060c76149a3b2fa263eb62944092e73cd41418f2692971c3c19791b30ca60baa489d21529c524060548ffc91d71b949d740a98b6e1a3c24c922b2fea5fb436e90850151233693f8ee3276922ee2b785c70b4a14acaca967110c621a4401882d2c72500244bc6e52b2521be2199792904715fc6c8475f93c20a4450247558c6a59a4a6c42e3afd20b8c84246af895a42243a9466f82fa060c0c38e931c825e5468c463589c6129482d462d8fa65362315c7670fbe159427889a32965184e0228079302e03f47944611a4ca58122abc16f02e2008406c909c8a8b112c80444c7864e0cac4ec444b9ca23acc2af8eac888b337c67c84452d5e060c670444599f2333c66843dd86560c9c56e436b93da0f44506434599fe5c5a196c94b273d093e2b88b1a84933afc71c4199941628d2016c02d1a39039614f82ea81930e5c07286ef08960d144808199327a18640648351098e1abc37187110e46445cc2495d48193032431a419988960e5c1a280e50332093c48086ef06a20cb4032866f04ce46e412486ae865b5f7c2ab86dd0df6131a127d341112e0cb44cc950d215e4d120ccc44b072e0d1448080e50dde0dac1a8819907ba161c37e8711049d0f7637785bd049f33bc35786210c4a188c36e92f51f1e263c65480ef272e544c868864e83330e5c07286ef06d634c41a2844b0332161c37e8711310e0f720ccc39701ca1bbc1b583512762112c1a289010e4616f426386dd049e05bc0cc8170849f1bbc39186fd049e5a8c36e8545088a111c857914724bd111646e96a305be1b742de83e51a6206b43778545088e497cb9280af0bea111414686111bce3fdc95e8ff0888b34f46758d4f088a355a308c28d1c9e05dc75545458c421a6412f82e32df649aa222c5650aa10f761f288dd0632287a16fc2df065d0dae1a2839701ca112c9c482bb06be0f742c3836b271223741af8999215e1b8415d86ef088a1514b56854b917634f41458f768a8b615c14a8507234d11161af86df0dc20aec377979b065e0a54bcb98cd28dd0f761cb86ef0dfa1c8c31543b987ba2c5a1a2c39701ca1bbc20486fb068a131c36e86190c460ee42a28065088a5de492f454588960e5c07284090df60d14263861900e60ee2263c3510dde45d435796172a0e03bc9cb43b98812161c1a283511a620e5c37d844b01ca1bbc1dc939701de037407693432a0e05c42a285bb2b0a47f476d43b981ca0e5c377844b08121bec1a283512c2e1b8c3108d3107723dac677864f22221d5411795132666434487982d11db50ee62c38d3111ba2ec42d883b90cfe152c22398fd1eda05bc30984c70c21184e2fa976f32a9152ea1a88cd150a4764545821713ee64cc4f34345868a0e5c204844b01ca1bbc1af86e10dbe26640398405263e5724077946e8a8b4e5ca98997281931bbc7169723019209c418a80ef263e554a1a2c409089603942a29389068a161c3708999215e5d1a263c32f0b8a18b419599168813112c1cb80e50dde152c1a886fd0e221024b3085570aaa090c03296170a6662ba204c39701ca1bbc37e87230a9634c42258bf9046610242638f6b11d51546195988a8a330c9428c454b88960e5c07286ef27121bf4388835f0dc20d144cc90af2f4515161af844b872e03941a98357245a112c30986fb28a2053c0a986ef0aa21d7c37198450886161cb0586ef28a215443af97972d46053ca1183e511ba151441195312aa20c548bb886f0d1e3a449d1854a90471bbc0a796a328a21544a11854511ba0f940a992c90ebe1b8c2de89732aa2244c18a9235239e1ab441184d692e742bc9cb850530ca4bcca2649138dde1d7cbcb96a328a255448188315006221bc48994750d31244e94a904b0b8a18b444c88bb85120a3468c48999e6a3aac0bd8d3c90df5e6c17291cf0d5a208e0e898648ebf1b7492d80e128dd15169fb976b2d5a0c1c4d2833301ba08b408d854525291546357855124b51abe37198452b91184e225815328a20d5c1a9839701ca1bbc37e87110e46575c5fc925b0dc66114ae494231cc915162c98e14889751441ab8545089515469fb82948a8b00c4070827101aa0ccc14a444ba45a0d5c1a9839701ca1bbc2a286fb0aa2112ca1f81550c2515461ab8dd12c15112e2c398b11cce1bbc225926f0bfa52d481886e30c4263f42a8945123ca629a2a8c32f258e046c2a8444bb202161cc588e6728a21abc3af84471d225c54bcb936f04e20c5499980db01d603bc17792a711ba56dc225845d1c520afcb6f8e751bba3f447ed8d0327851d7ec588e6728a21bbc3af82952f2e09c418a80db01de467422e82e50c96188434c475f8772161a357c5873162399ca2886ef2316572445d862107721c4c30891df2539152e714854a8a8b0d4c1cb80e50dde1bf438885452bce59aa2a2c35701ca0e5c37786fd0e1e23cc3918e6728a248b45fc8233098e3af42a28d2d050e462c98c45459a1a2ebc54540e5804e0392263ca1d138a28644f38a0714360f4476b44098466237446683e51e9a3554730818110aa64c218cd4fb307a06140bc8cea81cb131c1cb840901ca0c642a2866f86a2019412c866f0df61be425593568cdf62ec6e28be109561bdc942454586ae))) (q (ReplayFast.packedGroup 6 0x2dac55c801d0b5a31542d48c713242208c60d401d961e2fac5b58ab907860b045d28325003a30e404e868b065e26dc3e487ab102a3584640825730064e224dbcbeb064a2dac5268ab8803b2c3c63a8beb064a2dac55c83c3065e1a2400e825719223154be987c91499007663a8beb064a2dac55c83c305822e944db8cf90dca328464d8c5506ae007267cc6892c7933de1e3919499e739dca8b4c67abfa0fd25b5cc752bfa2fac1608ba518ea0d04b1789b7161e1a245b58c3918ce0a3c679825704ba14641e3973b22dd33ce3498fe898cf2dac61c82c1174a31d41a089b7076e067c7354b6b85822e941a08b6b051e068c1db4b6b98ea1a245f58b6b2ba614643e3825720ce44d46338c5519cf1b949d64b6b878e0b045d28beb11f60f445b54c6785822e942d58c551c5e5422164c7110e1e029cc0c8d3685832fac4db83cf0592095c1608ab918ce2c3c63a91350c3e3154372891b0b56652461c4c6798ea0b04afe8ab885830b046798b0e8583319c3e390670f921eac0d682c1324230e45f583cf07760c94345809d18ea5ddc16586c7051e0a4438f8d8b18f1319ec488bea858331d41608ce7161d0b06164825717d60f3c1dd94dd0f921f1c63a87bd20ce324462a97d305821a141cf8c790d9e56cc38f42c98592319c55c8cf398ea339e5f583cf077646143e4826123d63154be9868129ea31e2633c2c92bfa31d2164cb0f17d60c94a6e87c90f560b2463c83cf077620dc1478c752e961a6c63395ca91031c343e88a4c8a271a5c28990a51101156621c86930b7e05342ac4a4d87f22932156c2ad266e0c5c56d4ce1a5221a9266fc341307d33461a08cf2926f3f0480282811ac909261248936999f171cab19594999b014c9229084827b1b7436f813c98171614a9e85173245302685393aa980f4844c274c05b1de4782601c21120a12fd6b9d914c97c35e5cba54bad932603249914b358dde1bfa186c61b2a2a0a941868d75306d2b9ea8593ba8a4f149c603494d872a0322293cc05129a149c6058add867e1bcc30c83952596097413289ca94ff1bccb278347259d149ebfe8c0b175a2b9c19386ef166a29fc34d80c907821a2437f872318061bac1e893b3295e177c2934a7f975a2b7459a8a7f15ce2f84b398c0897c32f846054add98162b745f0cc05175f38ecaa94add9812302c5d6839506561a747f7832f14ff5ff46024a4781921bfa520d6772531286e195832715c527b62e29954938b2edc1e78b82916f098c12d803a8d5f006403c46ab8b8e5322337cd47050a3e7a31bcd09050a3c9a1bbc44b20010d2e1a5828d050a3e521a5cd3d050634a2180c10101fa3d2a15dc06d011e13ac8a7408181020d2c15d8289050618dc1bb87c313da4ba418043779ece0ddc50d463781020a0c14491a3022a0c063618f850f863eca040c08106960aec1809181241627141bb89ed04fe291a180c08106023fe40c198711c9d09ce13f8f768103459c974911f010211c4139920b1fee379c7f88ff3020a1394357875304325bbc3f04273810211c488f92e922ce09cc7c28dcb1eee3e0c7c09181095a3904982874922961d4a040c8b728a2020c0408e4f01b200840ba816d1d5509ce15d92e9069609cc7fb91811cbe05d47608377072709fc7d9427388e2447c8b382732302379c7f8876f1fe509ce13996b286970aec139839686033fe40be8eaa8577459c1098df306024ba488f9011201a12b415d8a411cb24c143a4914b0696020c04080d9004205b21a5c4710ea6403a15dd2e92022015484e81130c6d09ce15d827306030e4c809818330e23962139c2bb14fe045480891670cde044cb788df31efe447c80692ef095a1d243ec827328a211c480783fd0d5509ce15d8a7f022a044c10980d901b629042ab816d006a0d2cb52813704e60c0480b4a7f8576459c6f9866f1efe020c84e805900aa403472c818320264ba42389011201e0ff4bcf466f8576482c02b909d022a404431bc6c31fc10e4ec6f901285770e4c15d80570f8634c484e80db01ba18dc377846b296118de02b909d0f861bbc31b8619255a5bd231bcd312cce1bbc8b382130c6e1bf44e783570c8918de02b909d1a621f0c37784710ca2193c310911085770e5415d42bf85123fda15dc3930aae0afc50d82bb2cce020c04080db004609c431b42bb8cde0afc88f83932c16273c15d835f08e2266215fc66f0726447cb0592e9004e1bbc8b392c328a201548d1918108e2036c4cc8a7f0ca21884312926b025a61ac15f4a7fa586582c8b39797057f0b9487d8e29057e3f547e8876f1bb919be1c986ef22ce084c37e870f0e4623cc4e786452302462453f8add1f0e19bc0be83771d252b761448ff902fa3aac1ca879a94ff0e4c37786fd22ce1c3c109872311e6273c3229181072a2b7433749ed9f6a060c7234393872a155c1c989ed2346460453f4add84fe0a247ca4a7f81b609dc53f8f77150b09fc7ca4a7f85060a247b349ed86be286ca7c863784fe18da1c9c3930426459c1ab947e8c6f391c0ba8e9c8727084c50987230726015c698909d0b0a045430690ff06ae5d344e243939426459c10989ed0df2447c2c294510106020406d80d900460084139816d01920e4c36f834711aa18dc4328a8a93db284c39186fd0de227b42ab89c500aa16c49864a479f0e060c7204a1b9c82) (q (ReplayFast.packedGroup 6 0x3d9472297e1048a5e92066cc211f4a03340798c531f26045c7928c391c8a06040dc8c55a4f25c22629c40d05ee0bc47d68f8d1d1a128c18e883c987330847d288eb1f4e139c07980dd1e4a30b43a087430f261ffc28884ad1f421a8cbc5931f1f5a18f47d485972eae30ce0d88ee8985b01dc06c8c2d2e1130864758fa709ce03645f887fb0ff21cfc3f5874718423e4c08681170226374c7928d27094e4c14b848e45185b4b74a124c2191d63e9ca6c8fa1051a349c06e840508d611725fac1092d192fc64758fa701e614442538dd3021a2f7e3618f92974b00345cfcdd3172704345c7cb851f252e1e03387fb0fee1cfc1c3800300f12e1647587598d863e9a006c8eb1f4e3eac27380f301ba02240068e9b00d207ec3a787590fee1f1428884ad1f42173c2b08b73a63e3ea2006c0dd01b603540068f250222522c578caf11a4d26768e495231dd1003604488eb1f4e3eac27380db04262dcc3e9838700ce00040068d2702263e4c4ce8fa5094e028c24682b9058a0af432b8f6526623e324cec0671a4e23ac857978b08e21834851899c96e723ac7d380f301ba1cec3fb8511095a129c7d08fa5263e42bc7d4846b1a4e00fc7854b6b80d23a6a5a9cb1f1f492cfe0dc912d26012ca638d8f9e963f06c45584b0f93c6358c15c82bd1eca573c7c64af38e761f7cbd94af1851a3e4a558c5951dd12a46a12818125ae3912533cd271e4a2936b84879da84a06043ce4a139dd225fea918e9a91d7046c7c981152d151e7696e8e448cf34c14722465d8f1a03fc2f194c486cf139408085110ff6452c39f985e859f284c47582b9059e0fd43ce836716e659cc5c943678f3a0ce447582cf0b461c2c32e832907921ce41f882910f921f2c63987bd0f721baca5795cb2db60d9c2e2869b31aa063c134859b0dde1b74326465d8f3a0ce450988eb05720b3c1fa8bdf161e1972167c2cf11d60ae45098b1f059e1e744bf84990d1e1c2c1eb8a4d0d36248c33c85c5051e43c48cb97dc92ff1e7416788eb16e6360ca5584da8f3b1e74c3a8a13059e23ac15c8b1f14ce1e7450982cf11d60ae458f8b8f12fe0f3c1f2832f06522d4c148869d1f9241cc7fd497f96521e763ce897e94cf2ac4a7a497f91d6284c16782b9163e168c7188a9114ce10a44bf479d8b4638c41678a1315e61e7459f85a31c620b3c5f88c73085230e23cec8eb064a284c16782b9163e0cbc32b82910f3a1c94a5d8af08f3b1bc419f83950f3a3f1a579c5a31c620b3c5098af3185a0e545fa4b3f8d1e2e945f58d8092ff284c16788eb05722c7c5cf42cf986623ac5c283250e160b3c12b8c2127de2cfc5c383f10f921ef4a7a897e859f23ac5c283250572284c2d187070e166514aeb8beb167e2e1c1f885190f920a3c3d587bd059e02649c88b6b2db6063c0f2832f07ca30967bb83571fc12fae3788395067e4b2c881806117d525fe5c288eb0572284c1fa8c2512fe2daa558c49911991976148839f8d3a1c1c385839f0cba1f043668ab0987331ac2d28c4e97e331bc2d28c52973f2e442d28b9c9727284c47582b907ea2e4c2d28b9e971f2c642d28b1c956321ac25a49ab892a26aa533d90f171d23ae4758ab114cd2c2e0d182a519e52bc662885a518d92ac65098c330d2e3602548cb950b4a2e82533c8eb15fe169458548eb91d65c145f88ab10e16284c5788b1f14ce0f248c287c720ce1f243de99132c4a2a425f8ca130b461bc4aeb93ef2c620cfc1ca814f02922fae4218bbd872a0cfcc4090e928f52e960d085372f052c7e7fe83f491d7168c50988eb1c620b043858ba5283a2ef46168b1f0dd62fc42d28b8f17d60caca568c4e97e31bac160870b17362fac19594ad18d52fae05996fb0d2e51a4526825f04b21a6c6fc4bbd942623ac2d18e31174a0b04c3a4b29965216945964ba581665bec37893ef067e0e5412c8fb72f72125497d4b8794260f1c1e48ee116d52e16b8092b5177923ae610869511d65104b5348eb970a2cfc610971d0b4638c45d28b870dd6284c38581a12d225b4c2e2936d11d52e965c28b3f0dd6284c3858ba52d220d3c2e288eb961e23aa5d2cc212e3a168c7188b87a0f22fc25c2cc210b46284c718833f0de22e14b8e8d4d0d2a2e1c0d08ba5329a02b4cba82eb05da018ccb44ba584b6098cca64b878de22e1c12d92151396186cbbe4b878de22e145c3971d070236225c3c023015a3a94cba4b8583460d1ca8a83b72da65df4150994d04c63a946c64b6b96d664345c34b6b8b4a2e12475d6952e021c1c3858bbd11d62f1a587c3d707a22dca568c64d0ca2141c8e54ab9840a5bf2550c69105da490c0569762952f083c96f485f90be0c2c65c485f9eba217ca1e4a919612169457e4a6795a2169456a4a4d8dd61c2c1eb871f10c61ef4bee93c922f9284ebd58a1314ce0f443758a910e16461419587c72b96419c34e84db1541284e6b6944b0b462a4465f8a9708531a4c37894412aae186421e84290dc6272c6e196b8936f1bbc2c548b78dde1bf2440ca1331b1208e340934685830b044bc93c1025a024c86b82c112f24f0409680932e7622da160c2612e51007663a8b6b1572208c62a85ad0dca0b045d2801d17d60f0c130830d065631e43408880904700748f58c748ab314bc2d98cc72b06486a00ecb6b157200742d68c553242208c2ac8c749047) (ReplayFast.packedGroup 6 0x12c2569273220a1d2c3c986bb1f5a30247cf83ef05ea249c1138ba91126178c2728fa908e23e8a17cc0291dd206b40008fa1019a091c792812f11d63e9c69382af0c26011495e873b1c36374c3bb8251821a3e4c1f78f9f2d7a01960c98049824a3a6a014c1ad00023e8406682471e4a04bc36f86db0dc223ac7d380f301b600a469382af00ce184c95e873f1ba604340538f931ce616547c68fa509c6616a014c1ad00023e8406682471e4a04bc36f86db11d63e9c07980d9022604247c98dd3009612b49398a4d0e961e4c35d8fad18123e7c1f782f5044e14344ae8b6b14d9000606682471e4a04bc4758fa701e600a4693811302123e4c6e9808900023ea4a8684771f4601b4272804900ca070472281df008e293404f8745173e1d3c7cf82f727563eb20e0c47728a101961238f250052349c0848dd300023ea40248477022618f47c98f2523ba3e7a024c0cd01b206b4003c1b125ee3ba2000c0291a4e04246e981131f2603341238f25025e23ac7d380f301b2178c02481ad03622c7c7748fa5149a235427180a307320ebc000800727ae3e32024c1c10052349c0848dd3019a091c792812f11d63e9c93687950ffe01940248405080e3e8c7d284a7251d01964758fa70382091c79280cd025e49b43c787470bc600a469381091ba6044c7c980f325f2028403284a7080e3e92097c1ef03da3e7cb5e8e9a809304246e980cd0db61b8406a8049008e3d94722812f2da907061238f25019a1b7c36d80d902fa257474d4029848e3c944758fa700ee0abc4c28e9b03da00a47d485e30cba1d043a187930ffe48c41288fa5163e0702128c8eb1f4e138c5f8411d90aa3ba2014c2471e4a261474d81ed00ee0abc03380cd11d63e9c079950d1f46139408e810d1f26178439f985b1f1a0944014808f01163e94774813905f100a60668077048e3c94a868fa3023a04347c98067130a3a6c0f688eb1f4e139407982af0bc21cfcc2d8f8d04a21b8406c86791f3e1f8c7d68e5b075247dc09c94630051178603b80cd01e601e4a4a80410bc119e603b82471e4a54347d1811d021a3e4c4758fa709ca261474d81ed055e019c1f790cf0f1a19e4c564985819a0364162c135067e05ca157c247019a1b7c36d80d912ba5092123c0cd0dbe1b6c06e80d90222349c123895d279e19da123c9851f42035406e80db20c63e4c06c904d1ba6044469380cd0db61b844758fa72e121cec3cf8ba50946129c7d284070b2a583c774865700ca21440da8e45025e018c01d90f904a23d9487b8f8c80cb033406d80d505720b1415e8f651f1a091c0329123055d2e96b84873d0e8e033406d89e31ac60ae415e8f651f1a091c1a082ae930b035406e80db20c63e4c06c904d1ba6044469380cd0db61b844758fa701e612b45d28ee9130a4af44f181b5058a39147b2812f21f20fec7e2498581b2036c06e88eb1f4e044469380d520c63e4c06686df0db6257433b86bb130a3eb25d2c0d901b603748268dd311d63e9c25680d520c63e4c0888d27149a20f43a287d3171f16545a94a4d819a1b7c36d86e101b60ae415e8a4c96a753647d24a4d9ce63e3232ecd272e12070231ec0cd01b2036c1a0833f07c517861aa8e44895f178c0c391e322c90b0e0c3806703de433c32e40cd895e03340e0c63d1ba506562718fa4819b033406a80dd01b606547929063171d06562578d27007e06547d480cd11d63e9c2f19165030e1cf43a087430e8e1e4c3ff924d1dd2070425383ca838323ac7d380f3014214442718b52832b03341618fa31726374c0ca85e11f4223ac7d384ad0381178688f81948383044479288eb1f4e13940798e7f0bae14443fc87790fd61d1c0e08879260a00147d28e450b2a2c7c96b8ee9111e064a0cacb9305863e8c06680dd023a4f3c792411d9ba6349c01f88eb1f4e13940798213149a047454887490ef61e443f687fb06365c2439d81950a22493425384b19dd20f2e2ca8fa4832b02244758fa709ca01b40798c9f0bc2070425384b11f4a165477481b103d6088c0ca874f0796603a0e0c0f3014221e45a941bfae121cf43eb873b0fbe00fc25692bd25de5d049828951037e0704344893e973f0fbc49290ce970b042469388eb1f4e3e8c27280f31e552a467928a911a4d0b0e1618b9e8c7b0434b4642c381ba0334a868fa111d63e9c2568b851f26045c0898d2705861adc7d690871f4223ac7d384ad019a03cc31e85911f4a138c28886798bae39fa161cf250ff61fe439f8747185a19e2066c8eb1f4e3eac06685df17bd03367d580cd1f462e946e982c317bf3c9408b8f9302225a2a533d7431d350b0e044806d11d63e9c27380f303e20b0c8a78a4d1a4e044c5ef42c38586349c257c113171d0b0e0f88a670d3623ac7d384e701e6327c01f8a4d0e921fec40f85110946129c25784b1095a3e947d084071d1a3e3417d85cf0dd24fc416181bf013d293603b821301b21cfc5264a679f5a2fd47c98113022e01b43518f25011223ac7d380d9070e1cec5334bf591d61aec7d34ba5821a2fd2066cfab174a30847d2840d019a374c084810d1f260bdc1788fad1f1a3a3405595cf2929033606687490e7e2e147c9811702263c946939709185a060472240cd9f562e946108fa5081a03540668d27022604447c98f2505ee0bc47d68f8d1d1a128c6b193050b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347928d2702ee3a6c100817100fa3e84a9283a9003e0244000845b02d21786827968c875342bc94585271f4a14147d585c70ea901f600f800d1e4a0004202807d1c8a06147d484690537571c320407d83ae08bc0768201263e19da00fc01f1f42178403e80ed0c7a349c33b931f1ba60034792807d03fe3ba41028fab1f4618f42f08e9b0aca184c7d2801f1f42349c33b81771c8a153c031812504063e7c1d480df005203b403480fb0cba0a6c0d69133132a3e3214dcf9f1dd2055c9bd98b129e604c43d2829b0cae1e847c6463d803e3e8400087988c27129c8f6407d8bc23a6c1d4801f1f42374c0068f250c2618f47d4867702f2349c722807d08d619e49c08f9e8cf33e8c2b18027005201a407d808903f219e47d58e5d1f5a5db48a584f28cf33e8c07d85db0cba1e5c7d284a73041197638d8fac8c7b007c7d083a90bc23a6c0348dd301f600347928001223e349c0bb8e4500c64a947cf822f2dfa33fc0d681d90bea181c77487151f560494273872f22663e947c684070cd60c1416a910f0565184e0068f25254a0e222f0c3a90c7a349c3098fa3001a3c94ba18e451ba6548c77481b5040205b401780011ad63e942f086418d6e3eb231ec00d1e4a08040b6802104a1184e0068f252e8639146e995231dd206d4100816d023e007c7d0863d08d211ac3098fa88c7b4bc48578fab0e5e3e92309c1851a4d17861858503241d1626ba18f2487573ea433b81852e8639121d4c001003e3e843cc968c803f374c25684190a160034792801f0752162495283aa8b13003479280291a4e12b42c482b925de1d343ff905b0bae19f22c4c00d1e4a4a947cf80291a4e019c07d8089000216240d692730e8a1f4c2f04589801a3c949528f9f0052349c03384ad01f6022400085890ff21fdc3f585e186620bbc182830b0e9e25c47c68fad03ea3eac32084b08b13416c2eb91c487573e7c0498095012e57847748f8d09ae0e7448743a9803e2bc2188c4ad0e921fb441e8d630d760ae415e8f651f5a3e3412295cf06220ac47d28657283d0dfe09f81771d360c76100910302e1007e6e98251003e015c02a8e45019a3dd4256804b001a3c94014876f063a3e8c3ec8471084214ec7d4431d895a03ec0068f250e921fec9398511035a06d42eb8d4b1dd10b16a928e9a805313a42738fad1cba3eaa006c001001a349c0148e9b02ea468c72242518002427200dd20b278a3d947c68051047e006a014d523001a349c00080291c8a060c1288fa8855f0004128d2b1223e3e847748e45035e46ac7d580cd08f211c47d38943020a177c0978223a2ce374a066c001010500a60068d27000220ba006c21300ee06040c394251c8a3ea40958a911f560034014816f02da4f54076924f2f16118c7d08fa508da587c7d34029801a01dc10981871f522a447d581811c8a50944a18029019a088cc4d854f1f4201141068f9f1dd2022c0f880fd00ce53cc1ac977522b6471c9db8dd305720bec0d891d08447083407589431f5607c409580fd00ce0d640a98223048f05bc2c486f10715088e0d68f9f1dd2022c10985d70b7a078c8c78f9307de4942066c07704261e72014c0770426548ca12400d80ee084c0c08e45284a0cfc916400783e2177c27397590f265312000c007001a3ba45c98dd3036206d47928e450222045c0008061292900060668007001a3ba45c98dd3036a391400094e1035a1b7c36d972e801b033400381ad2091001e4758fa700023eac27380cd01e6001c6e98089001a3c9408881171a4e3e4c033803f044600a474d82512f823ba45268247013e3e7c35f874484a300fc03380890efa1d2c069831d013d091e08b8f930222349c06683ab149a073442881771c89088e0008fab019a07dc0fd81fd1dd23a6c7cf837f1e2500a609a9524801b001c6e988eb1f4e00047d584e7019a03cc06c82130bbe07c40068f9f00523a6c0978fa10446173c40f87c522821e5498082251c8a50940be81c11f51088e0008fab01ba15942b08b731f4504be256955b24e500360008fab03e223ac7d385df0426001c6e980cd01e6036400682252fe20fbc7c98113058a5092006c0011f5607c44758fa70bbe022427380f30f1a1e543ff85110e36129c7d691111f4a19c417d800d0e9e01b47d1400791d63e9c0008fab09ce033407980d9021204340858d271f263c94033800700523e7c1f782f52fe226743c64029826a4f1a003c8eb1f4e00047d5810b1e4a177c08480f31d3650949d287910e7e1972000c0cd11d63e9c1238f25025e00047d080071a4e0abc30980450e761cf43bb874704463ba401492731c3609446e940298052374c1238f2504463ba40d78e4500b603340008fa1000e0abc5c288eb1a4e184c39d87d31f4e0354a6c8fa5081a44ea111c0011f4223ac1238007055e349c309873b0fa62e3c7d3402980023e844758247000e0abc69386130e761f4c7928fa7163e2d4a003c029048e3c9406680d90212374c00380011f4223ac7d381091ba600a406682471e4a04bc93987450eee088cb5e83ab1d365f04774422391d63e9c0848dd300023e84939874b0f26044c7c98029019a091c792812f0dbe1b6c07980d91f3e0fbc53c822312ba5a7474d82f982ba2982014c0011f4203341238f25025e23ac7d380f3035a00a477482f9022604247c98dd31c2a) (q (ReplayFast.packedGroup 6 0x3e8419181bf0366374a0dfc00d302e1cf43a3856d037e06c47d18ee90a0a082c2ea41b380364ffcc588fa10ada0b3c09f800100b64674543913b09463ba41ac854d0366456c49f86c11f250c8e00698170e761ddc00d92bd1ba6016c0ab8a87023e064c7744247801a034c7d080771e4a06b495e8dd303a23ba404581eb0645034e7928755003611dc3d080d31d3604ac4cb835525ce091a069c75508d23e8c27284771a92349c082800d03da21242b28fab0efa1d04b8480791ba6000cb46899701a60bbc8c7477d83da06b4006877d2f823ba4096820b03464404af7877f1f3d1e863aa84691f46139423b8d4900c63c94082801b0002055c543811f026204ac774888f01161e843be81930362374c98e84c126411e86693800d0e82034c17797091ba61e76b46918f132d03a67d3875500360034000879d1f42018c23b84691a4e3e8c3d0921f02ae42647d5811f1d36159407494b28f43009c7d38d27020200340d681d71ba600fcb84873d0e8e02849c384a31f4a101c8a694648f3b1e748c98d268f3b08cc286c00d035a075c95e8dd28647041400680011a4e019c02298171c361cec3a08793044a14343a782ef06461e5e1998f928edf17749d391648eab1d5400d8bf91f511d5600d85868ea3426474d472f801a132c25d8dd3009a3e9232ed1392eb9006e006865d00362872032c5610ea9006e3978fa30ea2101400d8fa700ca3ea432e85db0eab49dc7d5475180ca4cba397c0651f52197433c85268d7f5d0402584ad2ff119760328fa900363e9c006865d265e10cc35f846b0e5e116c51e85e30bb63c94b4d8faa8e5f3ea4006951f324628e40768fab25ba158474d46bf80ca3ea400d8fa7001a3e8c33c8a290a1e28d233cc55f0ac63eac33bd2d71d3519769b2806580363e9c29c80010a9e3e8403284a30a9a184e8d18d268a9b003402298170e7a1f5c210414ba15e3e92032c54f1f42006c7d38539001a184c0a58fa307fa01942a38d27008a1534c0b45478002468a032c54f1f4200042568dd3236e016c8ce8f25035a07447748065213a349a032c1eb020a0034c0b873b0e821ddc3c982250bbe3eac96b80648297160c2a78fa10a8e003400084711a4e605c013873b0eee197425684a51ba63e948db805b233a1034ab7978b1e4a06b40e8814b22e23ba4a7092b703d6019232ec00d145918f6c0b84a507fe1532309c01b06ff0dfc7d3454da0a61cf21bfc00d142d006e1bf801b265d14762378d268037006c2a3854d0a3a4d1200dc01b0c2300042694579a3563eaa1bfc01b00020dfc269c4f70a450dfe1bf84751a4e006c00092671f46153c7d485391f4a134c7d584fb0a451476ad792de89a71004006855f24a6013479291b71ba50eaec14857886ff006c28e4169952e3eaa00fd62d1dd1006e00f801b253e4cba057c563009b47e4b84401f894614e400688f10a9e349c7d08045003e01347d189510fba1d0cb8480791ba603fc9688f92809b11b427c9554803f3e844788d27003e3c9200dc4a30a72000400d8f25009a3ea4997842d09763e9405798bd1f4502be00680010802494c8488faa809b14e4478854f1a4e3e8400fc0fd003e011400680790e7a1f5c4a8841b1f460fec937401f808a003423680791f461cf43eb895080371c3c2df84a30a72003400d842d1f425cc4ba18e9b26ca11e42368d271f4601144a887d50fbe18ac58a8fab051a3eb472e8f92803716fc00d84bb212615242cc401b8e1e555427b98d1217500360068f250036349c1d5801f1f4e003479286050036349c146867d1f25006e00f8fa725d2007c7d3800d1e4a006c2fc8fab1f5242047d080cd08de3e8cb7487e10fae464c9068e45009a3d9203ed1931e49006e0068f250036464c722401b9f52003479281791d3642842db813f001a3c947d481791d36428400d952303c9006e00f8fa7001a3c940b481d7039e076c722807d003602bc1bf8d2721563ea40bc978f1d350dfe00f8fa7001a3c940b481d71c8a05dc0c28e9b2e5a3ea200dc00d1e4a05a40eb8e4500360dfc69343a996523eb200dc07d001a3c940b481cf1dd2022c0eb8e450246007c7d3800128ba014c840847908de3e847d48fa30a7601b41fe801b1f26148c27e86b91f5901f60068f2502d2075c722801f1f4e18147d4818500f905a600f8fa7001a3c9400091671a4e05a411886051f5219dc0c294d71c8905a68b38d2700ce007c7d396d71f42003479281e903fe081410182011dd23eac7cf8e9b011605dc72292d1236e3e4c25184bf01fe0bd47d283ff09da1d44912407da2ce349a00fc00100fa00347928169045e007c8b3800d1e4a080474d801f1a4e19dc0bb86071c8a46dc836911a82d30034792823300fb007c0068f250002075c72281691a4e05dc74d8201046e007c0068f2503ae39140b48d27030a3ea40ed80010c0e1c5403e8fa100be475426989a5292901f600f800d1e4a075c72281691a4e06147d486070bae01f43aa8fa480fb0034792801f03b61c540b48d270202075c72281cf1dd2048c0d6807d1f46139403684c52a3a18447c6949522664a947cf4169a2ce007a03ec01f22ce007c285800d1e4a349c03e81691c8a46dc0eb911b0d2e535c33b83a909861c5430382328753446c8db884f244505a6693800d1e4a05dc74d9525006e05a4b64864082d3) (ReplayFast.packedGroup 6 0x5e02581ad000a175c00680170ac23eac00d81cd1e4a4e943c78747014212a41e5401b9dd204940f98005009606b400d80a124ea1d1200dc099095a3e9c2fc85f71c2a25d200bc04b035a003400b87e50e96114c93980a11f463e9c25184a91f4a006c77481f31b09006e27c81ad000216540e68fab1e4a08f428e8520802f06b400285d7001a42dc3c9962d274a3ba40e68f24800b00340008755000a005c7d080d3003606b40ee84a3097e374c02582311a4e23c4237882f1f523e8c74d8563003e02843a48745228218acb168ab11f55007e3aa8005001a006c0d681dd0946034c25f8dd3002e3e8402582311a4e11bc7d188f11f5200044178e9b0ac6031407b928d1e4a1f940e690b7003d08c6b8480f525710776002861101a5006e06980050002006c25f919c803700043098dd3000a034c27b801b058604b47748021006a0034b84873d0e8e03d400b8fa10096001406984f70002148c0ee84a3097a3e4c4f180a1057a0ae40d88f8d04ce3c94956908f2a8507760968ee9001a5c2439e874701ea005c7d0804b000a034c27b80010a46128c4f180a1057206c48e382311e49006e03b801b03b90b0e6e9800d2e121cf43a380011eca148c25189e31ac60ae4c598f93238e194a069c01b0002034c095882f058607760ee81568587005c7d0800101a620bc69380451f4a00340d682c31ba65c2407a84a925710b0e06982c31f523e94002875508da3e8c2758001105e349c00b8fa1001a075c0d98f248587005c7d0800101a620bc69380450586374c18f916502d2075c792431f8586374c00080d3105e349c00b8fa11f4a0ffc39d87410fa61e4c18f820f04023eac7929757244a06b4251919c863f0b0c6e9801b01a60c7c000800501a620bc00b856d0eaa120427c82c31ba6349c7d081ad03ae3c9411e85d51f550c7e02d909885870004069882f002e349c7d08fa507fe003407a84a91f89058617780f081a73a6c7d281611f52034c02a81dd80c2265a0b0c0050eaa0034478846d1a4e3e8c0ee804d2eba374c3f2968d132e42dc0b0915a83bb00143aa846d1f4613ac4788d27002e3e842b28fab09f60774b4d8f2483bb3e8c00681b381fa3caa069ce9b000a1d5400d80d30ac2158c7d58fa309f611bc0d9856d3162317485184648367349c2b68fa5002e3e84002801b001a06b495d8dd303ba074462e961d0e05034e74d8fa5002e3e840028755001a034c2378fa32eba1f843f28747216e58b477481b3035a07340e88f251ba6012c07b9054836700343aa800508de3e8cbae87e5216e58b4774801b150d034e74d8fa50036003469380d302d21cec3b3962d150e3ba20b4cd27001a5c24b46899722b6374a069c0171f42011400681ad2576374c0eb81d11e4a3ba47a49164802f00143aa800d08e611d42338fa91a4e3e8c00b8e9b0ac6034c7d2804d2eba374c3f296d7216e05860e8801e81a7349c7d18fa91d36158c3978610802f001400080170976134a00bc01b0256018c0ab8755000a5d0c79284671f463e9423a8d2708e63ea40d681690abe1974bab400581a63ea400b87551f4e00142f1994b1e49005e7d3800501a63ea42f18f2506aa05847d5400583663e847d38755000a5d0c74d801709ca138c7d18fa508d6025c014968c802f0d547d5800501a63ea400b85631f460586282969a802f001400082c31f46005c0f9816085870d547d5820503663e847d38755001a000423585051a4e009c08080f105de1bb40b0cee9039a08d200bc0d31f523e9c006844f00121cec00b98591a4d005e8c9800583663e840698fa91f4e1d540008f25000a11ac4178fa31d36136417786c329d63e4a004c7df0ece115c00b8160800b3e9c79283551f5606cc7d0806301a63ea4693800500120c7c6e94009820a003400080912b6e467425184c11f4a023c27185110ff61fe439f87eb22ca526c0048f65091a456c16b94371f26411c1618f9e800b349c7d38f2506aa3eac0d684af000a374a257c105001a5c2439e87410e8e1e4c9c3924d096100160d68d2701a63ea47d3800d03a23ba40f5926d0f221e3c39f877922ca00140c9435581a63ea47d3800d0002176c2738355035a12bc74d882f1a4e04042868f252eae1e443ca873f0ffe5c24a4d85111ba63d94251854d866a5a32286ca67095f034c7d48561095e3e9a1aacfa701a63ea42ed81b31f42018c00d800d21323a6c2b08a34863f006c0068a8718662732123c1f1020a00343fd87fd170e1cfc3c99709293662b46e9831f1eca456c7c941b381a63ea47d3800d0002091c7d585db09ce0d5479281b31d3620bc6939817047a1d0c0d687ff037e416a0d9c1f109ce176c2b085cf020a003441087c50ffa1e5428881b327490d561238fab01a63ea47d383551d361584257c5db001a28d21aac001040220bc1aa4247848e3c948c98001048e3c941028fa706ab349c2868230848f106406987550002091c74d820f105e11f428285d4848f091c191c5471a4d091e0f68fa701a63ea42f18105001a00040229817095e1d043a187930ffe4e940d681bf20b613a41958fad23823e4a0d9c1ad037d03a6693800d22961cfc03c80091089034e7d3800101d2184c0698fa11e4a041400698170e861ffc12381bf03663eac2ef9028836706cc33b41bf8002128c256919d1ba506ce006819903da))) (q (ReplayFast.packedGroup 6 0x144469387fb105e452cbaf8e9a8037001c7d48017001a01f47d180a31f4e5b5c6e980631f4a006c69386790099006e051801a80c7001c0518fa72102349c20384bb1bb2025c00b96d71ba601f47d180631f520034b84873b0e821d9c3c98817029614e422494f5207604ac0968e9b1dd2158cb16414b800e3ea400285d7001a5edc2bb8e9b0abe5d0c7d585950381028e03e8fa3002e003400080a30ff61cfc0a58fa50322374cb848612832313048ce40a380fa3e8c0518191000e139428580050bae151c69381010a22128c241973683833ba49268f248323005cc58414b800e3ea48a586792eb9028e29c8fa3000e3ea427280050bae003433c857710221f7c22a407d80fa028c693407d80fa5ed47d3407d80fa374c09284a71f4a025c27f864100021b0c7c9830b236603c2092c00d2e121d0c3ff87410f261cf43a380f5000a175c28884e709d2138c7d58fad1f4a165404b8b0f1dd23e4c92680291e4901f600b800d2dae3e9c0518d27020201f43fd873f29363d948ad968c8147018c0008db680fb005cb6b8fa70002467400285d70202007a01fc4c11f4a138c2358d270202007c3fb874f05de1e72003c00500fa001c092803f1f42018c2a7840523e25cdc2dd869309b900fe002814b1f4e17c47d580a30002468c0c88fad09ea00142f88fab0c0a3c940f88125014600048d18d27000e374c01f80f50112019c006807913b6281c39d83250e9e3e4c177833083235ce4b46414b824a01f400091a31a4e0124271814a824b028c00091a31a4e001c6e9803f01ea01f4006846d08d201e47d38fa10e7e0c4435b8f9325563eb2051c0071ba601f400091a31a4e003415c81251f4e028c23489e3095a3e82051c0a31f4a42bc03e40a3824a3e9c15c8001000a468c69380071ba600fc2eb80a2824b0004002807d09f211b470b94b4800f000400280172b6e467434b8007296a3e9a003c0050002005c8ce85bb2b6e01f428580070afe153ca5e4007800a000400b919d0b7656dc8d18d27000e3e8402484e71f5617cc84a4007800e016c03e840508d2110cb3a4007800a000400b919d0b7656dc34b91a31a4e00348ad82d7038249947c98f8d296a3eac30397f31f4e001c792407d800200148d18d270bae00347d1807d024a3e9c27280491f42153c0c884a306cd07062f685f324c906460248fa10202005c00285d7001a000498e97371ba6101cb848fa50e86129c9004125824a3e8400b854f00c600142f885fd2fc2055a092c0050c0a3c942f88fab03e200048d18d2701fa250c03e8fa300da175c006804500f21cec3a0873f0c561e4c74d98ad25ce221c7cf83d3229d01f67d18001000a468c693800d00fa3e9c30284730be23c947d08943036501f6002857f002e62c400091a31a4e175c272810100923e8403180e90ff6144436184a30d6e3e4c2248fad0616524c1984049802e00142eb800d037e605c8df905a802f00142eb800d035a005c6e9805b03ae07447928ee903d601f47d080491f4e041411287910e7e605c1288d26809301f47d080171ba6075c79281d11dd207ac00281ad0bae00340248d27008a03f4028c99f0449012600b8dd300b6000495480171ba6016c00280011f464b5403e8fa107fa23c47d4806d002e374c0eb8f2503a23ba40f5808b00b606b400280010172049492282dd278a42147b28f8d1f56014411f96e90fc21ca44178048824b175c0068f93020608943c8914b2dd23eac1718f7480fb005c6e981d71e4a074477481eb035a0014000807d099606440928195a102349a092c5d7001a03f411287910f261cfc092949b1ec9049690384cb1aa20b5c1718f931f1a250cbac407d802e374c0eb8f2503a23ba40f5808b035a00142eb800d1f4e041411287910f2a1cfc3ff807d1f4601b42729259024a349ca4d801f06423d9419a8f92824b3e9c03e8fa309ca005c6e981d71e4a00142eb800d035a041400081c103ba3ea203ec00100fa380c693407d802e374c0eb8f2503a23ba40f580050bae00340d68fa7020a08943ca87ff0f221cfc03b949b1eca153400fc4a3098206542884017800a06b42eb801f1a4e01f479280171f4e03d40069709095e1d047d587931e89005e0928ee900fa3c9400f8d27002e3e8400282c31f52153c23994b50992110431889968587024c07a81ad0bae003400097090e7a1d043a38793044a5d5c0f78fab1f3e13ec966903d04cf3e3494b8f928323119c9dc412580fa026400285bd2ab901f600f81ad039a3ba4533807d1a4d034e0f9800d0ece1ddc3a7913703220bbc1ea836307320f8c7cf407d83e60034b84873b0eee5f0200fc07d01a63e9c00280171f42007c00081c11f5206b42eb800d024a3e8c27281dd825e20bc74d412f83da4e942b180090f1904960318db681a7005c8408fa0803f03ec00dd0811f4d005e00b80f501ee01f46934017835a00142eb8001002e3ea400f8e9b003623c43b68fa71f461394097401b835a175c0068d27257a3e9c3028f2500364e9200fc0171f5200140d685d7001a000409591ab1f5620bc69392bd1f4e181479281f118a9006e3c8873f2e11005e00080171d36007c00d80c59dd200142eb800d2e121d043c9924d0b11007e00b8e9b035a00040e68f25003e12a47d2882f1a4e08f4025c5951f55007e025800d000208c400dc82f1a4d) (q (ReplayFast.packedGroup 6 0xc8e090812314250c8623490ae863f0004260931d012e101cbdc93de862f12ec13c8e8f1e4902160008084862302240028e45001a000409081fb227e5bac1778769109a1d1c9828f2484cf001472281b502461cec39e87770e8e099c0c942e3800a391477481b51a4e03d400680011f424af491e8fa71f5213dc161c6050a45099e0028e45036a00040fb81f51f563e7c2809065209e099a155c0051c8a04840dc8047001a4974980427989ee000413c8d2708f2148213cc2791f4613dc0028e45001a000407e82ab0e761d043c982c3035a06e46e980b729e200942ca84a11f5618ac74d820725fa3c4c8a182a52b490b0e27b80010a4600342eb85f1044a07c47d542ab81fa001472280410537003403c427984263e8c13c8d27000a047472242799dd213dc002800108f25d4428f8fab0bfa052c6e9805303c202da0eec0051c8a06bc091800d1f52077492b8d2703fa3e820e0c0051c8a048c0f581c084a3003418583171f2606fc7cf41fd880e016423a94a283bb001442a8e4483831dec0c941bf820647fa0c8c4f70bae025c0028e450002011c0c88f250c0a07fc42682ef037e03040fe81fb1f3e3a6c1878859209e04cc7c68f93057a070404f81ad035658340b541c19f1a3ea400287490e8a452c3cf96e91f42101c6ec84bb272a195cba590f714aa3d920dfcfa9011213dc04b81bf01f23e4c0ad904f075106fe2af84f100da56c20c8c08909e201b40028e45001a00040f880f70372496411282ef0f22450c8a082071d361594b75414b800a39142eb800d024607dc0da81251f521814792924d0f1e1de40c94125800a391409184f10abe2072062d6e92c66495a041c56512fd001e00080071c06001c7d3840505363e9c6938101000a3914020800d08d201e439d87410ece1e4c04180a3804e000436186b71f2609e47d640839f52175c0028e4500923eac30696f904023a6a024c0051c8a0034107820504163a6c7928ee9035e4e92003c0071f4e1b0c8d98f92800f001c7d085d71f4e000402485f51f56139c00b8d2700cb11c40414017801a0004c0b80450e863e943ff80972f16416c25180172add01260038fa10bae3e9c0028e45001a000479281050092349c0339817008a1cec3a08fa50f26025c27f90af2f1603c42c282ef009a05c474d93a5035e3ba42ca8fab113e0e1a026d3bf2d1901260028471215e012474d9523055d01267d08fa71f4a1294271808f020a175c0028e45001a000403481ed217e374c0488a89035a4e9492c878f05de1fac078974f0a0e1a7c7d64045b02e46fc31a401b9a4e605c39e91212911005e35b86a51f59001e7d08fa9000a391429d800d217a28ca002c017000e006c7d080491d3604ac0028fa7037e4cbca728d27024a4f846e94005809a3e8c00d8007002e001402280650b72154c36c86e11f9605a2032c0491d36006c7d080071f52005ca728d2700c6052c7924045809a3e8c27c804508ba01347d1801b000e005c002840f0f5a62c2022c73d0fae01347d1801b1f42005c002800108de145c693919d008a374c03283fb081a3e94254841c80cb01347d1802708de012474d812b00ca1b8436d90f9132d01960268fa308de349c0008017000a145c8ce8dd301ea009c03387410f261cfc39d84f900923a6c2eb800d2e863c949268ee925fa145417780a31f56019412085971f49028e78992c50de64b02032c0491d36001428a82ef0b62005c97e8001000e01347d197431e4a11bc6938517233a374c07a808900ce3eac2cc81f12f7e453c15584f52b4a0ec48e18fac809301347d180071f52005c00285d7001a00040518037025a3ba42a380491f4e05a439d87410ece1e4cb168f7300ca3eac28b85f9233a3c949268dd28093151c69380a3009a3e8c00d8fa1009213a43218fac8147028c77480c506463c9400d8fa1000e3ea400b80050bae003400080630e821e4c9268dd30122016cadb919d02ae331c8a495ea818b006c7d08017000a00040c88fab0bf617e47d381bf2326349c09280c51ba506460518ee9000e3ea400680011ee642dc3a086130297006c7d08017000a003400098172e123e9c6e98609018b56dc836919c8147006c003801701464bcc997807c8147028c7d580071f5215840268fa300363e84002800d00023c9430680c51a4e01143b740c580aa4aa2051c01b000e005c002859329be1eb403ec15700c242d2031c04522c901360038fa9000a175c006804d0a72018c74d85632f6e20443ef87670c565d74b1684b11f55018e002804d0b72006c0038553026214e47d083fd1f520034ba18f2524a615e2026c01700c6374c02d8751009a000400280071f52006c22685630a4e145c8d1847c80c701340038fa9000a018c7d3851700fa3a6c2b1852680fb006c7d08017001a53940518d271f4a03d42758f2a809b006c7d08017001a00048ce8dd300fa3e94254804d1d36539469397090e761f4c43c404d80fa3e940008017233a374c0038fa9001a158c026861280fb000400b919d1ba6018c7d3844d000e3ea400285d7001a028c74d856300fa250c2fc8f2515625fbc92640a3800e3ea400d8fa1002e0034a728d272e121cec3ef96e91f561654062407d800e3ea400d8fa1000a175c0068563251a1f9440b857a80c7001c7d4801b1f42005c00285d7000213940df80fb0092) (ReplayFast.packedGroup 6 0x391409080690112012c7d0800d00023e9c07180fb035a05142738fa309fe42bc426847105de44740b4414589ca02eea5985650ee21f9c946404b80360014722800d063e374c1908fa301763e9c07180fb037206d47928ee92136349c357873b024a3a6c315804a824b04cca9240bb80360c8427b8473062d006e00281671ba60494029814b00363e84260846b0289006e05d81ad02c23ba400d8fab03ee001472281231f52003492b92750eb902ee0b38dd3024a014c00d8fab02c23ba47d480051c8a003400080b7097e13047d38fa10bb614ec2be80051c8a048c0068813102244843b392572df206bc05d414b82ce374c092805300363eac7d480051c8a00047d1855f029602dc25184bf09823e9c7d0974130465d520a5c01b1f563ea47d180051c8a0584774812302ce374c00681ad018a0c7c7d0412580363eac0b08ee902ce374c7d484870002052c11e8fa709ee12fc1b38fa302d606b4c12812482d7157c0028e45001a5b5c7d0853b075502ee74d83e71e49006e05d81671ba6006c05980051c8a3ea42608fa10a76013c25181611dd2048c006816b000a391400081af21063c9200dc0051c8a3ea40b38dd3017613047d0853b009e12fc7d384a302c23ba4091800d0002006c05a81ad02d7495c3b287dd0841006e0028e451f520034029801a8177001472281611dd2048c0b38dd31f52003400081dd1f4205ac05d972b035a349c92b923d0eba030493a416b800a39140ee8fa1009e058477481230116059c6e9800d00020ae40b5802500a60174b078d271eca195c03388551e4a3bbc177829f1f1a08fc14c87a30e7e1cacc0b807907fa3e9c1b38fa282d707747d08591000a39140b08ee90246059c6e98fa9001a000405b81ad24ae1d743bb81c11e4a076c11a96d32efa064c0f981f51d363e7c1c2816a838300147228fa902c23ba4091800d24ae1d840e042358b2200140f08ec5040a17ecb7041dd82ce0c7c6e94161809608d47d381671ba63ea424380051c8a00342ed823d06220ea40e78f2503e2077408282250f221e348a096f91d36081c09981611f4213041988097000203c413384a082c304142ed800d03e208943c887610f1a025c24380051c8a00048e9800b001e0cc40b0838687530c440b38dd3090e08d47d3823d1f52176c2e280051c8a4bfc26084c31f425f5c29d8a9b0c161c8c551431182ce374c24382351f4e08f47d485db09ce001472281ad25fe128c2608fa1009e14ec18885110ff61f642104311846a3e9c0b38dd3035a0014083985d1f2508f66938101029508d60b38dd3090e000427b84bf0b2a3eac11e81ad25fe02dca788d270296009407e84a11e4a1a443008234847b165c0b38dd30b2a3eac25f8fa9062233140ff92ff2dae3c94693823d1f410c462c78005272a00040b38dd30b2a3eac25f84f71f52121c722914306224bfc05b94f12dae349c0a580251f4203fc250853b15463e4c348939b27990c460b38dd30b2a3eac25f84f71f52025c24381cf2d223c940f881dd0942099c69380fd0295099e32b82ef00a65cac01d82b9053e08ec73d8f8d05325a2412841dd8bba0014722800d07f6101c2068fa11f4614ec2af87e882cf059c79283a91f562ac40b38f25000a39140dc80e303821d840ee4167812e00340b38d272e120c441338ee88623059c24383cb0095059e0b38311019b11bc066431182ce07f47d084ff1f5200147228fa701c612b40d681b51dd242a474d804b01f6139c2b0831083fb000470141679f463ea40028e45001a059c0fe8fa10a764afc7d5855f07570eacb7441679f463ea40028e45001a3e9c07181ad036a3ba48548e9b0096158c09084e503f6059a1d4c4870796001472280471f52003400080f703e206e42ee928901c6089425181fd0f223e848a596e91f4611bc1d443cb9a4e03d40a543a989fe14821b3c4bf304e11bc69380ff1f260cd44cb435588da42ba0a5c14b1f490cc63ef8fa509fe140c7d18fad0abe13ca0a5cfa902963e9c2ed8d27001a0014722804100f21d0440b8323215e3e8c2af857a8647349c7d48fa7000a3914006804100f21cec3b396f91d3606440518482832300147228201040e0474792414b9a4e000427b814b0a4600147228041001a000425184bf1ba608c40d681b9036a3c9411a8ee882973ea40028e45001a052c28b84bb2fae3e8429d8a188297349c0008323296e5a344cb8467066a3e8c6e9819102963ba2191c5d71f5200147228041001a3e8429d80790e82205c2be40e3800a391419180051c8a011c00680e31a4e4684b8440e38662000470180e2828b101ca4840e39f4e0cc41aa8fa906ce00147228047001a3e8c1d484a3079605143ae87650eee20640718fab0abe176c2bb40e3880e001472285952c1e3ba4b7394731e4a07d40718f9e87973e9c1b38331080e0ea4251853923761adc3618fad1f26140c250920b29e90ea67d38fa309ca0d547d480fb000a3914023800d01421d243a6914b0ec21ffc0a285110ade11521b3c3551f4e03ec0028e45008e00347d284a701421d243b08145066200340028e45008e3e9c7d48fa5094e08c469380fb01421d343ff84e3000214442b7981d1c063e8a1aac3551a4e3e9c07d80051c8a011c04c800d23421aba1aad11f06633e9c7d092730e921d8400680051c8a011c0a180051c8a)))) (q (q (ReplayFast.packedGroup 6 0x41f423a8fa32eaa3e8204bc1ef002e3e94047874f0f1a453c3ec800d24b206fc93685d71f263e9cba28475012e3e820b3c1ef000a391400681b9009a4c540df82b92e723e4a005c01b1f3e07bc0038fa9002e3e9404780051c8a0c0c0058fa102ce374c02380f7009a06540c9c0670325059e00d8f9f060607bc0038fa9002e3e9404780051c8a059c6938067008203f40c9d11d22c9059e0058fa100363e7c18180071f523eac00080631f4601b40b38fa709f6481c26584751c2e421428f416783de005c7d2808f001a000408285e32fb249643ff801f835a007c98e406388d65172005c01b1f3e0c0c0f780071f52005c7d2808f000a391400684190a7600a46938063001601b47d181251ba6058425184a525fe3e9c6f6846f128d058600b8fa507fe0014722804f28f1052e3e9848a824b12a42a14063802e3e9404780071f52006c7cf81ef060600a469380051c8a14ec20c8fab00c6041407b81031f4e374c7c98053248a025c3ea87df162a3e8c237908d099a18ec2ad8bfc812f005c7d283ff000a2a547224063802e3e9404781ef060600a469383ff000a391429d804f001a453c8d293250ec21f648ac878d0836128c2548dd300a64bfcb9581ad057206fc92b8f93002a4f1442d8f8c8053019c07e911d00c5006e0038fa91f56005c7d280051c8a0004108801b09f641447c680291f42013c29d83ff012e349c031873b0e7a1f4c3eb841b0952374c048904710c23eb204bc0051c8a001c7d480291f4214ec7d580171f4a003400080971f5a429c8238dd3012612a42a1811d82463ba204bc0051c8a00a47d0804f1f560844000801b09f641447c68213002e3e9417e8097207a024c0488ee903be34cc6e9886d0952224a04bc6b91f2500a600d802903290216bda8fa2805303f40028e4500823eac1088001003613ec8288f8d000e3ea48b2873d0e8e00a46e981b9013e4a5c15c98b51f2500a639e91210e761e7c0028e450082084400084fb20a23e3400b8fa5001a024490396d7208e0ae40d68fad10b600540a1401b9f4e00047d5804d1ba602448238640800f3eac0038fa3002e3e942758401001a0014722801b1a4e010407e9302803700a400d8084809b001472281b901c5012e07b80fd27ea374a014c0171f4a001c7d184eb08023e84228801b002e3e940038fa3080213ac3f0914b0ff600a42eb85f11f4e0414252851080531fac00b8fa5000200a47d384fb0a3e128c24540298fd6536200dc01b002e3e940038fa3080213ac0028e45001a11cc23b8fa71a4e041402093028037005c7d280071f4613ac0068fa1003611e40d98d268037001c7d08fa71f46006c774820b004e000436186b71f26543c7d6401b804e005c7d28fa7094a04140028e45009e1004275806d011e000409181af01c6374c36186b700363e4c7d68f650616411ca0c8f9f0faa51dc89987270cae3e3411d82d30561006e00086c30d6e3e4c7d6830b2319001e00b8fa5001a0004a868fa107fe006c7d38105094a001c2388fc51a4d001e000800500365434282845d081e00a4bb38006805300a4000801b06fd00a6282845d0002001400d9657000e161a00dc5050be211b42924017800a391400d80291e4a005c6e981b901c60d5400b8dd300523c940028e450372038c0258fa1009e006c006827909464ba41188d26802f00a4792804d1f5607c400b84bf1f4e013408e81ad002e12fc7d380291e4a01347d585df09ce025c7d181050946006c857851108e2091c693404d812e3e8c0148f25003600140268e44823b00a47928105001a3eac09285df0449025e0148f25002e12fc7d380051c8a012c7d0800d02c23ba4045812303d606bc0b381930296047404b800105de03c41088f9f06060bec17a8fad1f2619c416999250561064e002802902c2005c26181e082d719c4839416789ca01b4082804f0ed505862ca814b802e12fc7d3804b1f4213940148f25020a128c0028e45001a3eac09281f10bbe089428881af0ff63ba48a580832e8104762498016809b42bc2ca84711dd221546934017809a349c97f8017005200142ca85b703c1013600b80291e4a001472285950239005e0148f25009a3e9c082804b1f420014722800d1f56139c0f885df024a08940d681af25fe3ba469398170e761f7c00b87531f45005e7d3804b1f4200140398007002e08240d382071f3e0e2446c412580963e8400d800d0f221cfcc0b8d27024a4d6c7d141258f1a00340258fa10f221cfcc0b8d2722963eac0148f2500360014ba080830c5603ee1578e9a809b00a4792801b04f211b4c1340298036000407d8dd3005213dc25f82c28053012c7d08097001a00047d381251a4e019c08098170e761ddc0a2814b1f4613fcbc5804d1d3600a40788eef109a07a41018fab1dd24f947cf84e723920f540cb40298002003404b8fa7024a052c7d184ff2f16013474d804b1f42349cc0b873f01d63e9c693810100ce00042f08f9f03f25a34014865320fe3e32026c20102e20134907414b801a012c7d081251a4e605c39d87df0ea505160028e45023e04841624125844603ee002801b0096391407d8ee9036a038c9748d271f42013c006823109460b8a07dc04b1f420014722800d024a3a6c09085951f5603ec0a28fa3128602ea0a2c355003503ee00d81251d3616547d581fb000a) (q (ReplayFast.packedGroup 6 0x1c03393f4800f001c00d8fa70bbe041400b8fa509da07c404780051c8a00340228387229e469492c878d228245640d681af037a06ec1148ee90096006c0268dd3007e3e8400084d100be3e9c00b80070b8a00147228c9f080a014c74d96f900923ea47d6931f0d761ad40768f9320f64bb4a688cf680a7000400d804d1ba600fc7d0805f016a0ae4048813325fa00ec90d8399075a08ec14b8f8c80973e8c00b8fa508021cfc8a5801b1f4e04140028e45001a400c04196cf1a4d01161778001008a1e5a024c0051c8a048401f8fa1003e001c00694b32bbe3e8a022c01b0eb100fe00f801b009a374c0038fa70bbe005c7d2800d008a4fd200fc00700363e9c2ef8105002e3e9427680051c8a003400f8fa3007e3e8402783ff094a01142888d270ff611c43ec97531f5100fe00f8fa3003601346e980071f4e177c0f880171f4a023c0028e45000211a42358fa91a4e019c005803f0091007e00d804d1ba6001c7d385df020a07c400b8fa5001a000420080531f42012c7d4855f20061f948a587930ff6007c9364053802e3e94200800700363e9c2ef810509da003425280450a22349c3fd80832296400a025c01b009a374c0038fa70bbe04140f8800d000211dc07487910ff6007c1124049835a4c7200dc00703e2005c7d280051c8a00340248fa1009e014c00d804b08f211b46938fa301fa01e439f82ba8097006c02980171f4a01247d080051c8a013c00384ed03e2003403f8dd300c63e8c02582bb22961cfc03c975d0106349a031c00100c501fe1ff84a9260a515c2454063a4de009427c9867099e385c9d1401b802e3e9404780491f42001c27681f100a63ea40148d27000a391429d85dd001a0214408801b00fe15da00dcfa9010a20440028e45002e3e9400380491f42018c774808f09da07c402980291a4e14ec2ee800d003602542bb40b789f247d204ac5c5002e157c7898fa309f249bc231840f2ae25b42042c0171f4a023c0248fa1000e13b40f880530052349c1ff80010fbe1f4c40d96e9091649247d184a300fe4ee2031c123035e474c93e96e680a7001c000806300a6349c03f80832fa23e8a041c007000a157c041856501f63ea203fc46f08f23e8c2af8fa880a7030c17780491f42005c7d2800709da0034029807f010a3cac7d14085800a3914000846d09f23ea4b7c80271d360644078407f809202140028fa1000e000403f8fa309f249bc231840f016e5d9c4db8094816f147cb2b8586812b180cbb386ff0b1501fe00680c3002e3e942768f2a80c7030c0318d2700fe149a042cfa1000e0014722800d1f52177429d8a1d1cd2286203fc0051c8a01247d0804f002e3e9400384ed001a01e439d87410fbe205c9468fa308da3ea42ee936a80c7005c7d280491f420ffc00380051c8a0034031846f08f23e8c6cc8fa880c7018c74d80051c8a01fc08f812329023ba203fc0631d3601fc7c9908d1eca032c06180491f42001c0f880171f4a0014722800d000202147c682fb05fa08fc7cf8fad0e5a48ccba28793012602442eb97db044902160318e9b00fe3e4c17780491f42001c00b8fa5000a39140068095010a3eb41818f9f041a212c7d180b7018a3ea4a738dd309524c1498d8b14816f001472281ad037260bc6e94085802e3e9400384ed000a39140ad9745040e175c77481af103901fe00082f505e20bdc7cf8f8d1f5a0254919406380923e840028e45000e4c040298d270556374ca2e80051c8a048400b8fa509da003423780bb1f45014e85b87410186001472280491f42013c14d404980923ba40498053040e065400b8fa5000e0014722800d0002019c02080fd00f21cec3ef824105de03c427c97b31f45014e00380051c8a003474d90811a4e010407e80790e7618ac0424049800a391442a8194801701048b291692461001e00b8fa51f56002c27584e31f463e9c003975b1f41001e7d58007002e3e9400584e31f4e13bc7d68fa9000a39140248d27008245943a087930e7a1f5c39d879f019e1384000853b07fe106c25184a90912374c42a80911dd2082c94d80f102b63e341288f93035a43dcac28f6480933eac00380171f4a002c2758fa309c63e9c7d480051c8a11bc8408fa10a764a0493790a328fa300200dc0051c8a3ea429d80171f4a003474d812128ba04946e9400b80163eb400d8f9f03de001c7d48fab002e3e9404780051c8a00040298d27008203f48b281930e7a1d0417a82fb0e8e1e4c7c9929b02ce01241058dd30bc63ba41698fa7035e48f49038fa080a7002c7d6801b1f3e3eac0008053016e01fc17a82fb1f264a6c96d80051c8a3eac0058fad0002006c7cf8053016e01fc17d929b04163ba40d78123041e3a6c0f780071f5200347d3804d0bc6449c6e9812f1f42018c7d140b7800e3ea47d580171f4a0014722806d1f4602dc7d3804d1ba6018c7d0853b094a058205bc06d1f463ea40028e452eb611bc9378fa128fa14ec4a340539f5614240038fa904260014722800d020a03dc0818fa71ba63e4c048805302b6491410592392102333431d945d1f424f346c880978a7628ba03fcfab00163eb4284801b1f3e07bc0038fa9002e3e9404780051c8a0034000914f234a1d3c3ec87470f1a059c6e9809100a6025c0d681af016e3ba4251820b01e20c2c7c983ef0452175c2f1807f1f4e) (ReplayFast.packedGroup 6 0x16e09280bb00b60584b588c1682c302ec0108d7700fa0e5c030819128a204941a09956828b162c6cf40bb8322514409283410cd2051405d816106ae058cc828ca9254e64e47998d3b1d5205ec4f08a15149e59cc4f941638cd206440a280bb02c20d5ca2881250682344c902816300725b8cb4641638322051405d8d130cd205841ab9451024a40ecc5041618682344c0b1988126b105163348145216a0e5c0b1957102c1058e85a8163072d05860a290b5072e514490d837102c102de05b80ab092658320cacd1331e645320c8d451024a0d046898c170c361a340c890b51ede5a34677932d1c8506461ab94f482d3574c1e094ff0f91059ebfe8c1682c7514409283412c420a520b0c1250529052e092967b0b163fac60b8ee5327104961978125216a05161308c16824b0cbc8fe91b30682344c1cb8125021a05146de8c16828f10447bd4145865e0b4416a8c17025f23cc00e4125ac1a61b2091cb7717362e840a28ad50d120c94afd812502462c740978b7e828b2dfc34a82612bfa5c74c6294f51aba5f32097c919009a1b94ace412596fe0b3c48c8ba082472e845cd891515ba2e7208ec3950de20cfcc559284820f46cc0b841058b564d4a081c1cf2ac9040634e8cce81ff141423f40858b0602144378a48810b160c52485830afe290c51d8085104e419cc3480fb149d021621980730b0615fcc848a43147615b407f959f114209740a6803b0b8e3a2c2f28085145903fe2c1857f0ada64245218c91305a5e2207dc433255903a619588aa81c70c94a6440d38dca2052067c36f02dd03366e38dbf0aca363a065c61d0c71031651697a913a9030e56c83cf15c902ee01a9654816f4c843709805070102d614e8512815f15cc2e3896681471ba42e3852b0ade1b94a0a893f233e214c8f0907503de041440784e9060629bc2b3409585220e7c9ee40938c3635e412d82633076127c01d40858a166232041c6190c664c7ca94407f879e4612032c09d1901018e378963480bf192466840538b764e6a026c04d15f2311434a826111e6311a026cbc7188a0c940268b4d00a62e341e483c10dd6572c39c869b051e0a44ba58c4880a7312c16783c1009a0ae4197832900a6017c67c8c9b188a33bc3468c9d188e0a1437789a318f5017e12b94f51889014e0268b4d2ce63122026c04d171a312c167804f872a012a026cc4b06520ae41678395065e3284a2c404b86520f0415c90b5065e095c6508cf880930f3c34e86e92b9501161e08325007f0f44ae5401b9e265d34b22859a802f1a043448b08801b30f451b857518b100265998f42800f5aa42ba877e800b036c185982a800300040028faa800300047d08009007e119c7d3801b1a4e04040228322800b001c79280011f42002401f84671f4e08140514001808a3ea40028e450036349c0208009000e3c9400b8fa5001a14ec31e8fa709f20a2c7b280010e7a5c240b48dd32d1a23dc19a922926a100060028e45008a3ea429d800d0036349c00b8fa507fe01041458f65000e3c9400087d72242106c25184a91ba656140d681cf023a495a022c03f0036349c00480171f4a003423684691f4e01247d0403f800e3c940268fa7007e01347d3804b0036349c0038f25001a0114b8491451ba5011600b8fa509da013c0228fa107fe052c39d404f809a3e9c0048001016d013600b8fa5008a3e8400d8d27001a0122025c0451f42006c6938009002e3e9400684f91f4e0126c0b862d0e750116004840508ba1414ae380071e4a005c0a280452a464d24a6d85a0808b00242828fab0036349cbda8fa702023eb42708005002e3e94047800d1d3607ec0228f9305ee1c6c89e8f9f06c638948ae4045800247ea00dc00903fa01147d4801b1f4e005c7d280051c8a3e84027853b280d0116004800100c9007e3ed8763028d006e0668009800e3c940048005063900267d180071e4a000474d801b001215942b18fab1f52487c0d691671ba64ba407140099f46005c7d2840109d63a6c0048457000a391409080171f4a1004275800d00021f843f287eb216e12340b194b32c5a606c1b18fab1dd23e7c049904707da50da00dce9b1f46005c7d280051c8a003469380410036007cbae401b9a4e3a6c7d185650ac63eac7d480051c8a010400b8fa51f46003400d8fa702022bcc03c401b800e22447924009800a391474d8121002e3e947d184eb000e3c94006801b1f4e00247d080bb007f4afc7d5401f8fca1f9c85b87431ea25baa004ce9b00363e9c2518fa3000e3c9400080091ba6007c6938475008a3eac0fd803e808b17e47cd403f800e3c9400f8d2721363ea42b180051c8a005c7d2800d21725baa00fc0171f4a003400f80af1f51007e003803f1e49002674d801b1f4e128c00b8fa51f4613ac0038f25000a391400696d7039e3ba40f9801f1f264204693804101fe00247d4803f88e64b4a004c56300f2002439d401fadae017c92288f68037128c0028e450242005c7d28fa3080201b40038f25011e003400084a7094a374c7d0805f2cbe4f7ca6381ad1dd207cc00d8101020e349c7c9909b05a60b747d48f8d1eca158c227823f24d1006e0f980051c8a04848d781f3000a391409080171f4a3e8c275806d000e3c94047800d2dd652cc2b18fab1f52081484d8d27008201e4069873a800f006c0268dd3003e))) (q (ReplayFast.packedGroup 6 0x3b5400ac757227a1e9c00a812705320e92068c4a30972384401492ff1acd01a625181ad07324f4c73f80690baa140428280d1036212e420c802927861ccc97f8d5e81a3034408792fd1e2252fc786410f9da252fc76640d18ac644f4786811f035501a625183bf0416083c0688e7d00d229bc89e81c9002a049c04e916c81a306b40d781b106fa388c8ce8d9c80cf0efc02984a30d0e143c05786a30d42175c37485c70b52028c03393d301a2086410e8215021e4b8c2ea8ca70416083c1eb8c8f06fa3222087c5010a0a32bc655808f00da100424840d18bae019c02984a327a6143c0d68ebb1929019e1df805309461a1c28780af0d461a842eb86e90b8e16a40518cb300ce3264c4e84f909ee32b4658840127a25eca033c5d70432087410a806709f213dc6568cb10802023c6f740678a464f3408a810f194a31f464280672e121cfca3840af8b52171c37485d72b2a478443388690e6e20b436285e9015e32dc65984fd0a4604541468c7c815f06b49e98e7f196a14242ea820b191e06bc0d88c87233a320a051c6570d3a478405193d3313e32d2051ccb730de32ca029c053015e0efc1cc80a301a2313caa08be481a316a42e386e90d021a74c3491e110d61b943e88bc916f6087c9c640a380a602bc0518c7730d221a4416829a814702bc05194d3009d014e057805317c6014c15580af014655047ce8c4c80a7014c14b82ab0dde028c34792910c4202bc1df81ad07321264068984d1aea41c441f869b051e194423395952796218c04c87ab1a222b8c50d82ca855702bc027429781461a3c05785a90bae007431082970b6a1264c2696790d361b64370852f09aa30442858cce852f028c1df801d015e16a40d685c70dd20a5a14dd10914910a5e3479291309a3e74068869b1d6a3012057c0a3015e0a5c2da8e070c2e1b74aab98470d5210bc34983bf0b52171c37485d7053656544318869105a44245258681289220542438cb72a76576a14dd557308e246434e969f2a822fa214bc0a3015e09e6aab801c815f028c13c83cf0b52171c374823f22120864057882720ce1c7434d958f176909e68bf8869105a442411f40a384f2014c051427984f24eec5df427990d61f44bd88bbe81472ea414b89190146308caa08bc081470a5c1df85a9053615bc051827910524424446429b92320a6c8bf8869105a4424513429b92320f3c5dc42978b5225bc61b8bf7003a028c61380fb145a30ec10c80ae81470efc2d485c70dd215bc13c882910c644242f2871d0d6a55cc051427990065f4c29e867f2971099e38995988207040c0e7934282030404502823f123227fa080ca0513f6099c50189ff13fa09e411f8a012aae599c4fc81230a1e15bc080427993fe27ec50282cf0b5616b439189f929762702133c9ff255a10644fd8a05047e2804c23966713fa27e409182cf0a1e12cc2b79367199d098e2dc987320ad08ee34d823a848f0964176423f944a091c4ed823f13ce0904027423f86c6098c4fb8341047e288cba48a2084c7281c195823f14460eecc4787390f8e288414790672b0e605212dc3e504a325347f04247847e288c444824713ce1bc49f7963100c2288431096a11779091e50380450d3608fc5118a21175e013a11fc23f13b61a7412389e7008a281a123ca251112288456e804e848309849f7423f944208f6bfe804e84770f5caff423584064a9c1f5423182a64e720fbd4131aba48340fb422992320582111c39506b9081e28495da8403088457341fd867e0ec4a798e25216a09149f381a900c251ea03ac57f00e9024ec1c809283f71c8c46c410383fe040a0fcc693312d0116375804483ef599c60541f5931e23ca072c69101c900be017996c83771704ca14135878206ea067c135019d07ce312948683e307ccbe0403180625c4a0f7c5b332cd0776348902c83b75c6442b41c18dd2201a0dfc36d2c4106f61e1990a83771a2499f41b58c42198a0d9cd132ee1065e3db86d32c310646b6e90ed2af105864a68ede823b1ef480c4053843e2b9a027cbb1023a013c59b83d1182e014c6068161293e43c45458869175a20b45fe888b143d05860298c0d0b8e149a029c04f182e2cdc1e88161151606445fe94350b5a529433f805312ad06460b0804f182e1c8c2c08c130dde10243804161982e04745d6943517fa013c59b83d10dd60474609941d15d2246c02296730b561a6c5928c14809f305c0b18c17023a0d1c6068191072a40ac02790b51c4a2ba4195813f02c22a2c1e18fbf0f921e0ca96818f07664db4a7483c7182a3284c0f4161872a389409f8bad17fa23b4293411d982e05845c08197023a2a2a0cbc16103661c8c5c081970d02255c5608c14836705845c083cf20560e54195811d04663d0c8da8f3282c32e040b08c0d0a4e0cac3554161982e05843778c1282c31c8c523411d82c25ebc3408957182a305c1ca8993023a125a0b0cc1702c6264c1678160832f0eec60986f3182e432c50f85271ec62ff20c8c347181a255416785a90b4e2a2c5f988fb034654242978e2727c643949a58495076e4f6c8a94163872a56f20b0d43501d1052e5af83d117b9051636395ca824b1bbc34693bd010502ee21294408127024c186405b824a0d04a28805b02a6596c05d90b52cda0dc40a240bb80b6068c1a0815303220d5c862814b2839) (q (ReplayFast.packedGroup 6 0x191c2388dd7050a33220eac931079e24420dac0bf033a1a44043808f011202340da86dd0b26165c6f08e0d25b219d414f8e0519c25bfc7049523046e366c6e08565130106d634881a1033a16dc05f8087046e079c0da972502a209647ab8df9093e081a0dac69105da0394199415186ae5ee209cc5b7017e021c09c819d03aa054411b961282a314bc10296990b6e3b1434881390342036c0a897df0c5e0b24123925482a314bcb4c849f0d2216dc0a88f57036a0a8c17582f30dde43e2102c691027206840ce852f0b6e39fc2ca95db0a1208dc73d81e702a237e209cc5b703c653841028f20817f02fc05985b702720b6c2db80ad0166022c047808d044a0b5417082f91e223be478482d705a60c3c9a7960122e603b4550968085f3022c046850f121a4e0c3e0886b27762582170c0b305c2143c17bc3cf12190b86045808f011a3c4477c82d32e0e3c0c35c8f1685b74d54b1f970285ab021c045808d1252242499587f122c20aa41d388ee855358c40a48bea844b16dc0438b0b2da65df414b85352b36507209cc5b7017e02b4059808f011a24cc4b18687027208945858d452efa266c2c8869d26d2566c41988fd10ce5562112c5b7027224cc043808b011e023409183bb27060f3c3df87c1106621ac9b4899b059a127c31082251bfa0e042e292172ae623f2112c6910116023415182a919163bd4b00870d29c20b3a09cc933010e022c0478c8d0b3e167429b852f0a6a171416782972bd2048a05fc08b011e023405f870f0272068c0ce81a105aa0894499899b02464da49fe9382844b06740d082d5034602cc11242d5814e02b40da86750cf60a8c94d95f4827302cc09c81d585aa031e06381a302d904e609c82d7017e165438780a7015a5a440ce8ed319c20b3209cc2db093e021c05f82db0b2a1c3c05681392f0a57d40538e7b033a127467090868273073c0ea80ad05460b4c339803b20d204e437186f10dde1bdc82e8f7485b7074405982d5018e4e240b642d58116023c046893313364da441d87c12706068c0914225818e05b6045808f011202349a687f122c20b0c48e93831279031e045808f011a24a44b5936910761f040d19383121902fe0e781d103aa029c05680b3035a3b1438a926505f20b6c1708087011e0234a919155018e3f347268f2f1d4e05d405f40c7aade4d54203954c817f023c0468e4d017e003c00180c727de4e2489483e507de3f4a005c1ad017e003c063808b011e02342eb87230b7a0bdc25596a305aa499416d816d1dee07440e78e4d1e5e0bec17e8fdf0c2a060c00582251a721e4423a876123a63f7217dc58505f325341b0416daf361c8c25596a305b63d64045808d2da60be42ca85d302da39e417d808b011a517467a888702fe254c77d42f98e4616f493280ad010e0be41158391039e37f401c915485f316f4391860f289a1614c1342d58e465e6c2558f590112023416a96df1cda55bc6ef85951bc6548c6c9856513050b56044808f05f25a8c16c8dcd05aa0a246f542f9af365a8c16c82d50b7a022c04482f91b4e078c6d083032a5609ec6d14303845a08acb5182d90b7a1c8c14e8eef2286182c2c2894d21690be60d1979b0e4612aca9585952e0e0c0c979944d09ee0be2181d79b0e4612acb83952b05f203bc24d8031056d0be6ab784a1082a559c16642f78e465a8c17d82f72d4619fc181858105f10c0eb51867f267a0be217ec5bd0e46073cbcc98a9203d0beeb3382cc85f302240468925119e25244a283c1064a229c44b42f7a9761a3c0478089011a237c49a89a9026a4ddc9b442f5918e1bacb5d42f19212571447442e7826a0b8eac8919a85a34ff49b442c58b52169c45842c3811e0224046934d26ba4da215dc2bb12de1a0c4dc809313590aee7a3868113710ac600e8223003a4fbcb1886f1072a0cfc12e96e328d90abe19f83e111f62404af842ad8b6e2a84b9295f485570d04a11429b86820ab214ccf2d32ed00261f28008852f00ec8919804843b2accc6e4215aa720fd2107cd671f860a04803420b99aa09fc66941b184ee03bcbb241aba6925d343074193af2e53f417341298a0a42b2038d16724960bb2037c06f1d463502037c06f00e1049e75881771a81043e40c876481930e54b3280c881a33de413f8f96815f282c10c82f881470c9cb1d409da76e60c4ae8409b84c20d62034c5831299019e715822280a715cc7444029805209fc1448f2280533c741418f1a802b0efc2d485c70dd2175c02984a30d0e143c05180af0d421a8c033941b20ea5ddc42388532a7e439c2b983d9101a45843c487f5043a4cac0348015031e0e6c0d8837d02524d3429484870b4100562e385a900a61a1c28785d70dd20efc25180a3015e1a843518067283641d4a9f90e70ae60f64423916110a61fd410e932b0f1201a40689777101a06b41cc8015269a12e40e4848700524f0c537856b035614a497e85a0802b171c2d480530d0e143c2eb86e9077e128c05180af0d421a8c033941b20ea54fc873857307b2211c8b088530fea0874995878900d20344bbb880d079e1cc40d68399013602749438193002a043c09381290aba06ac97e8cfd20fa3c3a0d5cecf20fa33c2094c56b08061b52093c5c70d461ba4369833b0ad64f0c65d9156821f14b419e812881a30efc0d6839901a202740d88f1525fa) (ReplayFast.packedGroup 6 0x25ec4c686e90a5e2504045808d1e8e4d8c48f85c52d7501fe00588c3002216b44bd85af12de25040478089011a04d43d4882526d226e47ce895e8023250400588c30786022c044808d00fe239409a87b10f12004203fc9410016230c1e180a9014e0aec48f810b0f7a1f2403f40a98dca26b48f5897a814f250400588c307864d7c4a0800b11860f0c04580890023071c10b889e8017031c3d787cd0f5220948b0800b1282029c47283c10022022c047808d2706247c194868926d226e4054896f112e25ecabb8628818f002c05388e5018e2502053c00b01160224046815103462c2c4dc80a71b4a18fcb83869d1b69029e0058151161626e40b6883310ce00444a08087015a029c6a285c50ba2174ca9080f1120a0a74ad2416d811e02349b441518016247c0a8896f058226b20a8c00b131a002c4a0810b22c20eec0a8897b0dca16acc2841518016042c045808d12821ba4b5d85c50f7a1f243df88330776023c297889f2dba466439a936904260c6c48289b9059a0d24156410b9282022c04693828023002c08588e5002224144d08941010e022c046889f044204e43dd891e82734e447c782a1070235f205fc3c10112023405f410b801625041e089a10112023444f83252c0e1f243d581348023002c4a089a100222394ae285c713190046005894106c6022ca0e891f220e088444f400b8016004205fc6892c99004605f801107ea021c154802586825f3a008c025072a0094008808b011e02246fa81a11e0d009600880bf011e022404683e5004a042c46488e907a23f4c6ff83292bca3fd2085c0bf004a022c04693830f8221ac08588fd277623e2085c08b011a4e0c3e0886b0f7e1ebc06388db2b6a235a063c089011a04d2012c08b1196242449988ef077a45f43e0886b2f0e24c2008c0bf011600942e28011018e232c48488ef077a45f48cb9572818f004401285c5017e022c044808d018e042c17840c78116023417a88c88023004401285950de2021c04580892c6205241ca833f27de36a460f903b21e5004601285950116023400880c7072a3bca063c909011602341f288ef07ae3bd2008c0250b2a02fc0b680111192022c046810104420c9476e8ab91de100462e2808b011a5aec1e786eb0dd23bd41f2821107d20c4c7798ee706e6004473c4025817e04e404680c702a200940448de3039e3cc40da8909044221f20dac08d02a2031c01280891bc607440da963107ca23bc1eb8fd8836b02fc0a88025011202340638de3039e3cc40da83cf044906d646d88cb044221d20a8c0bf011602340a888db119623249c187bd0f925f0c43a415182a2023c044808d036a048c48481350f521ec483388250fea5704995891d093224320dac0bf02720544045808d077a0e8c3de87c90f7e20cc3f987af0f8207540da8205044a12649958928844b022c04683bd07461ef4103c7c929b90816044808d026a24f20eac08f011a17642d383f3125212649b4893c836b023c0468685033b1984364870c82a3031c012819d02a205ac0d0c1d12c6105460ce815102d506761e891b082d723bc1e788e882a3022404683951bb5031e01280bf02a2165c063939882a302fc339816b20e20672012c0bf004a05ac05f802520e2054415a8253033b55241664151804a02fc04580890cd619cc0a88db31e324d5478a900b0d763c120a8c025017e41c40a8819d060a4b820ced355011602246d182831b4d054601286730cd602fc045808902a236c478b900b0d723c0a0b6c0bf027105460128673017e04e42ef850f02da0544442892882db22144684151811202341734025804a02340458eff2dbe02fc9aa832f1df21aec77840258116023477e96df017e140c1bd802526aa3be40b686ad061605420b6c70f2dbe022c046900b02a31b0c7784025adbe02fc045808d004a1994b558edd0272177c9aa8ef88273022c044808d1266048c46d810ba7061efc3d78134804b140c34d96df011602342308ef90272177c76e810b2d56131405c8025094104e6045808f011a24cc09188db13364e0c34293fd0cbd046e1ca8da8818f1bbc16640bf817e16dc06381a31616078c8f48087034618fc045808d01123694150811b2d0616dcb4d81e2823726ac9c240c7818e02fc09c811b0d2e021c0478089011a1264a2182a928d2503c6f09797276e42046eb8deb0502332209cc5b7010e4f040f2863f2e5212540a8411b810e217cb7d869709560674897811b0b2e1254bdc86f7186242c4a0b411b811e02246ff8e0f0e361c5c34e808b011a2474b5d893c818f04e42db80bf0116022404681a10236031c0f18da52e3e36ac17b863f011602240b6850f093a62746d840c782720684063811b859e022c04689630246013434383bb27061b9493140c78236031a0d0c2d51265046e34885b7017e021c0da8e7f02361b7431396990ce6081208dc1b51cfe037406d85b70d2206840ce80bf010e02240ea9699093e65ac10282a31d1a00ec10392f300aa0ab408d82cd0dde5524371946f06da330c6fb8dbb1b2e05ec47f8894840f127c04380bf0b6e1a441028e8d01b6022469b862f2c820b3437795490dc651bc1b68df71bf61aec6f2420585d60ba40a8862e83ab02fc0ce8691225e16dc04780890db21b842cb8dff1c1a19d45fd81d5262e023c0448d9b0aca15847028e0b272e))))) (q (q (q (ReplayFast.packedGroup 6 0x3daca884089810e099412e834100b60d6c9568a7f072d021e34688f2810b1a3445080fb017628cc8a686e520de2752025c34131f62854025839713e6026c02289e080970d0450a801d0c3201fc516932d0de65ff44f0852f14661b942d598f900960f1cb118ad1266501fe0438a15010a01fc1e089e0810f1a4c7a389e1120227541e28a151ade10e40438a32810b285403f89e1149e59cc4f982af142a01fc4f0869313aa021c51997f71cae021402d408786561b942d68cf904ae04ba03fc341271609846ae805a806b28ec3748a15020263d41e794c9320e572a00fca4910de08fa009d505112e4dfc39b960880231a0440a400f86da588a005c6f32d42104c01d40038016000c4968011126a246449240038016220c007800311960f1404580890b5a05040e48785100a50b4498400b8016000c00783c30022022c0448875042e004c463957f0f921e0c99481c70386236c2d6813f273a234a009c00f0006002c43a8217078600440458089072a004c46d92e531b6234c2b688d70b5a0504295853f21be071a009c003001621d400793290f1620c488488d68017003c1e1808b01120234192800b05c60b2c38381c70f121f3c8cd400b8016003c10b887b064a022404683d10d1205a2005c00f0786000c008800b010e022c044808d0de20ca409a832f0f5e1f341f883c7072a0cfc780838d071607f497e400f801622b400188a301120234192800f114a0f44009870702d1003e00f800b115a000c4518325001e22cc3728011011e02240468395065e02fc6f28fe71f8e0b3ca8e939a803f002c456800f11661b9400188a30b4602fa009c00b115a000c451800f11661b9405f400f8016003c45c88ad0006228c19283c10112023409a87af0f9a581c438400f801622b400188a3064a0044044808d0e4616e42c090ff114a0f44b9a81688007002c001800f002622b400f8f4712120054498401f8026003c00588ad000624a499586870fe21fcc8b0801f1212024c49a401f8b52022c04683bf074a1b2c3ad401381160234007801326521e048b0938320ce1e1c3f980030022002c043808f01124d3400f8f4709b6245c474861b0852077200fc90d01262592009c00f0006002c047808900263d1c458934d0fe2419c99a83c7001645fc45a4013801e002c45480350f7a1f24b6e822110e1003e00186910022003c7f28932801f000c3488011001e024c7f28990801f000c3488011001e3f94091400f811602349c187bd0f926242001c00f0016023c04680030026230416880348027022c047808d0b52004c99487870f0220cc8b0936927062472009c011011e242449e83bf02ca0f5c0b582411269000e007808f011a004c9b4883b107220cc3c587c10fea007c01a800300fd00d6005808b011a22a49c188ac803f007c0088929088e24ca00fc08f011a4da441d87c10022022c9c18123088e2432009c01113360b34b33895a801f0ae4008800b006a0294053800f133616c4471939a801f0044005808f011a4da441d883910661e2c3fa88672c4a02a400188b90e4616c46a688bc80071a04009800f0006022c0478089078616bc25b88970392071c10b801f083d02a6008896302c623d2053c2c501521a0416180a7116102a6460896b26524c9c99540a7811e02341e193290f0e1e2c419819c814b00d449e892900ff004416189330e4616c46a68934806b0044047808d0b6a1a5c9cd8035126624f49b4883310ce61a44984035802216d40058697273600d436e85350a5e0b3c03f899b1316171c37480a680ff0b3c047808d26d21a74419886700fe0f0c45c9595116901fe047808d26d220943408165108e0f1c372921b2a6a25da01ac0110b6a1a5c9cd808f011a029401a807f0d8e1b3437582cd015202c40859571059e4de448140b1814a00d403f86eb059a02a437386cd0d8e00442da86972736021c047808d01620b3c9bc80c6806b0044043808b011200d40108037069e06a4909970d26fa02dc08d407f814a171400885b5212a1a5c9cd8087019a0b3c085807f2436439405882cc821716d424a84272fca5402066c00b014f023c04680a7106a4da2053c8c113360f0c10f810a814b00442da800b0d2e4e6caba85990b36069c05380cd014a23044cd83c3043e16a4085d3290f021e2c3c4906710621f3c38e95270bd103362da80110d2e4e6caba8599092a021c04686c70d9a1b9c37582cd015202c416780c70d3a208a063c011010e240c21489a8814f16d400580110d2e4e6caba8599092a021c04780a70dce1bac38c82cd015202c416781651182266c10f90fd265102c603f91232f7902a6008800b010e0f0c452963127de018490240a78b6a166c0d385992aea004434b939b014a266c2e3898a814b125400885b50d2e4e6c043808f011a1a049b495370d3a44941e38841243602c403f80a70862029426f94d50a160a74abe86c4814f00440058697273602c404480a709be10f4acb95f2814f142cab494610d8a0fbc6e4407f81621a5c2da94d32b3e10ec8f994268023002c0478089011a250446180110b4616a42d685af134225ec4b7852f2e362634374807f11ca029c4dc93692a6e1a7441983c7079e0f44433891f120a1c7484a855929061714c20857f0c0e486c22e889f2a4602c410b80cc814f01fc472800b118600442d7896f0b5a) (q (ReplayFast.packedGroup 6 0x34c4208bbb03fa29e4a7a82612b12081456f832f0aa20192102c25704c241bc56f41fd97b21a1c34696a304522f440a8850f010a53d43d9825704c22b7c2a894990fde1b12069cbd917761a1c34681fd14f25a8c1148151059e034a0fecbd90d0e5f4c0a881f39232013a0f7d6670135076ebfe809a8197074404d4009a9a60022039c3e51642032a004c1f3085a4d942bf81db00e607bc1cb821d001101ce039955703e607f4102959f29c64d942bf81db072e08741198cd132723cca102c1db26b107f69b2857f0b7e1a5c0fe41efb2e207ba0fec7250e2907ce2168b4280e710b4039940502aa05346038c7483b710b40ed940500e614bca69833f03e5076e21685bf079a076cc3b842d2fc507e6c4985832cba088a0f9c155029a620463a40938dc2024a0eec3d1008a5b9428c41d58de21bfa0e1c0811e8505a6b3381688377054c2c181bb0a66598a0dfc6eb07ae55cc0e196d90e3e63941b440bf84c2187c6ca8695068242d402797fd30960a84aec81bf017d02c634d80b083a3555c02741c7867e0e54b2e85831a6902f605e8c80836b00d40634033877600ca012c02507e9064e0a0893882cf442400f4161af8a384ca96404f836a013c0c9872302ce1c542dc8527047e071c0638bb3151a2ce40b08bfe838f013c0b396a30325070e37483d721c106d602781690325058610b942d28b655fa027c0c7009d028e8f4969a809f058402788dd07ca08f40c980a3065e0942027c19302c21bbc0b383412846013cb919440834f20543e48fbe82c3013c60785270b8e064c59c8bb32b6a527c4318a8d100605844a695c5059e2ffc575856f1f2214f20d0c3292e65059e0b3804e833b25340c9416782ce0674063834128461c4c38781930d1a35345da8b3b15da011434d954b1831059e06387130e1e064c0278d4d02ce2ecc59c967315d5059e3878166833b067434a804e833b0cbc05180c70326237412d4193976e031c59e832b0dd60f4400e819d151e0f0c86a803f230a307434d87c90c421ef460b974b051e41845c1819326762bbc28c825729e906760638bb7033a0f041dd8aef17060d04b368261009d067660b8bb7018e2cf41e891850f921ef4375832b007e1a6ca5785c521aa3074ba5828f20c23b245c1419383261a2457741938d021a1c60e8f4717ed05b61a68eb882d715b49ca8c5c8197092404dc16b18be1a544c48261003a026c8f79893019610fc4a695ea813730fc3728a3917aa317c0b5801d04822d6c1e88261013630a4afe94f51552656c632409b98be05ac4c4826103f2007404d8d5d129905ae62f801d16062f5451c868902d6316c2938919187e0b3cb21416b8d122f541e0816b0fa2149c48c81f7187e0214614416b97aa360ca6e8b5b05622e620a8cbc9179e05441ca8bcb02a2042c5d5415182a22eaa0b4c72302cf253459a41658c322f84326415197922f3c0a8869b0d3a2f345e581598c365d2cbcb954882a32f3c5e48bc502a21c8c026870f2b2a219c39b8bcb11e6555c5dc86870a1e1b1413083dc82a32f3c0a89667179505460a88bcf17922f14167804d0b8e5654434882d02b215b474585e714122ee410c94bb14ed05465e7815102b322dc5e54151979e2f2434e8bcd024a2f2a046c08d1981032e21580ca826f555c0634003800625c209ac003298504be001913e8237000c3a7410ba5961864085979d255a046cb7686330e1e2cd438980272aae04bc13681372ade191c09a845900ba562401d866d1af504de13792ad0c320564a764135b2720b7c7f18fc71fce3fbc6f284a90cb230ea097c6192596009c37996cb291e116481d411b8c32042c956979d0de6540c08d8383291e193422d91cc8237186408592cb0de65e749568347218a4cb41c7826d06b601841bc410b82361094013843722561bcc30c81f3259618c408596c682371bcc96596c5084a009c21b912b265a186423490a3207604dcb508cd9003d042eb50835a81f70cfc8d640cd8292210a063c0c7072a0332063c0c7009e09741328027067e306c379861913950336027802715ba38aa063c0c727de306a063c0c727de059a063c33f06be51449f792cb00b60cbc14a8371138a152a062c6f32e425afc325402baf9600aa05fd4f7032502dea83824c8163604c00e40abaac24b8a054c3e52cee017a04ed0b5013a4cca053cb350e1e23ca052c21522dd024e6b89032811f55ac250408d851a3e62045d03f045d02261428f9680970a1474c404985b2538a01ad4050866012c0a680490a6200d2025c43300e50126219940d10de624c0248357043a08ccc9c902e8093657c00e4035a07634ba00fc01f146601240258101142a0f3cc7a832b230a00d43e88a2d0d0e021200fc049003e012c0808a15079e63d451d86e906564614ae5801d29921f2434d85c50f7a6054b8594e08093293c02598f5142a040419580491475007e0258101142a0f3c4f094dd0f921ef4892801f149e1d7c81186d12ec1007e025801f142a27841928034803f2854025810113c253743e887c9064a0f3cc7a8a2d0d1629240428a33003e275406285af2eee05a4363828f0ebe572c6c58a4e810b1b94941404b8096292203fc341266e0a94921991b1a3e0c2419980ab3231012e025807f0126278203fc04b0d1a01fc51688a1003a021c12b825d01125104042907906ae) (ReplayFast.packedGroup 6 0x344c2db871505520ab4016816d31e201ec370853707660edc01d830f313101ee2db807b31e205b405f859b0b3e17cc2fd849903c6078490c972b017245bc01d967702564c2c68a801e80f71b7436f901d0b3d00b605f802d0dba1b7c36b93d8805b0aa415685b70e2a02fc03d95190b3e17ec37081e307660edc8628c03021a042405f90cd0b6e1c542fd85f3244e00b400f429f913a3df203dc2a9055a16dc38a80bf00f6166cafc85fb03c6486415383b7053e448c06d849501710a9ea8d90d3092a4144887407b85520ab42db80bf0dc214d41db90c52b5a128415390d3209602d40f1807b0c710ab62db80bf01da17442cd95190dc2127427f850326fa56b4ad5801c855316dc05f83f505521274a8c859f0a1264d2154c0bf07ea16dcc78816d0552448c01d996f2d210aa690a916281230244a9740bf817e02d214fc3b7076a08444d8429793a228fcac08a1084b7063c2ce40638a5e013c239825b00c622dc388829708ce1bbc0048423004e340431086ef21965bdc01391772bce554214bc25b00c61bbc86584353171098e5538a71155a1aac53e425b816a10cc0274251886a640c8bc406380c60072118c1531afd065e2b985c707a2065a031c24d0462013c219806316c909362c1804e8463013c118847508660d8c004963f2dee0fac5f18363258e09dc120c3d1069508c61208433049a31d45f180090b7208c49cd867f013630d455a8a4507a20cac1e18fb10d9604e2126c2410866091e63a96650de22d92120c01d129a4fb211ac5f9023233fca70421d8de65ada0e3c1c7018d081e132967e800b03ac00241fd81ee07f205fcd13017d023e27b808e805f15fc1314021804200ba01ac91900690016070800483fb05d459f40138b56004a04ac1a1079e1b1c367809483a3050400f41959ec6007a00dc20703fa16bc615821d03a200742d18195003e2d2400d815d17860e5c10b83d11d6e08d474141fd803a074410e870b1556007c0ca8a6b0e6a29cc0fe805a832b14bc06383490329081e10381d1816a45440e8801c843b02d416795a3087235bc01f869d2b460b3c00480c7043a56a42058b630b5229aa105c92b041606040ba8ce304fe3392105c20b0516386211fc47b009d08f66928d23057a32f211bcf3f013508a6923804e840f0024027403f809e00fc0fec035016900fe01f95bb040e00fe5f68c57007e2aec5f787c931fe07f47df41bfa8ce5852069c3f9003d00fe62b86e517da034c588822916da00fc5d382370b4a0c9419c8bed07a20f040d683f10f921f2c3e387bd0f72419c0df801e807f08a45b686eb17da034c58883c10b6e315c0d1823d0b5630ec0f980b5065200fca57801d0d361714aab93610b3a2a4c36c90af301508f65f6822916da0f440698b1119ce315a114c0d31622315c3728bed045208dc5d3965111f508dea278bec8453315c2d58c3b044b00740638215aaae02d2069cc5701a616ac61d82c10169034e62b80d317da2e9c37280e881a726ec0694207b2520816bfe801c83fb085c00f41f3a97602d20edc9132f4d072e1958abe838b0e5c7f040e78c425e5c13886a701cd06de6bc82a52b1506562bf993683274ce48b8416ba302459c1764167884a60e4ca2903a816b02d45f34031807200c209cd2b32805016e063805b14e902d605a8ab7032a04e40b38207016a2adc1e1816b0f921e0c5f78c510a5e35dc0c98b0d064a07140638a81036e5e8409f81cb186d07169ac839729c6337c66892a71e65064e6bb852f016a2adc02789af150206dcc70813f029a00e40e2818f052d05ae05a8ab707863efa0b3cc6d18c6171c10283d116ce0f1c05a9927156e0f0c99994f3018e063c0b3813f003e05ac0c988c518a20c9400481f31619059ea96878b1062059a09cc0b517463484631813918da64b457340b597ce07f44d780b501a634845d18be70273076cc4840d38b6e068c9c88ee1283a356c14e81390ba2412cb49960c816b02d461b8be70b6e2c34c2a80d307820c945d181a327223b841a08913078e4d041f88c510fa2021205acbe70b6e26bc10a832b044a068c9c88341016a244c157966c844b2f9c5d18d2103b6466205ac0b32df61a5ca0e93911ae6031c1f080b4842b07f45f34207b1de64a47a398e281a72f9c0698c6d161a0e64c2a8d21042a081c75a891a842b31b41de8c370b563144bbd857f1492318c39a80c716cd081e0a98be70b7a2c341de82150426081c3de88150d965964afb421597ce0e6469081db2db9034e0698b0c83fb07f4102cc6d18c6171c8bf886b10d21f444168a49044215cc87741fd878e34841e888fb16cd07e634d88ba83e7068c55b83c3075e0a94abd8c77051e0cac86a8b67003a1bcc0f987c907f229220f9d1252fa65d8462886172cd5076e1dd87c90f8e1f443de9067003a076c63b862103e6126461b98e3010a31442978b6f16ce1bccb35833718c60e84374818f13da1c820f9cc630dd21c8438f85c50d36248c9a29773186e021462841db8f8e419c25a86e918c5065610b8a4881a72f9c19286ab18c5032e0fc80c6804b2f4c0ed80cb17b22b7cc3f83bd16ea00941fa8169013500965e98bd9019661fc56f83bd16ea1a34b518025072a0652065cbd300cb2f640f98bd900ca2f5c34e868102a2032c5dd88970e6e026cbfe81690aa2589c5e840658196))) (q (ReplayFast.packedGroup 6 0x9e00783c70132009c378833f018e0e2c1c6804900fa5974136826f0b060754a91870f0e2258c49f7989b00c25d0c96e814910ee2c4c93581e301da104c22c80c521e64fca03ec00f004e0cfc1e386f1071a003c1118049801e031c19f86f1021624640ea870f285658c4066989a804f01f4024809911b2009c0439493065e345c05398011eea0c9c906924b1cfe04547f640a7801e1bbc59a870f03e9009e007807d009e524c48c832f004e5a34c0086ef166a029c5578619222a1c3c121835b2e5e02ec589409daaae53dc6ae407d96f2012600783c7013253cc99990b51c4a0d04689804f025a5e5c12280610076030cc82858300fa074c069809d00921c5437a84111f6e307c59580be81a7013c689907900f5030e00790b51c4a01841e39333048a53cc096804f1a26030c83c92112bda1c12061c00f078e53cc78990a326660274bcb80bf96ca00041419432817b068c54340b9801e013c2c280b58e4616c430a40b186820d1204cc04f212e003a04ac163001d021e0ce98a480f74ab4633405b839a08ca022c25f328100fe0078f33072a59dc1f282ab005300a49258968805b16cc91696450aa9007e2b98571009900760c2877e80370d5c176401384662204495400f801e02d48f5800f016a00d40da9939065e016c1cb89c52821004607590ea801f0044007801b055a004c0a8832b003a2e5400f80e923321a6c3658eb50f920474ba5401d803a0044007801b0026054455183c3040a2bfc05a868d065e0cac1568621010e095c67c81dd16aa031caab99530179004e008800f00360ab4372801315060cac0748a73040a639c52e8cf904ae00fc00e4013801e0ab4009802c807f021c05a402d840a639c0ca802480270ab45f7807a802300440098bc3003a08540274011807e1a74102802d0dca00fc007801b31ce00444318013009e02d40228aab15325654aab823918e10116007801b005a1b9401f820531ce00444208863055a02d4c9c86c5009e1f24009827912da30acaca91851f7e0f4c10d82ae805b004c01f8151184e1a741028aff008a02d45aa81370039004e01f801302a21a7400f820515fe0ca40078aa30946654c00d82ad065e011405a8b55017a4fa40588108803f05440078aa30786006c1568b952d9a0cac0a280e8802700fc007801b0dca007c0168013323a29cc008807b8f920cac0694013805a003c372803f00360814c73801110c6004c25a86e912362c12009c02d007e0ab4007869d00361b9410298e70022218caac889710660f1c9999939051e433400e97610026185c56686f315a100b600f803f055a003c34e86e500362df410298e7004a1ba49f883c726660a3c03d401f807e0ab400786e500360e64c8e8011010a218c3c5801f150600b403d828f05220e7406181d1039202646de80b480f71a7437280b5003a5ff45729939002500b615484b4803f003c00d82ad01d1003e00780b901e202fc00f800f017208941568aff15ee030cc9c86e52d1d007e00780bf15c9003e0e282a7001e05441128bc30b561b942db82ad31ee2df40428897102a1f044198863003e00fc34e8291268e4dfc4da86d1090e171412d83a4803f089415c81c50b6e007405a8621067e1bcc37180c70d1a042c479944106ae23342cb962a801f00b403d83c1044a00fc34e8095003e003c5ca85ab1711007e0e282a7003d02c61a3869d07821c349f487d1021a142c8cd82570426087400e401f838a00fc1e082250d3a025415c802d0d321c3c19485b7055a2e545c480c7067e1b94042832f0336007c9f487d12c6e142c8cd801d0246084c379932d23b651341ab85932c0900b61e08329057208940e285b7055a00b4058803f0d3a031c19f81f3012a0cbc00f8b951712021405a87d1033658bc00e919b22be1bcca20820706ae07d4b1581332e4d02c601683c1044a07142db82ad285202c45ca8b89010a031c19f87d12336084c00e86f30c421b8c8348ba329ea02ec81d40b187820ab4a6e87c90f7a02c440a86c70d9606840ed905e8163007431086f307820ae462186e903421a6c058867520e26182112c22503890abe374871d0b96000c91b41c5855a0714157800f172a2c8c3728b3306560ac405f961120f6570c2d5869b016a563c5c442b1807e59cc05f8ad8855f07140078b7c838b0e6459983e5017e64e419781c4855b081400e99390d122b94c958681007e02d433f87092aae031c56695c30d361264989422d845a34da102c20501690aa63748024801f003c02742a7801e031a14fcf431a8e1ac40c0879b1cb1094ebdd9959007507ce68989a71241076e14780b08213143c02640f1ac2202feafe80b4801f02fc0168109016a1a341fa816d0e260d04689962f03b664e4197819b001e068ca798d7b218a0f7c1ba921103e603c42e895192ade473c32a801c83e71a34116911123b63854a339167053d076e1a080b5017e00b4346832f2cda0aac65480db072e06fe925968c8337042c0df410d86521f443d9810c82db0364115819b288d043663f883682131c3c0f940b9817e02e457b80b5003a555c02d40b98212128c05c85bd017e0d040d1937d2e2e0364a224109803a0d1c3798109034602fcad683b704a6092c5684109868e02e42de80bf11ce068c01698f102da0edc34681da817300b405f83f500f71a3405a402d8346) (q (ReplayFast.packedGroup 6 0x3cea028c00106ae01848c98d1b00a20aac0588d2b022e253a028c06100bd006600e804f00c200641f2805100b2030c02fc24f2d5101661f2877f1cbe048402c903500be15ec40888170ece1d04b75962d01823c240818e01008e01e471f8d5280bf003c2b185612072410c282924f2cce5a6a02cc53b2912043c2be405187ca03b432d877f02023d2c72f812100a2354c8b38e0101ee07f402381b90ac24be4071912880a30f94076877f1cbe04847a581010cb601441808041031e01e439d87410ece1e4c0af96f9315a54848cb96da803315b40309389003203b402c805f01f326cc668405f851a5c440768f3b1ca607b4090804100f21cec39e87410ece44843c9815f2df2050caa798ac80b34e2403082ab00b2492c02f80f19a560a0c69f40d380c20d941f789e480b34e241a0806101b660fc02c89b301a501660309677055601647d940ed82f205f471e40d385060184b3b8ff700b3029c1b54019a7120184155920d0032337469581790242016408b96771a7e354c1b2832b13c90166906806106825c5c0818ccb008e07fc02f822f1a7e06b407c81430ec21d24193809e803301841a09717020607fc155801900b2068c1174059801e05fc06e80f3022e59dc03c873b0e7a1d043b39121102e15ec2b180591f6639247de836b02425224b33924f1f7501661408ff72862394a00ec04f00c203b4078801d06820aac9c499051d3e4834676828101a6045c757401d809e03b407880cd00c20074901909f1d82388c02c96a90a763b2a00ec04f01da03c40668061269201847608e23003a33b2078c00f019a01840008357232648bc0658ec11d2a33b446c828704fa599c75794fd1d3d03b6066856d00c200040768357019603c4084812b0f364adc8d9860d11b2354c7c282871fed04260308e871d8233b40c3877e81e3003cbca918123463b0474a8eaf01b6236413d966704ee3a7a065c00106a60d5c0308d130556490474f8e95019609ec13e80db01b20374757913119d903b6066856d00c203b48b380f106824e24c82920b1d0e3b047118d9d1d5e060c0dc83ef06d64c1c4e140f1801e459c066806101e203ec46c95332f321834b51858d1b5e297a07dc0811e9503c600791670efe3b047a58e5f1e264fac0ef89cd2cce2742076c0cd00c203b46a98ced19ba342c789818329e61dfa076c0cd0ada018407880ed06820aac9999389320a3a7c14089b31d5d03b603080ed1e260142078c187030a38f2028c77f1e96397c1808f09008207ac0d7805081db018476084450efd034e030834105564e24c828e9f00be532a066c06107ca59dc1a082ab320a3a7c065938900be492c757828119d9032e000835723463a5413e8cec818f0d04030817902fe05f406282032e2e33fc0458cdc818b342c8d18e3c8117427c088920d0115030e05a8ec100c2480c9178d53030a397a05ac17902fe05f472f8d5323263d2a053c0b5001d00564e180151419026689182a10761009e07680dd01de13ec0134095801e16cc2978553084622dc094978b26890246126800e80eb000404a987906ae0aac12a405380c2024400780990b0600b402980c2805f003c39185830b6624640048d130e2a00bc34c807504b20a84c8f80a68187003c48c8be280a7003c01289190b06599c1198a0f17b6273c0294099801e24645974091801e2464048809916ba599c5b24099801e02441e189190012160c2eb821f0b5208cc04c81a70d0e2d1204ccc9713de15cc5ac409181220f0cb4a80c3027e0262061c00f017f160c9ca40b7a73a003a04cc00f0b8a160c48c800929c2063c04c95a1147a273c0de8e132afd029e66882e48133003c2d98723125e08d43074091801e160ca4f85c529c24e540c7813f02c101c60a8807100c202440269545009a171c1678151078627a400f832b118902460078061012200040ce966716a102460078001033a599c518800f000201c40ce85852cce054439183c3042e43d40c885c50b625f54307820303fe53cc5c8407d801e1a543918001033a09842c293a080e305441e18c3d00c2019e0078b4b02a20cac86a95c318821a6c0ac809a80c3003c1ca800080930204675403f851a336a013d1432689004693d864f017e012404d815d1d5e0a0c74f400b97b6316419594010dd2200440490670fa21c7c25a83f90d3631ac56d8aac8003002c96580008017003c0008067001e01c43e18001067e1bc4013963100160e346a392dd051a46cc7f0400b801e000406381d50e1e01c4121810b2c62436c9fc80610e2209bc3e18011067e1bc404c803f02ae49ac6ea803b329e002c22c8f7b08fe13f48bb92932c7e02440db971e807f003c00080c703aa1c3c0388243021658c486d93f900c21c443e1833f013204b40a48131032600fc880859a807f000404c80c70466042c19f94e9139e00fc1468d0680e3003c000833f0de20e3c1c5820d01f500460078001018e5dfc0658919038e088a000c001002242d41f240118022541c0009677015206fa000c011004e02dc06180008023029c00780eb01b6009c04c80110dde551c37f807d0e1e030c00083071fc2131c14680711a8d030e134827f050619bc7bf920b1fc10046013809900224054075954700fa02fe51f85c70135029e06d980d07ca42d492583092d1901f601381c3053d012604d85c716bd) (ReplayFast.packedGroup 6 0x3a087d2c3001d0436865800e821759940074109ad46003a083d667001d03feaa9800e81f7554400740f59c6a003a076d10b001d038e856800e81a7161400740d18dfa003a066c723001d032e37c800e818f1bdc00740c58de2003a061c6ef001d03062c1800e817f1bec00740bd8b02003a05ac00f1232001a01cc05f000200e41ab8051018900e6146805f007200041ab828b1ef100e6007807700be0184a7e97972316461c37780390c4a4434bff80b5090a160c00340b58a92392cc3d9027065d02961ab8000813f12ac0f38715015a269202fc05f000d025e0f7800e80bf003c05f804e808701c454e401d80e2299200cc071139100460d280a4800f00640008061003a00441ab8097000e010c04f877f00bd027e000835306ae175c08b94f3052a016c48391fd32dd010e000835700c2354c68d809f0efd001e04b800106ae00740038d531a36010c04fc11700a1010e00083571a36018414480511a7e53f4bff8b78800f010c0bd80cb0bae0b3c03080070086088404f80b5100620a42f280ab8b8e2c6a04fc8bf0049010e007800700020d5c09f801d0bae0b3c2f588291056200c3b98189031a02ac05a9041194e3e147a586fb008608cc97981ad03b2075c78487151c0219fc07a9373058e027c3a2877703e102d609f80612d52500458d40ab80020d5c08b94f300b6530478f4097800e04fc00e85d7059e01dc04b80ab2c9617aa055c00f003a464c04b80fb22ce00048d180db00aa46041ab80610432028c52f85b703c601e4bcb827704e20b94377910d1a2e164c6e78b1b0512171c8034079800246041ab8078814702f4a794097800246041ab8061023a1dfc08b807980a203441418f68800f007403c800729e6025c02a80bc812f01e40038097022e00041ab9496812f01e4003811700020d5c028407980020d5c00e8079011300041ab80e28023003c00c801d00220224051856d000e397c0558f85016a03046f88097206903063cc8113057d02d606180fa8157175c906924b1cfe3d3a051c089003a0184051811d0f86031a051c089010e004403096a90efe02d42388b1b11761a6c051948d0c9e2c82051c061010e02d458d855708e21dfc2eb80ab1ffe3abc729856502ea401c0518f3a816b003c03091670bae1dfc737814114be654445b8b20815701841938d17318a2de2044c011003a01842eb8089021e1dfc0558d3f05120a0c68d8d2b2a0e0c54aa38d6905321c6cba68d66815701841468e5302ee060475793491e75001e030800681130224030810681130074044811d002201842eb80ab0efd02260309187002200742eb8089015719f414c408980c21dfc0764011803a4ccc9c48011015626cc0078061068264149c494f3022e000449b86f9016a3cb404440b5a6660914a79811700c20d2c05a802507a227aa05ac1170682344c02785d70002171c10781a932de217407f40ab809e00749999389002215b44d994f3022e0d042eb80ab0112177410740abacfa65ba044c5d7021a0222008d389022e0074906920b00223ca41418f3a8023003c9c4924b01ba036c905811700c20d04c82804f0bae000405580b502121be4238996f24f6004470f9058816b492c06e920b241a045c0308341320a175c2b685dd32de57747e1900701a63b52055c10b044204242ba81508153492c8d19388803b175c030967725d60f9408b8001019a00741ab80a92496022443980ab0422082410785c728be33ec1428eec81570334000835700c20f9408b9677249602a443981210bae4bac04481ed0682641414c83eb05de02ac10785c70b9204d409780fd1a7d02ae03080aa81133ca46878d0a803b01841f281172cee0f1c9c491a3016a0a544838211270100660308019003a022408e83e501824e2208ec11d07263e1208ec061022e0f947c28079291a0afa08bc0610555022600e8061011244643e19187021f354c1468ff68113007403080c701120f94076cfb3050a354a063d24b241659dc7d982831fed022603080f9001e00040308351320a0d5c00e804f126e16140638cdf2a8e0a64506832b011234fa063c00f000224dc1a580612ac259dc2c286f906a26414689835720ca0eb41228299018e48747db40c7848a0d2c1d68a3d318a4ab4ad6401d801e013c0308001078e00741a88357018e03b4c8294f3021216141b5810b053204360d182328217003c2c280010df24834238924b2416036c06e8e7f00223b547ad81751ce104267e0828505063594905900481db003c027801d018e00041ab835100c223640fd96a90efe1614737814114be5a8c2de9533299e022c16f8936818f003c0308cef29ee599c46c401d801e0f1c030801d2f2e4ccc46c85852cce3e2ca7e8289200900760078061003a161446c938900a23da414182851ef2460468d405184fe0a2c1448d2b2302034200ecf8b04fe3f0200cc0610002007400c835700a203041e3877f06d60aaca7980b919fe464c08b8294818300041ab80c1018e354c071cf8523020afa063c0c100020d5c03083e52cee0aac8d18d2b04fe346a060c00106ae018402f83e52cee0aac06080c5850a3da2060c28704fa4a647cb40b580020d5c8c9805900f3354c02fc28b1f09016603083e52cee02c2028c00106ae04fc030817f02fa016402880b507ca59dc0634059818a3c7c68581130512)))) (q (q (ReplayFast.packedGroup 6 0x3540508435084600e40088073029a152401186e281ab4f4c73f956c8047189493590b301aa148cab6401180c2008c01c804f00e2054c035802d000200d40668010807301c49ca4011865e286c0088133046d008e02787110e1e01c49fc8023086a00e401893708073013c2118435025a0024050870f014a05342a482528047000402787110e1e01c42ad8481014a05aa000c04f0e2201c4011803909f258a403091fd01ba000484e852f0aaa024e05282948047013c01a8061019a000c22d802301aa037c070940927ee46444e7802880471c4405080710046579c04983432cd5024e02780350e2201c482b8b6104a1008e02784590012018438880a10e1e01c409695e70046024caf1402380460964c1a979705462b42078c22116b9033e3488e7b0186605407398612625032eb3b879881931dfcb54857511b101ae9ca8423000601ac232845f258a04748f4406ba32601aa000c1b10001031e0648000817f033c00040b39ed60002058d4f9000102b606580008143031c000408386a20002039c353000101c605f8000805f0184017406b809e0024211803528ca002403580c5257e0464ba18003016201ca035c10b2c8101a63408c6a80b701c452b401186ee15142258f52800701840008003002218149108b7108da47a4aa380bf2c8200f42e1923504e21ab431280fa8007003c11985b700c2000a01ec0c32961006e8b3919330f9000e034800f2a8e006c001811704e2541c011909f01c6551c86c8b790a95000e0008011001e038c11995d72a8e01a486c81ad23d2006c05f80ad01065a6c9a480b300b607fc081884d2f1a03cc38a80030d5a030cc21917b2e79000e159803d0d5a1a64251897d0696028468b877f0e8a012c0789309047a01ac0018d42809721cc0bb828d009502ce9a4800f23d2020c11995472bae1ab405940d781862664c9d847e8167030cc21864d24b604f493598d303c9020e02780010022030c31086510bde02fc00782330e2a1934332954700d202b423484710b3a4d24071954721b2016c0818082815b000405f80c307ea337c38a86210cce1932034c00f23d2551c11980c300d2018468982ab05360d047c79717109a067cb5a40698002004403480010022003c11991e92a8e006c05f80c300c212ac05980ad327603fc08886ad028e035a088c0010022003c05f8233018647a403080e3095602b407f867d2182427c00d993b0166188476286910cf61b8c0ec97972c8a020a07fc9872d55035e000800f0466030c8f480ad2182551c33e86ad01ae07641ab81492bae5e9c172824b2e79035e0008011001e47a4aa3867d0466030c03080e3017e12ac05690c1213e006cc9d80b3006209c415b940b261e020e041834a815b0004119954701861b841a883532d2e02ec89d867d015902ee03080d7133102ce06180b3081a266460f40b3894216dc762408389ae0ee43bf401b8022006c007954723d2013c03086190186020c09287130d5a575c32680ff2a0e11a4c5f401b8002030c0648232802f030c31099148023000400b80c301a2033438782330cfa00440eb801a8023030c06880cd0cfa0184aa38233002e00c413880110c42194405d80b301af116402740bb84be09aa059c0170186034406682330022188401897fd016621dc3889371213e340401d804f02764094c04401180c2030c06880cd2a8e005c01882710cfa08cc43b806f01c647a438786ad0c9e610c32690c108220d7c5158011039e4082059c0c301a2033411991e92a8e005c3889641023202cc42681e500020d5cb944017802e030c06880cd0466054c06180d1002e1c449c9406f819a08cc388812e802f01bc0a880c301a2013c066823310ee019400b954721b2018457180c301a2033407191e904660c9c507857501762de47fc406f8186034402780cd046621dc032954721b2018407182cf042601bc1958afb07822d3c1e8868919464762037c0c301a2013c066823310ee019400b8061059e084c037954721b20f0407191e90466035c2ba89de81af0f0405d832b1a2e3fe205dc2ab03660444046406f81860344066887700ca01bc05d86e52b7e47641e881ca81772c9c2ba86bc80df1b9409b406580021c4438780c311e6186470380bb20760d5c05a9604802f030c06880cd2a8e436403080e323d208cc1678213009a1b94032806f028a035c06180d1019a4ecc91f869b3222059400b40d7ac36570c359959c80df57ec1e082ab03662b24088824080cb030c06880cd059e0184026954721b208cc07191e9141a2b8419380652bf60aac0d9834129e60444c82805b00dd019606180d1019a1a24372870f0e6220145ed944101ae01920a2cac9026f1a24ac64135a30a270a056c0ad30c504ce012819914162a9204fd1fd065e194c133809e82631c4c317412fa45e4c3a071d67725d502d609d90dc80f3030ca474015802a009202fc071153d001e003804e80a311c407140398b66119492785310aa5001e003803900be00041ab807900a102264df83d1138501460288d1a800f017c05a800723460184155911316f20222003c05f007200041ab8d1b000e0a2469f4007800e00041ab830700c253f4bcb80ed0e1e46a4197400f82d2003a096c1bb001d04aeaa4800e80d301a400740c98192003a092c125001d04a60fb800e8107020c007411dab4e) (q (ReplayFast.packedGroup 6 0x7c006402384be01549c440078066045c017800700660d0401383b10016045c4d998c6800f00740198341004e0ec414e8061022e002c34e8be916d20f44011802f258e1adc0034027878e00cc0168061148200cc08b802e8017000400e8033009e041cbfe806106825d241678027009a2f6c5ae83d10015009e0138575007e00945f28681006900fe0138221065623b45ac8c6107a20fdcb1240278002009c0a8403580020b3c45d85c7113624fc34e8959078e596c4e94033809e0074019800f00fa00d400080970ae2313201ac033003a01f4069800f00c20f945908e61245a091ca178096806700cc01a8061003a012c01f405980c2012e5bc97fd164100fe00081511136009201ac01d17ba5ff45ed403380c200cc09188d90002007402686e5059e0184195803519d25ff4b60842f185d00d6000804d0dca0eec167918501d21f1c034906716ba31a411d80ce806700cc0008061006a2c640cb8b8a806b000403083bb0402019c61e4033844223b400082cf003a15d437282210066026cbfe8b9680670eec35e8032805f024c439402d822e0d0403080232cee02a2015d24b2711008e00e83b101020a74a758023232625ca00ec01d009e0184197802d01a6041c0178247012e057401585711caa48b4758402b80020cbc030802b1c3a489c05996a91c9d00ae0008151020e091c069832f00c248b401a802b2346146c05c403580b20f44755402f803a286a016c01d005a00040a88bdb03820092016c061003a00b43728a1b005e2b2c5838197160100be00082cf0d120f04ace80f12b7d00b60008061003a0134013cb4f032e30f200ec04f0002007401281510ae214ac19780610dd200b455f815d004e500440088090f6a202c3ba94cd0ace062c56785c700ee045c57080d3011900b6000801d004a05440308689005a01ac0178abd022e2cc406181070c3219340fc8b2c805b000434480250dd205442b8852b02ba009c0179401078a2004404906710161dd42b385690312062c2e385cb0b9a01b407e82270f1a046c1ed86a30e3d009e0008151059e16ac094800f178100760008061004e00fc3448329003a00b4b3795c3012e026c34d82cf01860594ace86e5188100b60008b4b005a0b3c2d58129168100b60008b4b0dca1a24b1b809716ad0076000803f06521a24013832f00c200d402583c700d600bc00e96a9005a175c031406b80020b3c0948001059e003c2eb80630b562d1a025c0010dd20fc4ae587c90f8e1a74401906722fe018ca0082cf0252012a031c001009a003c5a8404b80020b3c531800f02121a345b4403580020ca434483d1295e04e42e286cb1236168c16780cd021604a400780d303561b6401a9361115d00fe1958027065e01840258ac70dd6570c01f809b0d36045c30c812a80970004013832f00c2012c1e88ac50a5615c403180a529ea3574adc81051585018e0008ac50ae239540e080d31591012e030832f004e1ba401f80b3022e0fc4ae587d10d3a014c05282651c9e59dc84e804b19ad014e00094f51aba56e457e808515e900fe00083e51a2e0fc47278ca32b961f24052869d0d662054a7a8d5d15fa16ac57a403580020f940ae8eab162e5aa42d5802e804f0cbc03083bb006a014c01f80270245014e00083bb07820f0c9ba8a5314a229641958a5b0ae202cc0ae80d31d6100fe094800f019a042c2de87150db600fc1dd83c115ad00fe0b69852806b0eec1e085d7044200d401f83f5157a065c569403f80020f041e1937514a23d5452c4035a55a53d4c2380a502ce08cc1958e32805f14ac2b89352805b344c03d98c132c5009e03d94a707ea10bc0b340239c9e38dc144920d1c8100662a580a5007e393a008ceb105063a82004c0190003000400480ed009d0026027800900a6043405b8023002203d403a4011801200b400880530462002401780228013013c01380c10b66014c2aa85530846560c004803500c6008c00087151a2653bc04c869880c703042d980530aaa000406880a50aa6108c01180f5022e0954a774027804e03042d980530002034406280cb0aa5009e0298023000216cc03194e1268a5e2c02780c10012120421180d12192120c04780c5004e148cb3b901a80c7018c013804f0182648a031c023068265ba029c0010db20244068402380c2008c2eb80530122013c0358f610465014e027803516f2013c06080230bae014c9ca922d1cfe000407683e500e6018c508407380e6013c060802307ca02542b982211e990256011804f01820404039800101da2b9cbbd821f13a101ce02780c10046175c0299395245a39fc01a83e5163628dc031c0c10b6614bc2a987990659014e02780c100460f9402980630156008a031c04f00460f94031877f009e0f9401180c1272a48b40318b1b0ae63d7c76c82212ef602ba031c0c100a7014caee4039a7f6242a011c04f0046236401c8011017a000406886d900c6503201cc02311b202f42dc8001009e01ac01c85528047013c00080ed0136008c02780c100a716cc00080d10db2018c2a940398db20342011c023005b0244997806b009d008e00883e50122013c01680231cfe5dec9ca91a300a60cb44e640238002013c048802d07ca02541244011800216e405e86148003013c3888071000200442ad8481047e0554938401180e2033402780090002) (ReplayFast.packedGroup 6 0x1b5c70389dd0352361c83c8ca90c66036c389924b2d0a079c2a08009138e620c4e189bd0dca591a00ed4f3266606a402782451a260d0481d907924223f3c29a8416802f030c30c8079016a104481d400b80224e2412b8d130682013c006800700c20074b3b9561004200a4017800b0186007cbfe86192aae01e43269685082247344be85412076005c02380f7023e07a4247802b2251007e0078061001a59dc014800d2952273a005c007148a018400e800b2cee00840088d130682013c49d801f076e009c21781a9180d009e9c4825d009e631412b8d13001a001cb428541004e00ac983807a805700042638009312a26f44e386e519f1009e0d49078803f4e24c628341009e01841f690c3243a361a00ec01127120d040278061069653cc999924b01b6007400f98c5195206a46c3401f800e291200ec01d0695004600380610efe0f941a58011003b003c00e834b22ce00344b9947f139d00760618087255e0184557807903ea116c208870f00a1004603080070202002c1dd89f106564354ae1873914961a6ccb08a44801b001c001800d241a38fc7168a44801b001c030800d0efe0f941a5400d852a020c0018061009e5c5c0ff800d046608bc9a180d30a36547a006c061052a020c0d1971680172844003c007027e01840058a4100c20f9408b92270042009ccbd400b803e001c006814100c204fc005804f0682045c9c49905003600ac530801114f608cccbd924b01b2037408a85d5004a171c77588ba8023034c012801d02ba0042015cee10017002c003813f00c200340a08a5f005600b49a48171017e51fc98780d906be170c02c9684805b013c003813f003e0184006814114be00e40168059065e345c5bc8b21064e2abc001835f322e1f0c2388078805b00b4068806100b22de40328b20805b01840618b20805701840078b208017007c003800d0282018409f800b018e007405686db00560c646aa934903023d32015c01d004a01842ab80811d863d340ae808b04562982005c01f003a0184005802382e2155c07591b329420d2a005c01f004a001c030800d00160574027813f00463b0c04084791d0a3b04019867d0d8600b2005c001059e002c5964023800e04fc01f80330cfa0d2a010c06107ca59dc015401f800e018409f832b0042008c0018033004e00b400f93891641007e09f8033004e00b40018061010648340278b21320a00d400f80d3046500d6041813f2cb6009e0198061009e0f94b3b80e324760d049c49905004d00ce0018061016253dc1af402d86963e54906827280470cac010800d0dca0184003813f004600b41f2803500020cac0308033322e3c4c0f085bd0b8623640648b17044221fc1e080591a2d00ce8b3947e805b001c09f94a880470cac0108007001a0504030813f005a020c01b804f022e6414cbd924b022a59dc01980431e463a047a0802306ca44447d7812514d1010e195802100c2001c0ba8221030600440698471029601e44e7403787ca297c79a8181010234f2016c06127120f9452f8f350102152a010c007001a050409f832f318a00b4010803727120d7c36d80c704c500de0308007148246cc00681410036482c52f8171007d00b61978061000e04fc33e92a3018e4d2405686db005a0d7a010c061000e04fc1978031231646cc4bc803700420cd4a3f403fb1da05d40c0804880430184105802102e500de8d991fd22ce044c905894b013e077a01ac03500660d2a01ac061000e04fc01a835f0a9602c44cc9167010e02ec22d864500a100d603080070f86445c0b898ed11320a340ba8048806702044b9402781a617fc8b3920d260d006e03080f8801b00040a8832b0002001c09f800d318a01845a78001004e00cc0a8804d0442001c09f800d006201841e885b7006a00dc001801b01c609d41a54037a9520f9479a4035827e4c3c520862f241219f4c7640338002001c09f800d318a010a013c001001a001c09f800f018e02b436d802706be017c016c13f021216f411682df2496007a006c001000e04fc19783dd009e003400780c701a61b6c013801f22ce00b49d49306805b000402f40278002033403081ab0b7a017a00fc13f0059003600083dd065e05440308007027e01341108027003e030c05686db06be008c0069349005b049c0c28ea2801b00040268061000e04fc222800d320a5aa2011c557241a3cf40bc8e80803f00040138151009a088419783dd009e0184003813f0046459cca880d10aae15b423c847708e200b49069389003d00b60f381df1b723cec79b8f390b1a3cfc35f4027800205440268221059e0f74197805b0466324c3449636804700040a8804d04420f741978061000e04fc011856d030a3a8c068806f1a09008e00083dd065e0544026822100c2001c09f801f06826414c8b823301c6596a00fc001059e0f74197815100c25aa41f298851ff2328c83d8f3500e219fcc9f90770465007600081510ae20092006c007027e111491395232e9a05c40b781df2bba00dcb1f84cb0451002e8c1817511c1001e00e803300c2045c0038691054a01fc6689947005d001e019801d0682013c00586a9004e0ec41d9829d000e459ca7596b10046427484f81151e82003406981a3139d00360008007003a00cc011909d022a427c0058341004e0ec414e94eb22ce5ac435480a71b5a))) (q (ReplayFast.packedGroup 4 0x46cc19794fd230e462c8f3800f2ffe00c417582cf31d204fc33f980f02a2009444d8a0c8007001c030800923fa46cc520832f00061dfc999801b2fce26541828653271205ac96380b906d639fc48340038002001c004800b31d20cbc006800322ce53ac9058305061603941af82eb05fe1b6cc2b80c702620a5a001c0090016001c5228009065e003400282dd001e000c0058061148218dc4e785b70c5d001600780030186002c03093f7236647f4003835f0dbe266451e800510960a4a006c00900164fdc8d991fd000e02948c08a450186000c007892b0baa28f44e78907029e05240ad973c80170cbcc6282612ffe5fecafe91810dae031c0094009800e0184004813f005e459c8d1967700160034b5884c7150a3092006c007148a002c0308009000e04fc01791a32cee045406e80db2326021c087803d1cfe11c451e8f4f31d5002e0008009027e001c01791a300c259dc02a80a30efd0026008800b078e53cc0d480112712002c1e39333001243cc0068007003a291436b80c70dba4e2468986230c420114b6a83f50a82005a00ec011001a52a4008938900160f1c999800921e6003400380170a82492c02b80dd3022472c0958a44802f0184044400980024e241e39333048a53cc12b8d130682013c006800700c2631449d8017003a) (q (ReplayFast.packedGroup 3 0x39c17f950701de036c070800f0186445c0419797009e1754006943d0a46035c20896910075003600082cf000e0404030877f13ea20543e491850029002e02e80612a0e036cb4291b9013a013a004c00100c2000c00381170efe0f94002854b29ee003c16780a5006600640808009098e3aac6518d3d1e6a379c09081ed008203dc0dc814322521d84c0787492fd500260008061000e045c3bf83e5000a152ca7b800f059e541c07780db018602940198243222e020cbcb80e705d2502c13082ff0d2e079cc74993b0a4627d4027847f102a55bc3e485d5026a4bb443240058002018408b80070efe0404bcb831b23fa) (ReplayFast.packedGroup 2 0x700c20004789922729e61dfc0114001800e018400181172f2e04043bf83e5000a00048b380870f860b94b8784c713b2275c1dd83f12b861a744ef87d100a50006001800500c2045c1f280070efe152c004805d001600040038061022e1dfc1f280050a960984c7494f70486)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40623 : (runProg 6 (evenMask 217) (s40623,get4 s40623 0) p40623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h56 h63 h64 h76 h84 h90 h94 h96 h107 h109 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,Z7714,(R u1 Z3 1)⟩,⟨(R u71 Z736 71),(R (R Z4821 u51 51) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R (R Z5670 u36 36) u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,Z7004,Z2495,Z2495⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3998 u76 76) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z976 20),(R Z4987 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1868 u116 116),Z6057,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7191,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4352 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R (R Z5279 u50 50) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6780,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3120 u122 122),(R Z7343 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z557,(R Z4595 u107 107),Z557,Z557⟩,⟨Z1381,(R (R Z5526 u36 36) u50 50),Z1381,Z1381⟩,⟨Z2280,Z6894,Z2280,Z2280⟩,⟨Z3451,Z7531,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3754,(R Z7750 u28 28),(R u65 Z21 65)⟩,⟨Z777,(R (R (R Z4844 u36 36) u51 51) u76 76),Z777,Z777⟩,⟨(R (R Z1738 u36 36) u50 50),(R Z5711 u50 50),(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R u121 Z2544 121),Z7044,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z269,(R (R Z4044 u60 60) u76 76),Z269,Z269⟩,⟨Z1054,Z5017,Z1054,Z1054⟩,⟨Z1920,(R Z6493 u28 28),Z1920,Z1920⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7223,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4416 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5426 u51 51),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2079 u120 120),Z6805,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7407,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4667 u60 60),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1470 u61 61),(R Z5570 u60 60),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6918,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,Z7787,(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z4885 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,(R Z5757 u107 107),Z1759,Z1759⟩,⟨Z2655,Z7086,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z4107,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1083,(R Z5210 u36 36),Z1083,Z1083⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨(R u56 Z2894 56),Z7260,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z453,(R (R Z4463 u60 60) u96 96),Z453,Z453⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5455 u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2160,Z6835,Z2160,Z2160⟩,⟨Z3355,Z7443,Z3355,Z3355⟩⟩,⟨⟨Z667,(R Z4737 u76 76),Z667,Z667⟩,⟨(R u62 Z1515 62),(R (R Z5603 u51 51) u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2393 126),Z6940,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3596,Z7623,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z908 90),(R Z4953 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1815 u107 107),(R (R Z5803 u50 50) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2744 u61 61),Z7141,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4235 u51 51),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1118,(R Z5240 u96 96),Z1118,Z1118⟩,⟨Z1977,Z6749,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7297 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z515,(R Z4519 u107 107),Z515,Z515⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5490,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2196,Z6866,Z2196,Z2196⟩,⟨Z3415,Z7485,Z3415,Z3415⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4782 u60 60) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1591,(R (R Z5636 u60 60) u96 96),Z1591,Z1591⟩,⟨Z2469,Z6976,Z2469,Z2469⟩,⟨Z3644,(R Z7688 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7727,(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R (R Z4828 u76 76) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5676 u36 36) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2500,Z7022,Z2500,Z2500⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4004 u36 36) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 (R u20 Z983 20) 52),(R (R Z4993 u36 36) u107 107),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1874,Z6213,Z1874,Z1874⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7198,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4371 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z5294,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6784,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3192 62),Z7365,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4604 u51 51) u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1388,(R Z5540 u60 60),Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u107 107),Z6898,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3456,Z7538,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7759 u28 28),(R u65 Z25 65)⟩,⟨Z783,(R (R Z4850 u76 76) u107 107),Z783,Z783⟩,⟨Z1744,(R (R Z5720 u51 51) u107 107),Z1744,Z1744⟩,⟨(R u121 Z2551 121),Z7056,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z288,Z4067,Z288,Z288⟩,⟨Z1062,(R (R Z5024 u51 51) u107 107),Z1062,Z1062⟩,⟨Z1931,Z6597,Z1931,Z1931⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7238 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z410,(R Z4427 u96 96),Z410,Z410⟩,⟨(R u56 Z1197 56),(R Z5433 u96 96),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2083,Z6809,Z2083,Z2083⟩,⟨Z3319,Z7418,Z3319,Z3319⟩⟩,⟨⟨(R u109 Z644 109),(R Z4679 u50 50),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1484,(R (R Z5587 u36 36) u96 96),Z1484,Z1484⟩,⟨(R u62 Z2364 62),(R Z6922 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3527,(R Z7593 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7793,(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4892 u50 50) u60 60) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5770,Z1763,Z1763⟩,⟨Z2659,Z7102,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z4199,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1098,Z5215,Z1098,Z1098⟩,⟨Z1962,Z6725,Z1962,Z1962⟩,⟨(R u57 Z2935 57),Z7266,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4475 u36 36),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 Z1276 121),(R Z5462 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z6841 u28 28),Z2171,Z2171⟩,⟨Z3375,(R Z7449 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z677,(R Z4741 u76 76),Z677,Z677⟩,⟨Z1554,(R (R Z5611 u50 50) u96 96),Z1554,Z1554⟩,⟨(R u63 Z2409 63),Z6945,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3615,Z7634,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z4960 u50 50),Z917,Z917⟩,⟨Z1846,(R (R Z5838 u50 50) u51 51),Z1846,Z1846⟩,⟨Z2751,Z7152,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z329 71),Z4315,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R (R Z5252 u36 36) u50 50),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),(R Z6754 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7322 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z531,(R Z4536 u51 51),Z531,Z531⟩,⟨(R Z1364 u28 28),(R Z5499 u51 51),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2213,Z6877,Z2213,Z2213⟩,⟨Z3424,Z7496,Z3424,Z3424⟩⟩,⟨⟨Z705,(R Z4803 u76 76),Z705,Z705⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5643 u51 51) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2478 u64 64),Z6985,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3661,(R Z7692 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R Z7736 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R (R (R Z4833 u51 51) u76 76) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R (R Z5691 u36 36) u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2504,Z7028,Z2504,Z2504⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4014 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z5002,Z1032,Z1032⟩,⟨(R Z1897 u45 45),Z6289,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2807 126),Z7204,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4387 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5308 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u36 36),Z6793,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3202 126),Z7383,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z620,(R Z4651 u50 50),Z620,Z620⟩,⟨Z1392,(R Z5546 u51 51),Z1392,Z1392⟩,⟨(R u109 Z2332 109),Z6903,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3471,Z7575,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7765 u28 28),(R u65 Z29 65)⟩,⟨(R Z806 u76 76),(R (R Z4863 u51 51) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1751,Z5734,Z1751,Z1751⟩,⟨Z2605,Z7070,Z2605,Z2605⟩⟩,⟨⟨Z292,Z4079,Z292,Z292⟩,⟨Z1072,Z5038,Z1072,Z1072⟩,⟨Z1940,Z6661,Z1940,Z1940⟩,⟨(R Z2877 u127 127),Z7244,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4435 u96 96) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5438 u51 51) u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z6817,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3327,Z7431,Z3327,Z3327⟩⟩,⟨⟨Z654,(R Z4695 u51 51),Z654,Z654⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5592 u36 36) u50 50) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6927,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3533,Z7599,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7822,(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4922,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1788 u36 36) u51 51),(R (R Z5777 u50 50) u60 60),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R Z2663 u116 116),Z7121,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4211,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5225,Z1103,Z1103⟩,⟨Z1968,Z6733,Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z7278,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,(R (R Z4490 u36 36) u50 50),Z484,Z484⟩,⟨(R u90 Z1316 90),(R Z5468 u51 51),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2180,Z6850,Z2180,Z2180⟩,⟨Z3384,Z7463,Z3384,Z3384⟩⟩,⟨⟨Z683,(R (R Z4746 u51 51) u76 76),Z683,Z683⟩,⟨(R u63 Z1560 63),(R (R Z5618 u96 96) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u109 Z2429 109),Z6960,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3619,Z7653,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3975 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R Z4973 u50 50),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,(R (R Z5845 u51 51) u60 60),Z1853,Z1853⟩,⟨Z2761,Z7164,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z333 71),(R Z4320 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),Z5258,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7332,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4548 u60 60),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1372,(R Z5510 u96 96),Z1372,Z1372⟩,⟨Z2246,Z6886,Z2246,Z2246⟩,⟨Z3430,Z7503,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4808 u51 51) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5656 u36 36),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2485,Z6991,Z2485,Z2485⟩,⟨Z3671,Z7697,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R Z7741 u28 28),(R u1 Z17 1)⟩,⟨Z771,(R (R Z4839 u36 36) u76 76),Z771,Z771⟩,⟨Z1712,(R (R Z5698 u36 36) u51 51),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z7039,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,(R (R Z4030 u51 51) u76 76),Z247,Z247⟩,⟨Z1046,(R Z5010 u60 60),Z1046,Z1046⟩,⟨(R u109 Z1905 109),Z6337,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2821 u120 120),Z7216,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4403 u51 51),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1177,Z5421,Z1177,Z1177⟩,⟨Z2069,Z6797,Z2069,Z2069⟩,⟨(R u63 Z3230 63),Z7396,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z626,(R Z4656 u51 51),Z626,Z626⟩,⟨Z1447,(R (R Z5554 u51 51) u107 107),Z1447,Z1447⟩,⟨(R (R u109 Z2342 109) u125 125),Z6909,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,Z7777,(R u65 Z33 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4871 u51 51) u76 76) u107 107),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1755,(R (R Z5745 u51 51) u60 60),Z1755,Z1755⟩,⟨(R Z2611 u122 122),Z7075,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z296,Z4095,Z296,Z296⟩,⟨Z1076,(R (R Z5049 u51 51) u60 60),Z1076,Z1076⟩,⟨Z1950,Z6713,Z1950,Z1950⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z7252 u28 28),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4451 u51 51) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5449 u36 36) u51 51),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6823,Z2136,Z2136⟩,⟨Z3341,Z7437,Z3341,Z3341⟩⟩,⟨⟨Z663,(R Z4715 u60 60),Z663,Z663⟩,⟨(R Z1499 u125 125),(R Z5598 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2386 126),Z6935,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3575,Z7604,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,Z7847,(R u65 Z65 65)⟩,⟨(R u90 Z895 90),(R Z4928 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1794,(R (R Z5796 u50 50) u107 107),Z1794,Z1794⟩,⟨Z2735,(R Z7128 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R Z4220 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1109,(R Z5233 u60 60),Z1109,Z1109⟩,⟨Z1973,(R Z6738 u28 28),Z1973,Z1973⟩,⟨(R u121 Z2956 121),Z7287,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R (R Z4495 u36 36) u51 51),Z493,Z493⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5475 u50 50) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z6855,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3390,Z7479,Z3390,Z3390⟩⟩,⟨⟨Z691,(R (R Z4771 u76 76) u96 96),Z691,Z691⟩,⟨(R u63 Z1569 63),(R (R (R Z5623 u60 60) u96 96) u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2458,Z6971,Z2458,Z2458⟩,⟨Z3635,Z7657,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3990 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z969,(R (R Z4982 u96 96) u107 107),Z969,Z969⟩,⟨Z1862,(R (R Z5864 u51 51) u60 60),Z1862,Z1862⟩,⟨(R Z2769 u125 125),Z7176,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4335 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6772,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3107,Z7338,Z3107,Z3107⟩⟩,⟨⟨Z550,(R Z4571 u51 51),Z550,Z550⟩,⟨Z1376,(R (R Z5515 u50 50) u96 96),Z1376,Z1376⟩,⟨(R (R Z2266 u36 36) u60 60),Z6890,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3443,Z7517,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4815 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5663 u36 36) u107 107),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2489,(R Z6998 u28 28),Z2489,Z2489⟩,⟨Z3690,Z7701,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,Z7715,(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R Z4822 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R (R Z5673 u36 36) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2497,Z7008,Z2497,Z2497⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3999 u76 76) u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z4989 u60 60) u96 96),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z1869 u116 116),Z6081,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u62 Z2780 62),(R Z7192 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4355,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R (R Z5280 u51 51) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6781,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7348,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z559,(R (R Z4599 u50 50) u107 107),Z559,Z559⟩,⟨Z1384,(R (R Z5530 u36 36) u60 60),Z1384,Z1384⟩,⟨Z2282,Z6895,Z2282,Z2282⟩,⟨Z3452,Z7532,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7753 u28 28),(R u65 Z22 65)⟩,⟨Z779,(R (R Z4845 u36 36) u76 76),Z779,Z779⟩,⟨Z1740,(R Z5712 u51 51),Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z7048,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z4055,Z270,Z270⟩,⟨Z1056,(R Z5019 u60 60),Z1056,Z1056⟩,⟨Z1924,Z6497,Z1924,Z1924⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7224,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4422 u36 36) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1191 56),(R Z5429 u60 60),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2080 u120 120),Z6806,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3302 126),Z7412,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4668 u60 60),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1471 u61 61),(R (R Z5575 u50 50) u60 60),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2348,Z6919,Z2348,Z2348⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,Z7788,(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R (R Z4887 u60 60) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R (R Z5759 u60 60) u107 107),Z1760,Z1760⟩,⟨Z2656,Z7096,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),(R Z4115 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1084,Z5211,Z1084,Z1084⟩,⟨Z1959,(R Z6721 u28 28),Z1959,Z1959⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7261,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4464 u60 60) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5457,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2162,Z6836,Z2162,Z2162⟩,⟨Z3359,(R Z7444 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z673,(R (R Z4738 u76 76) u96 96),Z673,Z673⟩,⟨(R u62 Z1516 62),(R (R Z5606 u60 60) u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2394 126),Z6941,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3611,Z7624,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z4955,Z909,Z909⟩,⟨(R Z1816 u107 107),(R (R (R Z5805 u50 50) u60 60) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2746,Z7144,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z326 71),Z4239,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R (R Z5241 u50 50) u96 96),Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z6750,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7298,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z517,Z4527,Z517,Z517⟩,⟨Z1341,(R Z5492 u60 60),Z1341,Z1341⟩,⟨Z2198,Z6869,Z2198,Z2198⟩,⟨Z3417,Z7490,Z3417,Z3417⟩⟩,⟨⟨(R Z702 u94 94),(R Z4799 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1600 u96 96),(R (R (R Z5638 u50 50) u51 51) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2472,Z6979,Z2472,Z2472⟩,⟨Z3645,(R Z7689 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z7729,(R u1 Z9 1)⟩,⟨(R u71 Z746 71),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5678 u36 36) u60 60) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2501,Z7023,Z2501,Z2501⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z4996 u36 36) u50 50),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z1893 u45 45),Z6245,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 Z2792 62),Z7199,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4372 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5296 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6788,Z2030,Z2030⟩,⟨(R u62 Z3193 62),Z7369,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4607 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1389,(R Z5542 u107 107),Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u107 107),Z6900,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3458,Z7557,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7760 u28 28),(R u65 Z26 65)⟩,⟨Z788,(R (R Z4853 u50 50) u76 76),Z788,Z788⟩,⟨Z1746,(R (R Z5723 u60 60) u107 107),Z1746,Z1746⟩,⟨Z2556,(R Z7058 u28 28),Z2556,Z2556⟩⟩,⟨⟨Z289,Z4068,Z289,Z289⟩,⟨Z1064,(R (R Z5027 u60 60) u107 107),Z1064,Z1064⟩,⟨Z1933,Z6633,Z1933,Z1933⟩,⟨(R (R Z2873 u120 120) u127 127),Z7239,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4430 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5434 u96 96) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u57 Z2086 57),Z6813,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z7419,Z3321,Z3321⟩⟩,⟨⟨Z646,(R (R Z4686 u50 50) u60 60),Z646,Z646⟩,⟨Z1485,(R (R Z5588 u36 36) u96 96),Z1485,Z1485⟩,⟨(R u62 Z2365 62),Z6923,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3528,(R Z7594 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z7798,(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R (R Z4894 u51 51) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R Z5772 u60 60),Z1764,Z1764⟩,⟨(R Z2660 u116 116),Z7103,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4203 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1100,(R Z5216 u50 50),Z1100,Z1100⟩,⟨Z1963,Z6726,Z1963,Z1963⟩,⟨(R u57 Z2937 57),Z7267,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z473,(R (R Z4478 u36 36) u107 107),Z473,Z473⟩,⟨(R u121 Z1277 121),(R Z5464 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,(R Z6844 u28 28),Z2173,Z2173⟩,⟨Z3376,Z7456,Z3376,Z3376⟩⟩,⟨⟨Z678,(R (R Z4742 u76 76) u107 107),Z678,Z678⟩,⟨Z1555,(R (R Z5612 u51 51) u96 96),Z1555,Z1555⟩,⟨(R u63 Z2418 63),Z6950,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3616,Z7636,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u51 51),(R Z4964 u60 60),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1848,(R Z5839 u50 50),Z1848,Z1848⟩,⟨Z2755,Z7153,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z330 71),Z4316,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R (R Z5253 u36 36) u51 51),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z6755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7323,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z540 u76 76),Z4539,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1368,(R (R Z5501 u51 51) u60 60),Z1368,Z1368⟩,⟨Z2215,Z6878,Z2215,Z2215⟩,⟨Z3425,Z7497,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4804 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5645 u51 51) u60 60) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2480 u64 64),Z6986,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3663,(R Z7693 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R Z7737 u28 28),(R u1 Z14 1)⟩,⟨Z758,(R (R Z4834 u76 76) u96 96),Z758,Z758⟩,⟨(R u65 Z1703 65),(R (R (R Z5693 u36 36) u50 50) u51 51),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2505,Z7030,Z2505,Z2505⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,Z5005,Z1038,Z1038⟩,⟨(R u109 Z1899 109),Z6305,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2815 126),Z7206,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4388 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5418 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z6794,Z2057,Z2057⟩,⟨(R u126 Z3207 126),Z7387,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4652 u50 50),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1393,Z5547,Z1393,Z1393⟩,⟨(R u109 Z2334 109),Z6905,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3472,(R Z7578 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R Z7767 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z4866 u60 60) u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1752,(R Z5736 u60 60),Z1752,Z1752⟩,⟨(R (R Z2607 u116 116) u122 122),Z7071,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,⟨Z1073,(R Z5040 u60 60),Z1073,Z1073⟩,⟨Z1945,Z6677,Z1945,Z1945⟩,⟨(R u56 (R u52 Z2879 52) 56),Z7245,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4443 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5441 u60 60) u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2119 121),Z6818,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,(R Z7434 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z655,(R Z4696 u51 51),Z655,Z655⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5593 u36 36) u51 51) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6929,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3534,Z7600,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,Z7824,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z4923,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1789 u36 36) u51 51),(R Z5779 u51 51),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R Z2664 u116 116),Z7123,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4215,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5226 u107 107),Z1105,Z1105⟩,⟨Z1969,Z6734,Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z7283,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4491 u36 36) u50 50),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1317 90),Z5469,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2183 u122 122),Z6851,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3385,Z7468,Z3385,Z3385⟩⟩,⟨⟨Z685,(R Z4747 u76 76),Z685,Z685⟩,⟨(R u63 Z1562 63),(R (R (R Z5619 u50 50) u96 96) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u109 Z2431 109),(R Z6961 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3620,Z7654,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3976 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z4977 u60 60),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1855,(R Z5848 u60 60),Z1855,Z1855⟩,⟨Z2764,Z7166,Z2764,Z2764⟩⟩,⟨⟨Z334,(R Z4322 u36 36),Z334,Z334⟩,⟨(R u7 Z1135 7),Z5261,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z7333 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4554 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1373,(R Z5511 u96 96),Z1373,Z1373⟩,⟨Z2249,Z6887,Z2249,Z2249⟩,⟨Z3434,Z7507,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4811 u60 60) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5657 u36 36) u50 50),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2486,(R Z6992 u28 28),Z2486,Z2486⟩,⟨Z3675,Z7698,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R Z7743 u28 28),(R u1 Z18 1)⟩,⟨Z772,(R (R (R Z4840 u36 36) u76 76) u107 107),Z772,Z772⟩,⟨(R Z1734 u36 36),(R (R (R Z5700 u36 36) u51 51) u60 60),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2538 121),Z7040,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z265,(R (R Z4031 u51 51) u76 76),Z265,Z265⟩,⟨Z1049,Z5014,Z1049,Z1049⟩,⟨(R u109 Z1908 109),Z6357,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2825,(R Z7217 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),(R Z4404 u51 51),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5422 u107 107),Z1182,Z1182⟩,⟨Z2074,Z6801,Z2074,Z2074⟩,⟨(R u63 Z3231 63),Z7398,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z628,Z4659,Z628,Z628⟩,⟨Z1459,(R Z5566 u50 50),Z1459,Z1459⟩,⟨(R (R u109 Z2344 109) u125 125),Z6911,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3503,Z7585,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,Z7778,(R u65 Z34 65)⟩,⟨Z811,(R (R (R Z4874 u60 60) u76 76) u107 107),Z811,Z811⟩,⟨Z1756,(R Z5748 u60 60),Z1756,Z1756⟩,⟨(R (R Z2612 u116 116) u122 122),Z7076,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z297,Z4096,Z297,Z297⟩,⟨Z1077,(R Z5052 u60 60),Z1077,Z1077⟩,⟨Z1951,Z6717,Z1951,Z1951⟩,⟨(R u56 Z2888 56),(R Z7253 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4452 u51 51) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z5450 u36 36),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,(R Z6829 u28 28),Z2151,Z2151⟩,⟨Z3351,Z7439,Z3351,Z3351⟩⟩,⟨⟨Z664,(R Z4716 u60 60),Z664,Z664⟩,⟨(R u62 Z1504 62),(R (R Z5599 u96 96) u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2388 126),(R Z6936 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3589,Z7607,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4930,Z897,Z897⟩,⟨Z1797,(R (R Z5797 u51 51) u107 107),Z1797,Z1797⟩,⟨(R Z2740 u61 61),(R Z7132 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1112,(R (R Z5235 u36 36) u96 96),Z1112,Z1112⟩,⟨Z1974,Z6739,Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z7294,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z500,(R Z4499 u36 36),Z500,Z500⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5476 u51 51) u107 107),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z6857,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3405,Z7480,Z3405,Z3405⟩⟩,⟨⟨Z693,(R (R Z4772 u36 36) u76 76),Z693,Z693⟩,⟨(R u63 Z1571 63),(R (R Z5632 u50 50) u96 96),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2459,(R Z6972 u28 28),Z2459,Z2459⟩,⟨Z3637,Z7659,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3991 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z971 20),(R Z4984 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1865 u116 116),Z5985,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2770 u125 125),Z7179,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4342,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5271 u50 50),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z6774,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3116,Z7339,Z3116,Z3116⟩⟩,⟨⟨Z551,(R Z4583 u60 60),Z551,Z551⟩,⟨Z1377,(R (R Z5516 u51 51) u96 96),Z1377,Z1377⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z6891 u28 28),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3445,Z7518,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R Z4816 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5665 u36 36),Z1659,Z1659⟩,⟨Z2490,(R Z7000 u28 28),Z2490,Z2490⟩,⟨Z3691,Z7704,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z7723,(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R (R Z4824 u60 60) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5674 u36 36) u50 50) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z7016,Z2498,Z2498⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4002 u36 36) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4991 u36 36),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1870 u116 116),Z6089,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u62 Z2781 62),Z7193,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4363 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5283 u60 60) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6782,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7350,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z561,(R (R Z4602 u51 51) u107 107),Z561,Z561⟩,⟨Z1386,Z5532,Z1386,Z1386⟩,⟨Z2285,Z6896,Z2285,Z2285⟩,⟨Z3454,Z7534,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3757,(R Z7754 u28 28),(R u65 Z23 65)⟩,⟨Z780,(R (R (R Z4847 u36 36) u60 60) u76 76),Z780,Z780⟩,⟨Z1741,Z5713,Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z7049,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z286,Z4063,Z286,Z286⟩,⟨Z1058,(R Z5022 u107 107),Z1058,Z1058⟩,⟨Z1925,Z6521,Z1925,Z1925⟩,⟨Z2863,Z7227,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4423 u36 36) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),(R (R Z5431 u36 36) u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2081 u120 120),Z6807,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7413 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4675 u50 50) u51 51),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1472 u61 61),(R (R Z5579 u51 51) u60 60),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2360 62),Z6920,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3522,(R Z7591 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7790,(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4889 u50 50) u51 51) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5768 u50 50),Z1761,Z1761⟩,⟨Z2657,(R Z7097 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),(R Z4116 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5212,Z1088,Z1088⟩,⟨Z1960,Z6722,Z1960,Z1960⟩,⟨(R (R u56 Z2902 56) u64 64),Z7262,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z462,(R Z4471 u36 36),Z462,Z462⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5458 u50 50),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2164,Z6838,Z2164,Z2164⟩,⟨Z3372,(R Z7446 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z675,(R (R Z4739 u36 36) u76 76),Z675,Z675⟩,⟨(R u62 Z1520 62),(R (R Z5608 u96 96) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2401,Z6942,Z2401,Z2401⟩,⟨Z3613,Z7627,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z910 90),Z4956,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1817 u107 107),(R (R Z5807 u51 51) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2748,Z7146,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z327 71),(R Z4247 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),(R (R Z5245 u60 60) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),Z6751,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7302,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z518,(R Z4531 u50 50),Z518,Z518⟩,⟨Z1358,(R (R Z5494 u50 50) u51 51),Z1358,Z1358⟩,⟨Z2207,Z6874,Z2207,Z2207⟩,⟨Z3420,(R Z7491 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4800 u76 76) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5639 u50 50) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2475 u64 64),(R Z6982 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3647,(R Z7690 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R Z7733 u28 28),(R u1 Z11 1)⟩,⟨(R u71 Z748 71),(R (R Z4831 u76 76) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R (R Z5687 u36 36) u50 50),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2502,Z7024,Z2502,Z2502⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4007 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R Z4997 u36 36) u51 51),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1894,Z6269,Z1894,Z1894⟩,⟨(R u126 Z2803 126),Z7202,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4379,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5301 u50 50) u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2038 56),Z6789,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7378,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4615 u60 60) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1390,Z5544,Z1390,Z1390⟩,⟨(R u109 Z2325 109),Z6901,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3469,(R Z7568 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7762 u28 28),(R u65 Z27 65)⟩,⟨Z799,(R (R Z4857 u60 60) u76 76),Z799,Z799⟩,⟨Z1749,(R Z5732 u50 50),Z1749,Z1749⟩,⟨Z2593,Z7059,Z2593,Z2593⟩⟩,⟨⟨Z290,(R Z4071 u96 96),Z290,Z290⟩,⟨Z1067,(R Z5036 u50 50),Z1067,Z1067⟩,⟨Z1937,Z6641,Z1937,Z1937⟩,⟨(R (R Z2875 u120 120) u127 127),Z7241,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4431 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5436 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2099 57),Z6814,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3323,Z7420,Z3323,Z3323⟩⟩,⟨⟨Z652,(R (R Z4687 u50 50) u60 60),Z652,Z652⟩,⟨Z1487,(R (R (R Z5589 u36 36) u96 96) u107 107),Z1487,Z1487⟩,⟨(R u62 Z2367 62),Z6925,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3530,(R Z7596 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7818,(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4896 u51 51) u60 60) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5774 u50 50) u51 51),Z1765,Z1765⟩,⟨(R Z2661 u116 116),Z7112,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4204 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1101,(R Z5220 u60 60),Z1101,Z1101⟩,⟨Z1965,Z6727,Z1965,Z1965⟩,⟨(R u57 Z2939 57),Z7273,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4480 u36 36) u107 107),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 Z1279 121),Z5466,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,(R Z6845 u28 28),Z2175,Z2175⟩,⟨Z3380,Z7457,Z3380,Z3380⟩⟩,⟨⟨Z679,(R Z4744 u76 76),Z679,Z679⟩,⟨Z1556,(R Z5613 u96 96),Z1556,Z1556⟩,⟨(R u63 Z2420 63),Z6953,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3617,Z7637,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z4966 u96 96),Z958,Z958⟩,⟨Z1849,(R (R Z5841 u50 50) u60 60),Z1849,Z1849⟩,⟨Z2757,Z7158,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),(R Z4318 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),(R Z5254 u36 36),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),Z6759,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7327,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4545 u60 60),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1369,(R Z5504 u60 60),Z1369,Z1369⟩,⟨Z2242,Z6884,Z2242,Z2242⟩,⟨Z3427,Z7498,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z4806 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R (R Z5648 u60 60) u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2481,Z6987,Z2481,Z2481⟩,⟨Z3665,(R Z7694 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R Z7738 u28 28),(R u1 Z15 1)⟩,⟨Z762,(R (R (R Z4836 u60 60) u76 76) u96 96),Z762,Z762⟩,⟨(R u65 Z1704 65),(R (R Z5694 u36 36) u50 50),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2506,Z7037,Z2506,Z2506⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4023 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,(R Z5006 u50 50),Z1041,Z1041⟩,⟨(R u109 Z1902 109),Z6329,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2816 126),Z7210,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4396,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5419 u36 36),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z6795,Z2061,Z2061⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7389,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z623 u45 45),(R Z4654 u51 51),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u90 Z1424 90),(R Z5549 u60 60),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u109 Z2336 109),Z6906,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3475,Z7579,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z7771,(R u65 Z31 65)⟩,⟨(R Z808 u96 96),(R (R Z4869 u76 76) u107 107),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1753,(R (R Z5738 u50 50) u51 51),Z1753,Z1753⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7072 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z294,(R Z4087 u107 107),Z294,Z294⟩,⟨Z1074,(R (R Z5042 u50 50) u51 51),Z1074,Z1074⟩,⟨Z1948,Z6685,Z1948,Z1948⟩,⟨(R u56 Z2881 56),Z7247,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4447 u50 50) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5445 u36 36) u107 107),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6820,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3333,Z7435,Z3333,Z3333⟩⟩,⟨⟨Z657,(R (R Z4703 u51 51) u60 60),Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5594 u36 36) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6931,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3572,Z7601,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7843,(R u65 Z63 65)⟩,⟨Z859,(R Z4925 u36 36),Z859,Z859⟩,⟨(R (R Z1790 u36 36) u51 51),(R (R Z5781 u51 51) u60 60),(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨Z2665,Z7124,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),Z4216,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1106,Z5228,Z1106,Z1106⟩,⟨Z1971,Z6735,Z1971,Z1971⟩,⟨(R (R u57 Z2948 57) u61 61),Z7284,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4492 u36 36) u50 50),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1322 90),(R Z5471 u60 60),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2185 u122 122),Z6852,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3386,Z7469,Z3386,Z3386⟩⟩,⟨⟨Z687,(R (R Z4749 u60 60) u76 76),Z687,Z687⟩,⟨Z1564,(R (R (R Z5620 u51 51) u96 96) u107 107),Z1564,Z1564⟩,⟨(R (R Z2452 u107 107) u127 127),Z6962,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3632,Z7655,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3983 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z4979 u36 36) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1857,(R (R (R Z5855 u50 50) u51 51) u60 60),Z1857,Z1857⟩,⟨(R Z2766 u125 125),Z7173,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4327,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5264,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6767,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3103,Z7334,Z3103,Z3103⟩⟩,⟨⟨Z547,Z4562,Z547,Z547⟩,⟨Z1374,(R (R Z5512 u96 96) u107 107),Z1374,Z1374⟩,⟨Z2255,Z6888,Z2255,Z2255⟩,⟨Z3439,(R Z7512 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4813 u76 76) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1630 u64 64),(R (R Z5658 u36 36) u51 51),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2487,(R Z6995 u28 28),Z2487,Z2487⟩,⟨Z3677,Z7699,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R Z7747 u28 28),(R u65 Z19 65)⟩,⟨Z773,(R (R Z4842 u36 36) u76 76),Z773,Z773⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5703 u36 36) u60 60),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u121 Z2541 121),Z7042,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,(R (R Z4042 u60 60) u76 76),Z267,Z267⟩,⟨Z1051,(R Z5015 u50 50),Z1051,Z1051⟩,⟨(R u109 Z1911 109),Z6405,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7218,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z386,Z4407,Z386,Z386⟩,⟨(R u20 Z1183 20),Z5424,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2077 u120 120),Z6802,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7400,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4665 u60 60),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1461,(R Z5567 u51 51),Z1461,Z1461⟩,⟨(R (R u109 Z2345 109) u125 125),Z6912,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3505,Z7587,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z7779,Z35⟩,⟨(R u1 Z814 1),(R (R Z4883 u50 50) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R (R Z5755 u50 50) u107 107),Z1757,Z1757⟩,⟨Z2651,Z7077,Z2651,Z2651⟩⟩,⟨⟨Z298,(R Z4099 u50 50),Z298,Z298⟩,⟨Z1079,Z5208,Z1079,Z1079⟩,⟨Z1953,Z6718,Z1953,Z1953⟩,⟨(R u56 (R u52 Z2890 52) 56),(R Z7254 u28 28),(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨Z436,(R Z4455 u96 96),Z436,Z436⟩,⟨(R u57 Z1254 57),(R (R Z5452 u36 36) u60 60),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,Z6830,Z2157,Z2157⟩,⟨Z3352,Z7440,Z3352,Z3352⟩⟩,⟨⟨Z665,(R Z4734 u76 76),Z665,Z665⟩,⟨(R u62 Z1509 62),(R Z5601 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2390 126),Z6937,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3591,Z7613,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z899 90),(R Z4935 u60 60),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1813 u107 107),(R (R Z5800 u60 60) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2741 u61 61),(R Z7133 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4228,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R Z5237 u96 96),Z1114,Z1114⟩,⟨Z1975,Z6743,Z1975,Z1975⟩,⟨(R u121 Z2961 121),Z7295,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,(R (R Z4506 u36 36) u60 60),Z503,Z503⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5488 u50 50),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2191,Z6858,Z2191,Z2191⟩,⟨Z3412,Z7482,Z3412,Z3412⟩⟩,⟨⟨Z696,(R Z4773 u76 76),Z696,Z696⟩,⟨Z1574,(R (R Z5633 u51 51) u96 96),Z1574,Z1574⟩,⟨Z2461,Z6973,Z2461,Z2461⟩,⟨Z3641,Z7661,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3995 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u20 Z973 20),(R (R Z4985 u50 50) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1866,Z6017,Z1866,Z1866⟩,⟨(R Z2771 u125 125),Z7183,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4343,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5273,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6776,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7340,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z553,(R Z4584 u60 60),Z553,Z553⟩,⟨Z1378,(R (R Z5519 u60 60) u96 96),Z1378,Z1378⟩,⟨(R (R Z2268 u36 36) u60 60),Z6892,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3446,Z7521,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4817 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R Z5666 u36 36) u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z7001,Z2491,Z2491⟩,⟨Z3692,Z7712,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,Z7724,(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R (R (R Z4826 u36 36) u76 76) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5675 u36 36) u51 51) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2499,Z7017,Z2499,Z2499⟩⟩,⟨⟨Z194,(R (R Z4003 u36 36) u76 76),Z194,Z194⟩,⟨(R u20 Z982 20),(R Z4992 u36 36),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z6149,Z1871,Z1871⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7197,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4364 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5292 u50 50),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z6783 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),(R Z7356 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z564,(R (R Z4603 u51 51) u107 107),Z564,Z564⟩,⟨Z1387,Z5535,Z1387,Z1387⟩,⟨(R (R Z2290 u76 76) u107 107),Z6897,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3455,Z7535,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3758,(R Z7758 u28 28),(R u65 Z24 65)⟩,⟨Z782,(R Z4849 u76 76),Z782,Z782⟩,⟨Z1743,(R Z5715 u60 60),Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z7055,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z4064,Z287,Z287⟩,⟨Z1060,(R (R Z5023 u50 50) u107 107),Z1060,Z1060⟩,⟨Z1928,Z6581,Z1928,Z1928⟩,⟨Z2864,Z7232,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z401 1),(R Z4425 u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5432 u96 96),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2082 u120 120),(R Z6808 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3317,Z7414,Z3317,Z3317⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4676 u50 50) u51 51),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1473 u61 61),(R Z5582 u60 60),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2362 62),Z6921,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3524,(R Z7592 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,Z7791,(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z4890 u50 50) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5769 u51 51),Z1762,Z1762⟩,⟨Z2658,Z7098,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),Z4195,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1093,(R Z5213 u107 107),Z1093,Z1093⟩,⟨Z1961,Z6723,Z1961,Z1961⟩,⟨(R u57 Z2933 57),Z7264,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4473 u36 36),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u121 Z1274 121),(R Z5459 u51 51),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,(R Z6839 u28 28),Z2166,Z2166⟩,⟨Z3373,(R Z7448 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z676,(R Z4740 u76 76),Z676,Z676⟩,⟨Z1553,(R Z5610 u96 96),Z1553,Z1553⟩,⟨(R u63 Z2407 63),Z6943,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3614,(R Z7633 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),Z4959,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1845,(R (R (R Z5809 u51 51) u60 60) u107 107),Z1845,Z1845⟩,⟨Z2749,Z7147,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z328 71),(R Z4248 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),(R (R Z5249 u36 36) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z6753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7320,Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4535 u51 51),Z519,Z519⟩,⟨(R Z1363 u28 28),(R (R Z5497 u50 50) u60 60),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2212,Z6875,Z2212,Z2212⟩,⟨Z3422,Z7492,Z3422,Z3422⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4801 u36 36) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R (R Z5641 u50 50) u60 60) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2477 u64 64),Z6983,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3651,(R Z7691 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z7734 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R (R (R Z4832 u50 50) u76 76) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R (R Z5688 u36 36) u51 51),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2503,Z7026,Z2503,Z2503⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5000 u36 36) u60 60),Z1023,Z1023⟩,⟨(R Z1895 u45 45),Z6273,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 Z2806 126),Z7203,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4380,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R Z5305 u51 51) u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2044 56),Z6790,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3201 126),Z7380,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,(R (R Z4616 u60 60) u107 107),Z599,Z599⟩,⟨Z1391,(R Z5545 u50 50),Z1391,Z1391⟩,⟨(R u109 Z2330 109),Z6902,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3470,Z7569,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7763 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z4862 u50 50) u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1750,(R Z5733 u51 51),Z1750,Z1750⟩,⟨Z2596,Z7063,Z2596,Z2596⟩⟩,⟨⟨Z291,(R Z4072 u96 96),Z291,Z291⟩,⟨Z1070,(R Z5037 u51 51),Z1070,Z1070⟩,⟨Z1939,Z6653,Z1939,Z1939⟩,⟨(R (R Z2876 u120 120) u127 127),Z7243,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4434 u96 96) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5437 u50 50) u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6815,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3326,Z7428,Z3326,Z3326⟩⟩,⟨⟨Z653,(R (R Z4688 u50 50) u60 60),Z653,Z653⟩,⟨Z1490,(R (R Z5591 u36 36) u96 96),Z1490,Z1490⟩,⟨(R u62 Z2368 62),Z6926,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3531,Z7598,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7819,(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R (R Z4899 u60 60) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u36 36),(R Z5775 u50 50),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2662 u116 116),Z7119,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4207 u36 36),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1102,(R Z5222 u96 96),Z1102,Z1102⟩,⟨Z1966,Z6731,Z1966,Z1966⟩,⟨(R u57 Z2941 57),Z7275,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4486 u36 36),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u121 Z1280 121),(R Z5467 u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6849,Z2177,Z2177⟩,⟨Z3382,Z7458,Z3382,Z3382⟩⟩,⟨⟨Z680,(R (R Z4745 u50 50) u76 76),Z680,Z680⟩,⟨(R u63 Z1557 63),(R (R Z5615 u60 60) u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2423 u45 45),Z6954,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3618,Z7652,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3966 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z4967 u36 36),Z961,Z961⟩,⟨Z1851,(R Z5843 u51 51),Z1851,Z1851⟩,⟨Z2758,Z7163,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),(R Z4319 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R (R Z5256 u36 36) u60 60),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7329,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4547 u60 60),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1370,(R (R Z5509 u36 36) u96 96),Z1370,Z1370⟩,⟨Z2243,Z6885,Z2243,Z2243⟩,⟨Z3428,Z7500,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4807 u50 50) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5653 u36 36),Z1614,Z1614⟩,⟨Z2482,Z6988,Z2482,Z2482⟩,⟨Z3670,(R Z7696 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R Z7740 u28 28),(R u1 Z16 1)⟩,⟨Z770,(R (R Z4838 u36 36) u76 76),Z770,Z770⟩,⟨Z1706,(R (R (R Z5696 u36 36) u50 50) u60 60),Z1706,Z1706⟩,⟨Z2507,Z7038,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4026 u50 50) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5007 u51 51),Z1044,Z1044⟩,⟨Z1903,Z6333,Z1903,Z1903⟩,⟨(R u126 Z2818 126),Z7211,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4399 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z5420,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,(R Z6796 u28 28),Z2067,Z2067⟩,⟨(R u63 Z3229 63),Z7391,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4655 u51 51),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5553 u50 50) u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2339 109),(R Z6907 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3500,Z7583,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7775,(R u65 Z32 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4870 u50 50) u76 76) u107 107),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1754,(R (R Z5741 u50 50) u60 60),Z1754,Z1754⟩,⟨(R (R Z2610 u116 116) u122 122),Z7073,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z295,(R Z4088 u107 107),Z295,Z295⟩,⟨Z1075,(R (R Z5045 u50 50) u60 60),Z1075,Z1075⟩,⟨Z1949,Z6705,Z1949,Z1949⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z7248 u28 28),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4450 u51 51) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5448 u36 36) u50 50),Z1235,Z1235⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6822,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3335,Z7436,Z3335,Z3335⟩⟩,⟨⟨Z661,(R (R Z4704 u51 51) u60 60),Z661,Z661⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5596 u36 36) u60 60) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6934,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3574,Z7602,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7845,(R u65 Z64 65)⟩,⟨Z864,Z4927,Z864,Z864⟩,⟨(R Z1791 u51 51),(R Z5784 u60 60),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2719,Z7127,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R Z4219 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R Z5230 u51 51),Z1108,Z1108⟩,⟨Z1972,Z6737,Z1972,Z1972⟩,⟨(R u121 Z2955 121),Z7286,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4494 u36 36) u51 51),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u90 Z1328 90),(R Z5474 u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2186 u122 122),Z6853,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3388,Z7474,Z3388,Z3388⟩⟩,⟨⟨Z689,(R Z4769 u76 76),Z689,Z689⟩,⟨(R u63 Z1566 63),(R (R Z5621 u96 96) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2454,Z6965,Z2454,Z2454⟩,⟨Z3633,Z7656,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R Z3984 u76 76),Z141,Z141⟩,⟨(R Z968 u84 84),(R Z4981 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1859,(R (R Z5858 u50 50) u60 60),Z1859,Z1859⟩,⟨(R Z2767 u125 125),Z7175,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4330,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5266 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6770,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3104,Z7337,Z3104,Z3104⟩⟩,⟨⟨Z548,(R Z4567 u50 50),Z548,Z548⟩,⟨Z1375,(R Z5514 u96 96),Z1375,Z1375⟩,⟨(R Z2264 u36 36),Z6889,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3441,Z7513,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4814 u36 36) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5661 u36 36) u60 60),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2488,(R Z6996 u28 28),Z2488,Z2488⟩,⟨Z3689,Z7700,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3753,(R Z7749 u28 28),(R u65 Z20 65)⟩,⟨Z774,(R (R (R Z4843 u36 36) u50 50) u76 76),Z774,Z774⟩,⟨(R (R Z1736 u36 36) u50 50),Z5710,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u121 Z2542 121),(R Z7043 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,(R (R Z4043 u60 60) u76 76),Z268,Z268⟩,⟨Z1053,(R Z5016 u51 51),Z1053,Z1053⟩,⟨(R u109 Z1914 109),(R Z6409 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u56 Z2829 56),Z7222,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z387,(R Z4415 u60 60),Z387,Z387⟩,⟨(R u20 Z1187 20),(R Z5425 u50 50),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2078,Z6803,Z2078,Z2078⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7406,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z631,(R Z4666 u60 60),Z631,Z631⟩,⟨(R Z1469 u61 61),Z5568,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6913,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,Z7786,(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R (R Z4884 u51 51) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R (R Z5756 u51 51) u107 107),Z1758,Z1758⟩,⟨Z2652,Z7078,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z302 7),(R Z4103 u51 51),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,(R Z5209 u96 96),Z1082,Z1082⟩,⟨Z1954,Z6719,Z1954,Z1954⟩,⟨(R u56 (R u52 Z2891 52) 56),Z7258,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨Z440,(R (R Z4462 u60 60) u96 96),Z440,Z440⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5454,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2159,Z6834,Z2159,Z2159⟩,⟨Z3353,Z7441,Z3353,Z3353⟩⟩,⟨⟨Z666,(R Z4736 u76 76),Z666,Z666⟩,⟨(R u62 Z1510 62),(R (R Z5602 u50 50) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2391 126),Z6939,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3594,Z7615,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z907 90),Z4952,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1814,(R (R (R Z5802 u50 50) u51 51) u107 107),Z1814,Z1814⟩,⟨(R Z2743 u61 61),Z7140,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4231 u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1115,(R (R Z5238 u96 96) u107 107),Z1115,Z1115⟩,⟨Z1976,Z6744,Z1976,Z1976⟩,⟨(R u121 Z2962 121),Z7296,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R (R Z4507 u36 36) u60 60),Z514,Z514⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5489 u51 51),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2194,Z6864,Z2194,Z2194⟩,⟨Z3413,Z7483,Z3413,Z3413⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4778 u50 50) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1590,(R Z5634 u96 96),Z1590,Z1590⟩,⟨Z2463,Z6975,Z2463,Z2463⟩,⟨Z3642,Z7674,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3996 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z4986 u51 51) u96 96),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1867 u116 116),Z6037,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2772,Z7189,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z340 7),(R Z4350 u51 51),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5275 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6779,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7342,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z555,(R Z4594 u107 107),Z555,Z555⟩,⟨Z1379,(R Z5525 u36 36),Z1379,Z1379⟩,⟨Z2279,Z6893,Z2279,Z2279⟩,⟨Z3449,(R Z7522 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4820 u50 50) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z5667 u36 36) u51 51),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2493,Z7003,Z2493,Z2493⟩,⟨Z3696,Z7713,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40623 ok40623)
