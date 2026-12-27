import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s26347 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 1859747) (lf 119859653066824) (lf 1859747) (lf 1859747)) (node (lf 16040845519) (lf 1044943975133790228) (lf 16040845519) (lf 16040845519)) (lf 16175177963)) (node (node (lf 1663115) (lf 116557292929096) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 1035951066443415624) (lf 3154468903) (lf 3154468903)) (node (lf 135804653068487) (lf 1044942876427452448) (lf 135804653068487) (lf 135804653068487)) (lf 7986798679)) (node (node (lf 10537312403) (lf 1008911880117026844) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 9150666053121420951658) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 972886383511928902) (lf 14832853149) (lf 14832853149)) (lf 3195149)) (node (node (lf 18143888187405) (lf 1008911881190768684) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 8191327221019652587528) (lf 1630279) (lf 1630279)) (lf 15638241507) (lf 3457357))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 1026938375670366294) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839151171) (lf 8781442895090918227990) (lf 5839151171) (lf 5839151171)) (lf 132507192090855)) (node (node (lf 1187979) (lf 131950455947336) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8412679184486756958292) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 127555698212902) (lf 66526426882121) (lf 66526426882121)) (lf 136905775456473)) (node (node (lf 10256777031044682629126) (lf 8634031075386093895708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691372703) (lf 5903624711100845686792) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025162911) (lf 8191246189211708604484) (lf 123710025162911) (lf 123710025162911)) (lf 3326231)) (node (node (lf 990879889489084556) (lf 8265096202707324796972) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489704943750) (lf 828750301761896460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 135805324288199) (lf 3277145))) (node (node (node (lf 1122437) (lf 12885229579) (lf 1122437) (lf 1122437)) (node (lf 10994736874783114616842) (lf 1035953271506518116) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 102762974708232082422267924) (lf 7969903249436533407766) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 132507192107185)) (node (node (lf 1140957193) (lf 1035947767908483083) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 9150666041026793046100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117015867454570708) (lf 8781623050071129653290) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 7449862207)) (node (node (lf 14564139159) (lf 116561118134312) (lf 14564139159) (lf 14564139159)) (node (lf 1153027619828400288) (lf 7231871349203642138632) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025212065) (lf 1044953874362466378) (lf 123710025212065) (lf 123710025212065)) (lf 3309863)) (node (node (lf 12819112095) (lf 981890284097585206) (lf 12819112095) (lf 12819112095)) (node (lf 120410416439491) (lf 882806691430170636) (lf 120410416439491) (lf 120410416439491)) (lf 131957033582820) (lf 3391845))) (node (node (node (lf 1630343) (lf 12886007880) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 1080980466318344264) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106488855) (lf 6494019613846566944800) (lf 48934106488855) (lf 48934106488855)) (lf 13651122103079349665842)) (node (node (lf 1543675923) (lf 105563585576988) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 9150593986731289870426) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253867162) (lf 8191246178216592326704) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227907)) (node (node (lf 1269787) (lf 1026937269984591912) (lf 1269787) (lf 1269787)) (node (lf 4899512387) (lf 127555697967112) (lf 4899512387) (lf 4899512387)) (lf 6913024035) (lf 3424567)) (node (node (lf 15100813471) (lf 8486457137089800208438) (lf 15100813471) (lf 15100813471)) (node (lf 12249124504285399777292) (lf 7305604288900155785236) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1071986469458690250) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 15369347235) (lf 128655746220104) (lf 15369347235) (lf 15369347235)) (node (lf 925769) (lf 7231844335302459260950) (lf 925769) (lf 925769)) (lf 16175177901)) (node (node (lf 95118293082253) (lf 117656804573256) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 1035953265466703944) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571270) (lf 1044943975939096608) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130775)) (node (node (lf 117108525670547) (lf 1080969474155085852) (lf 117108525670547) (lf 117108525670547)) (node (lf 1556650) (lf 101166210785318) (lf 1556650) (lf 1556650)) (node (lf 1008927827197329564) (lf 127556906319946) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3244303)) (node (node (lf 85837127663781805736280076) (lf 1080969475228827692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687883331) (lf 7305577262904345001996) (lf 56630687883331) (lf 56630687883331)) (lf 1062977070778040516) (lf 3244369))) (node (node (node (lf 1597587) (lf 12886007819) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 1117010368217940054) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 999900282413105174) (lf 14295916739) (lf 14295916739)) (lf 132507192058031)) (node (node (lf 1695889) (lf 1026937272333533268) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 8265123246295321624660) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769417) (lf 7453376409769309945894) (lf 66526963769417) (lf 66526963769417)) (lf 1153058410315186360)) (node (node (lf 14429708439) (lf 8634040082585348653084) (lf 14429708439) (lf 14429708439)) (node (lf 106115691389105) (lf 7969660047360073564168) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265145767599913156766) (lf 1044953873959813188) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277083)) (node (node (lf 2214846491) (lf 8634040091381441675308) (lf 2214846491) (lf 2214846491)) (node (lf 5973286983) (lf 828753600296828940) (lf 5973286983) (lf 5973286983)) (lf 9076870068535266394310) (lf 3440987))) (node (node (node (lf 13221601413) (lf 126450682626059) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 1053968769527660646) (lf 129204227498147) (lf 129204227498147)) (node (lf 117112149942421) (lf 8191075029336124031002) (lf 117112149942421) (lf 117112149942421)) (lf 141303419314353)) (node (node (lf 3288473609) (lf 1080987064931844192) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880016) (lf 9150566962934502342742) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765570287955625000986) (lf 972878686393663536) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 210014103650366)) (node (node (lf 12416360585) (lf 125357211287592) (lf 12416360585) (lf 12416360585)) (node (lf 97322144410151951708749891) (lf 828755799051681800) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 141302345441441) (lf 3162411)) (node (node (lf 14966579355) (lf 1116998272918945846) (lf 14966579355) (lf 14966579355)) (node (lf 981897982089117834) (lf 999900281742016524) (lf 981897982089117834) (lf 981897982089117834)) (lf 1925227) (lf 3539301))) (node (node (node (lf 79791760605864921497911300) (lf 117660629778439) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 1026938369496236104) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 7231916398394055458848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16510632146)) (node (node (lf 10134659219) (lf 774704902646890524) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 8634103170363527299168) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321755) (lf 1044953872617635888) (lf 6510321755) (lf 6510321755)) (lf 3350935)) (node (node (lf 10671595675) (lf 1053959967663112232) (lf 10671595675) (lf 10671595675)) (node (lf 5704851525) (lf 7969849198544423469064) (lf 5704851525) (lf 5704851525)) (lf 15772459235) (lf 3547567)) (node (node (lf 106113677893777) (lf 8412679167994082541622) (lf 106113677893777) (lf 106113677893777)) (node (lf 778319) (lf 1044926382947483668) (lf 778319) (lf 778319)) (lf 1071985919098699946) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 3473789) (lf 548899) (lf 548899)) (node (lf 15369347205) (lf 981901279884951636) (lf 15369347205) (lf 15369347205)) (node (lf 7584096329) (lf 7305658333195195957270) (lf 7584096329) (lf 7584096329)) (lf 62129856929895)) (node (node (lf 774698310208405636) (lf 123154362794056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 1053968763756265544) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061472918) (lf 828755801064947750) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577650871)) (node (node (lf 14295474325) (lf 981870486714122268) (lf 14295474325) (lf 14295474325)) (node (lf 4094009373) (lf 5903588682303826657288) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 127558248497246) (lf 6510338135) (lf 6510338135)) (lf 3178773)) (node (node (lf 121506840682651) (lf 981879282807144492) (lf 121506840682651) (lf 121506840682651)) (node (lf 98531217821735768159698950) (lf 7305586270103599759372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13208400242012121219110) (lf 3424597))) (node (node (node (lf 872488965) (lf 136348502523915) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 1053962172457893978) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134419) (lf 7305793441184017317910) (lf 14430134419) (lf 14430134419)) (lf 1080995317913796782)) (node (node (lf 1302663) (lf 1117009264881107028) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795094032) (lf 8855446078252865290324) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384981) (lf 828759099868315690) (lf 14564384981) (lf 14564384981)) (lf 893021)) (node (node (lf 10805764245) (lf 8412724189696705167388) (lf 10805764245) (lf 10805764245)) (node (lf 141300197744801) (lf 1044917586049024008) (lf 141300197744801) (lf 141300197744801)) (node (lf 1004422578034032798) (lf 1044946177512521798) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3522845)) (node (node (lf 2080595991) (lf 9150593961442522431532) (lf 2080595991) (lf 2080595991)) (node (lf 4899512329) (lf 6494019602851450667020) (lf 4899512329) (lf 4899512329)) (lf 9076870068535266164902) (lf 3244383))) (node (node (node (lf 1105927) (lf 1035922479140667403) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 1117021363334217834) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990910679573217476) (lf 891813891624452122) (lf 990910679573217476) (lf 990910679573217476)) (lf 1153054011731837104)) (node (node (lf 401425) (lf 1080989262411497483) (lf 401425) (lf 401425)) (node (lf 1499191) (lf 9150593984532266614870) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 7305766433879904206896) (lf 122610379350171) (lf 122610379350171)) (lf 17249018049)) (node (node (lf 14564139169) (lf 116553870278696) (lf 14564139169) (lf 14564139169)) (node (lf 15235326147) (lf 7231916385199915925512) (lf 15235326147) (lf 15235326147)) (lf 1153045214564941984) (lf 3375405)) (node (node (lf 1318945) (lf 1008906378532159542) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 7305793435686459179020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13355938164705535279146) (lf 3457383))) (node (node (node (lf 1138699) (lf 123158187999243) (lf 1138699) (lf 1138699)) (node (lf 11879686285) (lf 1117010363385823304) (lf 11879686285) (lf 11879686285)) (node (lf 122610110881991) (lf 8781442900588476366880) (lf 122610110881991) (lf 122610110881991)) (lf 2023543)) (node (node (lf 14161207443) (lf 7822239228152575868956) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 9150639026026098540640) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510321749) (lf 1071961177267748926) (lf 6510321749) (lf 6510321749)) (lf 3383707)) (node (node (lf 14698111123) (lf 1080987063388209192) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 8191237149027105013768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15504007363) (lf 3227975)) (node (node (lf 15100813457) (lf 9150566945342316298294) (lf 15100813457) (lf 15100813457)) (node (lf 6375989319) (lf 7305703368091958116372) (lf 6375989319) (lf 6375989319)) (lf 893035) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 1053958873923010644) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107603027) (lf 7010555464011580047382) (lf 6107603027) (lf 6107603027)) (lf 7449960551)) (node (node (lf 385055) (lf 125351037042699) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 1117021358502264904) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 891813892429758502) (lf 48934106603593) (lf 48934106603593)) (lf 206716307161204)) (node (node (lf 10537312389) (lf 1080949679992668188) (lf 10537312389) (lf 10537312389)) (node (lf 1432179319744348190) (lf 7305541231908302716936) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 105784551419033653416149022) (lf 7969885257028256448574) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211543)) (node (node (lf 88521223348365) (lf 1053936877918814252) (lf 88521223348365) (lf 88521223348365)) (node (lf 963883583311200390) (lf 7305604284502109274124) (lf 963883583311200390) (lf 963883583311200390)) (lf 128108608643239) (lf 3408215))) (node (node (node (lf 4630618117) (lf 963856091224653852) (lf 4630618117) (lf 4630618117)) (node (lf 162730942472200) (lf 1035951072483262560) (lf 162730942472200) (lf 162730942472200)) (node (lf 1744981) (lf 8781532967083465801750) (lf 1744981) (lf 1744981)) (lf 1076488969238724782)) (node (node (lf 1695903) (lf 1035945568885194763) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 8634112170965712289876) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 7969786166841337839658) (lf 136904298930389) (lf 136904298930389)) (lf 2105581)) (node (node (lf 12416458903) (lf 9150666010240467468316) (lf 12416458903) (lf 12416458903)) (node (lf 869299194036617376) (lf 7231844327605877866504) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510338081) (lf 8781623065464292442182) (lf 6510338081) (lf 6510338081)) (lf 3277089)) (node (node (lf 6375596055) (lf 9150666019036560490540) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 7010555458514021908492) (lf 1663051) (lf 1663051)) (lf 136905372803303) (lf 3408225))) (node (node (node (lf 581639) (lf 963870384875814966) (lf 581639) (lf 581639)) (node (lf 33538124898317) (lf 1008922871206674504) (lf 33538124898317) (lf 33538124898317)) (node (lf 990910679573102740) (lf 1044943975536443418) (lf 990910679573102740) (lf 990910679573102740)) (lf 974931)) (node (node (lf 10805715081) (lf 1117019159478976523) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 8412724223781565628506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 1044942877501194288) (lf 122610245066907) (lf 122610245066907)) (lf 1157561459784024256)) (node (node (lf 972878685320429716) (lf 128649974579240) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 14161633475) (lf 891813890416492552) (lf 14161633475) (lf 14161633475)) (lf 6913040483) (lf 3178801)) (node (node (lf 10805829789) (lf 7896161326730020814902) (lf 10805829789) (lf 10805829789)) (node (lf 565261) (lf 8191264172823892541452) (lf 565261) (lf 565261)) (lf 131407411962059) (lf 3457387))) (node (node (node (lf 614411) (lf 128655746220043) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 1053962166686400584) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 7305766425083811184672) (lf 119311441649815) (lf 119311441649815)) (lf 8121147447)) (node (node (lf 46731190509587) (lf 105563585839132) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526455) (lf 9150666049822886068324) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 999906881764573252) (lf 6241820701) (lf 6241820701)) (lf 3260681)) (node (node (lf 18143888236557) (lf 105564659580972) (lf 18143888236557) (lf 18143888236557)) (node (lf 116561454579844) (lf 7969885227341442498568) (lf 116561454579844) (lf 116561454579844)) (lf 1876069) (lf 3490121)) (node (node (lf 2886000675) (lf 9150639002936354357302) (lf 2886000675) (lf 2886000675)) (node (lf 14966972619) (lf 891813891221798932) (lf 14966972619) (lf 14966972619)) (lf 7584194605) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 123158187999304) (lf 11476983971) (lf 11476983971)) (node (lf 1071978770998051014) (lf 8781541973183208931348) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 15906726117)) (node (node (lf 1155085) (lf 116553870278667) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 1053965465221333064) (lf 4228243499) (lf 4228243499)) (node (lf 122609976533143) (lf 8781532972581023940640) (lf 122609976533143) (lf 122609976533143)) (lf 7986798647)) (node (node (lf 1220755) (lf 1026926278626541596) (lf 1220755) (lf 1220755)) (node (lf 2039993) (lf 891787500862357512) (lf 2039993) (lf 2039993)) (node (lf 15101305045) (lf 999907981276201030) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 33537319477261) (lf 1026926279700283436) (lf 33537319477261) (lf 33537319477261)) (node (lf 47834058006599) (lf 1044953869933281288) (lf 47834058006599) (lf 47834058006599)) (lf 15369789637) (lf 3490125))) (node (node (node (lf 1335435) (lf 85770966892555) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1035945574925123670) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839151123) (lf 882806692101259286) (lf 5839151123) (lf 5839151123)) (lf 132507192090831)) (node (node (lf 1187975) (lf 136348502523976) (lf 1187975) (lf 1187975)) (node (lf 26941189365801) (lf 8634040113371674230868) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287332425) (lf 1071957877524906022) (lf 53332287332425) (lf 53332287332425)) (lf 136905775325369)) (node (node (lf 10256777044239291965446) (lf 8855392004271011168284) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292335) (lf 828743704423596040) (lf 12819292335) (lf 12819292335)) (node (lf 122610245099727) (lf 1044943978355015748) (lf 122610245099727) (lf 122610245099727)) (lf 3162395)) (node (node (lf 990878240020267148) (lf 8634031084182186917932) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899528773) (lf 7305631306099873546252) (lf 4899528773) (lf 4899528773)) (lf 128108608413863) (lf 3342681))) (node (node (node (lf 13221568645) (lf 9060286504) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 1053967670016032868) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102762974726246480931749908) (lf 1044946174291296278) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141303419363561)) (node (node (lf 2214731789) (lf 1026943869403299936) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880044) (lf 8265123247394833252438) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794139) (lf 882806693846089776) (lf 1794139) (lf 1794139)) (lf 210014640652382)) (node (node (lf 10805747849) (lf 117660629778472) (lf 10805747849) (lf 10805747849)) (node (lf 1597507) (lf 7305658325498614562824) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 1044957173836922968) (lf 123710025179297) (lf 123710025179297)) (lf 3408169)) (node (node (lf 14966595743) (lf 1008911881861857334) (lf 14966595743) (lf 14966595743)) (node (lf 129206509461699) (lf 891813890684928012) (lf 129206509461699) (lf 129206509461699)) (lf 136355080093924) (lf 3424613))) (node (node (node (lf 1122313) (lf 12885491723) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 1117009263874179144) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232641372183) (lf 7305676353091263610912) (lf 52232641372183) (lf 52232641372183)) (lf 2023651)) (node (node (lf 1812111379) (lf 85766739132444) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 9150612001129799385178) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253801626) (lf 1044943977012838448) (lf 999920078253801626) (lf 999920078253801626)) (lf 3252619)) (node (node (lf 10404098780955983101962) (lf 1053958868151468072) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 46734143692867) (lf 1071957875511640072) (lf 46734143692867) (lf 46734143692867)) (lf 7181459523) (lf 3522871)) (node (node (lf 10805813393) (lf 9150539923744552026166) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 7231844334202947633172) (lf 1695823) (lf 1695823)) (lf 1071986469458690218) (lf 3309935)))) (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 1876131) (lf 131954281152584) (lf 1876131) (lf 1876131)) (node (lf 598033) (lf 7305631311597431685142) (lf 598033) (lf 598033)) (lf 15906676909)) (node (node (lf 95118293049477) (lf 117657073008712) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1053967664244621384) (lf 7449600047) (lf 7449600047)) (node (lf 8191327264458147414166) (lf 8781541979780278698016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130743)) (node (node (lf 14295408787) (lf 1116998271174115356) (lf 14295408787) (lf 14295408787)) (node (lf 1556634) (lf 130854232694894) (lf 1556634) (lf 1556634)) (node (lf 1826911) (lf 999917876880851032) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 85837127663780156267462668) (lf 1116998272247857196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98530627489893313900199942) (lf 5903633720499123699724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1892455) (lf 3342673))) (node (node (node (lf 1597603) (lf 9060286475) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 1008926176184107098) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 127555698081814) (lf 14295916691) (lf 14295916691)) (lf 131407411994831)) (node (node (lf 1302667) (lf 1035944471588290644) (lf 1302667) (lf 1302667)) (node (lf 62125695639569) (lf 8634058127770183745620) (lf 62125695639569) (lf 62125695639569)) (node (lf 12691900407449987498056) (lf 7969885243834116915238) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1153058410315055288)) (node (node (lf 14429905047) (lf 8855401011470265925660) (lf 14429905047) (lf 14429905047)) (node (lf 106115691389089) (lf 1044916486537379848) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708973726) (lf 8781623064364780814404) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3440925)) (node (node (lf 2214846487) (lf 8855401020266358947884) (lf 2214846487) (lf 2214846487)) (node (lf 4899528713) (lf 7231871351402665394188) (lf 4899528713) (lf 4899528713)) (lf 9076870068535266394278) (lf 3473755))) (node (node (node (lf 1220741) (lf 131950455947304) (lf 1220741) (lf 1220741)) (node (lf 15772000427) (lf 1080990367291932774) (lf 15772000427) (lf 15772000427)) (node (lf 121510599237829) (lf 828753601236353050) (lf 121510599237829) (lf 121510599237829)) (lf 1153054011731837160)) (node (node (lf 139273) (lf 1117015861950873696) (lf 139273) (lf 139273)) (node (lf 1080969475564863632) (lf 8486511197877514797142) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12765570287955624935450) (lf 999900284157935664) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 1720439936224313406)) (node (node (lf 14563844233) (lf 126456722931752) (lf 14563844233) (lf 14563844233)) (node (lf 13356277955) (lf 7231889363602151653384) (lf 13356277955) (lf 13356277955)) (lf 1153045214564942040) (lf 3195179)) (node (node (lf 12819095703) (lf 954863182198407222) (lf 12819095703) (lf 12819095703)) (node (lf 1053955576127045770) (lf 127555697999884) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 61030076604459) (lf 3359079))) (node (node (node (lf 9740205152083120300038) (lf 117660629778443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11611234445) (lf 1035945568885194824) (lf 11611234445) (lf 11611234445)) (node (lf 103367511405016791359471638) (lf 7305703374689027883040) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 991349)) (node (node (lf 10403094675) (lf 8264916049926136627228) (lf 10403094675) (lf 10403094675)) (node (lf 855785096552431766) (lf 8634112177562782056544) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241869909) (lf 8781623053369664536624) (lf 6241869909) (lf 6241869909)) (lf 3482023)) (node (node (lf 10537361555) (lf 1008926169741606952) (lf 10537361555) (lf 10537361555)) (node (lf 6778593349) (lf 7305793433487435923464) (lf 6778593349) (lf 6778593349)) (lf 15369789635) (lf 3457347)) (node (node (lf 123705863938193) (lf 9150548930943806783542) (lf 123705863938193) (lf 123705863938193)) (node (lf 909391) (lf 6494019607249497178132) (lf 909391) (lf 909391)) (lf 1941613) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1876101) (lf 1008922877649223764) (lf 1876101) (lf 1876101)) (node (lf 12396716473472877395984) (lf 1044926383081701398) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 7584211051)) (node (node (lf 774704907479523466) (lf 123154631229512) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040468655) (lf 1080990361923141704) (lf 16040468655) (lf 16040468655)) (node (lf 9076798001593970114710) (lf 828759099599880230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1117028512710705334)) (node (node (lf 1220741) (lf 1008892084880998428) (lf 1220741) (lf 1220741)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 1071978769453793374) (lf 6510338127) (lf 6510338127)) (lf 3195157)) (node (node (lf 86322065875085) (lf 1008900880974020652) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151171) (lf 7453160222693544607756) (lf 118211393151171) (lf 118211393151171)) (lf 13208400238163494748198) (lf 3473749))) (node (node (node (lf 1409359877) (lf 105563585478667) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 1080983770222166106) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569923) (lf 7453367393773962166294) (lf 14698569923) (lf 14698569923)) (lf 8855513644349823500462)) (node (node (lf 1433735) (lf 1008923973335646294) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 9150593983432754987092) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930391) (lf 7010555475006696325162) (lf 136904298930391) (lf 136904298930391)) (lf 892989)) (node (node (lf 10134659209) (lf 8634085118581622439964) (lf 10134659209) (lf 10134659209)) (node (lf 106115288670369) (lf 5903651732698609958920) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 8781560015069509140550) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 4228112411) (lf 9150611975841031946284) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 7305676342096147333132) (lf 48933166948361) (lf 48933166948361)) (lf 9076870067985174806694) (lf 3277151))) (node (node (node (lf 73735) (lf 105565330522123) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1117024661869101168) (lf 1417261) (lf 1417261)) (node (lf 990910679573217428) (lf 999900282681540634) (lf 990910679573217428) (lf 990910679573217428)) (lf 1153054011731804336)) (node (node (lf 9731940489) (lf 1053968763756265483) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 8855491115348650704982) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 7969849220534656024624) (lf 121510733439131) (lf 121510733439131)) (lf 17248952545)) (node (node (lf 14564139145) (lf 117653516124200) (lf 14564139145) (lf 14564139145)) (node (lf 13624729795) (lf 7305703361494888349704) (lf 13624729795) (lf 13624729795)) (lf 1153045214564909216) (lf 3391789)) (node (node (lf 1297054836638056464) (lf 1026920777310076982) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 614469) (lf 7969885229540465754124) (lf 614469) (lf 614469)) (lf 13355929156955920744490) (lf 3359083))) (node (node (node (lf 106507) (lf 125357211287559) (lf 106507) (lf 106507)) (node (lf 15906250925) (lf 1008926169741606984) (lf 15906250925) (lf 15906250925)) (node (lf 135804653084887) (lf 891813892027105312) (lf 135804653084887) (lf 135804653084887)) (lf 991351)) (node (node (lf 14161240211) (lf 8043600157037493141532) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 9150666047623862812768) (lf 12953526455) (lf 12953526455)) (node (lf 794717) (lf 891820490707484740) (lf 794717) (lf 794717)) (lf 3178761)) (node (node (lf 8043492070650799079562) (lf 1080992560946429992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 1044942874816839688) (lf 125908377182403) (lf 125908377182403)) (lf 15504007331) (lf 3260743)) (node (node (lf 15101075617) (lf 8412724203990356328502) (lf 15101075617) (lf 15101075617)) (node (lf 7449731143) (lf 7969786154746709934100) (lf 7449731143) (lf 7449731143)) (lf 7315742765) (lf 3473779)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 1080980471687282772) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704933443) (lf 7231916392896497319958) (lf 5704933443) (lf 5704933443)) (lf 7449927759)) (node (node (lf 647199) (lf 126452897726536) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1117024657037197384) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 909828290939273254) (lf 66526426882133) (lf 66526426882133)) (lf 1693419988264583256)) (node (node (lf 14295474325) (lf 1116978477548503068) (lf 14295474325) (lf 14295474325)) (node (lf 12953575607) (lf 7453115184498247565320) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195735) (lf 1044943977952362558) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)) (node (node (lf 121506840682637) (lf 1080958476085690412) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035941177349128326) (lf 7453178237092054122508) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 135805726957799) (lf 3424599))) (node (node (node (lf 4630683653) (lf 1008892087498440732) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1053965470992777312) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 7969885235038023893014) (lf 48933972254741) (lf 48933972254741)) (lf 1974385)) (node (node (lf 1695919) (lf 1080981567373705302) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 9150621005030519259220) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 127555698245674) (lf 15101272277) (lf 15101272277)) (lf 2105565)) (node (node (lf 14563942551) (lf 105564659351592) (lf 14563942551) (lf 14563942551)) (node (lf 1153027620231119024) (lf 7305631303900850290696) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510288929) (lf 1044957172628963398) (lf 6510288929) (lf 6510288929)) (lf 3326241)) (node (node (lf 6375858207) (lf 105565330669622) (lf 6375858207) (lf 6375858207)) (node (lf 7181295691) (lf 7305703363693911605260) (lf 7181295691) (lf 7181295691)) (lf 136905372803301) (lf 3440993))) (node (node (node (lf 1122439) (lf 1008906381149601846) (lf 1122439) (lf 1122439)) (node (lf 33538393350157) (lf 1026937269984591944) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 828753601639006240) (lf 1761367) (lf 1761367)) (lf 811091)) (node (node (lf 11879456905) (lf 1080992560946429963) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 8486511200076538052698) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 8781532981377116962864) (lf 122610245001371) (lf 122610245001371)) (lf 3162371)) (node (node (lf 972878684649324680) (lf 131948912115752) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235375299) (lf 909828288926007304) (lf 15235375299) (lf 15235375299)) (lf 7181475939) (lf 3244337)) (node (node (lf 106113677910173) (lf 8043735279319965663286) (lf 106113677910173) (lf 106113677910173)) (node (lf 761869) (lf 8191327223218675843084) (lf 761869) (lf 761869)) (lf 131407411962027) (lf 3506539))) (node (node (node (lf 1155211) (lf 128655746490474) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 1080983764853276744) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 7305793446681575456800) (lf 122609976631495) (lf 122609976631495)) (lf 974951)) (node (node (lf 1243008891726479364) (lf 954868684588482588) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136902151184567) (lf 8855491124144743727206) (lf 136902151184567) (lf 136902151184567)) (node (lf 761885) (lf 127556503666756) (lf 761885) (lf 761885)) (lf 3293449)) (node (node (lf 15944730714125) (lf 954868685662224428) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357547602052) (lf 8191246156226359771144) (lf 125357547602052) (lf 125357547602052)) (lf 13134604257418382426180) (lf 3375437)) (node (node (lf 6644097059) (lf 9150666024534118629430) (lf 6644097059) (lf 6644097059)) (node (lf 16040714443) (lf 7305793440084505690132) (lf 16040714443) (lf 16040714443)) (lf 893029) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 125357211287624) (lf 15235080355) (lf 15235080355)) (node (lf 6510207049) (lf 1044953870738587668) (lf 6510207049) (lf 6510207049)) (lf 15906726061)) (node (node (lf 3020136461) (lf 116557561364552) (lf 3020136461) (lf 3020136461)) (node (lf 7449468971) (lf 1080987063388209224) (lf 7449468971) (lf 7449468971)) (node (lf 135804653068439) (lf 7453376406470775062560) (lf 135804653068439) (lf 135804653068439)) (lf 7986667575)) (node (node (lf 14295408787) (lf 1035933477881298972) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 792710508083281932) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 127556637884486) (lf 15101304989) (lf 15101304989)) (lf 3162383)) (node (node (lf 33537050976269) (lf 1035933478955040812) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630151028807) (lf 8781623031379431981064) (lf 56630151028807) (lf 56630151028807)) (lf 15906709733) (lf 3539277))) (node (node (node (lf 1597579) (lf 9060024331) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1053959973434638422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430150867) (lf 891813891356016662) (lf 14430150867) (lf 14430150867)) (lf 132507192090799)) (node (node (lf 1302673) (lf 963886877550231636) (lf 1302673) (lf 1302673)) (node (lf 62125695688749) (lf 8855401042256591503444) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769429) (lf 7305793449980110340134) (lf 66526963769429) (lf 66526963769429)) (lf 136904835801273)) (node (node (lf 14429642899) (lf 9150539909450900865052) (lf 14429642899) (lf 14429642899)) (node (lf 12819292319) (lf 7231790284410349322248) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099679) (lf 8781541999571487998020) (lf 122610245099679) (lf 122610245099679)) (lf 3195163)) (node (node (lf 990879889489035404) (lf 8855392013067104190508) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166964805) (lf 8191075021639542636556) (lf 48933166964805) (lf 48933166964805)) (lf 131407143526567) (lf 3359067))) (node (node (node (lf 10000375941) (lf 117656804573224) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 1080989267780304996) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400518164) (lf 1044953870872805398) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 132507192074417)) (node (node (lf 3288473613) (lf 1035951068658057312) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 8412697199984778100822) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909840411) (lf 891813893100847152) (lf 52232909840411) (lf 52232909840411)) (lf 210014640652350)) (node (node (lf 12416458901) (lf 119859653066792) (lf 12416458901) (lf 12416458901)) (node (lf 4765294659) (lf 7969741112153366380552) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490593) (lf 1071984269159415896) (lf 141302345490593) (lf 141302345490593)) (lf 3457321)) (node (node (lf 10671579287) (lf 1026926280371372086) (lf 10671579287) (lf 10671579287)) (node (lf 129207314800843) (lf 909828289194442764) (lf 129207314800843) (lf 129207314800843)) (lf 136355549880550) (lf 3457381))) (node (node (node (lf 9740061023700435124228) (lf 12886040648) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865974057410572) (lf 981902372551442504) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 65427317907479) (lf 8781415878990712094752) (lf 65427317907479) (lf 65427317907479)) (lf 2023635)) (node (node (lf 3422724115) (lf 1080949679992406044) (lf 3422724115) (lf 3422724115)) (node (lf 105015642742935) (lf 9150621008329054142554) (lf 105015642742935) (lf 105015642742935)) (node (lf 990912328639266970) (lf 8781541988576371720240) (lf 990912328639266970) (lf 990912328639266970)) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 1117009263874179112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5704818755) (lf 7231979435594699227144) (lf 5704818755) (lf 5704818755)) (lf 7181459491) (lf 3309887)) (node (node (lf 12953329821) (lf 8043744286519220420662) (lf 12953329821) (lf 12953329821)) (node (lf 647243) (lf 7305631310497920057364) (lf 647243) (lf 647243)) (lf 1071986469458493610) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 1417349) (lf 136352327729224) (lf 1417349) (lf 1417349)) (node (lf 925793) (lf 8191075027137100775446) (lf 925793) (lf 925793)) (lf 1080994218402152620)) (node (node (lf 6346382602072256233604) (lf 119855827861576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1080989262411497544) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571222) (lf 1044946174962384928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781975)) (node (node (lf 10537312389) (lf 954848888547246108) (lf 10537312389) (lf 10537312389)) (node (lf 12752076954) (lf 5460866824533992112136) (lf 12752076954) (lf 12752076954)) (node (lf 53332690034775) (lf 127557845844056) (lf 53332690034775) (lf 53332690034775)) (lf 3293455)) (node (node (lf 88521223397525) (lf 954857684640268332) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217785703672605851654) (lf 6493929530858903093260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 61029808136231) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 123154362793995) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1026940574693621850) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 1071957876451164182) (lf 14698602707) (lf 14698602707)) (lf 131407411994799)) (node (node (lf 1433739) (lf 1035944469373550603) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 9150566961834990714964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709622509781) (lf 1044943976341749798) (lf 123709622509781) (lf 123709622509781)) (lf 1121531562716496056)) (node (node (lf 118209782145171) (lf 8634058096983858167836) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691323553) (lf 7231799291609604079624) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 1044957172494745668) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473693)) (node (node (lf 4228128799) (lf 8265123224305089069100) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 7305658327697637818380) (lf 48933166964745) (lf 48933166964745)) (lf 8781695141208057757862) (lf 3490139))) (node (node (node (lf 13221666949) (lf 105564659351563) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 1117019164310962278) (lf 15772016811) (lf 15772016811)) (node (lf 119311307415701) (lf 7305703371390492999706) (lf 119311307415701) (lf 119311307415701)) (lf 9445818464107210014896)) (node (node (lf 3288604689) (lf 1035953267681312868) (lf 3288604689) (lf 3288604689)) (node (lf 1515669) (lf 8634085150467459645526) (lf 1515669) (lf 1515669)) (node (lf 12765561280206010400794) (lf 127555698294832) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 17249018097)) (node (node (lf 14564139157) (lf 131954281152552) (lf 14564139157) (lf 14564139157)) (node (lf 13624713411) (lf 7305676339897124077576) (lf 13624713411) (lf 13624713411)) (lf 1013431976714764448) (lf 3244331)) (node (node (lf 14966579351) (lf 963870381587365942) (lf 14966579351) (lf 14966579351)) (node (lf 1053962173398212746) (lf 1071957875780075532) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 13355938164705535475786) (lf 3408231))) (node (node (node (lf 9731907717) (lf 119859653066763) (lf 9731907717) (lf 9731907717)) (node (lf 15906218155) (lf 1053959967663112264) (lf 15906218155) (lf 15906218155)) (node (lf 122610110882003) (lf 7969786161343779700768) (lf 122610110882003) (lf 122610110882003)) (lf 958565)) (node (node (lf 14161191059) (lf 864791194482688028) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287311014) (lf 8855473106447699329120) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 761947) (lf 891817192172601406) (lf 761947) (lf 761947)) (lf 3514795)) (node (node (lf 120407060603027) (lf 1117012562409111592) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 7453367386077380771848) (lf 55531042054213) (lf 55531042054213)) (lf 15369789603) (lf 3195205)) (node (node (lf 123708011454621) (lf 8265123229802647207990) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302214727) (lf 8781415872393642328084) (lf 5302214727) (lf 5302214727)) (lf 7584194667) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 125355869618308) (lf 1026937276158738516) (lf 125355869618308) (lf 125355869618308)) (node (lf 1728595) (lf 6494019608349008805910) (lf 1728595) (lf 1728595)) (lf 7584211047)) (node (node (lf 774704907278172292) (lf 125351037042695) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745452199) (lf 1117019159478976584) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 855785095410728998) (lf 1777753) (lf 1777753)) (lf 2039929)) (node (node (lf 14295408773) (lf 1026906483658915868) (lf 14295408773) (lf 14295408773)) (node (lf 4228309039) (lf 828739306377019400) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 130857454469230) (lf 6376087639) (lf 6376087639)) (lf 3227925)) (node (node (lf 121506572230805) (lf 1026915279751938092) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023044291) (lf 7969669056758351577100) (lf 127008023044291) (lf 127008023044291)) (lf 131407277777123) (lf 3490133))) (node (node (node (lf 4630585349) (lf 85770967253020) (lf 4630585349) (lf 4630585349)) (node (lf 162730942472230) (lf 1117012567241195610) (lf 162730942472230) (lf 162730942472230)) (node (lf 14698569875) (lf 8191237156723686408214) (lf 14698569875) (lf 14698569875)) (lf 1080995317913600174)) (node (node (lf 1695879) (lf 1026938371845161046) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 8634103163766457532500) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272279) (lf 7231916403891613597738) (lf 15101272279) (lf 15101272279)) (lf 761917)) (node (node (lf 12416376981) (lf 9150593952646429409308) (lf 12416376981) (lf 12416376981)) (node (lf 141300197695665) (lf 7305604282303086018568) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338137) (lf 8191327255104513048646) (lf 6510338137) (lf 6510338137)) (lf 3211553)) (node (node (lf 6375596059) (lf 8855491092258906521644) (lf 6375596059) (lf 6375596059)) (node (lf 5973286921) (lf 7453250294686092181516) (lf 5973286921) (lf 5973286921)) (lf 132506789404901) (lf 3318163))) (node (node (node (lf 188423) (lf 100064618414134) (lf 188423) (lf 188423)) (node (lf 33538393350187) (lf 963886874261880904) (lf 33538393350187) (lf 33538393350187)) (node (lf 972894631594852500) (lf 127555698114586) (lf 972894631594852500) (lf 972894631594852500)) (lf 1153054011597586608)) (node (node (lf 10805715085) (lf 1080990363466727526) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 9150639020528540401750) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 7305793455477668479024) (lf 121510733373595) (lf 121510733373595)) (lf 17248952513)) (node (node (lf 828750302433935496) (lf 123151745351720) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14161600707) (lf 7969786148149640167432) (lf 14161600707) (lf 14161600707)) (lf 1153045214430691488) (lf 3457325)) (node (node (lf 10625756950164884652048) (lf 1053942375476953142) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 614413) (lf 1044943974596919308) (lf 614413) (lf 614413)) (lf 13355938164155175485482) (lf 3391851))) (node (node (node (lf 221195) (lf 125357211287563) (lf 221195) (lf 221195)) (node (lf 15906218125) (lf 1026940568519524424) (lf 15906218125) (lf 15906218125)) (node (lf 122610110881943) (lf 999900283084193824) (lf 122610110881943) (lf 122610110881943)) (lf 8121147495)) (node (node (lf 945840594210685075) (lf 8264961085922410414108) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515703) (lf 8855491123045232099428) (lf 1515703) (lf 1515703)) (node (lf 6510321693) (lf 909834889216999492) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 1286173) (lf 864791195556429868) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 8781532959386884407304) (lf 125908377182341) (lf 125908377182341)) (lf 15772442819) (lf 3293511)) (node (node (lf 8265006124671624773776) (lf 8486511180285328752694) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449862223) (lf 8781442893991406600212) (lf 7449862223) (lf 7449862223)) (lf 7584194661) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 1117009268706312276) (lf 56628003282983) (lf 56628003282983)) (node (lf 5704933395) (lf 7305703369191469744150) (lf 5704933395) (lf 5704933395)) (lf 7449927727)) (node (node (lf 647215) (lf 126450682888203) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 8043744303011894837332) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 972878685722574886) (lf 53332287348809) (lf 53332287348809)) (lf 206716307144792)) (node (node (lf 1237015) (lf 7896161312436369653788) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 7969624018563054534664) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 7453376426261984362564) (lf 123710025195727) (lf 123710025195727)) (lf 3277079)) (node (node (lf 720662262378037388) (lf 1116987273641525292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035945575395639430) (lf 8781343810401557757964) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131407277777095) (lf 3490135))) (node (node (node (lf 9463472261) (lf 1035913683047514123) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 1080987068757049440) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 102762974726248130400632900) (lf 1044943975268007958) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7584210993)) (node (node (lf 7600842271574581133446) (lf 1008926172358901850) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 8855491114249139077204) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 1071957877793341482) (lf 16711885013) (lf 16711885013)) (lf 1941725)) (node (node (lf 12416376969) (lf 94562832187432) (lf 12416376969) (lf 12416376969)) (node (lf 1153027620231119008) (lf 1044923083607244808) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517664) (lf 1071984267951456326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162407)) (node (node (lf 10805829787) (lf 954868686333313078) (lf 10805829787) (lf 10805829787)) (node (lf 7181393995) (lf 7969786150348663422988) (lf 7181393995) (lf 7181393995)) (lf 1117024664621465828) (lf 3514795))) (node (node (node (lf 1237127) (lf 1035927976698888203) (lf 1237127) (lf 1237127)) (node (lf 11068532865974057410602) (lf 1035944469373550664) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 52232775721031) (lf 7305658338692754096160) (lf 52232775721031) (lf 52232775721031)) (lf 811059)) (node (node (lf 11879587985) (lf 1117021359777448042) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 8634085152666482901082) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 7453376415266868084784) (lf 120410684874907) (lf 120410684874907)) (lf 3187075)) (node (node (lf 972878685320429704) (lf 136347495497768) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 8338874188302428700867) (lf 972878683709308936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7181492323) (lf 3309873)) (node (node (lf 123705863954589) (lf 8265096208204882935862) (lf 123705863954589) (lf 123705863954589)) (node (lf 892941) (lf 1044953870201716748) (lf 892941) (lf 892941)) (lf 131407411765419) (lf 3539307))) (node (node (node (lf 1269899) (lf 131954281152523) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 1117012562409111624) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631447) (lf 7969876233336327274528) (lf 122609976631447) (lf 122609976631447)) (lf 974935)) (node (node (lf 10182981046450943836164) (lf 963875883843239964) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 9150639029324633423974) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1071964475802632260) (lf 15101305051) (lf 15101305051)) (lf 3326217)) (node (node (lf 33537051025429) (lf 963875884916981804) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026937276495052932) (lf 1044943974328483848) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1603345246266892386) (lf 3391821)) (node (node (lf 1368227) (lf 116561118134344) (lf 1368227) (lf 1368227)) (node (lf 14966972615) (lf 7969876226739257507860) (lf 14966972615) (lf 14966972615)) (lf 7315693613) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 1417379) (lf 126456722931784) (lf 1417379) (lf 1417379)) (node (lf 794697) (lf 828747003898052630) (lf 794697) (lf 794697)) (lf 16175177957)) (node (node (lf 80999653353768227677749252) (lf 117653516124167) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1117015860944044104) (lf 4228243495) (lf 4228243495)) (node (lf 135804116066455) (lf 8191246169420499304480) (lf 135804116066455) (lf 135804116066455)) (lf 16712130791)) (node (node (lf 10537312403) (lf 1053947876390813724) (lf 10537312403) (lf 10537312403)) (node (lf 12819194011) (lf 891789699885613068) (lf 12819194011) (lf 12819194011)) (node (lf 14832803997) (lf 1071965575314260038) (lf 14832803997) (lf 14832803997)) (lf 3211535)) (node (node (lf 85837127537679366701088780) (lf 1053947877464555564) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687899719) (lf 1044957168468213768) (lf 56630687899719) (lf 56630687899719)) (lf 15638241477) (lf 3178833))) (node (node (node (lf 1335443) (lf 100064618266635) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1080981571198910550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698586323) (lf 972878684648833046) (lf 14698586323) (lf 14698586323)) (lf 132507192058063)) (node (node (lf 1433745) (lf 1008922873824018516) (lf 1433745) (lf 1433745)) (node (lf 62125695688745) (lf 9150548947436481200212) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426865737) (lf 7969876236634862157862) (lf 66526426865737) (lf 66526426865737)) (lf 1153058410315186392)) (node (node (lf 12282224791) (lf 8043744272225569259548) (lf 12282224791) (lf 12282224791)) (node (lf 864796144030826654) (lf 7305577260705321746440) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973774) (lf 8191327254005001420868) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244315)) (node (node (lf 1302559) (lf 9150539918246993887276) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 8781370831999322030092) (lf 40136939708425) (lf 40136939708425)) (lf 135805726941383) (lf 3391835))) (node (node (node (lf 1155205) (lf 123154362794024) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 1117018064799334500) (lf 11611234467) (lf 11611234467)) (node (lf 119311307530437) (lf 7305631313796454940698) (lf 119311307530437) (lf 119311307530437)) (lf 132507057856689)) (node (node (lf 2214731785) (lf 1035951066443415563) (lf 2214731785) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 8486484176279750525014) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12765570287955625001034) (lf 909828291610361904) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 210014640521278)) (node (node (lf 14563942549) (lf 123158187999272) (lf 14563942549) (lf 14563942549)) (node (lf 5033746499) (lf 1044926382142177288) (lf 5033746499) (lf 5033746499)) (lf 123709890961569) (lf 3522857)) (node (node (lf 12819095707) (lf 1053947878135644214) (lf 12819095707) (lf 12819095707)) (node (lf 129207314768067) (lf 972878683977744396) (lf 129207314768067) (lf 129207314768067)) (lf 136355549880548) (lf 3506533))) (node (node (node (lf 9740205138888510980100) (lf 116561118134283) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686315) (lf 1008923970718318664) (lf 11879686315) (lf 11879686315)) (node (lf 103367511432038939215151174) (lf 7010555469509138186272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1859795)) (node (node (lf 1812127763) (lf 864785696924467228) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 9150666044325327929434) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 7969903263730184568880) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 10404368998033204142090) (lf 981902372551442472) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 55531042021443) (lf 7305766411889671651336) (lf 55531042021443) (lf 55531042021443)) (lf 15504023779) (lf 3350935)) (node (node (lf 15100813469) (lf 8265105215404137693238) (lf 15100813469) (lf 15100813469)) (node (lf 647239) (lf 828753600833699860) (lf 647239) (lf 647239)) (lf 1062978719843958954) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 1876141) (lf 963886881375436884) (lf 1876141) (lf 1876141)) (node (lf 925713) (lf 828753600967917590) (lf 925713) (lf 925713)) (lf 1957999)) (node (node (lf 702640716170477700) (lf 123151745351687) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702695) (lf 1117018059967332424) (lf 11879702695) (lf 11879702695)) (node (lf 9076770979996205891734) (lf 1044953871543894048) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577781943)) (node (node (lf 1286293) (lf 963856087936204828) (lf 1286293) (lf 1286293)) (node (lf 1392794) (lf 5682227753418909384712) (lf 1392794) (lf 1392794)) (node (lf 6510338139) (lf 1071975470918910040) (lf 6510338139) (lf 6510338139)) (lf 3326223)) (node (node (lf 88521223397517) (lf 963864884029227052) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768226848774) (lf 7231799293808627335180) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13208400242012121219142) (lf 3391829))) (node (node (node (lf 1089541) (lf 126452897726475) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 1035947773948379226) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134467) (lf 8781505945485701529622) (lf 14430134467) (lf 14430134467)) (lf 1080995317913796814)) (node (node (lf 1695883) (lf 1080980467862077524) (lf 1695883) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 8634085149367948017748) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762043093) (lf 1044953871946547238) (lf 136903762043093) (lf 136903762043093)) (lf 1153058409375531192)) (node (node (lf 7896026205551422750854) (lf 9150566931048665137180) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197744817) (lf 7305586267904576503816) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008928926440472734) (lf 8191264204709729747014) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490077)) (node (node (lf 6375612447) (lf 8634085127377715462188) (lf 6375612447) (lf 6375612447)) (node (lf 5973286981) (lf 7969741114352389636108) (lf 5973286981) (lf 5973286981)) (lf 9076843046387410583718) (lf 3162463))) (node (node (node (lf 1613957) (lf 94567060275244) (lf 1613957) (lf 1613957)) (node (lf 15771984035) (lf 1080992566315188330) (lf 15771984035) (lf 15771984035)) (node (lf 121510330671253) (lf 882806692369694746) (lf 121510330671253) (lf 121510330671253)) (lf 1085498367919587504)) (node (node (lf 270353) (lf 1035953265466703883) (lf 270353) (lf 270353)) (node (lf 1507476) (lf 8855446079352376918102) (lf 1507476) (lf 1507476)) (node (lf 12765570287405265141786) (lf 1071957878195994672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 17249018081)) (node (node (lf 14563942537) (lf 136352327729192) (lf 14563942537) (lf 14563942537)) (node (lf 14161584323) (lf 828759097586614280) (lf 14161584323) (lf 14161584323)) (lf 9445746397716005191840) (lf 3309867)) (node (node (lf 14966841503) (lf 981884780365283382) (lf 14966841503) (lf 14966841503)) (node (lf 1053962173196812426) (lf 7305766414088694906892) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13355938164705535475754) (lf 3424615))) (node (node (node (lf 79174032212100) (lf 123158188318816) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125901) (lf 1080981565829988424) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441748167) (lf 1044931881311010848) (lf 119311441748167) (lf 119311441748167)) (lf 958549)) (node (node (lf 10403111059) (lf 819740898920677404) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287310998) (lf 8855491120846208843872) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6241869853) (lf 972881985465417790) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 14698127515) (lf 1053965465221333032) (lf 14698127515) (lf 14698127515)) (node (lf 6778691653) (lf 7969876220142187741192) (lf 6778691653) (lf 6778691653)) (lf 15772475619) (lf 3162439)) (node (node (lf 12953329809) (lf 8412697182392592056374) (lf 12953329809) (lf 12953329809)) (node (lf 6375989323) (lf 7010555462912068419604) (lf 6375989323) (lf 6375989323)) (lf 7315742821) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1035944475413495892) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 8781415873493153955862) (lf 5839167571) (lf 5839167571)) (lf 7584210991)) (node (node (lf 253969) (lf 125353386082376) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1080992560946430024) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 882806693175001126) (lf 53332287348821) (lf 53332287348821)) (lf 1693419988264583256)) (node (node (lf 1745045) (lf 1053928081825792028) (lf 1745045) (lf 1745045)) (node (lf 4228309023) (lf 7231754255613330292744) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 7305793463174249873470) (lf 6376054863) (lf 6376054863)) (lf 3162391)) (node (node (lf 121506572230797) (lf 1035922479140896812) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 8781325796003048243212) (lf 127008023109831) (lf 127008023109831)) (lf 128108608643271) (lf 3359063))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 1409392645) (lf 1409392645)) (node (lf 162730472685576) (lf 1026943873228505184) (lf 162730472685576) (lf 162730472685576)) (node (lf 8043744303020015894674) (lf 1044942875756363798) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1080995317645164718)) (node (node (lf 1433759) (lf 1035945571099918422) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 9150611997831264501844) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711885015) (lf 7305703380186586021930) (lf 16711885015) (lf 16711885015)) (lf 1711431637323710524)) (node (node (lf 14563860629) (lf 9150638988642703196188) (lf 14563860629) (lf 14563860629)) (node (lf 141300197630113) (lf 7969687068957837836296) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690018337) (lf 1044953874094030918) (lf 53332690018337) (lf 53332690018337)) (lf 3244321)) (node (node (lf 4228112407) (lf 9150638997438796218412) (lf 4228112407) (lf 4228112407)) (node (lf 12101460469257547055112) (lf 8781415867995595816972) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 136904835916005) (lf 3342687))) (node (node (node (lf 319495) (lf 954863185621057590) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 981901273039798344) (lf 26941055131661) (lf 26941055131661)) (node (lf 990909030104334484) (lf 8781532969282489057306) (lf 990909030104334484) (lf 990909030104334484)) (lf 974947)) (node (node (lf 11879456909) (lf 1080990361923141643) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 9150666042126304673878) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 7969876242132420296752) (lf 122610245066955) (lf 122610245066955)) (lf 17248821441)) (node (node (lf 972865490509791368) (lf 125351037042728) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 15235342531) (lf 882806691161735176) (lf 15235342531) (lf 15235342531)) (lf 1859683) (lf 3522861)) (node (node (lf 1297089471455674384) (lf 1116992771199664182) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 892997) (lf 8781541968785162420236) (lf 892997) (lf 892997)) (lf 131407546245347) (lf 3441003))) (node (node (node (lf 352267) (lf 126456722931723) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 1035947767908483144) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 127555698163744) (lf 135804250415303) (lf 135804250415303)) (lf 8121147479)) (node (node (lf 1220629) (lf 8412535038512355262492) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 9150639028225121796196) (lf 16711622839) (lf 16711622839)) (node (lf 761941) (lf 972885284000301124) (lf 761941) (lf 761941)) (lf 3227913)) (node (node (lf 18143888236565) (lf 819749695013699628) (lf 18143888236565) (lf 18143888236565)) (node (lf 125358554259650) (lf 7453376393276635529224) (lf 125358554259650) (lf 125358554259650)) (lf 15772442787) (lf 3342663)) (node (node (lf 1335331) (lf 8855491097756464660534) (lf 1335331) (lf 1335331)) (node (lf 13893198023) (lf 882806691967041556) (lf 13893198023) (lf 13893198023)) (lf 925805) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 1008923977160851542) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107619411) (lf 7969786155846221561878) (lf 6107619411) (lf 6107619411)) (lf 110620845065368920025317422)) (node (node (lf 81605370723245044590002182) (lf 128651921014856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 8265105231896812109908) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 999900283486847014) (lf 66526963769431) (lf 66526963769431)) (lf 141303956300009)) (node (node (lf 10256632915856606773254) (lf 8265096193911231774748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575583) (lf 5682263782215928414216) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162959) (lf 7969885260326791331908) (lf 123710025162959) (lf 123710025162959)) (lf 3293463)) (node (node (lf 990879889489084564) (lf 7896161321232462676012) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035945575865442438) (lf 6493974566855176880140) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 131407277777063) (lf 3178841))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1117015865776078944) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 8781541974282720559126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1657386792662171696)) (node (node (lf 1187857) (lf 1008926172627337306) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 9150639019429028773972) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950553) (lf 8781541985277836836906) (lf 16711950553) (lf 16711950553)) (lf 17181802716)) (node (node (lf 14563860617) (lf 12885491752) (lf 14563860617) (lf 14563860617)) (node (lf 1153027620231053472) (lf 828753600028393480) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025212121) (lf 8191327257303536304202) (lf 123710025212121) (lf 123710025212121)) (lf 3211559)) (node (node (lf 10805829783) (lf 963875885588070454) (lf 10805829783) (lf 10805829783)) (node (lf 58829174300739) (lf 8781442889593360089100) (lf 58829174300739) (lf 58829174300739)) (lf 1117024664621465828) (lf 3375461))) (node (node (node (lf 1368199) (lf 1080963975187660854) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292748) (lf 1053958868151468104) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 1044926383752790048) (lf 52232775720983) (lf 52232775720983)) (lf 679987)) (node (node (lf 792721505079361672) (lf 1117024658312331376) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091751) (lf 8855446081551400173658) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867210) (lf 7969885249331675054128) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195139)) (node (node (lf 972878685320413320) (lf 1008922871206674472) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1613893) (lf 999900281473581064) (lf 1613893) (lf 1613893)) (lf 6913024067) (lf 3359031)) (node (node (lf 12953329823) (lf 8412670160794827784246) (lf 12953329823) (lf 12953329823)) (node (lf 7315431437) (lf 8781623033578455236620) (lf 7315431437) (lf 7315431437)) (lf 129207851638955) (lf 3162479))) (node (node (node (lf 1400971) (lf 136352327729163) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 1026943867054456904) (lf 7449485359) (lf 7449485359)) (node (lf 118211661586583) (lf 8191237162221244547104) (lf 118211661586583) (lf 118211661586583)) (lf 974903)) (node (node (lf 1243039678052057092) (lf 981890282352754716) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1581241) (lf 9150666050922397696102) (lf 1581241) (lf 1581241)) (node (lf 14832853205) (lf 909835988728627270) (lf 14832853205) (lf 14832853205)) (lf 3178765)) (node (node (lf 33537051025421) (lf 981890283426496556) (lf 33537051025421) (lf 33537051025421)) (node (lf 125358554259588) (lf 1044946173351772168) (lf 125358554259588) (lf 125358554259588)) (lf 1603345246266892356) (lf 3440973)) (node (node (lf 1400995) (lf 117660629778504) (lf 1400995) (lf 1400995)) (node (lf 16040714439) (lf 7969885233938512265236) (lf 16040714439) (lf 16040714439)) (lf 892973) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p26347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8439c46df900e1b7a3b6c8070ed91ade40a86b69017204c35b480990161ada3f9c8090d6d1dae40886b68dc3203c35b46618fe619821a4c76b0691004e37080128dbf1b7c00946db8db6004a716c05f1c5937ae3448dea9b6b01fc6da43c981020f2204ac07b0129024603d80908457017c11543cb81020f2a1e7c081079d08be02f822e845b017c116423180be08c2128c07f04a10e6e030839a825f0174097408f80f6023a046c07b0119024e03d80929aa301f46a8417380fa05ca1cec06107390e7e030839e873301841cc4dbf8d0e36fa6c4c3531b1101be020806e9ceb1cdc0e94e158aea00b2389c03301921c4c70a47558fda1d52739c0c91c2939c634486a69c7306cc02b82d51c7139be2c3837a874301841d04e6d8a5a14bc735c42d09c939a630282768ecb1ed43b24e678d760cea732c133059d1c8e40287229cc7038408f4e61837e02f272fc1fd04291c2e14c8638813f1c2c04f4e5d8ede1bca373c05300f21b9c72747638cd61d8a72dc07f051a02f272cc2bd0179395e0298e569c17027c70581209caf019c003838a87a302041e847d58faa203472ac81b0d850f3604083f907991d0616a87409ca702a41644e4f87ca014c1a38e4e9ca3014c727c3ab07191c3e387809e9c9b014c0904d758a7235d2725c6f70f111c16382809e9c93046c22b47ef901a1fbc330475b8dee1d6a723c0c7046609ec3a04e0f85ea0bba6ffc53908251d060298e0f0f6a1d04111800d000a37fa707c0530df61c7c7074e03813e380c0eb4e4584a60b02383c013013e1c1c36f474f8f6a1d3a721c2930c7139063228d768eef1d9c3bb4d75813e104c6ba87049c7f0a4c32547138e2603ea71ec0d705811ca60fe87289c77014c060808700ce1bdc3814e3981ce047a71bc4e9083e14342644ded80be37b211ec077047938d671282350e8a1ffa712c66b1c4938ce17a82ce9c63035c13882c08eeb01ec06b82710ee938be0f985549c5b0a3c1154e2b8d3238a635b87f9101a202a3a2c7ed0e89051619d8145067d389e17f82ce8ddb1bb43ca4ded851e37b2712c6730d31388e40d87a7901a1e9a3fdc7fd0ff51c36386809e9c4303dc167478f901a1e3a70fc10f059d387633e85110d8d37c606a8df0902f206440b8de68e271c4c40386f49c371004296473d81a61cf23a4c8050e91386639b86f78fea1bda70ac0570466385270bc0810799385601980648e03201c38047598eb20aba709c6c71ad31adc6b488168de31efc37888170d8d38266ab87be8eeb011c046474b900e1d2a39ec07b007a0232374c03d007e068a373c777013e1ba438746dd8e7a1d0436e86e70de61dd470447098e12027a704ce0900d1384604f838d0e121dc63fa87709c1f0194001811e9c1b01046bc46e58dca027a38dc7f50e35382e38d87f50e111b96372870a8ebb1b9c3ae4e09800e0e326f8c07b033237c238bc8050e2d37ce032809f1be61bca394c29b00be0b7c115471d8fc21ca2372c6e50e3a047a703c8050e791c9640387248edf20143b74707900e1c1a702c73303a9380e6f987329c0302941604dff823e01946fec717100a1bca6fdc0fb0e6a37e640387129bef206c6fac80d0fa91b8e371871501f50ab61568759813e1d646f9c8050e0937c6022808c9bdf017c14d8ded83fa08aa3f5c05f053607f411646eb8dd61faa6adc50b0aa1356633986c51ab21a5a3b1c6731ab51bbe37787629bd712bc3554205840a19a2376c6ed100137a609582f09bcf19cc3634de583c60692340c681070e119a6f1c68b05ee1aaa17dc68b0da20bec3554dbf8d9a36fa6f0cd8b0059377e29e866f082e1eec3c8843e9bbb07fc02382149bb719fc3634dd9821e37523afc8190ebd375e07b8dd586060b3a6e9c425096237462838dcf8222114a6e6c2ff1b97045c1674dc98d1212dc6e3c6d11b8b0c0435547f18fe219823c8c7fd0f21370e3c687a590321e926e0c7a510321fda6dfc5b90d4d36f606e82c09b7707b42aa4db98f1a1e5e40c87969b6f0afc15b80bc9b6b0a541284db38cde126420b843c9b63006401483789b5f01341bf4dad83fe0c3a6d5c30b061e36a603f81ff052e09426b7c3531add369e04083f706a60f426d2c6cf0d5d368e36786d30b8d368605280a90a59367e1d48b7c9b3b01841cd868d0731366e3b98d998fc21c726cbc39b1b2b165c2d086689b2702bc05a802c9b2317d46c7c66d0afe363635b87c30ffa203a6c5c2010cd1122e346848b00c20fdc1cd4d8980c20fdc1cc4d878c9619541498d85880202f26c1c6d10d5d360634386ac86a30d3c1a886688f5f20143d74d7f814602c40fa4d7d816e07d26bdc5c70b821a1c334406f80b6036c0374d7980b601ba6bbc0dd06660b226bac8050f0d35ce0818207005935c614986369adf02041fb83c889231244332848a8a5701841a5839a8a4f14ac05c85269adb10bc2188d6b8426082c0164d69903220226b3c66b0d3215f46b2c7f90f8320343e04d6384ba358635b87550fda20426afc665038a071c1774d5d89da0ef42664d5b8d321b146acc7f71aaf206440b4d558d9e0bf46a9c4bf0d55354607981728d3719ac33c869a9a9f0c444c44d4d885210ac0164d4b89d2143420f84c69a93352424f84a1140535264ff84a9143d351e6a389cd0952279a6a3c49f0942274234bc66b0d2d) (q (ReplayFast.packedGroup 6 0x113c77588d90bd617dc46b8daf8d9a1afa3bfcef3009a0d7c07b889d00f201cc4568daf06f23bc427b834d06fe1dfc1f084071e2a231a3bfc07500f21dfc3bd87910f4a36cc2228ed11172128c4608ebb118d0dfe03c80730bd63c6478783e086ef0ddc00e837e9eb73bac46c86bf1eb31b4443b4ef3913a3bcc7a64f5780923d2e1a683789de722747a588ad1de23bac46c86cf1de61afa7aac79510153bce44e8f4b115a3bc403c80751de63b4446084f71dd6236436780730bd60da41f0877f0f2236cc45c851b0a953d4636786be9de73bac46c86cf1e9622b4778866f1ea2230427b87ab0fa61eb477588d90d9e01e403b8ef311ae3c5c35f88d30bd618144058f3510a13bce77588d90d9e3bca7a8c7ab0fa63bc47a8836d1e72233a7a8c4eb0f521e447758f5111b13bc677588d90d76139c20388c71de21ea43c883691ea13d4e18186aa9ea336cc45c88771e9f1a246e24f4b9e96140c7a64f4b88a63d2c7a6c407118d3d2e3328eeb1e9623627a4ceeb1e9223627a5c6cf0d563d2618288769e8f13fc21384529dd73bac7a2c7f91c493cfe2f78ee09dd73cfc77588c70da61e9c7788df51de53d0e0b7830e9e831e3c3e0857b0cb610f279fc8d71e7b102444e4f3b80ea01e420a8427084a230445c84cf8a2a133a78bc5ed1e2d3ce678c86be9e6f109c22b4f1980f201dc2f586070c063c6446b4f35862221dc41e816f059e067c195830a9e6705bc0d14f3182561a442494f2f8d220bba22ac42508a93cb63338589009e0d3c1bc4f2b884a114a794c4f711593c9e08d8f2589f620f2791c69102560bba790c20f119d3c7e3fd8e249e3b092c1874f1b9e1610fa78cc8d31e2f184c2e84f158bee235c36986be9e2715a42f04f1182de0c2a787c7cb0ef53c36088883c8997143c26547bb9db21eea785c7951e13200434b4f078f523c163c8843e9e070c4c1854f018ff21a5a77fc5011dfb05bc2704efb8daa1afa77cc56d0ad600b277bc42709bd396615a8e589da313ac7684ef583d6077405e4ef38d7e3b5e2f58ed69de301d403c84e709fa140c4608ed111593bbe12585e29ddb139c35f4eeb880e2272714ce290d2d3ba618888511dcf092c1844ee583fe0942771c8d3119e3b8603c80771da93b7e3fd87d69dbb38dc76c87a89db7074419e4ed98ff61a5a76bc07900ee181c30088cf11a63b562ad85d29da71b5c35f4ed188321332767c07b01aa02f272ec34b07311c060e98701010d0e361c68e5d00d12ee613f828b17711bfe01b805501863b3c3fa87170dfd3b3e0c080868ecb15bc2f043198eca0c62766c50503493b2e01a83a7071a3b2672e80669d8f3b1c66f83b319a93b1e1d383ad19ad3b16291842d09bd154e26c8d508a9b154c35d854c9d87021c38081d49d83360c6d281f49d7f010c6bc4ebd836e0b5408f4ebb885a13f428d84de9d730d2c2418e7a9cff180c73f4eb7839e14ba70ac5771c293ad61f483e71a5d3ace03d81a29d63141c35f4eaf86ae0d543344d97808a365a756c35106f10cde19b86be9d570cbc35f47d98fb21ea42634335866a1afa754c29101ba0cb41604ea78a1a0752748c0d71d213a9616286d506793a8e1f487049d4301740e580bc9d3f1bf43c584128c93192435f4e9d8e2e381274dc5690b113a6614982c09cc301747304e91808e3a4274bc015011d3a56022808e8dc70b44193416382c61b8c3934e93863e02f2748c271012136160e78d849d1f18dc31a8e8d8ade179a745c34507153a2631180bc9d0f03a409747018e021cd2742c35106f93a0e2008dfe8cc30ba43344349869219826c2c29f1b093a061fe8483073d39fe2b485e69cfb18042f34e7b87fa0e6273cc5810cd139de07381629cc70d2c1bc4e5180560dea726cd8b042935ce0fc82791ae5391e09087170e2138ee3828e049bff0a7c31b4dfb9bf607521d0c34b074135ce6b98e729b3f0ffc2954d97833203540474d738de61d241214d4f868a0e3240ccd8d0af5205606a80909027161c1be481186960df213ac04704ea0242407c29f064d203636686ae901301846cb46e787da1b9a36ec0590db9122e245848c900f044c6b9480587d237fa158c27d05611ff60398e3a8feb06ac73147f1835639323f6c1ab1c8d1f8e1f38e508fc30ed46cf406980a601a2032c05300c9019e029806680d7014c035416380ea058a111c057044508fe03b823e82cb01d40b2438d80b20e32043c073010d0e2e02c838a872301641c8438f80b20e3a0b3c07502cd089e02b8226844b015c112412180aa0482091c0550245047e02a811e888319bc22044458cde1112221c66f088510fe337843e848701dc12146998cd61a6234ec66b0d3910f6337843c848301dc12047df9a9e24222bfc66d0afd15ee336857a8afb19b42be47d98ffa1fc23e7c7fd0f9d1e6e3fe879a8ec31ff43b047c38ffa1f0a3dec80d10111df6406877c8ea720343a940138fea004a38ac7f50e291c1640287048db7201436d4769900a1f7a3abc7690ead1d1e3b487468e631da439847ad8f7a1eb23cec7bd0f391e563de87948f071ef43c147798f7a1de2397c7bd0e5d0d263f683488fa71fb43ec47d18fda1f423c0c7ed0f011f163f687c48f9720643e947b790321f2a3b3c7670f6d1e8e3b387a28f171d9c3c547b58f6a1f8a3d9c7e10f651e863f087a08e73) (ReplayFast.packedGroup 6 0xe941c54ff99b260e6a637c3ff0735317e637823318bd3fde05480a70c713fd61a683c89fe709fc06287089fe30cac184435b86b619a2329c0a301420d34026802c844f0a04113464f8c9e1ae43294fef81a635e27f6c6691fd70fec2ec835b07953fa63e987aa9fcf1fe43e0857a9fcb10947f1c6910cd13f6e2fd8fda9fc310a41bd4fdf86da3d227eec5050aa13f6e1b5857a9fb3070478c4fd78bda143c7eb865b0cb21f563ea85cc9faf143c2f688c71fa11e6e278879a9fab1e0c3e34fd38b12013c7a54fcf8bea3f3a7e8c4e90a1e131a7e7c6131e92156c3df87cb0b993f36308855d0b993f2e25d8f469f93012404a4e8d810201fc7464fc786760a8431f4fc58c3216423f4c7c30fd13f0e10f8ca09f831a1c7dfc6d10d513ef612c8bca9f7732ec5e5825719993e9e05780ad010201fc33186871f4d3ee607b843e9f6f020403e850109c53ed61ea83d3171d3ece34386a89f6312cc7c44faf83e60d027d6c1f306793eae3ca843c9f53181c35f4fa78bce17a430086369f4b183c3624fa38c4219327d0c7bd1f3f1fe434e4e8f80f601fc15d8e8e9f3b01ec03e85070236068a7cdc0f703453e6628184ad1e553e5e05780ab010201f4735852f09c538ae3358e2a9f2b156c2be4f93877a131a7c8c419087d3e3e040807d09fe3e3a2e9c3bd0ba53e3e21384e48b2b16543344e8f8c1209da6b4c277015a028416448039d1e1792377cd690d890b6e33c82db0d2e1bbc4014f8d80de0d027c5c50f099139ae040807d1cd51bb6376843e9f131a243554f87815a02841624f059e0a1b827aacf5508793e163358e289f070a54101822c9f0303747bf81fd1c5a1a3c14782c1065a0b3c09882ee9eff0a3c7bb4f7d809202424b0c96106d625427bdc6570cb6119a286cd4b093e14343d387b90a793de603b82790e193dde0fe822c9eeb0d3c21283789ee7150c2974f7181ba0ccc1604f6f80f20fbc3824f6d9eda14d429d8c7e9edb349c29c8c7c84d3035c13480909ed719ec3624f69838202f27b3c0dd038602f27b2c3b119ed3d8e1ff839e9ec318042f04f5f8bea212240bc8170fed3d762ad8d669eb715fc7accd650d313d36217848106ae19a277ec42d1df9373e28284ad084a373a7a4c55b0af53cf60278e849e773c6405e807d061d3ce61b78369112d3cd631f86eb0ffd3ca63c887d69d933b241c54f279c461322792c3c90bd11e8e25587a30df939de0d88e769e430a441934f1980fe0a5c05e4f15853608aa705c0551c153c3e12b8f0d83f208f2775c04f00593ba62b88ee38d1e19a2770c0a9014e18d276dc1c501de04ba6d2c47111b30ff41cf437f87ee0dfa46bc5cf11a70c4c467c23b0611231e3d688210f561f4c30985cd0cae1b0a165c4ad06f10b0e16580a70585230618d83089173185431f48ad8d6a20f4288878d113b355c3614877897e369242ec6b50a221e6c42e83131db5217635a84971bbd21463e288498ab215f241ec417092e10fa417c5910fbb1edc3df479b882e125c70e843f0f222072398c30306791cbe36886be84c3140c35f41898a0611420c3c68b0b761b34354407180e601d477588d9109220f441781890fba1f4c398881f04c20c4443b88510da20c0416780f7030e074419e834106260c6c13982bb10ba01c446b867f11a61cae30986c484c3062413087da83130624424883d0d660c4477088511e321814771418983120986397872a831320bc4678ee9115a19bc0c48ee11015062677488ad10420624130472b905e212441e8eeb11b201d40398dd70315062677588d9118e1acc4178849107a3bac46c807500e61cac0c4887703a21b4418084b7067a22e41898e1c8e5720bc77588d90e561e443cd84b7113a22e42888417118236ca774ceeb11b212f41304ee1909220f4188807110a2234c7708f20905f21247924071909220f477588d9105e01c4188887710a20c04774824b059e0c7c187804b040e03ac01681730aea0f1c2f348cf909220f42f58f19119e19b477084fb11a6202c302831110a13bc62828f509093212413048c1892a19f423383a31139212642488c11dd6236477888c7897e231a778c4951dd6236403a807909d2143c26587a90f221e6c25e84b7115a227445c84191b6619f476bc3a308cd212608788489b770a5c19348499dd623646dd8849118e13c445684bd1e8d21266dd8eeb11b221247944dbb8a023bac46c8f3d11ae1b3435f85eb0c12181c76b8851119e1f4c79a866d0ed5212625c8f468eff180435f477b8d1219a2130ceeb11b23d64130437f86a60e6a130c89d1e9a2274778837f10a20984188883d1b7621da3a8c60b0d7d0dfe44e8ef10d7e182420488d684c32274778837f1dd6236413088cf0cda17f43a888ad09ee0db47a48f550efd1d462288f3b0f561d543bd4261913a3bc477588d900e601dc78686a70b76235c42485f9055209843a887cb1e713c3644e8ef106fe19942ff86bf08a23c6445687d31de719bc27b876a9de3140c77888ac8f0b1f0c3eb477f9b661aac34488b88ef717f4039807704c50dfe779877f1e4e0dfa227c6070ca90dfe779877f1e1e113c1af807900e60f843bd87850f961cc41bf8373119e3b844698f0d10a218147ad4f0d81ee01d40398f0c86ff0d7c779877f089e01341bd837f1eb53c3678a83111e193c560c58f0c9e1f))) (q (q (ReplayFast.packedGroup 6 0x18432480a3002a0d8a1c4cb2716cd07ee324805b00c2087459d80a3002a1544285883d16d607ec1b1c1750302023c58c41fb8c9200ec02d8061019e017459781ab043a14cc070805f16862c0c02881d50e6e1c5438d80fd0fea105c1b182d305ae119c3cc879d0fde20040fd869d1062004a10ec05b00c22d6402e8b2f1ffa2de40a88b3b004200543bc8539043a1a9435184bd05fa3dec1be90010711087602d80610c922d6402e8b2f1ffa2de40a88b3b0ef214e41f48465019e06ac070805f1686232c1db835f1ef6087420488c8843b20b4028836b118616d446288b7108e0b4410e86e48ef3018402d845b016a02c42978b7a876f1a5c3bc83b69ffb117c24e84a10432232a7c8c06100b62ce659c83a316753dee030805b1d972df4724c3a316e535de1d18b1696570e8c5a848bb8c8e35da324cb2b0c92018402d88bb16422d626f9c06100be1a342d74b2580ba016c1d18b2c9177192445d814d1649377e5a18b4187462d02599c2d50fd92cae1d883ab0c9222ec0308cf3029a2fea591c5670b11192645d8b231b720eac02d8021002a0de42268b2a8b6316c419ac3350c922cca600c15103492c8e5918061180236e601080151cdd2c8e591814d11752fe630a858e964722ec030805b107a113459183ab17f1112e010801508960de2623cc4716b20ecc6794c47875a0e945ab4bff8cee1a5a45dcc47059a22ea593c0b301621b5c19348bb80c222ec1d583b517fd22ee030805b11762c9a623c061188e0eac1da8d009a6b0eac1d48d349aff348c1d98d369a770e9c1d68d289a6b016c5c14d1f902e3892623c06100b62d641d48b5c9733182435f4b338166028c1644b3189d63e42594c3ab18f52c861d18b56913b1a5c44e87f6963f2de4588c3b11a3d2c3e1da8d36961b08cc42348d59e8e14c2466c4bb06f122ee1d48b28916b1dcc3b88d990e12002409048af8ab617bc2be48ab8cce198c24747798ef220022d8c0b30146191c2e3860b058916b62d886630b5922a60188df29027008400a88129143137c0b94897912e311c0bd8ba2912f06040bb8b98904b2094382485f8ce61b0a428c4db0a59213e01080150c0e0dea425c32716d121162838e48907b008400a83788eb713fc35f436786ce2c845868179163d0d9e1b38b1102f62cca1b3c18102ee2c3a110c60107950866422821906ce1a94110886f097a02cc051806100be016c01080150eb62d6464c8b8106fa16ec42582c91ff91d6e02d8021002a0eac1d1881316ad0e365c08b588023016c5b04005802200141c646818a5e217a220c05d00b62cc21c4c8c5116e400a1b3c22110be211405a80b1096e14ba110c86104330c0442284bd0da2086435490191a21086610c80f7108a0d9c4488881096e222422083890441110602f805d05d60c4c3cd4389908a12dc05a80b100be1d6c6bf4367844216ec2db821901ee211425b83670712229c20888ae8713211424a8389082211021b3c3b11a69088610c80f704421a041b385b9080e22823dcc5fd0afd0d9e42284b7043203dc1108681092a1ee444b88cd116a0d9c45447b9843221140a384b701ee1b441108681092a1ee444088a11112226c27886db082e10fc42787930bfa21423dcc21901ee088420386808db70aec1a04681908a125444888a71186232425b836d0b72110645988c5082e1a046dc84408443008400a884504320df407b849500b6088444888a7118612dc1b685f51166105c22087930f1a1f143cb857b1ef60eac5ab42218da203dc2088881112e12dc33784f10bea222441e879110ba1b8210cc219108a1254010801504422c941be85b70b7612dc36d8411071222ba36dc061116623141c38bf88713232446a88bb06cf13c420b86811b7220f2110c219108a125402e805b1122220425b815509e222240e88dde843334ec019805b00ba05540f281d1108a032c24a806100a2008400a8ecb044216e42db837d170220ac448888100ce20d442188a1112e13c437a80f90bea14f445587b910aa3d0410c83670dbd08864228d3b00663b2c02e84b70196018402890051a0630a41d580e11056019c444889b0de60e2436d822111562152802c0b5016214ba765c845096e02d4058805f1aff14bc64f4d3b908a02d4058805b096e405269ac06100b60e8c5ac4b2580c22c941d583b117f52c96030805b164e0e8c5924b8187560ec4679475b8eb6212c423485f80c2016c69d83ab170d2166030805b17020eac69a4845a02e2112425c5bb108610444254857882e10f2422c8450606342a422c06100ba215c42390170922211424e884290af35fc18086d10d561a1c7c488ab1b9a217c42c901b092e215a6bfc05d00b60c0c0ae815b021e35fa455c68b05ee401242fc05f202e327a3adc5b70b761d6c80d841110be087c46a4345868a3b2a3adc5b7200d0abe3ad82ae90af22ac10f8856a037216c10f88c4a03302d405886890a5d22de42d88c5043e211a42cc8b710b2087c4225017816a02c4030805d0a5e14b4344842d091d40562978b5ea02708cc6655011828e3752807c50102de067a806c50706f1402e13382c0a013083c160500790aa087c44d500580be0174178500380c2017c1c38caca003018402f8fff8ace16ba7fec06100b62d641198cc49caf006c11546dd8df21dcc1d58e56844b1b741124ffb868a) (ReplayFast.packedGroup 6 0x1cdc399871b0e0a0e0c09040ff803e03940088151001a192402d8f910356063c07f825304e235dc01b818101861c020c7c00d00b6007c324801101ca3dec322818f07e605540a88f910356038400a819b019e06dc03b8073169609a458b41b7851202cc058805b00a21b9416882d516ca0ca4193419b874600320c7c3a316e9055602f805b168103fe05980a3058903f63c7843c81cb00341d5800d0752192407b805d00b6055c008800d0c92016c69a83a307ce2dbc0c780ff043a03f40cd80e501c2016c028811f0dca1c6403980011bf2055458e419b80b602cc0688b5511760cd2072c05b001a0e8c5b780ff043a192407b80b5016206e4072885881fb016c00680110c9203841f380fd00be2d1405980b105a20b5442540ff8162016c324801101c200341f380ff16d203f405986e30022101c17a885a831f017c02d8b45016609ec1448b551c822e1207fc05b0162028c07e81f501fe017c5a28051050e0b540db840b0dc903fe0398075163a063c59b40fd80be016c5a2805106660cac5aa8b6904f6034416a81b70dca0be441340e5907a3d1c79585308023016c00f800d07462d5c6dc801080cb0c4c68f401f87560032009c3310d7d0036030801f00262e0403080131a0a192402e806100263094070801f0066003438880fc801b004c00f864900ba018461280e1001a039406580ff0a86340c0dc83e9033615242a381fb198a0cb403286be83f7018402f8c9900a208cc13d8824833701740308c2500be326402882eb19da0a1c16a88270dc903fe0098061001a0174612805f1932101c07f819b06260b54175885a833701846628ced065a21ba07fc01f00c2004c203805f161a3262072c64900ba004c02d80f702b5004e072801301fe007a0aac0a300420054047837902ea055207fc0611b722c3a07ec813087203fa072c1510019004e006801f00c2054400940978762348a032c0b30146008400a884f058e182c1bd4013876a2c42006c01f0c9201840068c7300ca31ac009827101460054048401380c200cc5d180c10026025c381808704a602cc051819a812f004c030805d18160384019871501fa10e46448813076231ea009c0611746017460580e100be31740198897002631e40db828705aa3af418c871e802702cc051806106520c1c6318e4500be018462e81f9050201cc0288021002a08f43a6801306c232247378c7a80cb1924030805d001a302c070805f18ba007c739827b0de61d2438b8ebd18f2019404b8ba3112e0c1c7878c62812f192400f800d03f60196030805d1816038402f871318b90036324801f0066018402f805d012e019416b8099035606b46128c11183a0ec41da84071ce608cc6188c3b187a1bcc37a86a51c0e37e441e843901fa0034072822305b612ec46542d7803e1924063803300c2017c02e83b1080e075439b86f70e2a0d247398c11194a0b5c656434980c2017466a8ce3183a0b5e40980e102ab10e407e40658876101c00f83b50762019404b8649018e00cc0aa80e1035637ea0aac06100ba008400a8c31187630f4352900d0b61019604b864901ee017402d815502ae1254411801f0c92031c01980510762119429984bb096a12fc3518837107220fc0d783e9082e19dc0ea86970e6e1ccc3fb86f70e361c143cb806508d61fd410d806100be3294656844b0d4a16c20cdc2ff0581025e324818102ea0184051805d002a025c0478b90812f05d4324818100c2028c02f8015012e023c5d64097835619240708175003e0ec436f83b50302031c019806100a2066c5838bc317a22f545e986a5089616c45dd87791ce608cc3f687410de61bd416b82d3179e1c5c18387f1176601dc6b980970e0a10841df856306911de6030827b050e0a046688307196d1b7e0ba80610146005404788968d47125425d84b5097e20dc41c883f082e19dc233879d1e111196203883a8877192407b83b780ba016c0aa436385120a0465f41fb82ea066e0518e96803f016c030805d165e19245ac81fb003e2cec0d580e102421c6c39b80cf080e07540ba81811632016c03080a3002a0234129836303362d321b1c05b00c2017459781ab01c2048438c874b00be2d0c1408f0c8337028c00a826b0119025e03b81f90dbd007e030805b003e05445bc401f80b601840108015003e10e421d837916d5007e02d806100ba125407b80b1003e0d8c04b8b1903362cd40b9818f02ad066e02d806101ee0d8c04b8b1901460054047805b00c2017459780e10362048438c8df90e4a025c58c849501ee02d40ba80fd02ca00ec5b58ff516ee13145bd8157014609d405a80b103361afc2a2852c812f016c030805d165e038404b8b350362391c1db4097806e016c030805d165e038402f8b43016602c400f817302ea03f438887150e2e1c0c75e812116ce025c0d58307010e2cec5a6825304ae3dc45a94363892a018402e8f47114a1244285851b0432229c25488b083f7192402d806100ba2cbc22d81fb16f2117c1d78b7b06c62daa1dbc03702f603f21b1c0f7016a02c446a883c843b008400a850306f107ee24a805b00c208745ac80a30042005425d84bf02a20d8c0fd850506f2023c5b5838987b22c621b1c64900b601845ac821d02a22cec067805d165e06ac29980e100be2d0c028836303aa1cdc38d87f51d7a0b441c4436380b6)) (q (ReplayFast.packedGroup 6 0x3acc0d2819f1efa05ac051802c9d6701f4759503783c606940698156a06b19e433b89bea06702ec05482c4a0630a34128502f869a0f2a816c3bd104926d62f889b494f710342038a7aa05710342038a96a053101c50048d78aba186446b8f6aa00f401c2f985ed1371409e2db86aca04b0ef47bd50238a2a217a810cf351c49407e2d785ab203b0ffc1cc501b839e0c2a80cc511093e0e0a80bc5150d8527b627689ec9823107c60850158c26173432b86c49f37020c7cd500d87e20d12803cb010bf226da802c4f109d22aaa4dac5f70bfe26d2046c0450119400e34785730cd13fbe33386651fdd3d3e7a780eb061d4006187830b052e09427fec4f309da28aa7f9c8ff09d224027f7c2290b653f9e6b286969fbf181c2b385b50b113f5e34686689e3f17bc78f4fd586460c2249ac4fb09e624d2498c4f312613f3627984fb120124c627d89308f9f1f5c3e785909f6313fc213804f0096115a7d5c50f0f5220742658de79bce05847814f9f8c32381c6fb8f6a9c53181c714489d8c12227216dc2db0c9d3e4619383089eb317bc7ac8f489ef7381c6fb8f709ef317f43de4f7386da208c3e3cfab0f8d33462828cd09d2f3a5c3614f718c3219ec3614f6586de3d027aac4a513e53d3e1878c7902e53c7e2f989829e2708ec5c24f0f8f6e1fda786c5590cea359a462c55d0c32231271fce3f0ca9390e72186548f3b1e743ca867d161f105c2888b0e9e131a3c1784e71896e39c277ec4dd0cd13b5e3378f549dab16e43544ec391a61b1275ec3e11faa15ea74bc60f0c9539ce33a86989c8f183c3284e45808e02521adc35906b539063b587d31c0d38a636685bb0c95381e2ae86190b9937ee18d830a9bf335841314dc3810a202c6e0c78307c1247e27b84fb09e6247a6dcc047011d36d627d89249b1b13ec47d4d7f9aca1a726bbcf411f3d35ce1fd86509a7710d40b884e082ab17ec0aa4d3586de215a676c68d0b51338e1a983f7079533460b9830e98f30c941844c638ab617bc62ecd8d0af930ee34385b29823145426347bb81720c9a29ec7bb0a79302e3398ed897f31f5c3e18f48979f00344514861801a21825d9c00d113d20e633b8838975b05840d04b858bde3b525bcc6790d3107660ec80bc96eb1a3424447ef8aba19d43f78b3a96d3110c5aac7950f8d2d3678f881c969712942538a82968b12942538a8496870bbc0e2c1c501de05ca5a0c3fb0c692cee3fc8698966f05841854b278b6e159c5934b238b6e2c8a59ac67b0c2a1b0a595c32505dd2c9e34385a8964b293c30a8a489633184c30c8a929623077c3984aed8c2618645764a55893e12a452a48c988323f4433988c8961f3b5c21e4b0d805a2c1e2188668960710647688dc308792b2e28a8aca95eb3d945ae48d58bde28da466c6d30aa123266e08698918f1a8c0ae4817902e1a5a462c3870b1d17562ae86190ba9230e309838291770db46d948b788ca2a5a459c6131ab122b6251849714d9229e3e9881f0d89229630a8f6a913b0aec1b0488385f20baa437c55b109d1e163c2857c90b717b457c48598ce638aa428c4a3094a2a62427c6731acd212e14c864e906b003441a4847801a220241fc49d154520f625184a5092e29c241dcb010bea2bda41cc49f1c5120de0278e6e9063030c7614439819610e219ac3fb066920be33d8bf88dbb032c36e482d80e63fca414c67d11591b9e06586e68667037419946498bde1922235c67708d5209e69d8d7e904b184c7eb48238bde3f7a409c5ed118d20160e18f72899f107c26744cb89d2132a3fec0cf10090ac606682b08feb00c43fe440b89fe102a195c1c906551fb60e480fe8db71b5436d47e98bde3d223f0c5ed1f991e662808efc8ef312dc7a747618c063c4a0dbc599036d1d3e3678fb08e93043c7194743807a3fba2a9c1c90aa500162c680048e830a6405e440b82de102a38fc1fd04551c6625c889906de220a389c7c30af91c462fe884884630a3c11847018bfa08dc42487c10e850cce19981f4845f07f411746e38bea15ea36fc6f300cd1a8e743815e844b0fec14c85dd0c6500160028224844f07e411346819a1234542e58cba8c930dbc7a446318bee17c42fd8af488d7126c20b846a8c5f140c229460b81ba15322d8c6910d1e0e722b1c7a90f5a1f0c410857d0cae1b1a2a4c3ab012d119630a86131521112e18782671b55110622087e1170511061d58b0e88771fa431f4439876a14ec209442183fe0852205c42709c10efe2b9802c870719cc44e43618daa19421a4c59d18dd0cd62ee83ca8663080c6da432b87f22142194c6cd06330c0c35442db8582182416442d78a0a0b1e3698b9884e3072c19342698c5e02ec31842238c2a1b1440e87610f9e0b6432e859083f715647af8615105d06de3318667040a0a3c116418f8bf615ea0aac6750ab23f9c34c40fd81fa229c24f88a481fb129424d88b2802317ec6b3400d801a0eac008800d01fa36e422040fd87562c92072c4eb083210f200ac7f909d6106407e40118022008400a80e5119a03940088155096220f20aac00d002202d40588021002a101c459838708c62314204837b119216d434040ff89b605ca00fc1ab019a382a008c00d003e055402d80ff165609ec072801102a23e4406681ab0c920384028840703ae063c17f8828833708f43a78f78831f) (ReplayFast.packedGroup 6 0x15b400a8dab02c241d23d4ca150f5228b241cc66b107141d651689ad1441419e2b69066a0e71b546db8340909f1a3433483bf8ae20efa3d2d003005915b628687a51476156c2f7884f0ad941be28a84c8a0db19e48384f5d805608522b6c7a51bb215b26f3c41909931fe43fb87a71aae379c2644e1d8f1e20f240bc673102d35fe6bf857c98173874605881c98c705bc3cc85251b7521be2138f128f4b1e94631886f0a1a41b23d2c11b059e0bfc3d28dab02c241bc4d68dd312fa19cc51285fd1eb941be3d28dab02de1d248378a309acb17bc6b249ad893e26b2837cdd320de41c62f78f5ca0df19dc33c89e48f4b046c16782ff20e237645288dd9207a36ac0b0855b0afa1efc3d2906ea0e336ac0b78dd9146941be71b8dd3145141b64e587a9146217bc2528f958ce63592437c50d14323e544378c62a0d30c9c14f829b0b59318e63190679bb200542868a4698c714346ec8a3f0a1a318a827c42f0ae23f5a12ac61304a9318e3a48c62a08710bc774503d8bfa17bc4db4c639bb2318c4e48a51139640f4185830902c208ec2788a351f161eac3e983bd170940f64e583131b56058451a84f10a1e3e2c7118dda98c714346ec8a1c8ddb1bb434e42558bfa19b46318255207a1f9a5fccbf91ee1066e13c819a9f2b17f42f789a29acb1a5c6b28f94a07b1f047ca4add95ba1fa281ccb550c913c9e18986c68f67027c3d985188d8f19f420f85151e4e1b1a80ac3bd18214016013903c9c13184c3618e091f291b267b88df70d913b56366868b05ee3b523c2c04b1cbd09562ad863f04aa1e147b848a7914e3dc62ad85ce9e93296c3cd8a689e2714040b78eff09ca406c4514edd8eae1f22308c55d0d06184476cc21f0b213a5e1fc85289be73b446d9cfe90b992ece2218b551e912b861de836f01ca2c0c3c981610fa63c4c1874add8f4a1efa554c66d18c529ee5aa857e94ef02a42974015802a272e0b78daa935b19dc76e48bd8552250241ec81b1d2d209615489448fcb18fc3f38f710fc915b651f850d85fe387a00ac50d1bb220f42b68825002a2b74555900510a219cc34b87f90f1e410c8158444802b20942b6850d117a2a0c00a8aae917b1ea42038a5e904b15b46ec8a99080e2bc22b6c83d104a272c10990390a1a29dc53989ad117a2aa42f9856d094e1a743fc87f70f1e37d46ab88d714f62b6a561c2a90c7d29ee554904b06d236cc21e8ac3082a3f5a53bc50d080e295c25289910be619cc81c8a7b0daa181c6d5816b0d2e1fe43fb8df51aae235c53b85b51d2e37cc53249cb904a3764570840714f9257e2178668904b376441e8bb30a1a20944d790151342257c1de89cb1db22ac280ad015002b129c1b48014a02b26bc4c98955077a272c76c8a849397184c15490150c7d20964e58824a04b0ef47d549cb89520ef483348258a1a1ea482a850f207240941de88251f5629843fd86d50c0e16d47ef86bf209e36c44e58df3113e1a6a815c0f71c4d2ece41e8dd917662a1c2048af31db31b5430386bf1db236aa5d9cdab17661b5430386bf1db306547134bb3880e40b454d47a98a1e13c433984a51db21ea440e8de71f1520f6286883d142620f4515883d1bb2280c1b48a3f094e005600a869c907b14346ec883d176641545088a1913fa0ef428788251ef640ac25490678d3a1fec7d5502b957616d45604bb38a1a412c6ec8bb31462214481587f90d3a101c54c4bb3a05220f46ec8407176540ae3d38f8b02c236aa5d9c50f077a17c483388c91ef616d454a483d8a1a20f420389fc907b14346ec8dab02c2412c8158607107a2144518841917661e343d28f8a9767084c81c843d06be16245d9856c907b20f48144f719bea34fe6ab88d6907b14346ec8dab02d640ac0b090390c0e412c2878f8b0f5a20847b884070a1e0ef483485671be63f4c41e8527098234fa834c8c9152940ae8159069205137ce2b3868d1be619a4835c42f1ad541a620383bd20cf20944648a9aa04b297c8128a5c95670bdc16740b3a07200b455980b31f213a5e33e85111d2d0c161828d8294df144459a47798da2125c251877914dd419620684071415418e02481a2a0c30bf43564dbb861e36ec185505f8626229280ac7e70fca37d46ab8f1711a6405282ec6130cfe1b0a72ac7bd1ca9416e1fc83caa0b30da46d9504f9bf60c6c82788c0a06307fc818504b89ee412a785cf0b01c9415e1b480e4a0ab17fc2f889a2902b067c40a81a2a0a710646ae5051803600ac1bc504f83fe0644818833ea09b0da4500504b89e613b455450478ace3b8a81fc4f314b13e2e20c8f8a935f17c42ff89ae8adb15b42b5903ea0870da453c425d85520972111c67f0445295650984a913f9228e1fc852e913f228c41e8a55113d2c0e2758b02953f323c29c8d4291472a7c82188a29567411c81f4a9f953e2acc2508a58a087126c2538a66a07301f4011900091472a1c24c8ad0913f2a9c24e8a628a1b3764821904b06ea0dcc283811b059e3acc1059039207e07440068151113e2244451888d09e63cac1de850d1111412e2838427081605bc272902f87f240ba824c55d0c22173a821c50702360b3c22c84571d6610a421582132085411e05982509fe33fc40d250458382067a821cd6b02a2028c04881a4a08301f403f830ca07f00b481ec16b200140ee0548528a073)))) (q (q (ReplayFast.packedGroup 6 0x3de2159c2b9056602f2868c4ed0dc1433e25986a6a19b1f042bf505989ee4162865c04d06f1432625d862e9c87390c3254b4b9696297c2548aaea18f17c42fb8b00a18b143c6ed50c3816e02e431a4827904e2e0a676c3970c4e33b2835c02d020205ac218906aa17f034c04850b18ad60dcc2c4410982122872857c4ed09ee2842856ca070c32282284fc419088540fe27b903e8043083c010508f805a05ac185506b824a03d24afc69112bd132628784c89d670c2c0e08dba8213283424c8a28814707f456740218042125405186071d66046c795907502122f3c0068891093e2222825c847001a12944484eb38c0e41d4010850d14a9387e31282930ca12a7654e849b094e27fa6f2cd7902ad04ee0888fca8043008430390748043008428688610213028c08d8eb31bca300409d81a506ea082c8558151021137966008457085635aa600c3730852115a583c6210bc5190e3468b0680430084286908e865701f403f830e804300543038569004216d4310819084e302048254021814604ec13886070ad21624109832b1cfe1d8403f82990c1e188c6ac831306f20c2c0108169017a043c6f2432b8ad23f4a138c5690c0e028c35f86430bc601fc286813b049e084c7d18c0104e242cc430802c84e31d848358fa3049a1d841bf807f0ad235ac1e183590cd20cac13887490d2509c62b48fab04e10cae296832b203509c62488271215e0b3409c81a49803043c6008e1e9f4705ac08381a29d33028405682c0969b16b48428d8882db05b45a64c41885a3f8a464c0bb218d0a4e14682930bc506467e987608147028c0c8850d1191028e0518e1e928f0c4c3b140a38e92028a0cec04f0b11028e35d80a30a0a005428385010a1a04ec087819d00fa05a44a34b958c0e16d47d14947a186181c328860f0c4a0c9c18485dd10c202f406f806302a604f452a908f0d3a217c3b187ff0e8a42c44a3823705aa2e541ea8c409c0302dc7004b039fee3a62051c50d01460a4485f82c0814714342808505002a141c184807f03fe0a3416080a301524324185816b005a15a43038b030ec2183c3228f2d0b1219a41af867114aa423c34b90ad10bd2c0e2b483b906b219a43388a55211e1a5c1858161213e284c51590c5160543262b48607003a013c1e485890c8a1d82863c0a90581430e30386231ae61d82860c3d91a4d2b2656483bd15a941ae01080b50791412e1a6802ca0530384090413b8a1a04ea75ac3ef1d69065e1ac83c8827701ec09d81970a0e046c22b8429085621846b548c9a1860c2a0cbc607027641d44648a55032d3eae8358fe29193181c83a8589041e15a400a4197841e181c83a90c102de065c35f8643211e00543b083b90d3a1fe43be87fb0106412c46485ff07c243147d59028a18b280c1b48a12a18707043a48dbaa0d7426483550c18616084c04890bf8e924012664cb5d199208cc64e50bd839a055a833c0a520cd42ee21b80ed059d3cbe0958acf1e5e42e614d822c8c730a7c31c50b787fa0e6a85ac4950922227a464c97b130223244bf50b3878e1d82858c9c10a1e270a848c501212142be6778d0b0d82343a848c43502da424482d84e4a123140484884e1079605b46c9507f8b1a0d1271ecd731c2d04ee71e83730a0e181c83a804900f6083c00a8f7d0ad2028c05280a920fe0f242f3824f023635ac6a6813b021141fe283816f084e13846dd8fe50a5d04ee0b580f50276067a71ecf570c0e41d410780150ec2188c2c38e3d0d7641fa84ac9510f36255283fc04906f23d5c00a87610c1e0d7c3a1834b069e3df483f80a501aa14b484a844114aa2a7c5015095892a4254847869d215b1fe43c790ad1456039450950ad8a1e40a24a3c9470a1e2512855d0ab1ad538f632a8e3f1c7942ae08382cea15317fc13240f185e203c433450a7820e00b2852c993094a26327d0c66b1f4126c64ce89b10946269a851c1cd02b91fbe33587ee9087003442150a1853a08b284fc7f90f4e132c814509d96c2333484dc233194142663488b068213141c6a6802d0212114a6f4c50b10bd2b3e3488de894ab29545068a1d094628fa52aca55094e12945014a8595622b3c24c8a84a12f1a4c334509590be423e8478a3ea12703b433449eb8ce627aa0f1c1c30a5d07660f181d8a123140426f508f880e2832846c08903412d3621a84e090bf2d3442f4e93863a3a4a845c5051da5422604482b904ed421e84384a7093629b2843ca5f09422a8a54ec9fd0942283a52bca57094e126c5324a57953a128452b50858d1a16aa841cedb02ad30c67728308965b2cb41d58c309fb7156c7ed50819db6067a83fc16f09c92b7656e8d5ca00b029c05283269f230d2c1ce4ae18ab61732059c50d0165272e27686c68167272c3a4811b1b5605bc0b49005002a373c2828ae10c5e11647c88429009e02ca7c8c0151e17079c2a640b38a6202cc05d81ff1f212b8625d801493971434570907f143219cc1b789cb1e1628c283fcae10ce6359283ec6131e6a1a7283dc50b0a9941e606383ed06892b866ec850d143a272c51a8ae114a13ee63c78fb8a0ef005483ac6d320e927ae33e867f13d541d628286bea0cf02a429847a989da13dc556456d86d61ee200ac56d002a1ea42868a369fd33fa46ae47a98a1a1ea46e990748f53419c2b6801513961ea283ac9cb20ce) (q (ReplayFast.packedGroup 6 0x386e3908777071d366e6cd81229b5f118c1c74da784ce0b126d2c1cb025d366606e8e609aeb0fa46ba4d35835a09f43824d1b80ee0a0c3844c8986a23baa62fc0a7015218da62cc28d20150f461fc83d0800b034414482330756001261ec4db1b4d166e22d81208b2b166c2ca4b6f87460eac5b74bd5946e129450a4b7d88ee11bc3344b3d8362366438e873902423a9c0b24b1181960ed42098e4b00cd29ae343862121f5223670588b5001e0e2a440c23104062c1a361c30f038e0c22353c1e10a9914a662f8b3c880b106478384c685ab14b47cb80bc84c717fc131421d8c020a4c312864c812f1b3430086bf0c96025c35386890c46087427e901b0a6108763668601012e1a9c344864b0c46069e80d852e812f18045be8601043a3a6c04b86cd0c961884311860f0a1612dc2978527039e1d6c24a86010d9a40fc0d3867b0d86206c3c78b1113fe281469a89fc834f29740d3836f1511087630086cd0c96188c71f8655097e12f425b852f014a073c10e8b1106ee402c73f41a7950229ac52e84f1082e387421e4097a036025a058c1c90615025e36686010c9618840d380970caa220444682d50c4602c42948bd50d1210125eac6cd0c02192c31186550c42069c04b88810a5e2df629f8dae911b1b34300864b0c42069c04b888d07563922446c6cd0c0219543258621034e025c4408153074633ea440c44101b635e402183a3075234a20d3cda511b2120435340978c021b3432586210c4638fc32a80b1110211045be809705aa3d9c25f84b71efe14bc65681cd039e072461e8c59009e069a294c4b9095e14ba202c3770ad2452435f853f1c350b5600b802522b614a41be41a78196069c68d8c8901ce01d414382d5111a38e43728bd50e3610140bc913c911b029471890ed0121220630086cd0caa036c4408ebf1a4522061d78d3702a6341210ecfeb016b3f4c1bb40b1801a180444682191ef202d40588f51043a13f42818e9b0a62220479c8d2c911b08647bc90df001a222428a888ca1bf086430084fd1b5d0866448821921be1a2487050df8432142c448806100ba003486f850f092610b44464fd7884a3f5a8bac417093610fa8b9c60722e31b4c13048bf89da13cc45f516f80f601fc7344db3877a17c46d984c6a2db13f435f4e998c0a3a32294c0af01563e3c25c84af0a512e261078e98912f225c5c446af86061aba8b5c17903a945a6226837ca2cf184c81451658c1236ba8b1c5f122c313ec3de4ff3942613d447d4fe79fce1fa2515cff309ea13bc515515f805a05c4185515d8ad200a41258eef1cfe0c3c1fd81710791456e03f80811cfd456606b808ea2af0b3c025914a836f3e0c0db85e2a2ab0c4427a87bc9dbb17f41328edd0af5454e2fa8f5a8fe3032c3f851518e86055a8a7c397092142162e39084a29b15bc2f1514b8496093c10a4ed98d063b628a4c589009e082c3348351086a00b20c3c2f7030d0f461ac84d707a13d06849802c9e033d047805147848e0c3a728c01b1ca145160228094a1334264016501b8392406a8a1c42d032d30360d881a9036a30328a0c05300aa0164597513f8976116289ec73703a942fe27e850502e500f601e90bea277208c2538fe6a2733e6428184ad009a114289bc41f1f2544d630985ce9dfb3bf418751338802449a583c56f160d44c62838456a25f18843b2512d83fa0b9478a400587e60012895c0c100d12f8633784f90f792e265c48be502f22f82894c2cd0681449e14f8634a24b039c090512381ce0592890c3f909b63fd288fc3f91fe944762618172a2371a542e351198e72075a88bc03100cd44562fc85f51329444e33c86771399444600c911085c70b941718338a22300a41bd42958d9e1552101c203052a08aa887ce5f221b0bcc885c04b059d439630190e4a21304ac0ae42af81920abc034510786260bb27bcc6cf1ef1302e24f8c0aa207440c01651058ae20e542d746ed882e126c37640a385ea028c797510382060b3a880c11b059d43fe1fc83c8a1fb046c7a34fc78c2a212487887c106261f9c7e343ef8e560c4c1f750fb8ade16aa87ccd730c46178287bc313042e0bb287ac7d1103d43ce1e384dea1e307e4452458f85e60b3a0cdc6130ce61574712876310be40a43fc87ff037637d43e8858f00b2066a156c0d107d20ab2877c613128e0cfc1509020a1db0aec36a833e84e3013c1384f2f85ea3cba869c49b21a61a72875c24d048a0052874c19302e53fee1f88ffa868f0fb41a3838aa1cf038c0d48164a1cb15a42f14cef993a0b5467750e38ade3bba211c0e1084611a270cc00d1111220e02f805d1105074e06381d31c32019a870c00d21bf1444444453d89e2129429e4de78a1e379a86ecb3f0b1a2d6286dc7dd0b25436633a85590021435e23186dca1ab0c4c77350d38ff21e3c42b50cf861208ec7b843ef85420cea0fcc81b0f823d7a0cdc6150cea17b43f0855d0b9e40841f7859103f2066a814c2a90bf24082777c6051ddd232e71287f911631f04457419b81a2066a448c00d112103f622d80fd1162125c4654b118da22c420fdc67b03f53de634490ce9d6b142c75a4b078c022c1a570c5ef15c13dc62f78f7082db14040b64d558d163552372c0550dc922d602a88b49d9306ac81447f1876200d403346dd8dba0eac6cc87f1001e000c76442b98cda) (ReplayFast.packedGroup 6 0x366c2754b9b80e601e45cd44d7810219a41ac8f40832f135c1fc8196990734941ec8bd6974f320c1ec8ba698eb01f46af8fb522fd2f2663a8bc902f2314a8e9d0670a99339e66b83d319cd2f661ec83d317b14266455895e98db19b43378ab6976b01dc03980791769257e4af909897e72ef463686ff17e5384602c83f31c2147460a58153059d473e3478e0ea39b04cc71951cb810230cc8cb4fb58cd2312621a8433005930ce1ac8ee897273ed461983d91725303608e81ab181a06e4624411f8356047a8e4c6ff17e1471e0fe91aba17246aa8ded1bd023d471634781fd0b5215c48cb51c385fe0ce2699c3e707d60f946994e1b87e6386c09151c1880214c28dfc3eb0c7a104a8dec4611c350b9e34782e72355153e27e86cf085a1d3c344851b0a9e12328ddd00307f63bba124c6050aee09242f14dfd9bfa0482734c24b1cd11736668855087af0f5c1e985cca373129c2528992a36f14d454f4eeb9dd635e27a0c05b007e3d028dac4fb09ee2432752c4fb122936d6216848c991313dc6da41bf816e02940e581bf1d4a3802076c669059e03b464451b38cd2112474251b1809e07f402f807f059e32240858e84a35f01dc13c8708a35b031c0608ba2905f12541d4854d0a1620ba8b5c5fb0bfe26ca81ed03d136617cc57b5139a31216ca897d12f0ff144de06c8e0ca26b17c455e40f5825a03d22a7c1390a9d06262128188a25f1e3c598512b9aae3daa7f9cff309f213c44805125942e186450c48d591aa28ea7e2c50b102d04561438283192104160828115005913460d484d09ecb17ec7b24daf8cf63f123cec4990f3913ae1f88dae8017033c005440589d6101288bc5ed226944162769136a1f3180487c4e97804e3a5a6e2c6d11b8938761f38e1c9bbb09ac6ee50e78082397a535c5b914d543860609116a12300c48954ffb8d1a44127c5c45d1ff505de0bb90e69def13fc77b41bd831a06f274dc6031d353c06300912e9d7b109489c48a78bde229a364c5ef0d9138262f78e08976717bc5d94eb18bf63af274bc0192121334627e8cd09c3f180470f4bf98bde2fe2539c4eb1f152996532851114e51d062f085e707fe1d0273ac4db1d2d37860258de089a3030c8b541c9836244920cac1c901d606542684b6f8cca0bc258fcb1f07522dba58fcb1f075e0ed45b54deb89e60dbc2528f0094df045c87044af895e29bc6f547158c123ac2234c685070e156410f859288471a1c5938fff053a1c7a07dc4170cee129427886970a7a1fe43fb878f0f2e45d442b8469084600ec0d580fb019e1c5473a479d89e21e728d5cf83061146a601085c29e0b19bc78251a79aaa04ba8d2c6d7234714142aa4dd18976374279acf350d31468630a87629ecb13dc7b25057894e415a6e2c6871b89467e18885f90dc1467625a8490a1db087c6564fb1884e3ec4726507d8daa43b212ec5f904b932f62f6907c812f025c7214bcd997a2f3412b8ccea337466c57f86191601466e309861515f922a60398053018222a28ccc5ef0bfa261a8cbc2f52216440a7e2c55d1f893586188808509f63584132443b855210ea8b4c50102de205287ac5ff22a920be2ac8b3521ea20ba14cc5e70bc20a6431b448b809a45a2177c4271f3212b428d8ebb069a122c098854c840b0bbc178829b0409464e1018309061e0a6c0e3832694df10947958451009a0dec1a58135091d263e53784a52326263c29989b0931f125c4c78dc912f129be8c9898c83f307e45375195840637bc18451938a66128c254849d1362267c6e4897a8f0b1e141674fa58aae195c7d285e285fb0bf425b8f8897ff127c5ff519186de0dac5304f1b882e19dc78d46dd87ce1b728c7c1ab03a91cc63688730a31b0c444c04b6d87aa2db2619cfb518654626757839892c325848c4836912ad041e08c8107077d462e0268e84a3130dbc4b0518781aa024a8c2c6131ee1460e0d08045033d4606025804703451c2e5ee83d91a5118e6385863906111e9677487a4a2ff03ac0b941bd81d606f40b9517d9d5e0e728bdc435086635aa8bcc6d30efd45de0138019042910ee2fc861508761c42595c1271655452636a860905761952744c6251d113c8e1b7818e872b0bd47914229825612d487d8229229210bc1ca848ea2930bd48a4804b0082056a8a4c02d020638ca89ec4fb0bee1b8287dc2f5159d3e062b38faa95b70bcc19d833d1f020bb2563cac70a222b6a74bc1c91d2d428685085e28f9f381c2ae87cea1db0aec19d48b580be22d2874c4270ce63d1c22b849506be3f9a870c4b11e55370e18885ff1b8537e618885ff010a13ec6fc50498bda4122837c41f20dd3c9e187830902c23c9a86fc665023644c41af857ea1af126c805503f84962c1a805c41706de13dc21e48a3a036228a801c6050496179a7b4c29f1ed13fbe07590e8911b03344464feb8d760692751c0cf1d453ce6134863707f6179a783c0c721ad3bae053822a9d4f127c2528a0e89a313440b94da7851a369a116cf7f1bda16d48874205840a08b245ac1fd1911223613f870880170f9c0d583a908c222d4005888c916b0ea40d584611169353e1f383a31a9d3a2e0d681d69cc30a742cf8f769c970d2c1a44e4987f2136c1e44d75835e35d271fcfef200538e61f5828b0e1138c60638066916b22d41c54e1d87463a2a6fecdfd00d5))) (q (q (ReplayFast.packedGroup 6 0x13e426b4721835e075237fc543201d1b966778c26876f0edc07b800d00ba016c0ae810f092a12d441a88890b4b13e478d459f89f2434a2a4d14b061113ae281854a89af126c42b446d822e3f2a224c1e9211910de6248391849e0c3a1c7c04d20c50cc64078eee854b161c2e342a38a923b2a145c50708b1053e06c814f1d7e1162142d093089237820accd111a0a0fc40ac427d9d6a2dfc6988c8d1e0e310a0accd0518ee30ac7838b60807f00fc6bc41498b96331a09fc4fd0a0610da09ec4c10247227c68640ed87ee450c6c4403795e62d145584009808207f46bc8eeb014e3ddc004868f0142016c7579196801307f40208eeb1af2029c7bb868f0b160b44050874300b600242cf85a5006e0bd47da895f1966419c16780ed2396052c04e8d01024613ac5c9412397b2349a08fce9b2295027669483a31a6d00de0208d790012029c7bb85a50b3e07f47759137092a1a3c050805b05ea3ed44af86691b020562004c1fd00823bac6bc80a71eee1a3c2c580bf01520294050806f226e1d0c02d91c50b3200dc09e809d092a32cc84c800900b20ea408f8123027e306c6048b8f0c7a01cc6ba8c351f6a14c209fc3a91a9e0f643b88b8d17161e2429d91be82472e5c1ec8c38823f0f9c1d482d100161184275838f0ee21e24091811f174d048e24a85330a5e2e941ec8f6c823f46fc63483d9173d002602d80411af2029c7bb80a103fa3bac8e2809d19661d0c037868f0b3204f401b82d1017e44dc0918b9117462f5c5dd8bd100aa06ac29d83eb075e46fc3c487870e361c14004811e8247048c02081fd1dd638cc09981491849048e02081fd1dd635e40538f770d1e016c05091c50b3204f489b812307b231ea091c0410e8607f47758d79014e3ddc347805b014247142cc813d006e0b4405f827d0246300c0a48d0682471d0c0208d79017e07f477582d1006e01bc0538f770d1e016c05091c50b3204f413e809d0a7606ac02a807307d61c143c3812317f62fc41d791be824701040fe8eeb1af2029c7bb868f00b602848e28599027a05241ec8cf2813b048c04e81490296340204ec1230e8602745e9815317850276091809d006e01046bc80a71eee016c05081fd1dd647142cc868f05a202fc89b8073050a2f9464580e107d61b940dc813f190d0a16091809d00821d0c0fe8eeb1af2029c7bb868f00b602848e28599027a00dc16880bf04fa0f645fd427d835601cc07086e507d6320a091c0411af2029c7bb805b014207f477591c50d1e166409e8122827f3ed44af9066827b161c8d98e32824701040fe8eeb0e86048c719814902962f1a091c1fd00823bac89b8d79017e029c7bb8037013a0f9c02d80a1238a166434782d100e60f64091814b02a604f45f180e10dca06e463f866908da3ed4833413d87ce06ac37280e117ed048e1f382d118fa06ac37280e117fa052467b409d827a32cc02081fd1dd638cc0a48c26806f01046bc80a71eee016c05081fd1dd647142cc82d100de44dc3a1803718ae048c129809d05160a14896813f1a3209f466f428b851609fc5eb8d3919161bfc0a58c028517337c6358bbb0296472204ec06f006e315c0208d79014e3ddc02d80a103fa3bac8e28599024602a405291370e860a2c10781fd092a047484c8c57013a02648e285990d1e162c1688e33059a46c43a491cb1f6a19a46a88531054634941d78b9c854712542a6827f189a337466a8ce1075e1314532428b806e01040fe8eeb00de38cc0998285987e09fc60e41599a9a474c44f4037808235e40538f7700b602840fe8eeb238a166401b8159024632dc5f5415980b601040fe8d79014e3ddc0508eeb238a166401b90e70b0e3f7c03791370e86048c65b8159050a09fc5d883d9196905661688743176e05640a5858f05162efc1ec8cda85170a8c152894c82b333ac13c8cc0824701046bc81fd1dd60bd487380a71eee1a3c167833109ae1d8201bc05b008235e40538f77014207f4775858b006e0564091804103fa3bac71981490296343a091c09d01320b4423081230e421ddc1c88343232d056601b80411af2029c7bb81fd1dd602642c582d102b211841d48e1a82b309fc01b805b008235e40538f77014207f477591c504a6166434782d100de44dc3a18669027a2fcc7a084d7069e339a09ec04103fa0564775403780de04f4145827f006e1ca4896813f19a51ca602081fd1dd601bc60f8159829638ca01bc13d04fe0a2c02d80411af2029c7bb80a103fa3bac8e282530b321a3c03791370e86125401b8159183100de13f828b013201bc89b8743225a04cc5dc8c6717de14ec01b8181106104f60378729184204f4667472984fa2fb4394912d027a33c2394c0411af2029c7bb805b014207f477591c50b321a3c89b8743185e0566394866902b23d0426b834f17252fb609f815318592fae60a8c17027a04fc6874bb7976e0a1413f8c61176232e437f814b17d52ede5fa827919822edc632814b0dfe2fb25facceb177e31c40a586ff17e9305e0378c15182d32de0208d79014e3ddc0fe8eeb0b1601bc65b8c151966305e60b8279184132ce02081fd239a3baa60ac06f05160a1413f8c15225a32ca65bc09d01320b4423081230e421ddc1d4838e98af315c6728285196d315e13c827f197d2e765ce80e7237a320a5cecc5707b22e72275c1b908c6) (ReplayFast.packedGroup 6 0x318632586bd09bd29de0528a76985f0c8c19280bc968717c42fd8a8a95273afc0ab40b1a0ce14c45c980b094d342fc4664a5b94d2126c52d4a8d80be0692256c6d30d7a192a0c4cebd095a0dec0c44a7586362d0c6fd40fb8a2203ea4abc5ff1ac1245618d833c913330543d245d18e56290a205c8071c650ab636b81f321dd0996217884e81fb099433980fd055a41c454b42ad8ba203f671287f9055a099407e840b133622646e68a609133143448c84f90571210e1898fa48f8f1f1c634890c88170ab4421840b10b203f42868dcd2369225627d84ed1221102e15680fd112a102c2e382ff059e455c0898cbb113202547de4899881a264a44ac2ad01fa1b5c17f805103e645dc8ab8313063e33446ad8d1e8a7b0f1c80142ad9c4a1fe43e08265055a14f44578a968a7b102c15689191c4a1fe433588950a7a458244ac2ad04ca1acc6308f0d15250ab615685d181fa099471285f50ff237d444a8dcd0ba1225633986131eb20f4c57045d18ff21f0463842ad81fa099471287f90f821fdc6ab8dcd049618146308309062622947d28f2314b9099671287f90ea6274c54680fd055a1744421899510b2139c44c8ea502360b3c4ab82a904ba099411d80831fe117463fb8d570ff22a3444a8c2f0ba2226652d850d17c2245244ac24b18c20c2482f8a888ba31fdc6ab87f91bea19cc63a8a8918c22a2c309872b20ba0c4c28583090476445c2e8855707723f5c77b8a690a2a29d2156c0fd055a2654188850d12290ab63598e250fee355c3ff86eb13a62a3444c88950ce603f41298c751512318454586130e56417431f8313062e0c541508309055a091c122822b0b8e0bfc8e19137213931861258c6121c531d63fb8d570ff237d445288d706263b9c5454c618c1e251c184483586de3d62205c50d01fb03f44dd8679140a282c2fa88f90816211c41a440b9c4a1fe46fa840b06260c2411d824b230a2822205ce250fee355c3b188a50e56183c50390e3141103f6502832b18c214040b7840b01f93186630811b140a26ec33c8e250ff21f045058a010bea454c7af8d6706be281c2ab828b1fae27fc25d8ffd20dd31865028e250ff21f0450589fd0bea3182249c20d092531c652f8c6186de15fa249cf1d02d6218207ecf1101fa318c6dd8c61039e0edc059440b884e102c2498c631e2503f60b78f1101fa073c6dd4c6b895a0622634c7c709ea296215cc3110571299e1e385e094cb2994287851514cd319e1018b4c98cb1b5c7d74c61913e043c0f3819e98af3ee440d41ed83da4692421c843222a2a32626c37706b920ae4158764903319b440c47159d5e2022360c7150d81312627a8e2a8d83141c3604c43983636aa61fc2f51b9530e63df87cb1ee130d627d84f31225115e22b842b08520834103802c985f21542f68a8a978b029c6be4b1b96360f541e98bc0963733d41ec8bc480bb01741e983d91635309e13c8c909843046c145862f009e3f8260fc667227130760e39044983745dc0b944378cee38aa049c0d7012500360068436850b00341424c19801a31d260bc00d1f6930560068c4892bf00344af4c09801a472a601c00d1bc1041600681048e8300343a04bff801a465a114c00d04512ff60068f8097f700348bd43bf801a0efa427c00d109d041e00681068f4b00343d24bf7801a3a22138c00d04e12fd60068f6897e700348af4bf1801a3be216ac00d05a92c360068b0c856700341594bef801a440a5f6c00d211d2fae006906a83b300340ec4be5801a42aa5f1c00d1f552f660068e9297af00348394bcf801a3f625ddc00d1cb52ee60068f66976f003478c4bb1801a3cea5d3c00d1cb12e960068ece9747003477a4b93801a36125b6c00d1b6d2d560068d86900f00344034b17801a35aa44dc00d1ad902f600680bc805b00340164891801a3532441c55b1db921861c18eee90ab17bc2fa8a96908f23e41888978908717f42fa899a905736242d94817a1ae27fa3e3c4f909e2244a37fced70cb23e120c7c4f706de1ca432b86590f8e063a34dc5fd0bde266229ec5f70bf62a321dbc501076d124e87e811b0dfd0ede006816f076e3bfc08c8436883b298c1b78a8e8837003462490f300590ede0b791811e3a20521c1c00d1c290b7e2588f4681fb083407e42d986de27f210cc1171e8d03f60068f431dfe091c624406185be080a02fc00d0232429a02ecb6d162d0036430800d060200345c9821880b7105c782405185fe1b5c7d6400d90862f3c0068ba310c207cc4238b55076d00365d1886100ba016c448800d08b603f42608bff108e1fe427884170f1e10fc07b82ff02b5003670c8ba310c2018402f805d001a412c028885505f2220c5b78f3106263f12028c8912096218417f869b0fee1d7c3ff87d10ff21e3c33c884709e20034415806100ba0144710843f082a196c32f841d08360b64285853d102e0e0c1f580cf062a0c5c71c8e0b0ee20e2c61242d98cf20034030805f00ba124c346889b043e3b6416c8c9e974737344304b9f87ce0d125cec21f04451b063bf801485b31b0416c4b5585fe2182371c36d0ab222ec5aa86e2972f02141324b93897e218402e805b03e605725c8c4fd22f12e3e27f8f36971b1b4c7d44b8b89860f225bfc11b05152ac62fb88898cf238aa41ac4fb10b11dde34b8f650ff11ca62fd8dea89af)) (q (ReplayFast.packedGroup 6 0x12ec32c814f0aa90aae4708daf120903e68368a2108a628540d2890309f219e424d86970ff21e3c8ba87f71aae167c3358edd12921df45228a15144213e43c7917501f2135c01d8df5093621cc43a867906ca174478c8613197a0c5c18a851705561c1c2b283d68efb240c77f8a2d02fb1e9c8b1817d20a5114e2cf81a50976045c281845308b211b433c835f082a19ac34c8f590ff2240c7178a2d0f4e1df48b185f1077a36e46ae4659897618bc0af815b08560784097459f9a92069433c866b0d2e1fe43ff87f710021f443cb865911aa3fcc5878ecf0f3a38ac2f98eef11ce25ec4bc859f05a60d7c7ef8d388f3b396c744879d108d2c3e10786588b2727f450b85931281235608b8fcd0be2083c3d3866b1d9e351c1078e89065636ac0b08e37190e13fc0b88c01162d196633c8d491c721a5c3fc87c10cb227fc5108823141d19660d28e391fe619e46a486970fee1e5c3fc878f0cb2351c2f788d5140a2c3c50a46598cf2352434b86590ff138e633c81a51bcb045c71c8d491bca3c7a71cca2b171e0d7c7ac8e389e3f17c46a34de59bca3c2e51b8407140937963598f94917b091c458c30f0d8645fa0d2c6791e1622c440b810f03ce06942f8900f153a42bc7c2428b8a0a079c25d828b206e2a4a266cf311429069678581e70cf21a5434c88b1102e069454e8021021e083c2668a2712fa459c4a144cd8d6a1fe43c78857201e41bc82641a5902e19e434c87f90f4e1d4c35a86b30a0a079c34a8a0f0042286c08781a5033e020c0b0820f12f6403c45e8a111e6a097c20f85cb0999205e28281e7022212ec0cf828b1db60dd481b8de48cb32a743c78659102d22c6785850503ce19e434c87f91e66043c458819e9e33230c52248b19e161f043d38f1f1162126c3248a2091633c640b087a7082e22c46ae816f14593cce78586790d321fe43e087a71e3e41b450a4f1f8a0a079c6e8811109763f2c20a819f051605841af87e91aba28b278ccf1914413c2e7858f1b841e0052785cf0b1e363c7a40bca151442416450246598f1e1f047988659102d3cc67ed89fc9e3f19e46418a130eee28da78dcf0b190605d47838a1501f6288278ccf65141d3c2e6a486951e16280c78c8021081228f278ccf07146d3c2e34a8f0b00424192785c6790d2e1fe43d385070222101c4ff8a050a2243a48828a009e0f19e46b24eff89fa0b1a77cd16711cd3bde2b38fd69deb0aa44be4daf843e36ba2c9c55d043e0e1c2c94c1d82d630746dd4eef8be617b44c44eeb84d2343a76eccf11ad62f844814de791ae27d237fc3690dfd2aae8688aaa85a7105c33c82d28fdf17c4444446b9cd6379a169c55d0fde0e1c2c982d308d53b6627d90d111e53b3e4be88fd143e3b2e2f9915481fb1a5407e44938656124a1dbcfb7076d063e252818e9d7b1b4c3284ea781a246fa2a7c4b30a9d08b615d822c8dbb031c36e411b9f3a046a751c5011e652e6e03a8b9a98db19ac63642298d1a08a26e1c66d0dc112be34484ae8f9f18643e74d3589f6370a59ec0e71679108e2db8422819b033469a4db3835e3a8a5f9c4ed1b6526c68208bf2934326844d849e789e6279a752ccfb074634124d0d0a5237212a44d04e978622268a32cc6b5227619647b94e9391da0c444ba4e89a31a2402735c97d062223f2494c92122ea24a272dc97b062223ea483c9870622241a695c665183d335e66b863d1a55351e7c288891a8d00de34a8036855b1a54156889e9cb339ac216884e9c832abc27a8920855b0ab48434e39920613d451b48f791ee13bc4f74e2f920613bc5164e2189e627ca1f7c6130fce206c1f7863e9bcf283c5f088fc925b13ec276892c9ab713ec6ad49e98cd61b8471587c30cae19dc33c857b13d111462288459085204124cdd06f06263c4450848db8d6a379a08dc11b2262084c4cd48d191b63cfc4684da582ba382c6d24db982fe0f824eec6d71c5d27664ec8db913b92766252849f13b1386e27d84f7124138660f9815e9c2b17c45694e0b82be03a40ae4deb838e203a6f0c3090d860c9a6dcc49b13cd36de0b9830a9b37406c6dd4d8d900e0b3a565d17f1b552b1e563850f1595361e20c8f9299e333c44814ce599ca23824fac905062226124f0c9f5094a27826c2ce97162d360627984f713b923d627d88f49afb13dc6c64d6d81f623f26b5d1991e3e290a6b0c1df02b9357e18f830891eb13cc47a4d5b89e624ca478c4f709f623c26a7c4fb120535364ea85f312ed34e652485f3130934c62818a6e9337082c448491993360c4448c4d278bfe17c44cc49958d3626542f98a8a9a4b140c1634d1981d636ea678c311130533be2858f0a99d733ac54b85f3133533ae2f685f91331276e27689da99cf0c246d581c720d13396188893a99c302dc18f8c3099bf182413b82d71b712a8625084a715413376369916c99b728542538a048b570efc2d54bd785fe0c7c5ec81ef17ad334e36a833b067a077c5b6414d828e053419e4cc18bee44d265fc0470096069265dc5671ffe0d2c80f412b8256467265cc31b067132de2ff8988996b051c2a54cb386562c5a646c32b18e900de254803699173e0c850484b84a20a344254c8792fe0c4447f4c839d4e287c24d8a1298ff26bc252905491d317fc4744c7d9b7209da63ac20b17fd31c62f883bd1c8131a6015801d0429) (ReplayFast.packedGroup 6 0x131c2088acd155e2bac3718ae888a70bfc22982ce88af0db453d88ba88a712fc6e486d101ee0534189840904632bbc569879b1579088e35086d10b6e114c1188a9713aa2a444ac8dd5043e0534189822288a70bfc2c7820b026e053485c82f084630bfc16785b70da20bfc0a383410462052c6e4840913ee2b4c57d8973043e0e1c59f8c9907623e4464b442b84da0c3a1ebc66f0ed61f141b6857b0cb63b5a0a7ca5107ae2824181814f1476128c6e58a18829f0c0c3678d550e9e289424c8a19022e053a1ebc3d70d9e0c0c25f86ab0d0e2c9477543d79412293c2088a3a806f2d1401b8a6085df3c3c34c42dfa3a63df20cdc19b14290aae1778c6a8337126c51040f99746460a01ec36f142500ee01e803b138d024633991528077066c01e803b01f2024426b88f0833700f42f8819b05563a4c42c42ab841e02420cdc09109ae00ea07cc091007600f407c819b08da17c442c84fb09da23ca07ccdd3102d024601e803b01220aac478810f0076079c01e80910556403c07c42ab89ce1ac435a866b097611b408b845906be10ac47b87e90f863b6207cc4f713b5024607c803d138a19cc34c8f590ff21f041b7809081f300ec01e84bb0a06045c22c835f1a6217c44f4842b1d260cac1554091915e277a01dc03d007602442738d8111ea03e41eb8111093d0246048803b007a3c6c0cdc20f1d2500ee01e803b1b0223d46e9811113ce19dc07c8f47171e12541af8fe71c4103e627989ec807700f401d89c3138a063c4de403b807600f408b80f9096211541af89c50ce63d6207cd0351bc902462f888588077005401e85f101220cac106820701f2318c5f5802904ca00ec0cd8f0d13c100ee34e87f90f821e3c3d3803a81f30cac0ba845301f1066e7aa89de807705d401e803a81f3276434e87f90f821e3c3d3803b915e277c01d89ee8123043c7ce850708ae0d7c01e86731eb227cc20389d2807b02440cd803d01f219e433586990ff60b7c70d846d12590b7e08781e705be403c35886b509ee2aaa0b1c9a3135241644cc409181f2058c4c385ff0122241c42c40918122066a16fcf99102d066e07c819b1ab60b7a263ce4109e213e449942df833603e40b189870bfe0b7a24fcc011b090b7e48388888123058c048419b82c6005201ec0f91486058c6b580f902c619e424f803d143213dc04889070d321fec6e1403d81f2058c33c84bb08da34c401e82df0335127e33c8a3b09e600540cdc9071c55061603f807b1ad1058e10780f9148617ec0cd81631a62061450c437b8f821e3c2bd865b0885058e0cd80f9148621ec33c8a2502c60aae281811708ae4324214820d06f5066e07c8a430bf619e451d87291432066c51284b1022e11541af8f5a833703e433c8a3b0bf6127c34b87f90f8215fc1b58a08830b0dbc5bc817da19a1fe20b1ca1909361dda07cc0f902c60aac0be8091030a26d433c8e2b033603e40b1817d012234c42638e5a83370aac0cd80f902c605f40488185136a34c433c8e2b190e0ef42b2419b81f210b40b1851b096a3aec6718b7502fa02441558185136a19e471587df13ea066c67245659cb61f7c678836f1f9d02460f3810f1d9a011c04844cd8d1a3f7c2b38351009e082c58642ab81f2058c15584cd1a6235f43f744cd82c603e4698817d055619e472d883519e2131e2e584a7108d0aae36984b503ce468a0c2cd311af905f610784c7030a058c07c8679099a1a643fc82ab02f91336263818502c619e477f8b3b02fb1f0426686490f821334335890319b605f451642ab8ff21f042b287ff0fa237d425a8ebb0a3610b41dc8ce316ea1f8415586491481131e10780f902c612d416b818516f21fe43e084c70acb286c3248a44898f1fdc6ab8cef20b90b661b582d885bf13ec27688fe830b058c69880f882c703e40c2816305be131c2b28c7f123e22222b2c565095226bc44484e714dd159653784e71a4e2222263ce890952211a16fc01502c7061407c867902c641b41078bd482c7125408b845506be0b7c10786991eb21fec51b9025145900ee20c8b3101ca414c1de84c70076038c0da8162830b03e433c85650b2617c42cf8fcd030a3e142e5c5f10cf2396c34b87f90fee1e9c6fa8d570656084c6d5816120a6321c2168171109e379a0c2c59f1f9a164c2f8856501f212c408b845506560dcc7e48b170b06161c3218c0517ba08bc7d08185195e27d410f88e08b3f00542c9c20f0acb3c1c785417d8f1e05f4598451783ce043c766819f1db6454201ec1e70a0a043c766803d033d135e0f3810f1d9a083c10980918122029c7729005061111ae5f68c1d0059114e60a8f128517140c08b81e721020a2a215c4bb184100f601e908287af3e3c45f4365954a128453042d396b62d8c2e58b4884572a8452d41a582220cac45e810481f319e40d2859f01f208ac16986990ff21e3c1078eef08d60d941eb8be120b2211a1ebca1b12f6459c4a0436592123be447042d38976140c08b862f180210ac65942ab9436285c308894084570d942cf80f90c0e1b4c0d282ab1fbe16d4325820b041e18a4128822b1976169c67342ab8cf22a7434b87ff0fa21fe4155820f05a625f42f9846a85a719e434b87f70f2e1ffc3e8859309f20f5c7c2884705a627d21ebc5f31a720b4c4bc436581f2181c8b8859e862f0ef41f0414f8a06))))) (q (q (q (ReplayFast.packedGroup 6 0x13c448b8a6d0b4a297a1bdc2ff09e1053617f849500260dec0a6893715aa2afc80389b7082e0c442cf82ce829b0d9417f80130da212fc7e08dd501ee051c0a6834106260a44162851b01520e7c151437b8026083c1bd893715322b5455f8af7107613e422b437b841e0d9417f80130da212fc7e08dd501ee0534189851b093e08c21b2c2ff06f61a541b2911a8b5b0bfc2c7910f026e0bc22c9c1030e5111966f68def06750dee009837a874f34a41d88b82851f16848c441459d8e08cc65383a71955004e0a28013051e0cde17f8695027b01bc632813c851f051488d801305fe1a54037858718ca1d0c44f84c10b2508ae17f8c65238613046d2401385fe051434a822b08ca004c147812383e6048a147c20f05fe16b417f87e08027119411582130416083c17f81450d2a161c2c085c5051e07cc44f85cd066e004c733891f136a19cc34b8f850ff218c42d0832b1d5e2fba318cdf50426082c10782ff163e24644618a651f2e2fbc5fd835d0772233c78b4013828a1a5444f8213041e17142c285810b0e082c00984e70c621684284832b182d18c61898b1f222633ac7c288b312310cde23281450d2a0a3c0f9889f03de08ac2e285850b0e084c105820f05fe0a841628337015a139c5f7867300521ca458f8ceb1f0a32f448c45cd88ca051434a828f03e608ac10985c50b0a161c105858f0d1e1df482380f702061b8c1898013163e142431f8bfa851f1194115820f05fe0b8c14785ad98ca014414889dd0a9a0b1427e906685c736940df8338851f08ac10581450d2a171417f84651c16084c44f872902ba1604347828f23860b8c18985b30c1e3562147c5c50d1e084c17f820b0b02227c70587290b0a161c10787750d962c7c14782c5014229dc60b8a6521822f6a232c22b041e0bfc0a28695098231940288291058a07cc1678da90206119405286d7061e3b842e6917f09b61a02232c22b05fe051434a8365898201441678103041e319414882c5014a36a42c28cd11da508ae17f81450d2a446c11581f302790b960f984c1113e0ab617f8d0c8457051417f879702ba057c70580f700961fbc02885d105ca0ba42328e85045608540158d8b027e2772115c05106260bfc632911b040e09cc37186311da616b427384fd0f1a08ac1568a5706ca464420c8bb28f1b209c3c647ef85fe1e5c0a2911b0fc31a54091479d913e1c2a3cbc14505fe1a542608c650eea0bfc88d837719f60f645e5478d963235623bec58f0262473a3bcc58f0d1e04cc178472f84ce40c2394c5a10dc746247578d92837f05740df88c68d97083c347904705da0a4475582c50a1202845fd46c584e20d34105837c8d631b4432cd1371f1918fe44288930f36222a314c6d1065a18a46f18da48c531704109820f05220b1405084110b0a1cbc31485088c5f0ec41d58ca48c2342544a9460d96a20e8c5a94565818e075a278cb61076233ea1c6c611071912761da83a916b1119e6a2863d19d1118e2318d0688a72d841d58d04887f114c67b414585fe05140f98c65087e0b3c4ee854d032a112a232d1330a9910fe0a2841100a20c4c17f8495087e1194538891b14c6184c33e8417059e13e462b86c488cb0514204843f892a1044028831305fe1b5c0f98a9b12722b5c56082cf082e13e407b8103087e1e4c3c687c50fa2355c3cb867d08ca208c57c84670c1e44cc36585510a2a13f457344678dae0bfc33e8ac1082e07cc1078915093a0e042338dab19c2142c85f8550893b36ac6709195217e16b42c28ed288cb2b5c33e8a9b118a2bfa208c2ff18ca355425f806f0ba1051617f8145113e130418f83ef14e22a1c30985111a1e342c86184010a5d0fbe204831f9536101c579414585fe1b4418f8dc71b8a19c413482cf09e205145768d0f16162d8c54285ed08221f1c54089131f8e0fbc53f87bd041e0c444c9441187660eb467e8f911a0d051617f86d1063e0b3c07b8dc504d2360c24e85ed08221f1c2328d0f16161704107898f028a0a8431f87e71d961ef44878829121905160a283411be236a45e6449d85fe1b4416784f11b8a360c24e8a6116321de4687449d85fe127457a85870b811276251849d15490c7e368862f05fe15947e085b70d0e1b446ea832b063e040c0898147077e0d04334844b02e610cc26988070c1a1cba317c14d1ba9159636882ff1baa0cac0818113028e052c09b814d06820c7c18e844b060e05cc31486d106821594368834104d21a0426a872f04e61832314c6a10b82082c2c08c168c232e04590442b859e45fc2158c4283f32abc5518ab903f22ad22cfc0f70b3d172e15489568b3f373455f84f91e09164e5e383d919ed053e0a7837b8b3e0bec2c942299532126456a885115e22c0446e849515ee20ec1b6882f06f62bf440d822913f241ec6ed42fb892a373417f86d11b920bec16784f10ba2125e2e58a6d14be125c54145d185fe07cc6d280508b97172c45684991599172e41f8aae8b3f088c2c9cb0108122a62111cdcd1b921b4417f82231b0612fc16780f7029a0c4c11884090a35159610782c5015229dc1cf81588a3729b452f879b1505088e36882ff044637141348d0f059e17042c384f115ea22da278c1431f19114e5ae83a71a01088e6e486d105fe12fc263822308a62a0c5368a5f152e2a2c2fa8dd709af105c42e8f04893f) (q (ReplayFast.packedGroup 6 0x160418085c506562fbc0df820f012a0b8a0dfc2cf1dd21a3c60c8dfa812b004c11183010b8a084c195820b17de0bec167859301ee16142c08587041e15e424a84c1026e1b5c63280511da614fc27e8095122a06fc6d3830709ce02fc1c68229088a162c1a1838d059e03dc22b84650cd216541ae8671077210ac10d8467006a019c37a86f90eda0dc424b8bc9080a244224bd00d18a22f0c6128c7302f22cf2233cc23178233f46798c0d00e63842232c3591635115e64c8c9f201a325a215c9cf139a275c83786968603004c11185810b0a16dc180824d0da20b3c2c3821304160cac5f7842b028e07bc0ef86ab017a19941e1874106b910ae11185b70e6218a411643018612439418e8f388447004c2e385c106021b442c5856f0d0e0b3c8ab86ab0cd2012c849918b0612357c187855302e60c740a382231dfa10cc04a822d0bd2407416280bf00ba10ac67c8b9f1a0510ae75a842b068a0f4c67f442b99ea0f545e043e396e20e8c5bd436594ca342a19fc5e30bca02041c142fb9cfe4394169c3590b2908b618086d10681088e2b786051d32201c1ac85e6837f38b478a833e829b161c58f412384d60c3a009c0130246052617f86d50cb1048e71382ff029205340f7814703be3b04091414d85fe004c36a86db06ca004c36a912905fe1b6c0818137037e10440a680130daa44a40df814905fe1b6c19e804b095a192c2a88607039e08540118b6d0a3a10aa0a6c641029a36aa0e3d01d0b4e3aba0dfc13700261b5417f833d062644a415f86db1b52012c07b814909823f040df863f0a36071c7b18b9302b1071e714821500560e74340905b02b106fe00986d505fe05247e08fbf0cca0cf40df81c722fe114c6c48f6311b231820dfc01305fe1b6c6d5414985fe004c36a865905fe0b3c0a482ff037e3194260889f00261b5419d831301ee012c1168cc90446058c57a861084471b5417f834103de0cec10782230b86189c44e422d863637ba0dfc2ff059e004c11686470576052417f86d5020606fc17d82d3029a04dc1f142d382620b4a1f1c2ff06cb0cf418d82e28643012c6c58669180615ac10a42fb80260aec6d542d383e60cb40a3889f0f8e0bac37289d712ee23bc4e889cd1a9a0c4441c42ad8182031c5d0422992a62544376895c829b0bfc36a833d02ba053426041bf80260aec0258163037e36243ba82ff1635088644f8af4837f004c15d804b02c60bfc1c641638b0e127a0a6c1c7217e3bea061c0c31c05052600985bb08220bfc36a814905f6058c1a0833b062605346ea80f70096051c72f8cc912c625a43cd896e829b004c0a6822882c7375400982bb0822052426382fb0b7616e417f86d501ee012c10a849f00560e740b18a6d14be2a0c4ca84d682c716ec3238b1f0d420aec02582150056008c8bb8efb180614242698daa8293004c2dd85b908220bfc36a8163092a378c2328dd501ee012c0df8341067607bc18982ad042a127c2108df1004600ac1ce83210c2205245fa83fb06ca0884119805c8443330c1e98cc682930d940a4836104420f8c1698233088b2d5c1ec8b1485a70b4c0658cc3198a41fc66742d396a20f645894149829208cc1694149996205246674365992e0cde1ec8ba88643125458f42ad8daa0bfc19d8313092a371c6ea834103de03dc33186650b7616e42088e8f0c12201c1118d7318fa08ec44e860f1ec60d741af8bf9093a3d2453f41bf892a375402582ff0daa378c2dd82bb037e0cb4210830882c7004c2dd841105fe1b540b18de308ca375407b804b04520b8c24f842104620cec18982ad19921842156c2ff15e908c619683088453371c6ea86630cca0bfc36a85bb0b720aec74786db0c1241f440381ef044635cc44e8f631899088e30482bb179e31f20b1cdd500261b5435085bb029a012c0a38215225208043238efb19c236ac62184d30cd1053617f801320221b6a009c14d05fe004c0378c64802705340fc8013092e13040b181f900de383419b80a701522c0431a846682c705340fc85c70b8a159c2608013092e131c17f804100de002489b8e0d0416083c2c387790672029c0548223062618d4167859301ee16cc118867119ae08a433586970ff21fec3c78163233e24a2114c369157d07e617f86b0829f18bc6ef414d829a07e40a782ff0dae319402881f30ba20a4419082c50152182c2aa84fd0a61088e48b8a6d133233ac4ea8a9906221a14715414f8026053c0a684970559053e17f82cf029a053c2e385c50b0e084c1058013098e03dc2c98b1f14da297c3768a98829f004c34a814e83f30d9417f814d0446004c10785c705ca057c07b81f900a20c4c70d8377088a421c1148abe888b09a46a283a7116d07e613485c7098e125c6a2919b0ce61a5c3fc878f116e0e9c1af844503f22af21b2c14d0446083c2e382e5041a081c1b285d104561dd41bb879c86cb162c17f814d0026171c172815f1c161a3c60486e323160d94843814e86cb2e0c6478d371a8241e4694422385fe360c6e2820f0b81053624a8013029a0d7c22b8223122e2a5c5368a5f12b2266467584f910ae0aa418887930eaa2e5a111c14d05fe115c1b28223098231940288291058a02a472e8452893f3d741be4457829a083c1bb4223892a004c1114365829a004c2c3911b029d053617f849500260d940a682cf01ee) (ReplayFast.packedGroup 6 0x3f454d8a9521e22a3a118ceaf091d008e286802280a319fc10f87ce8047008c17f8c65004607cc028832b057e0adc01186d705fe004c19e84b502ba3a8428f854c80a3008c17f8c650046014413382731da613f4118802305fe004c25a815d038a0c3a028c02305fe319401182ff0026014425a8e1880a30cac01182ff0026012c0288291065a0b14197889b096a040c0ae860b090a0c82197c42122ee1b5c25a8497061d0146028802285673a3421f42238d1a08548bb8d8b1b5a39646a841f98b0e170a0efc26903bd008e009802306360e52011c0131b920bfc16782230682008c2e28dcd05fe004c02581f906fe040c1598f8720660cec5f88b7d1ae211143b081de85670bfc00982071ff200947578393056611dc2438d6083f3012c2e2810306ca083c8198d7103f21b143b0832f03bd07e61b285c51d3607e21b2c37708090d0617f82cf0446008c00983410ace012c105820f1f0e10aa1a0c0131b9a088c150802305fe171c6f68ffb068212741958d8c86830ddc1bd433ba06631a41cd422385fe088c167432f8b8a114a01bc9a1006e459c5a542238656008c6e6822305fe044c2e2822f213a0aec081801317e20c042228b7d08a50c064ad840d12a90aee1e183648447373401182ff0026040c089832b0d1a0efc427842b113607f42e3909d0b5e0d94237844482172c5c85886bd1801008e0098dc90daa0bfc009833b0576088c2c7910d0d222b6c196810b1d5a008c348910901462ff42d64023804608547ef8f2e82171a442128fe50216362c1908215015e181c2c08ef70ad2390a111c2ff0026131c111830107260b3c08981031b2607fc1844301898e0cec36a82ff04460cf46e682b70576004c18085230a121dfc6184301859e04c40a384908447131c05c833b00260aec19582ff059e012c111839707ee0ffc1c9810317de2c5c6d685c318360c04762422385fe0cec009832b098e02e4167804b0446040c1978523068245fc1c1844a865f0bfc19d82bb098e0b3c6e682231bde0cb415084030c8a189c0ac813708820cbc26991b71a21134e5408fc313a1088e17f833b00260aec19584c701720b3c0258def065a373415086d507f20fec08186c509a6088c187917f09aa0f147d485c3054634440ac8137236e244c4c98a8314b229fc188808506de220a111c2bf057636a4111811e89a71a341df85b2898f0cec15f832b05fe2f64669434181721004291917f1ec2112a19dc2ff0daa0d0419d81c100260cac5eb82cf0206051c09884c7072e0ffc1c9864f162e170a263c6d5092222ac200852321f22274565449d81fa2a3c48d899d0cda255a24bc5550a9a148485f446786220214854443b8d06087c21d44658b2e2df222bc34b1b3911162208e63074d0b8e22283b105c511165b283ab1a2d10fe2b7842a88770ef43e7442b8c860994016441187620eac66a44058b860a8c07e8360874f0e9c1d783b516e50f0e203840912e10d9607e895c80271434009436195361034543430580420dda009cdcd00250c0635e86d50c950bee3108f0118ce2c1a15cc4fb05710b964ae8a99133a246c54d82a9010a184c5df42e387462d9a126c0fd12ba26745478a9b08762a52116cd891ec61d820dfc1bf167d07be59683b103dd07e615181df83be34520f7c3a3165d077e58c88b6838f19941ae4095988e10fa009c0950292004a09ec2ff0cb1004e04a801303f20bfc09e40c39a862a7c5ee8ce9195e323c0d783e900e609ec02b80c2802702540fc85c70b8a004c10d915b012a07e417f86590082383410585870d761b5c5f78a770982227c014841b06ca064668083a319ed025604a81c71c4e040c08980130c0208b40f781df229206445fb802322b60852116c095038e389c081811305fe1b5400986010db60cf40c88623049a08b40408bd6849b01fc5eb422d9cfa39fc2bb821483230cfc03f8421070606420e3c013038e0252115c3c70a11071e0e382ff0daa180411581ef03be0b3c025810304460cec11685c322b616045fb85e321f22eda116c6010c420d82111c2ff0c020aec322833f00fe07fc2108bbb04462fba115c2ff0daa180471386db06820cf402581030c8a0cfc03f81ff08422fbc5eb822387861d820e3c5bb05fe1b5430081c703de077c6ea81470d56198c7d38bf722ae178a0e3c5bb05fe18041168e270db61914025810308420cfa0dfc3ab1931025604a81bf05fe0b3c0a3830505c906fe04a832b00260bfc167804b02060e0c0df81c71d360d2c58b41c79b12455c2f481c71ec506fe17d822b0656004c17f82cf0096040c1c180950602082c10786031d362c5c3628e7f049a088c16281bf014a0b8c74384c11da60dc629f8158865f238c4a8893d0cde255a115c2ff197208aa180c2fb00260bfc167809518da455c1848d5f061e23046d2917f04561304150832f09fa0ddc35f8605054603f448d895713390bee195801305fe0b3c0258103070602547e08731045a0c7411191570452181410a802b073a0bfc04a8fc10e620c74116801306560b3c02581030706088c8ab82290c0a0b142088a771b0604dc0ac42299e72178a111c20f0c063a6c16286c501520a6204ac2ff0129086e6c4859d0ec1025618085c5044616142c0821304160cac0098bef05f6093404a81ef03be02f431583c30bc10256111820b0426))) (q (q (ReplayFast.packedGroup 6 0x76213ec32b0f4907660cf803a80832c1c1258004805f2b944f8821f12d900160ec8015005e37640028621235100166ec8021000a108402580471d4500166ec80210842011c0278dd903b2005401084210096010401785c318d2455c2b78f0121fe004c6b783c9119243e435d8feb0e9204e40a88203229e116458f889f14ca4304002402f805e076628286d31f5210840f38cbe823f31bc325402f83fe212c0178625051a193a017c1ff109600bc35d8dd90042108465f86d500fe36f4327862303b100be6ec801521d61b0430083051d36047c01791571076010478080131bba31a432a864b054231646de860f18de02fc52a82a30e1613040a0845b04fa320461b8b730dba348a13ed1410576258434e8d5910be38d43ff81bb050e09f43a28f6f0dbe08e241dc6010bba192a41cc4ed18e120d611d825c822304440f38ecc905f044489f482b8d121ab2414c59d1ec5031606291ae904f004c49f48238d9a1702139c2730585205e4a188119dea289a0cac4fd032a15340de8eb2900302ec72947ef86b60f245c883ca8fc30d6c1e447cf86120a446f042c981ba0b223e3c0b702e640021b3c3670756225a3ddc05300b22d621fac3f507e6340a096c2cf0096082c0968be28d5316dc35445db873e3d8c2ed456b8f1a0b3a096c6670ad61a44096802c87c70f8c1d583b11a411e7613382288bef17dc65b473d9c022324298415f8e7a461c0af47978a161f522bac1fd191514f62ba853d098d057e8a2815e8f270c6c2f1c5e30d1e29d23c6c68b0d9a3b5435581370ee9169630985a48eeb1dd470747858f0a43ea3bec6190d661a143bdc8d30b490c7e3cd8a2283c340e42214127824e07840ae42b7856e0c7a07ac43101e91d963028c330ec91de66198f008eeb1fac178476d81760a7c1cc85b28e8313dc50942fb8ade0bea145cdd305151cc66c5802c883714040b6841a833f1434198410182d604040cf41498e6205246034731836206d46144729a1122f6237fc24b1bc11bd6723885e8de3183c87143318af20cc2376c24b21c618b46f0433180260cc437680130bf638943fc87c10afe0dac7e68847078515263028ee70496210a198c03b041a19cc00885570496152436183308ddb1bb42fd8e250ff21f042bf836b01f91bb6009803b0dcb18048b880130bf638943fc87c105b215fa36dc085043e2eaa323c1f30c8d1b2e1258f1d0c5e1b0c01481728d8b3a5c49046b1859e455c4584685909244ac3df468386de4332340c3b90476179a31ac5150c6919c6897869c88870dbc22146598ade3b8a32bc4fb0785194e08b85ac8a93083c2a4458f8ab2163a323c5ed21dd19060528cde8c53033c6ba441b8c52106a31fc67b0f9d18de2ad8bf28c6b107c5f94631a3760e0c0b58f1c8c5f400c8dd83c885f30be448a462b85fe31921e1c3c31c5518a603e808109c5182e833860a8c4f109c771461189ee129c37f460d81523b8460f412d825a08122f4c5f70bd1178e4608dfb1f06178a26fc6bb09bd17a6660849b1c29178e0e282ea8bc313ec1f041f183c207c45fb45db919219422a9c553129d175e17881371c65174605080ad059245ba2e6d15b162d16be052903a8b5b12c422a45a98ade20aa2a9c55314a5169e08181130059135e2fc84d68b4b30e4457459fa00202dc6a84597861e1b0c60d459394a20ef451a458f8d06087c86d87108aa70aa44c542b58c12029c15a829718f9154627d84ed125d146e33385e08a130e1c87644e79122432226bc2a91e6913562ff85f71371134e208860c898f092c458449f907617bc42d441d8de222ba15dc2bb08390b16162802c893b269c0428924892f0dbc56e448fa12600b2002cbdf177a2c745e98005175d04161b98104858b30541624405996a2332201c33f00fe0e0c533802c83f743c487b81fa87df396c24d8e6a8787195c10043b79fee3af2126c24d13150e5e54c861915290e4e80080b722fd0dee59c825187622ca205bc0b704a21b0a1b2c36f16d23c8a1b0c16f1b360eda0cad01b032a36ea1aecee51bc10d061bf8d9f0bc1008e01189b90bea26ca19ecf630c9504f62bb8383027a01fc19f433b82de140421983c709c90cbe05d87ba865b10bc3bd4321957e186455d41c78ae2071c2d443018cca198c1ae42e58bee17ec57c413d84d20e0c2ed85d7015a04f204ec09d075e0ea469142c5878e0d7215fc61315810aee1b58369156d0ade204836084cb13f469d424d8622242a111c5fd0ab208063368c5c83cb05cc6dd41498372314a09ec575067e364c31b403786de2b02011c5f90bfa2be2009c02300261b5c09e401385fe008c00980370187002487d40378186008c01b874303ca04f40878fea8187052401140378046004c06186b10e86373409e86b9008201bc89b8e0d041e082c19c80a101522fbc16780290ad609940a585c51bfe16247e987610696171410082e5060200dc68642018b8a0f0c68680370752466c69e40c38046004c10086b10e86171c6e6813d0d721aec020806f0012081c89b8e0d04ee0ce4050830706262fbc1678133005209940a582b704463d3440880c3075e33ea111c029015202942e384911cda194c75242018046004c02086b1084208546348d790b8e19641678dcd0296080405380a501521ae435d849f04460934114839b0576027401b83ee856f) (ReplayFast.packedGroup 6 0x21e05280a70152327c29c8c5b174a2ea406c8b3f0062037464980ff010e326c20683d9018a325c651834d1fea09fc1e58099055e20dc84d409987b2325c649825304ae0214648804f03fe108420d8587213a193c47240878a72316c05280a701522e942ce4055993e015464c80991752021c62d83a30302031606e8c9301b22cfc1f480ff01520f6408a8c9719220d341e585c9018a03be3b9874c818b095c13c834d00b208fc0fb827103a203140da81b9189603bc60741d18dee20dc29541838262303a043c07300b20fa405f81af010e1c241128b3f07aa0f6464d8c97008621ec65040878302021c59f80db192609e464883a3022b0f6419a834d192d021e0d781810c1e0fa405f80a9161200c411287030f620f541ed83dd07b2326c64b834d1fea0cd42618c91022a146433e86ef04b2060c04341819946060464980db167e037462d805901fe074430b87fd0f12089607f877283a32cfc62d807301fe36cc37990e0830301cc02c80ff04fe18f475386290f12316c37b80d910b9026602a8c9900b2327c07f80d701aa324c62d8099193601e40c08ca304fe18f431441819936327c1e98c97193601e406a8c5b035e035c64980d3167e016407f81d1192209e437381810c510746024826b0842161c65041818b1618ec62f409981aa316c0d780d7192601641f480ff017e026437986fd0dee1dbc3c591af03023a9c6488343066a328a04cc0d518b606bc06b8c9300b20fa407f80bf0132104c753863b1942328c1128c91235e07443b88180844b0cd4169822483a3035462d80d3167e03fc0038e30830303fc06b8c931d4e328c1f480bf082618ec0698b3f0fc6162c62f409981aa316c0698b3f01fe02fc3c4877103a2035c64980d3167e02a413f8279194632442ee83cb06861f8c2c5863880ab01542328c9b06a602645d480d70301026664f805508ca326c1a98099167e036c0c0cc9304fe09e46518335192102662328c9b01320fa4054870f0de61ebc1ec8d6f0302325a387c0ff21c116761ea8ba88a57426c848446587aa0f4c5d48c9701ae324c13f846480ab327c1f480551752034c06b80d5192601a459f8c5b01fe02fc0e8c0530f121e1c37b8db30002019a034c0ff017e104c753863b194632842ce8c5e80ab327c1f480bf015201cc0348c0f00aa06e4387876707b20f5464b8c9b1ade0606261851908b63972034c0ff017e02a405380a10302316c06c8d99167e324c01881d100d21bf41ec878b192e3a9c232cca31c9632820e8cb3f192603fc84d90e10dfa1e2c75383d91946392c64b41818302116c0e843a387aa326a0e8c3d51b12326a0c0cc9f035e01cc1f480bf08ca074407f8887111e11e42a640ff81520e8c64e83b5075e0ea459f8c971932328406d80d301b20d2c7258c931752316c1cc8ca30a76116c13f80ff193e06bc404852b08fe015460740ff874632741da8b3f01b6324c1d48c9919420ebc64b8e4b194609fc1f580a906960e6422d80d918b614ec0698ba900e602fc0528eb9181e01540d581811c760f545f380ff19350e8e1d18ca08a570fa403980bf08cb1ecc1ea84c31ade326a1d1c3a30152222464b852b08ca39720c0c1811d3a3b22444c3b1167e2216069833691070f4c64d43a3837e326406983a31752325c4418ca087a317741e885951fed220e02183d5193621ee1a68e6e90e70d2465040ff82ea05e462580eb01fd21768708b3e90b72f9c2268348818f191401d90e5018e1d8462c8e0111920f2480280291b6d215e39980c90a76075a428c6cd1f651d063a0850d123d1d062798740909f05ac0918fa28d4f004c52644eb8cda172a14fc6ff1dce0a7c2494463800a2c1a222c67d0c26405a1ffcd1308c630b21a4c58706ed07c6369854b03e2378c00981951ba907c600981390c4a283209cc6d309d615340f8913706ee04e435341f18da613ac2a69137041e084c22281630b6a2c7c1ff834903e218e2353c84f06ee0e9a312c0130a9a1894369854b0c1e1a9c7198103217e251c18546258076189403f81f08c4b00ec3128de0909f0ddc2e1859d163d1dce37b90e08693005c012844506f20d2458f4139874e04e458f43f3955a0da453e413990520d247c48689085e04e424643a588ba0e947c587730f4212aa071c17b01c601d402c83f304fe027c38e8b8b02c9212e1a58e9a909305e45e541e983d202f22f1cba917862c5483f8bc086370c6c17985e2908700a401590770f8d20fe009803a90770094215482b896e20aa403c6cf1aa51e1634390268ef717e456147658a2a116238fc30315661e1482188068e171a1c2e046df883e14543ec46c1826e0b3a354c3031b951a6e34386a88d0b004c505429d8ace16dc343901f0e3e02ec14e8399164d16a622c867d0d0a183c2d48a950d321d8c3fc8df50d8116a622c867d0b522a3c54586990ff21fdc6fa8d571686235a2d4c68504d2183c22c867d0ab216a442f90191ace145434d85ef14f23bfc54145a995321dec2d446858b861a1436ac2f51a291b061898a89219e2a42342c013215916a630c85ef0d090ca634385b90651123e10185a884930bdc2b7868f059e09243b2804b091d116600989fe860b17c470342a391d22162063c64504ce4392035c0c700d50a36303806f0ca1025e30386cd0b76025a143c0e906a2300a020c0410e92)) (q (ReplayFast.packedGroup 6 0x60058ba90332316c0c98c4b035201d40ba80070a66033c0ea87370e761bdc3c58001193201641f38e3b00622cfc0df806b08260a9c7488c928063000464c83e700162ea40cc8c5b000e14cc0ba80cf029632741d4803e800300040188ebf167d00c60058ba90332316c0c98c4b0352001c2998175019e075439b86f70a0a0004031803100d609d483a8f511d220a9484e403186960ed464e844d2195002e00381750a660f6464b8031167e010c62d8049189601f400581bf076a0d2c64e8be50915002e06090e100161be464f87390e4101260218083000e14145d6404380620f6464b804d02ea001c0c68c4b0306010c59f86f307aa438464d83b5037e0d3464e82cb1b11010e3918e76807f019c0d5918f08c2003c399403187b2325c000814b0266050c01840358e66075a007c76f0e2e0e2c00781208017438437c87390301001e0058043000e00360248c9700023a5419b40078016012464b8337000e05d40c98c4b0352052c59f803503a5002e08b800b193a004c52a400b8092325c000800b001a00fc1e98c9b07f2078c851852e801b002c34a8c9d0092325c000845b1f121b441d7800d167e1fc437986f90ede1c5c3d08e1d0956326429d848318b6303c0e181c903ea0634625400b8d2a000464f80550d12002c01f8b3e8017327c64e8535193a327c22d8049192e00d41d9806918b612ac098879f181e36d438b800a80d314dc3d18e3080ab1a5464e8049192e01a402a8c5a80d3050c0988b3f181e0ecc22f845880ab012464b8537074a32646c488828093045c4394043828e316a018cebf02b90036000803e801707240de8c4a800f0ec40a58b3e800303fc05f80550086327404f8b3f00622ea406a8c5b0a76002c0068001000e38c464a86f9035a4462006c3eb07ce0f946518c99193611ec2408fec800f002c0188ba900d2325c0248043193a027c59f80d518b614ec06b8c9300aa0004588863b0c7a328c6508e831eea1652000c00b08b601a464b80311752035462d809f167e0154050800300662f9c0008ca3000e326436e8c0f090a11f414340078016116c0348c9700622ea406a8c5b01ae027c59f805501fe02fc2418e4b181e42740d58dfc8003000c00380010016116c0218c9d00622ea406a8c5b0a76035c649805501fe09fc753801f0f12303c3b8848307163262005c069192e010c64e809f167e00c45d480d518b614ec06b8c9300a6015407f80bf014a028404c8c9907ce0034651827f0c7a3a9c0058b110f0e303c0008033019a1c143518be7192a06a407482e918960d4460184d91fdd003604c8c9907ce00c45d48069192e01240218c9d013e2cfc06a8c5b01ae324c02a80ff0152026c718806b0002426c0628c9520ce3adc00684fd0da61552062c053035a033442b409b813232641f38031175201a464b80490086327404f8b3f01aa316c29d8055017e1be437e87390f1610e4650863b001a3a2c64a400d815202848338dff2266165426c800c813301a464b80a91cb901a60218c9d013e2cfc0188ba901aa316c29d80d71926015404c87f10df21bf439c878b00d2026c2b24031814202a402a80a70062316c5dc8c93013e2cfc03980530a1603fc05f8b0907aa0f6c1ee83d91936325c1a6902f1c92172462580c519460fac13f863d21c21bcc3b487050c3e06cc33d8e1304b605fc3fa40c580aa0f5464d83d9192e40bc2e480a10152029c0188c5b1772324c04f8b3f01fe0454648827904ae03bc1204031813e2cfc0188043193a015407f853b1c621be439c84d118960f6464b83d502cd027e0698ba901b2316c0218c9d00aa02fc4428c9707aa326c1a6911f1c92130c62581790352027c0bb816517ce039c033409f8a761c8c702408788c2019e0998c0e8087019c5d4804307b2325a021c0c501b2316c06d8c9300ce2ea4039808719320f9c02c8055017e02a402183d519360d3488f8e4906f2130c625844d03522f9c0bb80e30e3a328c04f8115184d031605080a900aa029c0438c9900ce031462d8bb919262cfc5d480ff07aa0f6464d8c97069a074402a806717520f5464d83d9192e0d347248c4b205e065c05080a9014e021c64c80c518b62ee464983e700b2201423984750cd2303c2ec81b1105a328a062cba9167e08940da87270e6e0f6464b80c5030313441ea8c4b02cf448464d40c58a6616bc26183d51936136c62581790352059a033c08700aa03fc05f80d3167e026464b80c500ce00cc42d8ca0818b01540438c9901a62cfc06a8c5b036a026464b80d719260f9c07f80bf01521bcc37d86fd0eba1e2c06284130a66060484e82b11d6e32520dac45b08ea1b7460741818a661dbc02480ff10f6326c53b845b068d03163b78055010e034c06a8099192e316c06b8c93167e32641f3805901fe18ec31e8ca31942031464a8e830b16165472784471eae326a062c313019a0ce4431409981aa316c06b8c9301a62cfc64c83e700b203fc05f80a9014e00d4650834500ce162c37986fd0dee1e2c04c863b0c7a328c7418633192a06b468d83d31922177464d40998ede387422d80d518b6035c64983e700b203fc05f83d30826326c2998e75189601d40d4888d235e328c1e88c90810f01540548ca108e20a3c46c40558152327c02a8535193a021c64c8ca1013220a41cf8d2b1b29026623b846f0e29) (ReplayFast.packedGroup 6 0x14e069809301ae014c065854d0b6a12d406f839e8197035406b809301a60334414405381c6033c02980d70b0e024c06986070da618ec2998fdd01e6039c75a8651019639840778d1d19aa329463d8079046609ec0d788a90eb22f441298e4481df032c75a87f107623a7a073c0e301ae161c2da80570c8a1cbc7bf80e706c632a41e98ca481cf034c06b858701c603bc04980f3035e039a079cd2107a634ba077cc8507a631ea073c0e301ae191469980d3019e3a448d680570e5e2ed402985870c7614cc382878701ce094420940e7819e014c29980e31d22015c3978bb501ae191469980d3235a1c14399856481c7015c30386d31c7a385c06fc0bb0152004c80440cf81ae161c06780570c0e1b4c5b580df1c7a3a441c440df819e2ddc06b858707a62daa06ec937077a24ba06bc0570c0e035c25d80dd0cc616248288db1041e41d43e340dd8c0e037406b84bb1e5a19a206ec0130c0e159c02b86d3041e195435f8b030959035e06980930a99033e06786070da601bc32a40d198aa212463b40cf80ae181c2da8e0d00de0eda063c0dd015e14c2049c20f01ae181c3698013012616ec39e86548127015c049801301ae142c06785b50d4e0344063841f1469033e06b80130e7a033a049c0931bd103768338b5481af004c02b832b01ae0374290851f0c0e1b4c72185810e5e037c3e740dd8a3e015c19580d70da6181c31c865081af1a347ef85670b6a181c06b8f9921620a1206bc04f0ace0de4828883a8127024c30786070da619440098b888127183c30386d301ae192c04985b51efd024e06b80e70a3e14845d3860f01ba38a401080e30da6181c32585b50d4e015c1e680931e9a42da049c0010b1a33fc04983d51785039e30786d30c0e192c2da88d901c6035c06e8e290d4e015c285839701a20e1c7d485030a7e0c8424c8d0081c7183c06b80dd002638a436986070c9616d402b839701ce2364071853f1f51038e071839681cf1b4c303864b00de12d42da80e71d02038a073c6d301a612d42aa82f5032a055a071c06f0299037610780570026232401d8e0101ba160406fcbe30a61037636986070c95035e30780d58c0e3af2068c0d115a9034e30386d3171a151c2a081f10ca2015c397820f1d520c22068c55d0cf62b242f886190fa9031e5288a350aba18645f9406794a228d431a8a2880af084c3698057051a35e406386070d7e13f483391d103e101760a582ce80af082c06985870da6019c30386510c1e16ec5ca80c700ae116483a820f0026211c2b490f9073e456c5068e250fee355c02e80d11dda0a8a068ce250ff619ac058c4fb0bfe1b8202ec85f2046142c4c882650589015e36980670c0e02c48bc865101a6031c2a3853f0a0a2e542b490f9073e456c299858707c6083c72280df17ee015c2ee86c280af39141bd81af0c0e15a42ba814f0bce3ad402b82cd0719015e269827b00ae03441bd82cf028207bc06a830705c62ccc02e40d586ce2e6c71d40b18da61dfc03386071d7a13f403386d3018e15a487c915b016204e2069c067019f181c05ac6d30ca9019e0338019003a1732033c6d3016a15a4322828d21ca031c0678d89002616ec2da8607036e41d414985c90c76456412586bf11920b0470084fd0fde02fc298860b1fea0f24349802905ea05cc16780010f760e3409b845907fe05241fa85e3051201cc382870d0de61ed487080670c3d02d606786070ad2162436982610169033e2b486070526031c8ad86d31e021d8431186450b1201bc02783a1019e02f45b680dd0efe13f428185311e5a36c47568a69061636ec33082e102b1033e30385690bce099c14980a500260b02063c01322b615a45f180c701a60c2c067830e81a7031c30386d30d7e13f483a81c5096a12446b781f10ec1033e802832f179e033625a854c818f456c2b48be300261b4c2908dbb1c3e033c19380c70c0e41d4009856922b62f8c36986bf09fa16d42ba85870d96391428180cd0d4e262c4e48a0d143a242c4a783690db5031e30386d30d7e13f483a830b038a15a48ad8be30026033c06384b501a6142c37a40d3892235bc3128760819f004c30386d30d7e13f483a85690d96140c2c48db102e6380432a40cd8b763de2062c4dd1aa103062b49003041208448ae83c70059027e122831d061902160428b0481371a2c83040998cea0bbc2c840958d9a3e22043cc590f9d01ae045827680d315ac345820f00d61aac35686b90b82061438f806880d71a2c16781370eea12dc1958069840e08341678103077e15ac345820f23161b8c60487a500d2400c4fe80951c1a00243064069859e1a2c107918b02960e344fe4067a1ba2d8a02ac22f000101365918423009e398a024c60f0925010e0098a12807f169c16740318b722142006c35307ee36246ce800d0fda36d40b9400d86a60fdc6ce837f1b120204013801901e6123421f8c3c80170ddc72884e680030004167400780de113a000c00d000e14cc0ba800b175206640c98c5b189606a40008c97019e075439b86f70fe22cfc018814b193900c6003800b1752000464b819918b6064c62581a90a6605d406781d50e6e1bdc3f88b3f0ee200c401f8c99010e387201fcd6f110500c60008c9700162ea40cc8c5b0326312c0d480070a6605d406781d50e6e1bdc3f88b3f0e6a1c94261912300cd)))) (q (q (q (ReplayFast.packedGroup 6 0x6a60cf801310f206a443e916509fa21c420388628353004c0be883309f617c40cf807900e601dc78b8613081a1f6c43887830d9e13f42a783e10ea221ac204871910ea19f42a5855b0f2d067e009887e831f1bc4038417d8026376443f417380ea01e42658e232189017e02f81a28243048480141559b2e155207dc7c3115d02468dd860504961ca2032c6130ef500f636087748023004c01e80a3144619f41078a4100ca1a9c71280110fee156c6ab85491491019601e82072356004c0518a2305ee2acc34582ed01ee1aa44038313142e1e6c51c403d802600f451c80651aaa1a9a032c03d1472261471287f90f82019452088af14920244300907505722412048c9851296019434a8a4b0b7e0b0c15482f51999019671287f90ea600f451c898512960cac1058213005e292c15491670bf240a4524860f0ad2180c8728be30476288c12e825f0d6a27d4041906f0a0a28bc7d18402807b261429980650d4e389401e87f91482082c8d5809121f6288a048c533007a2904109820b0cd6302c80c83130c1e0c2c0b089ad145e3c444d8890521663b2c524406586560bdc559868b01ee01940968dcb0416288c50b91ab220e1e6a032cab3009603dc34582f71cbe3934176831300ca3ec4216831f142d0196559804b084237642cb40418af2067c19881d90082019401e819f130200f40cf840712f10196032884522223944138824b0c0a3b9c78e8deb0bc901963338427085218ba020c04100860dbc3a081d9007a15e42fd815502e6264c07e903f150101060c7804103b200f42bc80fd131a436481f8a5c808317ec254836b02fa1a7201ec0411b9a00f2020c03d008230fc1984041807a374c129803d0ce617f42bc886f220231a478680410d32359c3fc85570f82437c2bf835f0e922dfc29386952326054c07e85c7203e2b1c0d440418bfa3c341298041000a2b1c0328308807b024401e81b701f624046b688fa81f7024401e8c830d3a1fe43c780fb0086402c50f40fb812200f4641869d0e8206dc07d818f141d03ee07d899b181502460cf82530af2443421088c0807b094c2bc803d01220bcc8878ace81231a5452a803d0bfa1a743fc87c1037e1ee46bf855718820dac5008a0311b627f201ec03d03b20cc41298463037900f60cf81b9081a00f404841bd833e06f20dfc6730e8217f471541bd8bfa3c3451c818f142d06e60cf8a1b031e28f20dbc175062217f41e187411b9a0c442fe833107863c3471284f50e8217f43fc87c10afa155c5158627147106d60da85fb036e06e41888656837306d448085fb1e1a0cc4279818f0786396c4fa86731c4a1a3c0088fb10cb6132447f41b7836a0cc42fd81b911d619cc279818f036e38aa0dcc3310bf613ec1e1918d031e06de61f8e5a836b260c2ff893119e221620d9c07f010202b40578802834b06c463583731f320aac0d241b1822e12c422a8425036606c405c81290922115c24641b39e8e11547cc8da1036207340e18a9283633d1c61f8dd308aa44440f241af8ea212ba0d6d147005906a669683b1170d066e2de81de833342742788826832710b46a8418d8b0e3cf2076c56f01da17742d9417b88823e441d3416386de29ec0b1413d832603fe0cb80ff0dae07cc09e818c81ff03fc0cd88cb02f6126c50c417b831a06645518e2502f61fe20ccc8cb031b004c07f819a827b0be40ec40ff81fe04f42538458827b03fc09e8197005e17a40c6891d10b20c44107899e81ff065c01785e901fe04f40c68199086e083c1f786d70c8d066624d813d0332083c3624199832e00bc2f4818d086d03fe0cb802f027a06342f480ff0936248c10789a5062210da07fc02f125600bc335820f01fe26ac4ab82a10c56204209ec13d032f064c34a889e8327045c6e68e33007506360c687490a1a00ea09ec495027906360c6819309f613b44934193831a128444a418d80262a7424a8218830b1d9453e4183904e1a1415489788303455c3974135988a343409a8c0482ff21dc385880680af3b5402b417b8bf61a0a034c2f700d105e64fe8409143505de36784b91ea505ce2538d76825b2ff4096413d8e9204f20b3c4ed1b0d03068ad80c082cb19e426b416389ee110a0a7c74905150536283882e829310bc118413d8a0a145a09cc6d3080904ae27b8364824315bc09e4115809e058a07fc013129903ce25f829481df083c06e404d8c0e3f7c14e83730099039e3e98d3e81cb0a7c77382b50dfd038e17b856a81bf1b3c18c40dd8026281206bc813220903562da82fa81a717c42e940cf8e221f746d740cd9bf21a0469a40cb86560cec5f240b1862202c2049c2f705fa1c7c411882a80cf0c0c40640578d9a16e4300862114d6220432640538c2a4082028c55b103100be3038cdd005e015c3038013041e0cac01d884318e900be8b980d70b6a16ec04980d300ae1a9c010802f126e246c492892f01ba0da418287d70f22032a017c0d70b7645cc2da86a700ae014c017801314a100be2f8802f155a259421d89e2805f17c43d4802f07e60da41de895d00a2275a017c5f100ce00bc31f80130b25019e2f886190aba0ef41828df3019a1f6c0bd8dc080a7035c2dd85b500a6024c02b801300cd03361de909f1e520c12033c6a70702019c54c838702562b52033c6a70702157430c812b00cd032e07284950a99) (ReplayFast.packedGroup 6 0x1e9401e820b005e1b8c60482c30306331c5a78cc5198639141f682ad068900f600485c718d2368c01e813f0d7d016e1678749004a004c01c884701ee11640008009022e130408a889f0e8233dc33e815f178e0f7c7c2805b093900e60008009004a209c00982cf041e012c2e185c7040e1a3c78482ed01d20cac0e5802d11320efc7578779209e16cc09981370c8a470466481f1032e2832000c065041e0cac049868b00ca0b3c025803905da0cac10382f101d2072c000820f001200944138133234e1d243c685c11132149c532917f16be3c74225901280731a2c032832b040e00248d585990cd200e420a8025041e03740188e610492215416780f70026058c03440658d16004c03282c30d9a3b543558f7f0bad0196012806d01ba0024413801305a20b3c0258421042a397c0fb80010f1a170434281830b1632c411382810e7e1d2c11e8243115e1f043f3806480db0cac0968013030e0b0c012818300121a2c01282130416160460b8d550a4e2994665403d804a004c42385eb0c0e180406e803d0786283201ecc69004a30d48da88951f62062434785a880130bd41678103009630fc0468025007a002404d80131a1a01b41038865141a0efc4af8a9c811b00f4004809b0e920bd40128013014601b410782cf0b52174429e840a80db0b0c0c18ccc807b009401e80a308b2002404d82f5002630fc0018d0d113e00bc36981270b5202fc3008b911a0a031c22e8d10807b30fc17a82cf0d1e002404d8d0d007a081c107918b19f630247808c3f05ea0b3c025832b011a04f415d403d80120bd468682cf0206012c61f868f01360cac04683bf113e00bc72f8c69203d002606c800905ea175a004c2f5001200f40fe80d9059e30240258103026e051c195803f0b4e01b43d288b512be0d540e38b2b2382056201ec0d905ea00f206cc2e705ea0b3c347868b0d22198c17a8025104e004c0a58117026e051c84e84c105d60a4406c82c304e6083c3ce819a81b31a3c3458691004a004c01786d30b521dfc05f8370804b0bd4012408da1f6028c0fe803f085500960468025071a0234012800901b60364167813302963c2404e80f18b8600bc2e240db8d16399417840d99c1a002487d8a77011a009416781330296045c85a8190811b036417a808d023a009402791cd1c6603dc08b81371d0a1a2c34785c301b5036604682f51cca023417a811d004a036464683510d160b3c07b813703f2036e6828b61075a04d206cc68f06a23232046c08d0d161a3c17a81f900060bd40128452811b0bd4178832b06a207f45ff4025804a0cac1a58bff0696009c00d832b05ea372c58b837c804b02341ab835506a6007401480250056004c17a87491d5e257c3d2868b11b23d8c1cf80a91c1a0b3c27880d90b86083c3b085850726137c2ed408d85ea0232061c42b0ace0852046c08d1c1a02a40618398811b13c404680f101b636542d18b6f08fe39ec6e582cf026204dc2a6822081b703c406d85c281e316c43668ed51bc60e7423c846f04090236278808d0b82036e1ce839b015e04b2046c0db09e216c46ca85a31e120cac23f91891b1237646c680a9059e023458d40db89e216c42e285c70ace168c0788cb281b31a2c2d085c4807f15c401f40d1a00a021a05fc39f1ec60cf405d80a905b502860c0830880db07f40258c1680bb22c40ff842a80ab20944bf4039841a224201ac30302fd003e10f800d86060152001c7431c1a028405380a5015202fc06d80d9001e01b4167814b0266000c1298fbb03fe3b94210884b0b4d000e63b8c2b1a1a14ec5e5800302ea034400683d51a11000e0d58831231e000c01c873719f61c6c2cd8e5c801f341470683e701b231dc05f805d1a1a14ec1d482cf026630ac23081ab001e00d20bec26d084105066098141195d03d60b580f482e705847cd40c182de001418740799b5e1f343e88df5103e235a03bc013036101d6289861b10bd01ce2f687bc80e3004c038807300ee01d443e8079109a17e442082a91c4a1fe43a9825e80f301d443e807100f201dc06087f90fee37d46ab8f1710f23b9c1898763114a063a060ce2500e101d6060802f10ea1b4c03a88330a0a01c43bf88791c4a3b7c79f40c180e2030443a804100ea1d2441940c180ea20cc0388695004101d6038807510e200bc43a85fb0ce638946b380c10fee156c4268d570a9221e203ac0710182213403a8867094a01c410788750ce61dda03ac17500e90306038866b00ee37e203ac071041e30fc198887480e3004c0be8071109a0c44039807700ea1cb43aa826280eb05f40098071109a0c4403a8073033e03dc08b818b09f2219a038c173002621c410780c100e205f40db801300ea01e40398875035e17ec768836f03521eaa0dbc07509de4354363419f9baa067a038c07500f201c43ed87ad01823b4426781af833e1b3c0098867035e21aa060c0c1002621b2038c19f00f201dc10781b71e2e1754468832900e106de0098878835f140c0d7417d82fa004c41941738182067c0be801300ea01e443684cb0f561f4c0db88791dce131c1898ab302e6214a0dbc0131e7e083c43a40c18026030443e840d036d06a63c085e08183004c0cf81a9036e1b34302875b10ce05f441984f500f201cc060903f10ea01c41b785591d6106de0d48605033e004c43886cf22d9)) (q (ReplayFast.packedGroup 6 0x38c17b868b03f628ca045c9c100f228c477380e506262e745194089841e01be03780758622004c4bf406f802623fa008ce250ff21f044578011063628b2008c6b31c4a1fdc6ab87f91bea1724107820b11ae167c823801080d30b4401d806f0c020cc4481866b00ea260c0da8df9047601a203acee7049640140688c7c80df0b441988d4f007629140378ab1148901be67890d50dda46845204069805e337483a859680a71024001401f8026253a007c2bf157d000e007801f00061b3c18184bf0d561a1c02940679b4a0c2a001c0010026007c0338a0310ca01a403780dd0006017682784b71baa0c0c2d38f890226040c2b986bb1cb2017202bc3031055000e47c84f5137619fc00f84590a22000c42383290dda1a147048a0880071164288866d137619fc00f86870006015c34285f51caa183c3098a09091e453202bc66d0006007c36685b900ae28242f7809a80df000c00f80670b6e159c0ce886500de083c10580c280df007c0338003164616dc3439195197501a66ec801e80cf003c029c013140d003e009858b003e0004413800f1375000e033882700061a1400f80e300a6182430085eb12ee265c03c899880cf000c34286010026282441380030d0a007c0718053009a037400989bb019e281a029c01f00060ca43424003802600048c988270c76019c02985c100d2000c139909c80d30c0c00f4053803e014c1818573065600fa029c06700a6004c504801f0d0e004c35e8605060600048c982cf22ae424c6f0830918d2012c05d862d0eda3964792406780a6004c3018a0880a7004c31d86bd0d7217ac00f861300a603743a881830fca281c35c806880a7209c3098001002617ac00f89bb0cfe01e40198a070f861a1c20687e9140605dc16c40258112022c7738631185d007e012867300de019c00f86b50d66004c000807506c2024c30180210426082c34281830d32014c5008a0720de0acc22c4093800201bc033802501ba03f4020860120e901d6000801300de0a7c033406f803e00940098001108e0cc40774067804a019600980010075007e0008025003e20fa02cc6130065007e0128059003e000407e401f80b200943008001003d016601280130002083c4138979137619e402c868509ae2de430787f921ca1d4c41a4059804a000400989bb0cf2083c4bc802f0042280c47c85ff18910026107800100260bec00440338fae20747619184804b004c506401f81ba01940204009801200ec74d835f0ad2181c335804d004201640268021001200ec74d85690c0e0d7c335801f12f2033447c401f801200ec74d85690c0e0d04117802f1c4a1ffc3a280251472270c876821f070a08dc1da801e804b002401d8e9b06be019c004804d004212a40128075003d009601d8e9b06be15a433586070065007e004803b045e3a6c2b4860706823f0c10f8509059a38d45f48caf02820a840a8815301c214a4012861d003d016647080cd127500963358e9b06be15a402680210012181c012803392ea033447640258ce63a6c1af85690c0e0d040338e731f86087c42f87630fee0b3404c8e35195a2d1c5f481bb062a1d7c32e855f0ac201641f8803301920b74070802480cf19ac2b4804d0042181c4c280cd12090136071804d00ce38a4200806e809b019c0268dbf08e2108a037c09700cf004c07185bb0d9a39c40498607041e01340338b030c95019e03384bd0b761b34738804d017e024c037820f1c0215a410e8e9b1b7a36c4097830302b1019e2dd8066812716ec30386cd0ca9023605580af0a5d01c60098a2280b7016c0bc406986061a6a02dc08d00860304508850f00e2287404980690146016c50b8e7310be347c3fc860f06261e9c3b083b9166e132a060c071143a024c4bd866b011a010c06088fb21ea3d12051c09312f601c450e808d00861d0402d8a19224a17cc80c885f10b2283c285850f1cb61e6450840938126083c50a407180b6285c4a080e300e1026e3de883c8127024c051809b143202340208a1d01ca376472d40a3811a016c50b85590e8217ec100409b8bde19b40468741115e1f0c370805b0efa285a049c09301c62872049c05b21b2285a046c08d143a38943fc87c1005e285402d8a170ab217ec2be408d80b6285c4a08d5500e3003c4de406d805e01a450e897b142a016c50b89410e221efc3e487b70e8e27f400089bd043e11a42c78701046a283c1c083ad0542464c2598377028901a650a897b0bfa016c7868a1680b7016c0178a150652287433990710dca2862032d0750661016e194800100b628547ef835f143a083c4bd85670c0e19ac01d8463019a23ea02dca1d0002010201ec24b2376400c77e87e0807301c43d9402580e21c1a00fc071003d000617a910b0072471c004803903fa0cac01e868f0b3219a460b88912176009400480391cc207f4195868f0b3219a44488c17007a00041ad805b062601a416780f700ca037410787490725019622c8065030a2a6433e841c80d300243bc87610b8d019622c867701fe359452f867114f1016e3478039001207f41958599182e1a3c1678b2b06161d248bf403d80720004004803d041e170c103820d0b320cac4af403d859e00e41958395009607f406187ea807343ec3a480130012000402d80f10d1e0cac784858b007200941678c3f0226040c0998131022a) (ReplayFast.packedGroup 6 0x3dc09a8010826f02d4185406b80d6218209ac135026e0b520a3c12d0236051a0b1c2cf041e058c024823b0496169403141638d860c3c075911c82571064095415f8136352c0644159809a02c20a9c3b91e0203fa001c3ab0005053e261852c829b130c1e7401189c200420a3c4e300210516272801082830f14008413f878e004209ec3c1002104ee28e8010826f148c00841358a4a0042097c171002104b60b78010824f10cc008411d886a004208dc5010021045627f8010822313f400840f7885a004203dc67d0dbd0176195805c807f15cc01f402580f6009206fc4f703c1035e1de851501ad035607b80df08da0352084c0b51dcd041e2f980a2813b0274001410582f6000a030c419092d00d60308034816b02d407dc013017d02d608280fb016a182483a8d2519ba00bc07481071d7a0c3c6a885950b85041e08286090da600bc024823b0496018c7238bf8816b182405a40fb820a182466e802f0092349400986410476092c07480630fd21efc3e580fb170904160828325057a004c04341058c12337483a82b5005e004c19382f51c6606047a740bf8186101c0014063802602fa004c00900c501560048054801f002400740498012012201cc0090071007e004801e81ff002435340fd8012042207dc0090b2503de004855081eb002450e40f180120932077c009056d00de004803681d3002415d40e580121352011c0090045038e004903c81c300242a940df8012322206ec00922d5036e004919a81b3002486340d5801224d2067c009093d033600488de8197002455340c980122b5a063c00915a1030e0048a3e8183002452940bf80122942058c009139102ae00489a6814700244c5409b80122bca04cc00913f5025e004890a812300244a7408b80122492044c009158102160b6801080e70e0c04840719e220042037c68f007901a66e981e7027612ec0a682df022101961b4800280c727ec81689f880ab2afc00786368093004c52340398bd641d4172403599f233d42628c4e80632c7c001400d80aa0124194800d0092015407189bf128600c451286b3006900c60248039006101260298a26806b01e4038403180aa00346ec8e6a801b01540188a27006a00c45138055001a0ca4038400d9286087c2c582d1001a015201cc04900a900d607189be806318ec0188055081a00d450f403180aa1aa402a804d144e019451285ed10d2016c33784f71de61f4c01c80710b6e00c4031403980e6206c30985ed209220e47038f6b166a0a0c1dd840d081e06ec01c406580aa013403288fd041e3914034897d0586205c042406980aa01345138943041e172c4be406580aa013451386031de2018e2068a1e80ab0024514404981c60392004c0010011010609284870e6100ee10d822c801300ec032856906561a5402080090b0e012406a82130416224408b85ad212d012601d80410012161c08d80650426082c10780130d2a000c16185c50092015433986990ffe1fec3a280691276239c03180890d6a3bdc08b8817171e41bc00840698ce61a643ff87450ff6083c1618587023619ac0348ce5227a2382034c2a900c501562c3811b00a9018e2c384110471015633986990ff6083c335898901622422004c0410076082c10980650c0615a4195820f002619ac74d800921620d7c082805313120334484850708d5012630182b3043501060098673000600ec107805b094e1a5c3fc878f00821a540248065041e004c00185f7041e415c30880110812032c3ef40418076084c107801300060b34020801100b601542fb8611081245a43ef40558006004c01d820f0d2a0126010802f1c4a1fec33580490162101c4c04049880e2402020ce250ff21e3c009800320ae016a01dc003007638943fc87c10bf60dac2bf403b802600ec00189c500d2053c2038a368077004c001804900b638943fc878f00760d84020404980d22712020d057002100ce1c6800280631a1c06f4011802237640458031002200cc0108a2c806300cc037808b006200ec300801120ea0102019c06f0066022c018803a806700cc0458944806701bc02480330ad2456c018808b13822de43ff8745041e0154161897f0426082c11c823502ca018c10b821f0c1e28bc3b08b4d0006161c0618d8909a501260458a328067022c5198031011600cc04b8054806700cc04c806f0bea004433980491e69026603786730d321fe43e0808b12fe15b400140978022022c14f409386d6000a045c50d002101d61df810701e900c63a48011800601d4018808b15c600442a8836b0bf6363a018c0030116004435483030126125404b8499094602640188ac50e9e2b6204cc9670e9e25aa018c30300020264018809500e2003410f89e48133000c1b6830302fe1d046c88ade812f1aa4009805a81271aa4009805b002623fc27c8003012600442fd83d68127004c0458a2c80ab0154519408b8026022c0298a32811701d4026806e80eb01d40008330811319ac89e40758002004c03a806913dd01d60098e250ff6083c47f897f0cd602c2008c011011200ce0098a2c802300cc008806f802628d2008c089066201bc3588793002228c2037c2f5066100ce0008013011228b403a806f0dda2704518867f011628cc30980fb0065022e194807580ea004c5174075802623fc009894501121acc03a8a2d0116))) (q (q (ReplayFast.packedGroup 6 0x3c46b1401f803e00843468f010ade2c1c3348001040603b2010c02101f5009600980a2804303fc00f80d5000e00bc06e9179009231b40888559004240ac078820080430354010876b0f8a009411180aa804b156479140218ab204ac04583110155007e031832b003e1334024801301e2035455440179b56005c05b911c803f004c00380ff00c6007c083800101e20084031807902b1008603180d518da038c3b580e70fe500760288062800f001c03b401b8cfe0162003c1170d523e6407780070b0e194a003c1170b5a12c41ba81171f323cac35d81150b06001c00d868d19da00740a781c32179007630390b1084a30fc2468489008201fc05680131bc1006e08b8f2b0d763e6430390b10d52001c010811f0036055c0ad849103860ccc32a401b822e181c85883751e5604542c18125003600748ad802c803b1aec721401b815e042a00bc0271b5a07fc361911c802b1b0c88e830e8023016c07e80650879003e286800b00a60302005c021000b002c28680370072003c00a8011001614340048025009217f40028309061e0c4c0b080c30a1e158c5394015802a0464167804f008e007400b801b0a0e11440a88a8c802b00240058015065600e4007802b042900e6004800b002a1434300803781861034060402b804e00ac2bb802c8017004c01b832b001200e42829179058603840f3810f197e002c07485c719b100e60048068805b00b4127833f0bce0fec5c54037809200240598495006e003c35c812d0a0a0cac185830f20020a5c00d881502aa06845d1813b0a9500de0048049016612540f6803700c60ef40248009001a00e402a835f06de31ac00840559f9e030201cc3bd09da156c2828dcf00da10641b7806101be05cc758403780c60ef427680490ab630443d587d301a608ec79340359716200a012c50d0012028a008c50d01e9003e096832b02361afc012803700720e440078011023a0c2c187802d052e03e2008c11b001e0e440088545006900e60048daa806f422c83a8009017204ec0a383b902820fdc1fd830b1b76018c06c9001062638fc7cf80fe804b046c0048015006e00940a08147028a100428d4037a1d60c3a012c11b001200540078391004a00d68c181010059009608d8025028e070c736402580120054012811b001e0e4401a918117da00b4802830f010a04742ef8fe3034d00d605e81c1061500960ed81e8801f049c09f81448013002416b850d0a0a0cac007816902d600d4183803700c6181401c8323004a39a41648cbf00870e0c0378228807318141958f21101e01aa01bc00f0012143401a8313025a05841078049000200dc01c81a513d60ef4309872b1bee2b8201cc55b0bde184c1de8df300b500de00780090a1a00d40b48001064e0a6c2e482d7065e449c10780490bde0c4c0b5812d02c20cac01b83bd1f3e03fc10683bf210900de4e580c8806b002401a8037082a374201bc309001e04b40b0820f009208ec12580630ab600da01ac00f025a0584286820f00923b9c18480630476156c01a80379fd2034a01ac41900b5003e1858009001e00dc10780491e3a018c2ad82d70a16010c1958035082a0c3c11d824701a622443ed80550f5a059a01ac009001e00dc282884f006900de0e7850d065614148c186e9071e07ac2a18dbb185e0ff4018403580120b5c107850d001e3c740e7850b062601246dd806304fa0c3c11d80db0d91003e004800f1ba200240f380350012143428281a1006e36ec0418009041e00e40218049004a0c3c031823b0ab6034c3ed878309da0c5a01bc20f01d100d600481dd0012141409181a0801f3c74187823b0cce1994189804300120b5c107804900e2017c217834f1d5e10a403980370c1e003c2d9836f006900de02480630ab6033c11d85cf0fae1f4c3e1881f00ea00dc2228649019501d611d8bf880e7018c02480ff01b619ec453405f80120cac187824704d6141402f407186b20532021c00906561414185820d109e0c3c0d68245024e0514008813d039e2e8c8468bb08013002409681370012046c0968073013e112409a8043028e0514046816c808701c41898009025a046c039809f089237ec1078049008617ec03183b90102338c5a08f9f17b203fc09e83f902ca02143328667035a395c2d94071801201c2039c009023604b436c86bf0616083c02480430bf6002408d812d062601cc123826f0342068c75981c100f6051c0a28e6d024e047403a407b80c60ee47cf80ff0d1e0d6c82d83cb010a01d60868d9280e704b41874043801204b478e400980123c740048137041e012403185fb09da010c00480cd0136143c1de8f7b01fe01cc04c830f0476091c5c287db0f5a08340af8075085501ce1de850f041e01242ad866d0cfe01cc32f8fd106161eb418988212189010e004820f009201ec031861300fa0ef406b8ae1018e1f5c6e987c30c92010a03ec0630c26083c024850f061e08ec78186c880f73c74004c50d0012030a039c3bd0fb201ec20c80c91ba60222004c74902e205ac0b0807d041a002414f80731dcd00262748063001205dc40d87a702dd05de287905d02eb004c060417182c205c4084806282e3083c02484ed016a156c0b787ab0fa6233c069416f877a132c6089053018e374c021416d824e047410681ac82cb046c04f8449026a05144518010826b) (ReplayFast.packedGroup 5 0x1a9435082cf009612dc081800723121b8c05d81ff1bc1001e00280090d4a0b3c0a586a1000e00ca004c0050026000400483031bb20042004c0050656004c00086a9060637546ec8103001201341078785162e161c2c28581065a0034007835d0076005435f869f06b60a640548e0d0015005600286bb0d5608ac180400d800a37540098001032a3d42004c0051baa004c0008009032a0014354830302fe0ddc367874f1baa03cc5cc8139028631a473d8032801300141818dd50206044c6ec86a9002600048c9832b001e37840ff91570b4e0024355818d02921b8c36685c1007e30ec0198ee11c1900260028dd506560c0c00080131bb2003c6f081ff0b4e455c089817d001a1aa433286631af60d24004401180221a2404a805d025217046dd81931cf10046167813302623b6c033400f814e2f14706815c801b004c00080d101410026002869f0ca2001434f86870d1220a431c8d730601001e226818c800b0014003802f01f5001e0298174800b001400380090092001c0078007014600340038096801b012404980dd000e03c406a80490cda0032007c0a3000e0304003809709d60242005c1050b0e00c2003cdcd0026016c0078097001e002c00b80d5000e028c07880e10cde1adc3ab846680170024005400d844634d40a9801c8017016c00580f101aa005c337880b0f2a005400684170021005e00b85ff0049005e00980088007000c5b04009800e002405f8111058d002600380b5061208ec00c8161041e012400b80630ab6002406a80d30fb61eb480a90530042003200cc137000d005e08480078012001c00b8f1d003203ac025801e8033001c00c8e690496005c7ea8ee70c0a06cc16782e11002200c1ad840a8033001c00b801900360b3a00fcf1d04963f5463c860503660e0c0908229018a196200dcf1d04963f5430281b301d601140214019800e005c78e824b1faa18140d9800900360064014812f011e02a401a401b9dce0b8401e80470705005e00b90050012001c125860518fa001c12587ce802f3b9c003c00100c6030400b820f019e001c4f5820f0092156c3898058802f083c00d804900c6156c06780170f860b642bd401b841e006c06d82690b7e1b5200dc0c10656002420582f51dd2058c09340178182006c0584015801e004c00f80c1003e0054010866f01ca005a010c00700b5005e07080ff01aa03c43b586eb1171005600a85670c860cac8278b16802b007c06a8049002a018c00b80c104aa028a00bc015209e1a3419580170cd215cc2d38e26802f10c400b80f6802b007c011800718da1a342b786430cd203dc00a823b22ae0bfc07080a301aa)) (q (ReplayFast.packedGroup 2 0x1aa408180031c1a052c0528a770d5e1ab404e8dbb0d7619947a588a0800700141818009000e000c682400d800a001c43b400b9bb20012004c00506060014003882b000a0b3c0258007002600048c9832b00121a1c1cf8f9101523834043819880133abc8be9189203a02e468c85aa800f001400980010012) (ReplayFast.packedGroup 0 0xa001c02b800500160024003801300020c0c167804b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26347 : (runProg 6 (evenMask 217) (s26347,get4 s26347 0) p26347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h38 h40 h52 h63 h64 h76 h82 h84 h90 h93 h94 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26347 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z5590 u32 32) u100 100),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u71 Z2023 71),(R Z7156 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5688 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2232,(R Z7466 u52 52),Z2232,Z2232⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z467 76),(R Z4984 u32 32),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u90 Z1433 90),Z5869,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2384 126),(R Z7750 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3373⟩,⟨⟨Z663,(R Z5240 u32 32),Z663,Z663⟩,⟨Z1765,Z6878,Z1765,Z1765⟩,(R u82 Z2590 82),Z3675⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R Z5619 u32 32),Z932,Z932⟩,⟨(R u57 Z2097 57),Z7247,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z2852⟩,⟨⟨(R u71 Z318 71),(R Z4502 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5755,Z1182,Z1182⟩,⟨Z2250,(R (R Z7595 u28 28) u52 52),Z2250,Z2250⟩,Z3105⟩,⟨⟨(R Z515 u12 12),Z5017,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1585,Z6733,Z1585,Z1585⟩,⟨Z2434,Z7800,Z2434,Z2434⟩,Z3430⟩,⟨⟨(R Z702 u94 94),Z5270,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1817,(R Z6936 u28 28),Z1817,Z1817⟩,Z2647,Z3729⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4139 u32 32) u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1047 u29 29),(R Z5638 u32 32),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2160,Z7279,Z2160,Z2160⟩,Z2908⟩,⟨⟨(R u7 Z335 7),Z4631,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),Z5786,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2289 u100 100),Z7684,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z582 76),(R (R Z5117 u32 32) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1658 u94 94),Z6810,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2484,(R Z7838 u52 52),Z2484,Z2484⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R Z5435 u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1908,(R Z6993 u28 28),Z1908,Z1908⟩,(R (R Z2715 u84 84) u100 100),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4422 u32 32) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1100,(R Z5669 u100 100),Z1100,Z1100⟩,⟨Z2198,Z7423,Z2198,Z2198⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u1 Z389 1),(R (R Z4908 u32 32) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,Z5821,Z1374,Z1374⟩,⟨(R Z2344 u125 125),Z7715,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3321⟩,⟨⟨Z599,(R Z5151 u84 84),Z599,Z599⟩,⟨(R u38 Z1713 38),(R (R Z6846 u28 28) u52 52),(R u38 Z1713 38),(R u38 Z1713 38)⟩,(R u57 Z2522 57),Z3575⟩,⟨⟨(R u76 Z791 76),Z5468,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u38 Z1949 38),Z7061,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R Z2766 u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z897 82),(R (R Z5594 u32 32) u100 100),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z7194,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,(R u126 Z2813 126)⟩,⟨⟨Z287,(R Z4478 u100 100),Z287,Z287⟩,⟨(R u7 Z1148 7),(R Z5693 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2236,(R Z7472 u52 52),Z2236,Z2236⟩,(R u121 Z3047 121)⟩,⟨⟨Z473,(R Z4988 u32 32),Z473,Z473⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z6409 u28 28),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2396 u102 102),(R (R Z7757 u28 28) u52 52),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3385⟩,⟨⟨Z676,(R Z5244 u32 32),Z676,Z676⟩,⟨Z1779,Z6894,Z1779,Z1779⟩,(R Z2607 u122 122),Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3923 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z5623 u32 32),Z958,Z958⟩,⟨(R u121 Z2117 121),(R Z7254 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2858⟩,⟨⟨(R u71 Z322 71),Z4566,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,Z5761,Z1195,Z1195⟩,⟨Z2259,Z7612,Z2259,Z2259⟩,(R Z3119 u122 122)⟩,⟨⟨(R u76 Z526 76),Z5025,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1637,Z6744,Z1637,Z1637⟩,⟨Z2449,(R Z7813 u52 52),Z2449,Z2449⟩,Z3446⟩,⟨⟨(R u7 Z707 7),Z5281,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u40 Z1823 40),(R Z6961 u28 28),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2660,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4171 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R Z5643 u32 32),Z1056,Z1056⟩,⟨Z2171,Z7304,Z2171,Z2171⟩,Z2922⟩,⟨⟨(R u7 Z340 7),Z4662,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1233 u84 84),Z5794,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2318 u61 61),(R Z7693 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z586 76),(R (R Z5121 u32 32) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1680,(R Z6819 u28 28),Z1680,Z1680⟩,Z2499,Z3517⟩,⟨⟨(R u71 Z746 71),(R Z5441 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1919 u102 102),(R Z6998 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2719,Z3783⟩⟩,⟨⟨⟨Z164,(R Z4433 u32 32),Z164,Z164⟩,⟨Z1105,(R Z5674 u100 100),Z1105,Z1105⟩,⟨Z2212,Z7436,Z2212,Z2212⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z415 65),(R Z4925 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,Z5839,Z1386,Z1386⟩,⟨(R u62 Z2351 62),(R Z7728 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3328⟩,⟨⟨(R u93 Z628 93),(R Z5161 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u38 Z1723 38),Z6852,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u121 Z2538 121),Z3620⟩,⟨⟨Z798,Z5475,Z798,Z798⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7105 u52 52),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R Z2771 u125 125),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z909 82),(R Z5609 u32 32),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u40 Z2047 40),Z7220,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2826⟩,⟨⟨(R Z296 u102 102),(R Z4486 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5698 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2240,(R Z7568 u28 28),Z2240,Z2240⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z479 76),(R Z4994 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1520 62),Z6716,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2407 63),(R (R Z7766 u28 28) u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3412⟩,⟨⟨Z682,(R Z5250 u100 100),Z682,Z682⟩,⟨Z1791,Z6910,Z1791,Z1791⟩,(R Z2635 u52 52),Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3967,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5628 u32 32),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2125 121),Z7265,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z327 71),Z4582,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u32 32),Z5771,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u76 Z2272 76),(R Z7633 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z573 76),Z5036,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1642,(R Z6762 u52 52),Z1642,Z1642⟩,⟨(R Z2453 u127 127),(R Z7821 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3458⟩,⟨⟨(R u7 Z716 7),Z5296,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 Z1831 40),Z6971,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2664,Z3753⟩⟩,⟨⟨⟨Z88,Z4235,Z88,Z88⟩,⟨Z1072,(R Z5648 u32 32),Z1072,Z1072⟩,⟨(R Z2183 u122 122),(R Z7355 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4683,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1341,Z5800,Z1341,Z1341⟩,⟨Z2325,Z7698,Z2325,Z2325⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z591 76),(R (R Z5128 u84 84) u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1695 65),Z6831,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2504 u104 104),Z3527⟩,⟨⟨Z758,(R Z5447 u100 100),Z758,Z758⟩,⟨Z1923,Z7009,Z1923,Z1923⟩,(R Z2743 u61 61),Z3789⟩⟩,⟨⟨⟨Z194,(R Z4443 u32 32),Z194,Z194⟩,⟨(R u82 Z1114 82),(R Z5678 u100 100),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2220,Z7443,Z2220,Z2220⟩,Z3018⟩,⟨⟨(R u65 Z428 65),Z4956,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u89 89),Z5848,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u62 Z2360 62),(R Z7740 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3341⟩,⟨⟨(R u93 Z644 93),(R Z5175 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1736,Z6860,Z1736,Z1736⟩,(R u121 Z2547 121),Z3645⟩,⟨⟨(R u76 Z802 76),Z5486,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1995 7),Z7121,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u38 Z2780 38) 62),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,(R Z5613 u32 32),Z919,Z919⟩,⟨(R u57 Z2089 57),Z7239,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z314 7),(R Z4491 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z5703 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R Z7590 u28 28),Z2244,Z2244⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u90 Z483 90),(R Z4999 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1574 u29 29) u32 32),Z6724,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2423,Z7778,Z2423,Z2423⟩,Z3424⟩,⟨⟨Z689,(R Z5254 u100 100),Z689,Z689⟩,⟨(R Z1813 u100 100),Z6925,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2643,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4086,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5633 u32 32),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2136,Z7271,Z2136,Z2136⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z331 71),Z4603,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5779,Z1222,Z1222⟩,⟨Z2280,Z7639,Z2280,Z2280⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z578 76),Z5054,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1653 u94 94),Z6785,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u40 Z2463 40),Z7829,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3472⟩,⟨⟨(R u7 Z723 7),Z5310,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z6983,Z1871,Z1871⟩,Z2697,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4334,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1084,(R Z5665 u100 100),Z1084,Z1084⟩,⟨(R Z2188 u122 122),(R Z7381 u52 52),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z365 71),Z4703,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),Z5817,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z7710 u52 52),Z2334,Z2334⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z595 76),(R (R Z5134 u84 84) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1703 65),(R Z6841 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2509 57),Z3545⟩,⟨⟨(R u76 Z785 76),Z5464,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z7024,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,Z2757,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4455 u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5683 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,Z7454,Z2224,Z2224⟩,(R u57 Z3022 57)⟩,⟨⟨Z447,(R (R Z4979 u32 32) u100 100),Z447,Z447⟩,⟨(R u76 Z1426 76),Z5860,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2367 62),(R Z7745 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3355⟩,⟨⟨Z654,(R (R Z5235 u32 32) u100 100),Z654,Z654⟩,⟨(R (R Z1760 u100 100) u102 102),Z6865,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2560,Z3658⟩,⟨⟨(R u1 Z823 1),Z5504,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2018 71),(R Z7130 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z2787 62),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5591 u32 32) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2024 u104 104),Z7157,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z2803 126)⟩,⟨⟨Z247,(R Z4475 u100 100),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5689 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2233,Z7467,Z2233,Z2233⟩,(R u57 Z3033 57)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4985 u32 32),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6001,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2386 126),(R Z7751 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3375⟩,⟨⟨Z666,(R Z5241 u32 32),Z666,Z666⟩,⟨Z1770,(R Z6879 u52 52),Z1770,Z1770⟩,(R u82 Z2596 82),Z3677⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3899,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5620 u32 32),Z938,Z938⟩,⟨(R u57 Z2099 57),(R Z7249 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2854⟩,⟨⟨(R u71 Z319 71),(R Z4506 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1183,Z5757,Z1183,Z1183⟩,⟨Z2253,(R Z7596 u28 28),Z2253,Z2253⟩,Z3107⟩,⟨⟨(R Z518 u12 12),Z5018,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1590 93),(R Z6738 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2438,(R Z7801 u52 52),Z2438,Z2438⟩,Z3441⟩,⟨⟨(R Z703 u94 94),Z5273,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u40 Z1819 40),Z6939,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2649,Z3732⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4142 u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u29 29),(R Z5639 u32 32),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2161,(R Z7281 u52 52),Z2161,Z2161⟩,Z2909⟩,⟨⟨(R u7 Z336 7),Z4650,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),Z5789,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2295,(R Z7689 u28 28),Z2295,Z2295⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z583 76),(R (R Z5118 u32 32) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1659,Z6811,Z1659,Z1659⟩,⟨Z2487,(R Z7849 u52 52),Z2487,Z2487⟩,Z3509⟩,⟨⟨(R u71 Z740 71),(R Z5436 u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1909,(R Z6994 u28 28),Z1909,Z1909⟩,(R (R Z2716 u84 84) u100 100),Z3778⟩⟩,⟨⟨⟨Z141,(R (R Z4423 u32 32) u100 100),Z141,Z141⟩,⟨(R Z1101 u18 18),(R Z5670 u100 100),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2207,Z7427,Z2207,Z2207⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4909 u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5826,Z1375,Z1375⟩,⟨(R Z2345 u125 125),(R Z7716 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3322⟩,⟨⟨(R Z620 u29 29),(R Z5153 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1714,(R Z6847 u28 28),Z1714,Z1714⟩,(R u57 Z2524 57),Z3579⟩,⟨⟨(R u76 Z795 76),Z5471,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1977,Z7074,Z1977,Z1977⟩,(R Z2767 u125 125),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z5595 u32 32) u100 100),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z7195,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,(R u126 Z2816 126)⟩,⟨⟨Z290,(R Z4480 u100 100),Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5694 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2237,Z7473,Z2237,Z2237⟩,(R u121 Z3048 121)⟩,⟨⟨(R u90 Z476 90),(R Z4989 u32 32),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z6565 u28 28),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2401,(R Z7763 u28 28),Z2401,Z2401⟩,Z3386⟩,⟨⟨Z677,(R Z5245 u32 32),Z677,Z677⟩,⟨Z1787,Z6902,Z1787,Z1787⟩,Z2613,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3927 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z5625 u32 32),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2863⟩,⟨⟨(R u71 Z324 71),Z4570,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1201,Z5764,Z1201,Z1201⟩,⟨(R Z2267 u12 12),Z7614,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u76 Z529 76),Z5026,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1638,(R Z6746 u52 52),Z1638,Z1638⟩,⟨(R Z2450 u127 127),Z7814,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3454⟩,⟨⟨(R u7 Z710 7),Z5282,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 Z1825 40),Z6963,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2661,Z3738⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4178 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u93 Z1058 93),(R Z5644 u32 32),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2173,(R Z7322 u28 28),Z2173,Z2173⟩,(R Z2925 u104 104)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4666,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1234 u84 84),Z5797,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2319 u61 61),(R Z7694 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u76 Z587 76),(R (R Z5122 u32 32) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),Z6821,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2501 u104 104),Z3519⟩,⟨⟨(R u71 Z748 71),(R Z5444 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1920 u102 102),(R (R Z6999 u28 28) u52 52),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2735,Z3784⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4435 u32 32),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u82 Z1108 82),(R Z5675 u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2213,Z7437,Z2213,Z2213⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z418 65),Z4930,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1388 u89 89),Z5843,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u62 Z2354 62),Z7729,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3335⟩,⟨⟨(R u93 Z631 93),(R Z5165 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u38 Z1724 38),Z6856,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u121 Z2541 121),Z3627⟩,⟨⟨Z799,Z5479,Z799,Z799⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7107,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z2772,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5610 u32 32),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u40 Z2055 40),(R Z7225 u52 52),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u63 Z2827 63)⟩,⟨⟨(R Z297 u102 102),(R Z4488 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5699 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2241,(R Z7578 u28 28),Z2241,Z2241⟩,(R Z3069 u127 127)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4995 u100 100),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1553,Z6720,Z1553,Z1553⟩,⟨(R u63 Z2409 63),(R Z7767 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3413⟩,⟨⟨Z683,(R Z5251 u100 100),Z683,Z683⟩,⟨Z1802,Z6911,Z1802,Z1802⟩,(R Z2637 u52 52),Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4071 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R Z5629 u32 32),Z976,Z976⟩,⟨(R u121 Z2126 121),Z7266,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2874⟩,⟨⟨(R u71 Z328 71),Z4594,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5772,Z1210,Z1210⟩,⟨Z2274,Z7634,Z2274,Z2274⟩,(R u62 Z3192 62)⟩,⟨⟨(R u76 Z574 76),Z5038,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1649,Z6764,Z1649,Z1649⟩,⟨Z2454,Z7822,Z2454,Z2454⟩,Z3469⟩,⟨⟨(R u7 Z719 7),Z5301,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,Z6975,Z1833,Z1833⟩,Z2665,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4319 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5650 u32 32),Z1076,Z1076⟩,⟨(R Z2185 u122 122),(R Z7359 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z2929 u104 104)⟩,⟨⟨(R u71 Z361 71),Z4695,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,Z5811,Z1355,Z1355⟩,⟨Z2328,Z7701,Z2328,Z2328⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z592 76),(R (R Z5129 u84 84) u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1698 65),Z6832,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2505 u104 104),Z3528⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5448 u100 100),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z7018,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,(R Z2744 u61 61),Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4445 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1115 82),(R Z5680 u100 100),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2221,(R Z7446 u28 28),Z2221,Z2221⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z431 65),Z4958,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1421 90),Z5850,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7741 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3351⟩,⟨⟨Z647,(R Z5187 u84 84),Z647,Z647⟩,⟨Z1746,(R Z6861 u52 52),Z1746,Z1746⟩,(R u121 Z2548 121),Z3647⟩,⟨⟨(R u76 Z803 76),Z5488,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1996 7),Z7124,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z2781 62),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5614 u32 32),Z922,Z922⟩,⟨(R u57 Z2091 57),Z7240,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z315 7),(R Z4494 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5705 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R Z7591 u28 28),Z2245,Z2245⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u90 Z485 90),(R Z5000 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u93 Z1580 93),Z6725,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2428,(R Z7780 u52 52),Z2428,Z2428⟩,Z3425⟩,⟨⟨Z693,(R Z5255 u100 100),Z693,Z693⟩,⟨(R Z1814 u100 100),Z6926,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2644,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z5634 u32 32),Z1023,Z1023⟩,⟨Z2151,Z7274,Z2151,Z2151⟩,Z2878⟩,⟨⟨(R u71 Z332 71),Z4610,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,Z5781,Z1223,Z1223⟩,⟨(R u76 Z2281 76),(R (R Z7650 u28 28) u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z579 76),(R (R Z5060 u32 32) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1654 u94 94),Z6786,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u40 Z2472 40),(R Z7830 u52 52),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3475⟩,⟨⟨(R u7 Z725 7),(R (R Z5431 u32 32) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1874 38),Z6985,(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z2703,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4342,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1090,(R Z5666 u100 100),Z1090,Z1090⟩,⟨Z2189,(R Z7413 u28 28),Z2189,Z2189⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z366 71),Z4711,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),Z5818,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,Z7711,Z2336,Z2336⟩,Z3317⟩,⟨⟨(R u76 Z596 76),(R (R Z5135 u84 84) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1704 65),(R Z6842 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2512 57),Z3547⟩,⟨⟨Z787,Z5465,Z787,Z787⟩,⟨(R u40 (R u38 Z1939 38) 40),Z7031,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,Z2758,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4456 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5684 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2226,Z7461,Z2226,Z2226⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4981 u32 32),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1427,Z5863,Z1427,Z1427⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z7746 u28 28) u52 52),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3357⟩,⟨⟨Z657,(R Z5237 u32 32),Z657,Z657⟩,⟨(R (R Z1761 u100 100) u102 102),Z6866,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z2581 u52 52),Z3671⟩,⟨⟨(R u1 Z827 1),Z5506,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2019 71),Z7145,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u38 Z2789 38) 62),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z5592 u32 32) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z2035 40),(R Z7168 u52 52),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u38 Z267 38),(R Z4476 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1145 7),(R Z5690 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2234,Z7468,Z2234,Z2234⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z470 76),(R Z4986 u32 32),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),Z6057,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2390 126),(R (R Z7752 u28 28) u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3382⟩,⟨⟨Z669,(R Z5242 u32 32),Z669,Z669⟩,⟨Z1771,Z6880,Z1771,Z1771⟩,(R u82 Z2599 82),Z3679⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3903 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5621 u32 32),Z940,Z940⟩,⟨(R u121 Z2112 121),(R Z7250 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2855⟩,⟨⟨(R u71 Z320 71),Z4554,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1186,Z5758,Z1186,Z1186⟩,⟨Z2254,Z7605,Z2254,Z2254⟩,Z3117⟩,⟨⟨(R u76 Z523 76),Z5019,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1591 93),Z6740,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2440,Z7802,Z2440,Z2440⟩,Z3443⟩,⟨⟨(R Z704 u94 94),Z5274,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1820,Z6943,Z1820,Z1820⟩,Z2652,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4154 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1051 93),(R Z5640 u32 32),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2162,(R Z7288 u52 52),Z2162,Z2162⟩,Z2911⟩,⟨⟨(R u7 Z337 7),Z4654,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),Z5790,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2310,(R Z7690 u28 28),Z2310,Z2310⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z584 76),(R (R Z5119 u32 32) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1663 1),Z6814,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2490,(R Z7851 u52 52),Z2490,Z2490⟩,Z3512⟩,⟨⟨(R u71 Z742 71),(R Z5437 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1911,(R Z6995 u28 28),Z1911,Z1911⟩,(R (R Z2717 u84 84) u100 100),Z3780⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4424 u32 32) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1102 u18 18),(R Z5672 u100 100),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2208,Z7433,Z2208,Z2208⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z395 1),(R Z4918 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1384,Z5830,Z1384,Z1384⟩,⟨(R Z2346 u125 125),Z7717,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3324⟩,⟨⟨Z621,(R Z5155 u84 84),Z621,Z621⟩,⟨(R u38 Z1717 38),Z6848,(R u38 Z1717 38),(R u38 Z1717 38)⟩,(R u57 Z2525 57),Z3611⟩,⟨⟨(R u76 Z796 76),Z5473,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7075,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R Z2769 u125 125),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z5596 u32 32) u100 100),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z7199,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,(R Z2821 u102 102)⟩,⟨⟨Z294,(R Z4482 u100 100),Z294,Z294⟩,⟨(R u71 Z1158 71),(R Z5695 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2238,(R Z7477 u52 52),Z2238,Z2238⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z477 76),(R Z4992 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6713,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2402,(R (R Z7764 u28 28) u52 52),Z2402,Z2402⟩,Z3388⟩,⟨⟨Z679,(R Z5248 u100 100),Z679,Z679⟩,⟨Z1788,Z6906,Z1788,Z1788⟩,Z2632,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3947,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5626 u32 32),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2121 121),(R Z7256 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2864⟩,⟨⟨(R u71 Z325 71),Z4571,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u32 32),Z5766,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2269,(R Z7616 u52 52),Z2269,Z2269⟩,(R Z3121 u122 122)⟩,⟨⟨Z535,Z5032,Z535,Z535⟩,⟨Z1640,Z6756,Z1640,Z1640⟩,⟨(R Z2451 u127 127),(R Z7815 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3455⟩,⟨⟨(R u7 Z713 7),Z5285,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,Z6964,Z1827,Z1827⟩,Z2662,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4203 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1064 93),(R Z5645 u32 32),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2177,Z7346,Z2177,Z2177⟩,Z2926⟩,⟨⟨(R u7 Z342 7),Z4674,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5798,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2320 u61 61),(R (R Z7695 u28 28) u52 52),(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z588 76),(R (R Z5124 u32 32) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1692 65),Z6822,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2502 u104 104),Z3521⟩,⟨⟨(R u71 Z749 71),(R Z5445 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1921 u102 102),(R Z7000 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R Z2740 u61 61),Z3786⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4439 u32 32),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u82 Z1109 82),(R Z5676 u100 100),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2216,Z7440,Z2216,Z2216⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z422 65),(R Z4953 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u89 89),Z5844,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7734 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3337⟩,⟨⟨Z632,(R Z5170 u84 84),Z632,Z632⟩,⟨Z1726,Z6857,Z1726,Z1726⟩,(R u121 Z2542 121),Z3633⟩,⟨⟨Z800,Z5481,Z800,Z800⟩,⟨(R u7 Z1990 7),Z7117,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z2774 62),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5611 u32 32),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z2083,Z7227,Z2083,Z2083⟩,(R u63 Z2830 63)⟩,⟨⟨(R Z298 u102 102),(R Z4489 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5700 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z7588 u28 28),Z2242,Z2242⟩,Z3071⟩,⟨⟨(R u76 Z481 76),(R Z4996 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 Z1571 63),(R Z6721 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2413 63),(R (R Z7768 u28 28) u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3415⟩,⟨⟨Z685,(R Z5252 u100 100),Z685,Z685⟩,⟨Z1805,Z6913,Z1805,Z1805⟩,Z2640,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4074 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5630 u32 32),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),Z7269,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z329 71),Z4598,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,Z5775,Z1212,Z1212⟩,⟨(R u76 Z2275 76),Z7635,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u76 Z575 76),Z5040,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1650,Z6772,Z1650,Z1650⟩,⟨(R u40 Z2459 40),Z7827,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3470⟩,⟨⟨(R u7 Z720 7),Z5307,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u40 Z1836 40),Z6976,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2693,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1078,(R Z5663 u100 100),Z1078,Z1078⟩,⟨(R Z2186 u122 122),(R (R Z7360 u28 28) u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z2930 u104 104)⟩,⟨⟨(R u71 Z362 71),Z4698,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z5812,Z1358,Z1358⟩,⟨Z2330,Z7705,Z2330,Z2330⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z593 76),(R (R Z5131 u84 84) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1700 65),Z6835,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2506 u104 104),Z3531⟩,⟨⟨(R Z780 u12 12),(R Z5450 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z7020 u52 52),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,(R Z2745 u61 61),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4447 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1121 82),(R Z5681 u100 100),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2222,(R Z7450 u28 28),Z2222,Z2222⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z436 u89 89),Z4959,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5857,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2364 62),(R Z7742 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3352⟩,⟨⟨Z652,(R Z5209 u32 32),Z652,Z652⟩,⟨Z1758,Z6862,Z1758,Z1758⟩,(R u121 Z2550 121),Z3649⟩,⟨⟨Z808,Z5489,Z808,Z808⟩,⟨(R u7 Z1997 7),Z7127,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z2783 62),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R Z5615 u32 32),Z924,Z924⟩,⟨(R u57 Z2093 57),Z7241,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u7 Z316 7),(R Z4495 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5753,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R Z7593 u28 28),Z2247,Z2247⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨Z493,Z5012,Z493,Z493⟩,⟨(R u93 Z1581 93),Z6727,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2429,Z7797,Z2429,Z2429⟩,Z3427⟩,⟨⟨(R Z699 u94 94),(R Z5256 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1815 u100 100),Z6931,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2645,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u29 29),(R Z5635 u32 32),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2157,(R Z7276 u52 52),Z2157,Z2157⟩,(R u40 Z2888 40)⟩,⟨⟨(R u71 Z333 71),Z4622,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,Z5783,Z1224,Z1224⟩,⟨(R u76 Z2284 76),(R Z7651 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z580 76),(R (R Z5061 u84 84) u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1655 u94 94),(R Z6791 u52 52),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2477 u64 64),(R Z7832 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3498⟩,⟨⟨(R u71 Z733 71),(R Z5433 u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u38 Z1879 38),Z6988,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R Z2713 u100 100),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u18 18),(R Z5667 u100 100),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2194,Z7416,Z2194,Z2194⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),Z4716,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),Z5819,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,Z7712,Z2339,Z2339⟩,Z3318⟩,⟨⟨(R u76 Z597 76),(R (R Z5136 u84 84) u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1706,(R Z6844 u28 28),Z1706,Z1706⟩,(R u57 Z2518 57),Z3550⟩,⟨⟨Z788,Z5466,Z788,Z788⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z7032 u52 52),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,Z2761,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4459 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5685 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2228,Z7464,Z2228,Z2228⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z462 u12 12),(R Z4982 u32 32),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1430 76),Z5864,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2377 126),(R Z7747 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3359⟩,⟨⟨Z658,(R Z5238 u32 32),Z658,Z658⟩,⟨(R Z1762 u100 100),(R Z6867 u52 52),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2582 u18 18) u52 52),Z3672⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5588 u32 32) u100 100),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z2021 71),Z7148,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z2790 62),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z5593 u32 32) u100 100),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z7178 u28 28),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,(R u126 Z2809 126)⟩,⟨⟨Z268,(R Z4477 u100 100),Z268,Z268⟩,⟨(R u7 Z1146 7),(R Z5691 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2235,Z7471,Z2235,Z2235⟩,(R u121 Z3046 121)⟩,⟨⟨(R u90 Z472 90),(R Z4987 u32 32),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u93 Z1487 93),Z6073,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2393 126),(R Z7753 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3384⟩,⟨⟨Z674,(R Z5243 u32 32),Z674,Z674⟩,⟨Z1773,(R Z6881 u52 52),Z1773,Z1773⟩,(R u82 Z2602 82),Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5622 u32 32),Z943,Z943⟩,⟨(R u121 Z2115 121),(R Z7253 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2857⟩,⟨⟨(R u71 Z321 71),Z4562,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1189,Z5759,Z1189,Z1189⟩,⟨Z2256,Z7608,Z2256,Z2256⟩,(R Z3118 u122 122)⟩,⟨⟨(R u76 Z525 76),Z5021,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1604 u127 127),Z6741,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2448 u127 127),Z7812,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3445⟩,⟨⟨Z705,Z5275,Z705,Z705⟩,⟨Z1822,Z6945,Z1822,Z1822⟩,Z2656,Z3735⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4162 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u93 Z1054 93),(R Z5641 u32 32),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2164,Z7300,Z2164,Z2164⟩,Z2917⟩,⟨⟨(R u7 Z339 7),Z4655,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1232,Z5791,Z1232,Z1232⟩,⟨(R Z2316 u61 61),(R Z7691 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z585 76),(R (R Z5120 u32 32) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1672 1),(R Z6816 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2493,Z3515⟩,⟨⟨(R u71 Z745 71),(R Z5439 u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1914,(R Z6997 u28 28),Z1914,Z1914⟩,(R (R Z2718 u84 84) u100 100),Z3782⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4431 u32 32),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u82 Z1103 82),(R Z5673 u100 100),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2210,Z7435,Z2210,Z2210⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z398 1),(R Z4924 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,Z5835,Z1385,Z1385⟩,⟨Z2348,Z7719,Z2348,Z2348⟩,Z3326⟩,⟨⟨(R Z623 u29 29),(R Z5157 u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1720,Z6849,Z1720,Z1720⟩,(R u121 Z2535 121),Z3613⟩,⟨⟨(R u76 Z797 76),Z5474,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7097 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R Z2770 u125 125),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5608 u32 32),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z7217 u28 28),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,Z2825⟩,⟨⟨(R Z295 u102 102),(R Z4485 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5696 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2239,(R Z7484 u52 52),Z2239,Z2239⟩,(R u121 Z3059 121)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4993 u100 100),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6715,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2404 63),(R Z7765 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3390⟩,⟨⟨Z680,(R Z5249 u100 100),Z680,Z680⟩,⟨Z1790,Z6909,Z1790,Z1790⟩,(R Z2634 u52 52),Z3708⟩⟩,⟨⟨⟨Z35,Z3955,Z35,Z35⟩,⟨(R Z967 u84 84),(R Z5627 u32 32),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2123 121),Z7264,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z326 71),Z4578,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1205,Z5770,Z1205,Z1205⟩,⟨Z2271,(R Z7628 u52 52),Z2271,Z2271⟩,(R Z3123 u122 122)⟩,⟨⟨Z545,Z5034,Z545,Z545⟩,⟨Z1641,Z6757,Z1641,Z1641⟩,⟨(R Z2452 u127 127),Z7820,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3456⟩,⟨⟨(R u7 Z714 7),Z5294,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u40 Z1829 40),Z6967,(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2663,Z3750⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4206 u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u93 Z1067 93),(R Z5647 u32 32),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2180,(R Z7354 u28 28),Z2180,Z2180⟩,(R Z2927 u104 104)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4675,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5799,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),(R Z7696 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z590 76),(R (R Z5125 u32 32) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1694 65),(R Z6829 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2503,Z3524⟩,⟨⟨(R u71 Z751 71),(R Z5446 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1922 u102 102),Z7002,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2741 u61 61),Z3787⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4442 u32 32),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1112,(R Z5677 u100 100),Z1112,Z1112⟩,⟨Z2217,(R Z7442 u52 52),Z2217,Z2217⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z424 65),(R Z4954 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u89 89),Z5847,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u62 Z2358 62),(R Z7737 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3339⟩,⟨⟨(R u93 Z635 93),(R Z5174 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u38 Z1729 38),Z6859,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u121 Z2544 121),Z3642⟩,⟨⟨(R u76 Z801 76),Z5482,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1992 7),Z7119,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z2777 62),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5612 u32 32),Z917,Z917⟩,⟨(R u57 Z2086 57),Z7237,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 Z2834 63)⟩,⟨⟨(R u7 Z304 7),(R Z4490 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5702 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R Z7589 u28 28),Z2243,Z2243⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4998 u100 100),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u63 Z1572 63),Z6723,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2418 63),Z7769,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3422⟩,⟨⟨Z687,(R Z5253 u100 100),Z687,Z687⟩,⟨Z1808,Z6916,Z1808,Z1808⟩,Z2642,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5632 u32 32),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2131,(R Z7270 u52 52),Z2131,Z2131⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z330 71),Z4602,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,Z5777,Z1217,Z1217⟩,⟨(R u76 Z2278 76),Z7636,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z576 76),Z5052,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1652,Z6775,Z1652,Z1652⟩,⟨Z2461,(R Z7828 u52 52),Z2461,Z2461⟩,Z3471⟩,⟨⟨(R u7 Z722 7),Z5308,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1842 u52 52),Z6981,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2694,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4330,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5664 u100 100),Z1079,Z1079⟩,⟨(R Z2187 u122 122),Z7376,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z363 71),Z4699,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,Z5814,Z1361,Z1361⟩,⟨Z2332,Z7708,Z2332,Z2332⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z594 76),(R (R Z5132 u84 84) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1701 65),(R Z6840 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2507,Z3534⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5452 u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z7021,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,Z2746,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4451 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5682 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,(R (R Z7451 u28 28) u52 52),Z2223,Z2223⟩,(R u57 Z3021 57)⟩,⟨⟨Z440,Z4960,Z440,Z440⟩,⟨(R u90 Z1424 90),Z5858,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7744 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3353⟩,⟨⟨Z653,(R Z5210 u100 100),Z653,Z653⟩,⟨(R (R Z1759 u100 100) u102 102),Z6863,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u121 Z2551 121),Z3651⟩,⟨⟨Z811,Z5503,Z811,Z811⟩,⟨(R u71 Z2016 71),(R Z7129 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u38 Z2786 38) 62),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5618 u32 32),Z926,Z926⟩,⟨(R u57 Z2095 57),Z7244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2848⟩,⟨⟨(R u7 Z317 7),(R Z4498 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z5754,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R Z7594 u28 28),Z2248,Z2248⟩,Z3102⟩,⟨⟨(R Z514 u12 12),Z5014,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1582 93),Z6732,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2432,Z7799,Z2432,Z2432⟩,Z3428⟩,⟨⟨(R Z701 u94 94),Z5268,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1816 u100 100),Z6935,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2646,Z3725⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R Z5636 u32 32),Z1046,Z1046⟩,⟨Z2159,Z7277,Z2159,Z2159⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨Z334,Z4624,Z334,Z334⟩,⟨Z1228,Z5784,Z1228,Z1228⟩,⟨(R u76 Z2287 76),Z7672,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1656 u94 94),(R Z6808 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2481,Z7837,Z2481,Z2481⟩,Z3500⟩,⟨⟨(R u71 Z736 71),(R Z5434 u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1883,Z6991,Z1883,Z1883⟩,(R Z2714 u84 84),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4358,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1099 u18 18),(R Z5668 u100 100),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2196,(R Z7421 u52 52),Z2196,Z2196⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z386 u104 104),Z4724,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1372,Z5820,Z1372,Z1372⟩,⟨(R Z2342 u125 125),Z7714,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3319⟩,⟨⟨(R u76 Z598 76),(R Z5150 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1712,(R Z6845 u28 28),Z1712,Z1712⟩,(R u57 Z2521 57),Z3572⟩,⟨⟨(R u76 Z790 76),Z5467,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u38 Z1943 38),Z7033,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z2764,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4463 u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5687 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2230,Z7465,Z2230,Z2230⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4983 u32 32),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5866,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 Z2380 126),(R Z7748 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3372⟩,⟨⟨Z660,(R Z5239 u32 32),Z660,Z660⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6872 u52 52),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R (R Z2586 u18 18) u52 52),Z3674⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5589 u32 32) u100 100),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u71 Z2022 71),Z7154,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u38 Z2792 38) 62),Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26347 ok26347)
