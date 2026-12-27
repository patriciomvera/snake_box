import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s37197 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 6272568601973985820684) (lf 155653)) (node (lf 1333088032240467976) (lf 1026937272333533268) (lf 909835988728627270) (lf 1333088032240467976)) (node (lf 1477224663142137864) (lf 981884780365135912) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13208400242012120989734) (lf 9150639005135377612858) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1155211) (lf 100059182202891) (lf 7674755343157132083220) (lf 1155211)) (node (lf 16040452267) (lf 131948911853592) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 1117024657037197352) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 8634058121173113978952) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537312403) (lf 136348502523944) (lf 7453250302382673575962) (lf 10537312403)) (node (lf 136352328261814) (lf 1117018059967332376) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826967) (lf 8412724198492798189612) (lf 1826967) (lf 1826967)) (node (lf 3227907) (lf 8855491114249139077204) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 1116994971498381370) (lf 936857579513495588) (lf 6375596055)) (node (lf 5570601027) (lf 1116998271174115392) (lf 5570601027) (lf 5570601027)) (node (lf 1827035) (lf 8634085132875273601078) (lf 1827035) (lf 1827035)) (node (lf 3440941) (lf 7010438362724686807048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3285391) (lf 93467883945996) (lf 1335435)) (node (lf 129204227498147) (lf 1026943869671735392) (lf 114361960628286) (lf 129204227498147)) (node (lf 120410416455883) (lf 1080966172666970152) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407546245323) (lf 1053954475876499520) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 918828891447050372) (lf 136348502523928) (lf 765694402843934742) (lf 918828891447050372)) (node (lf 132503030849709) (lf 1008906378532012056) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573325) (lf 7822257251347178405932) (lf 123709085573325) (lf 123709085573325)) (node (lf 958563) (lf 9150639012831959007304) (lf 958563) (lf 958563))) (node (node (lf 18143619768341) (lf 1008900883591462956) (lf 828753601639006240) (lf 18143619768341)) (node (lf 102816283967642) (lf 128653330300968) (lf 102816283967642) (lf 102816283967642)) (node (lf 51133398278219) (lf 918836590779252790) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 8855464099248444571744) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293657) (lf 112163608395783) (lf 96768163708966) (lf 53330676293657)) (node (lf 46734143692867) (lf 131955086819440) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025212065) (lf 8265006138411358617658) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244351) (lf 87970057289736) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 111060070252556) (lf 4630814725)) (node (lf 24741897609229) (lf 1080990363735162982) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 1053952271081603112) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177963) (lf 8412724209487914467392) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695919) (lf 119857237549146) (lf 891813891356016662) (lf 1695919)) (node (lf 1466531) (lf 1008911876090232856) (lf 1466531) (lf 1466531)) (node (lf 5704933443) (lf 8855301941074556616748) (lf 5704933443) (lf 5704933443)) (node (lf 991349) (lf 1035951073288568928) (lf 991349) (lf 991349))) (node (node (lf 102814874558611) (lf 112162400985142) (lf 107762877497376) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 837769596718497846) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 990912328639266970) (lf 8855301946572114755638) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 909804098797781004) (lf 3326231) (lf 3326231))) (node (node (lf 6644097059) (lf 1080973869248479243) (lf 114360350015526) (lf 6644097059)) (node (lf 125907571875973) (lf 1035951070067343456) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181459523) (lf 981896881435787322) (lf 7181459523) (lf 7181459523)) (node (lf 3211591) (lf 93467615510536) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 9059893259) (lf 909808493555646484) (lf 1630343)) (node (lf 129754184654988) (lf 125354795368472) (lf 129754184654988) (lf 129754184654988)) (node (lf 8707854109071898083468) (lf 1008926169741606952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110620845065368920025317422) (lf 1008918480139583560) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 102263909990440) (lf 8781559988681230073878) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 981901273039798296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 46734814781461) (lf 1053954474534322220) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007709) (lf 8486484175180238897236) (lf 1007709) (lf 1007709))) (node (node (lf 121506840682637) (lf 1116992772475125814) (lf 855777391849848868) (lf 121506840682637)) (node (lf 1441187619047702576) (lf 981886983817871418) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8265136760400524181660) (lf 1053954475205410870) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211559) (lf 6493884492663606050824) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 126457528508518) (lf 855785096081817648) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 864785690750451752) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604257418382426148) (lf 8486484160886587736122) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3539285) (lf 107761266884616) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 7674521151578461880332) (lf 548899)) (node (lf 32438747504683) (lf 1080980468130512980) (lf 13557497930) (lf 32438747504683)) (node (lf 13490512009) (lf 1053942375476805672) (lf 13490512009) (lf 13490512009)) (node (lf 131407143297191) (lf 8043681241621995257920) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 105557411430411) (lf 122055723565076) (lf 1155085)) (node (lf 1450033) (lf 864785690750451736) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 918834391084875820) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510795824) (lf 8486511190180933402696) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408773) (lf 864785690750451719) (lf 8191210137324945391642) (lf 14295408773)) (node (lf 34638576050203) (lf 1117024657037197336) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966907031) (lf 8486529189186280128556) (lf 14966907031) (lf 14966907031)) (node (lf 3449251) (lf 8634085152666482901082) (lf 3449251) (lf 3449251))) (node (node (lf 12819112095) (lf 954868683179196480) (lf 999910174259494948) (lf 12819112095)) (node (lf 97322144410151951708749891) (lf 1008916278163537992) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1827023) (lf 8855464076158700388406) (lf 1827023) (lf 1827023)) (node (lf 3211569) (lf 7674521149379438624776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3408241) (lf 96766418878476) (lf 1597603)) (node (lf 129205167022243) (lf 1053965465221333003) (lf 114362363281476) (lf 129205167022243)) (node (lf 129207314784459) (lf 954868679756480552) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458690250) (lf 8265096213702441074752) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 253969) (lf 94568470110252) (lf 10066624534) (lf 253969)) (node (lf 1080969475564880044) (lf 1080963973643681816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353743) (lf 8486340038001930223660) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 1026937276964044884) (lf 974899) (lf 974899))) (node (node (lf 1261025489527685140) (lf 1053936877918584839) (lf 93469226123296) (lf 1261025489527685140)) (node (lf 1423172670715281452) (lf 837764099160358956) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 52232909905947) (lf 8412553067204515938358) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 9150639026026098540640) (lf 3211535) (lf 3211535))) (node (node (lf 106113677910173) (lf 954873081225707592) (lf 7305793449980110340134) (lf 106113677910173)) (node (lf 55531042021381) (lf 1026937273742819412) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101304993) (lf 8855301948771138011194) (lf 15101304993) (lf 15101304993)) (node (lf 3375425) (lf 891787497707962376) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 828744804740546580) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 1117021359777448042) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 123158993305640) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177957) (lf 9150593972437638709312) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 125354795688036) (lf 7305793441184017317910) (lf 3288473613)) (node (lf 12282388627) (lf 112163608395800) (lf 12282388627) (lf 12282388627)) (node (lf 12470404363979179180050) (lf 8043681230626878980140) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8121147447) (lf 1035953272311824484) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 954863185889493046) (lf 7674755349754201849888) (lf 120409073868947)) (node (lf 12953575607) (lf 954863187030343734) (lf 12953575607) (lf 12953575607)) (node (lf 6241869909) (lf 8043681236124437119030) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 936836691678330912) (lf 3244315) (lf 3244315))) (node (node (lf 12013887651) (lf 116561923440647) (lf 7453277332776530870314) (lf 12013887651)) (node (lf 125908377182341) (lf 1035953269090599012) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1053954475473846330) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 96766150443016) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79791760533807327459983364) (lf 116557292929035) (lf 7453277320681902964756) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 136349911810072) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1026943867054456872) (lf 6376005711) (lf 6376005711)) (node (lf 16175194347) (lf 1080976074177642568) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 13691314216) (lf 7453205266386399789082) (lf 12013707411)) (node (lf 105015777091735) (lf 1080980466318344216) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262509764628) (lf 8265096202707324796972) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 761917) (lf 8412724220483030745172) (lf 761917) (lf 761917))) (node (node (lf 990879889489084556) (lf 954865384644313146) (lf 891809487940616228) (lf 990879889489084556)) (node (lf 1441187618913386528) (lf 1053944577855930426) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913153249393756454942) (lf 8265096208204882935862) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408169) (lf 6493920521460625080328) (lf 3408169) (lf 3408169))) (node (node (lf 88859811084653856798556166) (lf 128656551796842) (lf 7674728336952530599984) (lf 88859811084653856798556166)) (node (lf 127007083520195) (lf 981879282806915112) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307497681093) (lf 8412724206189379584058) (lf 130307497681093) (lf 130307497681093)) (node (lf 3473755) (lf 108860778528776) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 7453178237092054122508) (lf 1204357)) (node (lf 58827831861283) (lf 1008926172627337306) (lf 7453367415764194721854) (lf 58827831861283)) (node (lf 14027399305) (lf 900822184887795752) (lf 14027399305) (lf 14027399305)) (node (lf 130857387475110) (lf 8633977051981774651456) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1206988890464952330) (lf 116557292929048) (lf 7674539171474529533974) (lf 1206988890464952330)) (node (lf 62126769446957) (lf 981879282806915096) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 8412535047308448284716) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 8486529204579442917448) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 30238650343447) (lf 112161729118215) (lf 8191264180520473935898) (lf 30238650343447)) (node (lf 94905178115550791936065562) (lf 105563585773608) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2040021) (lf 8634112148975479734316) (lf 2040021) (lf 2040021)) (node (lf 3383707) (lf 8634103167064992415834) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 1008911878707740736) (lf 14898937892) (lf 14966579355)) (node (lf 15235326147) (lf 1080973872201597000) (lf 15235326147) (lf 15235326147)) (node (lf 53332555735073) (lf 9150620988537844842550) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522871) (lf 7453178234893030866952) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 7305793435686459179020) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 1035953265466703883) (lf 8191264204709729747014) (lf 8633913990596238000266)) (node (lf 8634058124478226456714) (lf 1035933474257109032) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071985919098699946) (lf 8855392024062220468288) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 102265051504698) (lf 91269531746326) (lf 1302667)) (node (lf 131954281685164) (lf 1008908577555300376) (lf 131954281685164) (lf 131954281685164)) (node (lf 132506252353737) (lf 7379562415175108132908) (lf 132506252353737) (lf 132506252353737)) (node (lf 811091) (lf 1117009269511618644) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 1080958477897957420) (lf 882806692772347936) (lf 50031738740763)) (node (lf 35738356244511) (lf 954857689472204844) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961242) (lf 9150422830154240180278) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326223) (lf 9150639028225121796196) (lf 3326223) (lf 3326223))) (node (node (lf 105563922088092) (lf 1008916276754251848) (lf 7674737338654227218470) (lf 105563922088092)) (node (lf 117111478853827) (lf 1117009266290393172) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 8043681238323460374586) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 6272640657369000624136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3375485) (lf 6493974571253223391252) (lf 1105927)) (node (lf 97318390292621) (lf 94568469331992) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 131955086458920) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 9150611986836148224064) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 128653330571370) (lf 107762206408726) (lf 5435957257)) (node (lf 1507506) (lf 116561923440664) (lf 1507506) (lf 1507506)) (node (lf 14295916691) (lf 8633977040986658373676) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 1053968770332967014) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618171440365453450) (lf 1008906381418037302) (lf 114359947362336) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 1035927980323160118) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 8633977046484216512566) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 11812118576) (lf 3178785) (lf 3178785))) (node (node (lf 55528357404707) (lf 119860458741850) (lf 12349423658) (lf 55528357404707)) (node (lf 8412670170696942895236) (lf 1053968767111741542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 8265096210403906191418) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 909828288926007304) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9195012228) (lf 10470121496) (lf 7453340371076686266388) (lf 9195012228)) (node (lf 4228243495) (lf 105557411561496) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1117015860944044072) (lf 7449731147) (lf 7449731147)) (node (lf 16175194287) (lf 8412670170690432434248) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 119855827861544) (lf 792718200034066458) (lf 12013756563)) (node (lf 855785096552530086) (lf 1117012562409111576) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832803989) (lf 8855392013067104190508) (lf 14832803989) (lf 14832803989)) (node (lf 16040845503) (lf 9150593983432754987092) (lf 16040845503) (lf 16040845503))) (node (node (lf 2214846491) (lf 1008908580172857402) (lf 111063023042596) (lf 2214846491)) (node (lf 106115288670369) (lf 112163072213056) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321435) (lf 8855392018564662329398) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 7453151213295266594824) (lf 3162411) (lf 3162411))) (node (node (lf 1035927981061849222) (lf 136353133158520) (lf 8191264192615101841456) (lf 1035927981061849222)) (node (lf 13893165251) (lf 1053936877918584872) (lf 13893165251) (lf 13893165251)) (node (lf 129757741859012) (lf 9150593969139103825978) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342687) (lf 8781559980984648679432) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 909804095509135372) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 1117012563684425818) (lf 7674755366246876266558) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 1008908577555300392) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 981896881838440512) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 125353386082328) (lf 7231844335302459260950) (lf 112711552835717)) (node (lf 91880723694654925561987088) (lf 1080958476085461016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502259728) (lf 9150404810258172526636) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1085498367919390896) (lf 8634112164368642523208) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256632915856606773254) (lf 954857684640038919) (lf 891800691847495712) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 119857237147688) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101239497) (lf 9150638997438796218412) (lf 15101239497) (lf 15101239497)) (node (lf 3260681) (lf 8855491117547673960538) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627843104918) (lf 1053947875249963072) (lf 93469628776486) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 123158993797216) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 7379562422871689527354) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473723) (lf 828750301493461000) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3473779) (lf 7453376395475658784780) (lf 2483134469)) (node (lf 33538393350187) (lf 1053968763756265483) (lf 8191291228506517274698) (lf 33538393350187)) (node (lf 121510062301387) (lf 112163608395816) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742765) (lf 8486484164185122619456) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433735) (lf 13691486347) (lf 7453277321781414592534) (lf 1433735)) (node (lf 3959840803) (lf 1116994970222805016) (lf 3959840803) (lf 3959840803)) (node (lf 1080987069898670280) (lf 8265006130714777223212) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1859795) (lf 1053962173263200346) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426501148682) (lf 864791193341919286) (lf 7453340377673756033056) (lf 10404369013426501148682)) (node (lf 34638576148511) (lf 1035922482765021228) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066907) (lf 8265006136212335362102) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 9150666050922397696102) (lf 3211543) (lf 3211543))) (node (node (lf 123158188531868) (lf 1026930675532202056) (lf 8191264187117543702566) (lf 123158188531868)) (node (lf 125908377182403) (lf 1053962170041974874) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 8633977048683239768122) (lf 6778806307) (lf 6778806307)) (node (lf 3178821) (lf 91268592222216) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3473789) (lf 7674566191972782178324) (lf 581639)) (node (lf 96768634470540) (lf 109961632350232) (lf 96768634470540) (lf 96768634470540)) (node (lf 8117504253868195217548) (lf 1026937269984591912) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929895) (lf 9150639008433912496192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 136349911965816) (lf 108861718052886) (lf 1204243)) (node (lf 1499191) (lf 126457528238104) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 981896880496263212) (lf 14698569923) (lf 14698569923)) (node (lf 1007723) (lf 1117021364139524202) (lf 1007723) (lf 1007723))) (node (node (lf 86322065875085) (lf 1053942377691824182) (lf 891803990382395428) (lf 86322065875085)) (node (lf 7084410014100092207262) (lf 864793393506025530) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101304989) (lf 981896881167351862) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 909831586588475454) (lf 3178789) (lf 3178789))) (node (node (lf 10773096719422698307588) (lf 125358016593927) (lf 7453376411968333201450) (lf 10773096719422698307588)) (node (lf 56629748359235) (lf 1117021360918298730) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 8855392020763685584954) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 104462731952136) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 9328459800) (lf 7453376399873705295892) (lf 106507)) (node (lf 12819243183) (lf 123151745089560) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 1053968763756265512) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 9150539933640156676168) (lf 16040911055) (lf 16040911055))) (node (node (lf 46730922074117) (lf 126450682626059) (lf 91269800181786) (lf 46730922074117)) (node (lf 855784546461073558) (lf 1080987063388209176) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827027) (lf 8486484153190006341676) (lf 1827027) (lf 1827027)) (node (lf 15973728446) (lf 9150611997831264501844) (lf 15973728446) (lf 15973728446))) (node (node (lf 2080595991) (lf 1053944576715079738) (lf 909834881834975268) (lf 2080595991)) (node (lf 106115221553312) (lf 1026926278626541632) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321375) (lf 8855419040162426601526) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 6124994647185017716744) (lf 3309867) (lf 3309867))) (node (node (lf 22542605918217) (lf 981901273039798283) (lf 909831590682116158) (lf 22542605918217)) (node (lf 44535120453701) (lf 864791188308672552) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 8634112156672061128762) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 130851011411976) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 6493929530858903093260) (lf 286725)) (node (lf 1333091880732508168) (lf 1026937272601968724) (lf 13289062470) (lf 1333091880732508168)) (node (lf 114912455614661) (lf 1008906378532012072) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526599) (lf 9150666026733141884986) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 102263641554968) (lf 8191264177221939052564) (lf 1269899)) (node (lf 12819226791) (lf 136347495235608) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 6863008545114027376684) (lf 14966972619) (lf 14966972619)) (node (lf 62129722499121) (lf 8855419050058031251528) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408787) (lf 136348770959400) (lf 7453277323980437848090) (lf 14295408787)) (node (lf 1531963) (lf 1117019159478976536) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 8634085127377715462188) (lf 1630359) (lf 1630359)) (node (lf 3252619) (lf 9150639019429028773972) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 900825487650652224) (lf 999907975236206628) (lf 6375858207)) (node (lf 6644342851) (lf 112163609083976) (lf 6644342851) (lf 6644342851)) (node (lf 14967070879) (lf 8855446061760190873654) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 7231799291609604079624) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3309935) (lf 828759097855049740) (lf 1597579)) (node (lf 129205167038635) (lf 1035951068658057312) (lf 8191246189211708604484) (lf 129205167038635)) (node (lf 129206509478091) (lf 1116994970222805032) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245291) (lf 1080976073640771648) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 918828892453707914) (lf 136348770959384) (lf 792716001010810902) (lf 918828892453707914)) (node (lf 132504104607919) (lf 1026920777309929496) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595533) (lf 8043618180232095678508) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007735) (lf 9150666034429723279432) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 1008900883859898412) (lf 7453232291282698944544) (lf 13745439023113)) (node (lf 4362575931) (lf 131951865233448) (lf 4362575931) (lf 4362575931)) (node (lf 51133398278171) (lf 7822257256844736544822) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260685) (lf 9150612004428334268512) (lf 3260685) (lf 3260685))) (node (node (lf 10625612834976808763408) (lf 112163608911944) (lf 909828290939273254) (lf 10625612834976808763408)) (node (lf 55530236715075) (lf 136353133330552) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101321425) (lf 8412580091001303466042) (lf 15101321425) (lf 15101321425)) (node (lf 3277119) (lf 765686706262540296) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 8781559983183671934988) (lf 9463472261)) (node (lf 33538124898317) (lf 1117019160754192486) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713566560397) (lf 1080973869248479272) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726117) (lf 8486511185782886891584) (lf 15906726117) (lf 15906726117))) (node (node (lf 927837191354269830) (lf 123155772399712) (lf 909828289865531414) (lf 927837191354269830)) (node (lf 1466515) (lf 1053947873035026456) (lf 1466515) (lf 1466515)) (node (lf 5704933395) (lf 9150449846254446313516) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 1053965471798083680) (lf 958565) (lf 958565))) (node (node (lf 120407060603027) (lf 954863182198259719) (lf 7453376406470775062560) (lf 120407060603027)) (node (lf 106115691405487) (lf 864791194482769974) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 9150449851752004452406) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 101165137092630) (lf 3490073) (lf 3490073))) (node (node (lf 11476983971) (lf 1080973871060746312) (lf 122056931524646) (lf 11476983971)) (node (lf 125908377247941) (lf 1053965468576858208) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181459491) (lf 1008918479200059450) (lf 7181459491) (lf 7181459491)) (node (lf 3227975) (lf 7305703361494888349704) (lf 3227975) (lf 3227975)))) (node (node (node (lf 22541666230281) (lf 10470088715) (lf 7453232284685629177876) (lf 22541666230281)) (node (lf 1433647) (lf 126454307012632) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1026940568519524392) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 1026932878649098312) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5570256915) (lf 105562176487464) (lf 8191291199919214952470) (lf 5570256915)) (node (lf 105015777091763) (lf 1026937269984591896) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308438262509879364) (lf 1080976072298594348) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007677) (lf 8634058127770183745620) (lf 1007677) (lf 1007677))) (node (node (lf 121506572181645) (lf 900822189384204346) (lf 909820588183601188) (lf 121506572181645)) (node (lf 1441187619047702560) (lf 1008908581582143546) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 1080976072969682998) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7305541231908302716936) (lf 3227943) (lf 3227943))) (node (node (lf 56628003282983) (lf 126457528238091) (lf 909828291610361904) (lf 56628003282983)) (node (lf 12027736546106405347334) (lf 900814488306286632) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604253569890156580) (lf 8634058113476532584506) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359067) (lf 7453376393276635529224) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 82472767504396) (lf 77978150488493595035746308)) (node (lf 32438613270563) (lf 1117009264881107028) (lf 13960151120) (lf 32438613270563)) (node (lf 14027399365) (lf 1080963973643681832) (lf 14027399365) (lf 14027399365)) (node (lf 130857387704518) (lf 8265042170506912530496) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 9887652990688889487364) (lf 109960223064088) (lf 6272586621870053474326) (lf 9887652990688889487364)) (node (lf 62125695688745) (lf 900814488306286616) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 7822239236948668891180) (lf 1712209) (lf 1712209)) (node (lf 1657386792527724592) (lf 8634085142770878251080) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 954848892909928580) (lf 864785690750451723) (lf 7305793443383040573466) (lf 954848892909928580)) (node (lf 32439015923739) (lf 94568469332008) (lf 32439015923739) (lf 32439015923739)) (node (lf 122059885166742) (lf 8634103141776224976940) (lf 122059885166742) (lf 122059885166742)) (node (lf 3482023) (lf 8855446081551400173658) (lf 3482023) (lf 3482023))) (node (node (lf 14966595743) (lf 954868679756480523) (lf 13556596772) (lf 14966595743)) (node (lf 13356277955) (lf 1026930676673052744) (lf 13356277955) (lf 13356277955)) (node (lf 1826975) (lf 9150611981338590085174) (lf 1826975) (lf 1826975)) (node (lf 3359031) (lf 82472499068936) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 909828289194442764) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1080987064931844192) (lf 122058944790596) (lf 6862972516324592599178)) (node (lf 129207314800843) (lf 981890277923356712) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458690218) (lf 8412670166292385923136) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 385041) (lf 100066028216374) (lf 828753600967917590) (lf 385041)) (node (lf 131953275027628) (lf 1116992771199516696) (lf 131953275027628) (lf 131953275027628)) (node (lf 123709085556937) (lf 8633913990591875072044) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007715) (lf 1035944476218802260) (lf 1007715) (lf 1007715))) (node (node (lf 1261025489527685128) (lf 1053936877918584843) (lf 7453277327278972731424) (lf 1261025489527685128)) (node (lf 1564735) (lf 864785696924631084) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 8486340043499488362550) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 9150666047623862812768) (lf 3244303) (lf 3244303))) (node (node (lf 123705863954589) (lf 954873081494143048) (lf 7674728331454972461094) (lf 123705863954589)) (node (lf 11953868501719538221060) (lf 1035944472997576788) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123709890896033) (lf 9150449853951027707962) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408193) (lf 909801896485879816) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 7453160227091591118868) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1117024658043895920) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 125358016593960) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 8486529200181396406336) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 126454307283046) (lf 7453367393773962166294) (lf 5435957261)) (node (lf 12550824099) (lf 954873077803057176) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 8265042159511796252716) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 1053967670821339236) (lf 7986798647) (lf 7986798647))) (node (node (lf 6862900449933387776138) (lf 981884783385329718) (lf 8191264183819008819232) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 981884784794615862) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 8265042165009354391606) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 11141079078) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 116561923858516) (lf 96768432144426) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 1053967667600113764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 1080976073238118458) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 855785093397463048) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605864921497911300) (lf 119855827861515) (lf 96766955749396) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 94560953106456) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 1035951066443415592) (lf 7449747535) (lf 7449747535)) (node (lf 16175194343) (lf 1117004871196672072) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 13691346984) (lf 7674566195271317061658) (lf 14161191059)) (node (lf 101717107859607) (lf 1117009263874179096) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804051) (lf 8412670155297269645356) (lf 14832804051) (lf 14832804051)) (node (lf 14020074998952721350716) (lf 8486511196778003169364) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 990878240020267148) (lf 954865384912748602) (lf 909823886718533668) (lf 990878240020267148)) (node (lf 106115691389105) (lf 1080966175620202554) (lf 106115691389105) (lf 106115691389105)) (node (lf 1576312652513787934) (lf 8412670160794827784246) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3424553) (lf 828743704423596040) (lf 3424553) (lf 3424553))) (node (node (lf 127005875298467) (lf 131955086647408) (lf 107763951239216) (lf 127005875298467)) (node (lf 13893181639) (lf 1008900880973791272) (lf 13893181639) (lf 13893181639)) (node (lf 129757741859012) (lf 8486511182484352008250) (lf 129757741859012) (lf 129757741859012)) (node (lf 3490139) (lf 7674755336560062316552) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 7453205258689818394636) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1080983766396960858) (lf 107764890763326) (lf 90067113590792198824411146)) (node (lf 936859236700815496) (lf 112162668757032) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071983720075411622) (lf 8855337980866691924032) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1206988890263601156) (lf 119855827861528) (lf 8191048005539336503318) (lf 1206988890263601156)) (node (lf 35737416572945) (lf 1008900880973791256) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192777) (lf 8486322023603420708908) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 8634103157169387765832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84022336846697872777953286) (lf 112161729863724) (lf 111061009776666) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 109961632350248) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843401) (lf 8855473077860397006892) (lf 1843401) (lf 1843401)) (node (lf 3178761) (lf 8855464095949909688410) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 1026926277217255488) (lf 15972810788) (lf 12819095703)) (node (lf 13624729795) (lf 1117002669220626504) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457348688) (lf 8855491097756464660534) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 84671522357256) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 7453367388276404027404) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 1053967666190827620) (lf 8191291226307494019142) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 1053947873035026472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941613) (lf 9150539929242110165056) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 105563586355264) (lf 6494019608349008805910) (lf 1433739)) (node (lf 1466419) (lf 1026922976333217816) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 918839888643096620) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811059) (lf 1008926176989413466) (lf 811059) (lf 811059))) (node (node (lf 50031738707987) (lf 1116987274648551468) (lf 891813892027105312) (lf 50031738707987)) (node (lf 35738356211759) (lf 981879287236476972) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584816600607743361050) (lf 7379562420672666271798) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178773) (lf 9150666049822886068324) (lf 3178773) (lf 3178773))) (node (node (lf 123156108132508) (lf 1026930672914726919) (lf 8191246172719034187814) (lf 123156108132508)) (node (lf 125907571876035) (lf 1008926173768187994) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 8265042167208377647162) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 828753600028393480) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3391869) (lf 828750302298767380) (lf 73735)) (node (lf 130304007577771) (lf 100066027552792) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 136353133035560) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 8855473088855513284672) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 131951865421936) (lf 7453376400973216923670) (lf 3288604689)) (node (lf 12349489300) (lf 119860458373144) (lf 12349489300) (lf 12349489300)) (node (lf 1794259) (lf 8855337969871575646252) (lf 1794259) (lf 1794259)) (node (lf 206716307161204) (lf 1080990368097239142) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539877081226) (lf 1026920779659116598) (lf 122056528871456) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 1053942378832674870) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 8855337975369133785142) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 11812167728) (lf 3211553) (lf 3211553))) (node (node (lf 55528357437477) (lf 119860458774618) (lf 7453340383171314171946) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 1080990364876013670) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 8412670162993851039802) (lf 15772442819) (lf 15772442819)) (node (lf 3244369) (lf 12349145096) (lf 3244369) (lf 3244369)))) (node (node (node (lf 109960357789828) (lf 2684551175) (lf 7305793440084505690132) (lf 109960357789828)) (node (lf 7449468967) (lf 109955994943512) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 1053967664244621352) (lf 6375989319) (lf 6375989319)) (node (lf 16040943847) (lf 8486457146985404858440) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161240211) (lf 123154362794024) (lf 909811792090529818) (lf 14161240211)) (node (lf 855785096552530070) (lf 1026943867054456856) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14295802005) (lf 9150539918246993887276) (lf 14295802005) (lf 14295802005)) (node (lf 1949918) (lf 8486529211176512684116) (lf 1949918) (lf 1949918))) (node (node (lf 2214846487) (lf 1008908580441292858) (lf 1507364) (lf 2214846487)) (node (lf 106115624272048) (lf 954868684588482624) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195679) (lf 9150539923744552026166) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 7674512142180183867400) (lf 3195179) (lf 3195179))) (node (node (lf 1035927981531652230) (lf 136353133191288) (lf 111062486171696) (lf 1035927981531652230)) (node (lf 15503777987) (lf 1080958476085461032) (lf 15503777987) (lf 15503777987)) (node (lf 15839568068) (lf 8634103149472806371386) (lf 15839568068) (lf 15839568068)) (node (lf 3375457) (lf 8191291192222633558024) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 9395535884) (lf 1335431)) (node (lf 102816082665643) (lf 1026943867054456839) (lf 8191264200311683235902) (lf 102816082665643)) (node (lf 12175256455500754599946) (lf 1026922976333217832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176133265261609034) (lf 1008918479602712640) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552966797) (lf 126452897726488) (lf 7305631311597431685142) (lf 112711552966797)) (node (lf 91882494582086001678942224) (lf 1116987273641295896) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226540187664) (lf 7084387488397454164012) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507124760752) (lf 8855473093253559795784) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12282159251) (lf 954857688062918700) (lf 909815090625413152) (lf 12282159251)) (node (lf 104466155454634) (lf 123155772080168) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711950537) (lf 9150666019036560490540) (lf 16711950537) (lf 16711950537)) (node (lf 3293449) (lf 9150639022727563657306) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1080969473014235200) (lf 828759099599880230) (lf 1318945)) (node (lf 15235375299) (lf 125358017052772) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401323032608) (lf 918839889582620730) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522875) (lf 7231844327605877866504) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3539315) (lf 108861046964236) (lf 4630618117)) (node (lf 26941055131661) (lf 1053968765970890854) (lf 122059347443786) (lf 26941055131661)) (node (lf 130306155323595) (lf 954873077803057192) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194661) (lf 8634058116775067467840) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695879) (lf 116558702633044) (lf 96767089967126) (lf 1695879)) (node (lf 3959840787) (lf 900825483422728216) (lf 3959840787) (lf 3959840787)) (node (lf 1080987069898653896) (lf 8412580083304722071596) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1859763) (lf 1080983771027472474) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 900819985864507399) (lf 7305793446681575456800) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1053936881274535980) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867210) (lf 8412580088802280210486) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 9150666053121420951658) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 1053952273028038728) (lf 111061815083046) (lf 2617548835)) (node (lf 125907840344261) (lf 1080983767806247002) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 8855337977568157040698) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 6494019600652427411464) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3506557) (lf 87970862596116) (lf 1122439)) (node (lf 129754184655018) (lf 13691486232) (lf 129754184655018) (lf 129754184655018)) (node (lf 8707800064226900869260) (lf 1053958868151468072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929871) (lf 9150666030031676768320) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1543675923) (lf 94567328481320) (lf 7674755344256643710998) (lf 1543675923)) (node (lf 34638307581975) (lf 128656551526424) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 1008918478260535340) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 1117024662674407536) (lf 1007707) (lf 1007707))) (node (node (lf 121506572230805) (lf 1080963975187660854) (lf 909818389160312868) (lf 121506572230805)) (node (lf 1581121) (lf 900822190525055034) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1008918478931623990) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 13959602256) (lf 3195173) (lf 3195173))) (node (node (lf 10773348921001831055364) (lf 125358016880740) (lf 7674755355251759988778) (lf 10773348921001831055364)) (node (lf 56630151028807) (lf 1117024659453182064) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930162520133) (lf 9150539925943575281722) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424597) (lf 7305793433487435923464) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 94567060045848) (lf 7674737328758622568468) (lf 221195)) (node (lf 16040468655) (lf 125351036780568) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 1117019159478976552) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 8265123239698251857992) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243006692703223812) (lf 126453166161960) (lf 6494019610548032061466) (lf 1243006692703223812)) (node (lf 12953526455) (lf 1035953265466703896) (lf 12953526455) (lf 12953526455)) (node (lf 1728711) (lf 8634058105779951190060) (lf 1728711) (lf 1728711)) (node (lf 15973728446) (lf 8634112170965712289876) (lf 15973728446) (lf 15973728446))) (node (node (lf 4228112411) (lf 1080966174210916410) (lf 936856480001851428) (lf 4228112411)) (node (lf 1597507) (lf 1035933477881299008) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 9150566945342316298294) (lf 15101321423) (lf 15101321423)) (node (lf 3326251) (lf 6272568599774962565128) (lf 3326251) (lf 3326251))) (node (node (lf 26940786663433) (lf 981901276328181844) (lf 891820490707484740) (lf 26940786663433)) (node (lf 40136939708425) (lf 900819985864507432) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219142) (lf 8855473085556978401338) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 7231799293808627335180) (lf 548869)) (node (lf 1333091880732491784) (lf 1035944471588290644) (lf 936859785516154954) (lf 1333091880732491784)) (node (lf 110514274869385) (lf 1026920777309929512) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526567) (lf 918844288031850560) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 105557411430407) (lf 8781559987581718446100) (lf 1400971)) (node (lf 16040452263) (lf 819749693805658136) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 7084369473998944649260) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171728) (lf 9150566955237920948296) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10537312389) (lf 819749699509993516) (lf 909828290133966874) (lf 10537312389)) (node (lf 34638710399019) (lf 1080992560946429976) (lf 34638710399019) (lf 34638710399019)) (node (lf 14967005383) (lf 8855446056262632734764) (lf 14967005383) (lf 14967005383)) (node (lf 3318163) (lf 9150666041026793046100) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 112163072041024) (lf 13288128548) (lf 10805829787)) (node (lf 5033746499) (lf 954873082634993736) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 8486529194683838267446) (lf 14967070927) (lf 14967070927)) (node (lf 3522861) (lf 7305586267904576503816) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3342703) (lf 7010555458514021908492) (lf 1335443)) (node (lf 102816082649251) (lf 1053965465221332999) (lf 108864805060676) (lf 102816082649251)) (node (lf 120410282221763) (lf 900825483422728232) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 1117004870659801152) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 10470088744) (lf 909809593067274262) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 1035927976698888216) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573321) (lf 8264979109117012951084) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 981901280690258004) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 1026915279751708683) (lf 91270202834976) (lf 18143619768329)) (node (lf 4094124077) (lf 136349911810088) (lf 4094124077) (lf 4094124077)) (node (lf 51133398212635) (lf 8043618185729653817398) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293453) (lf 9150621011627589025888) (lf 3293453) (lf 3293453))) (node (node (lf 10625756950164884619280) (lf 112163608395787) (lf 12349390886) (lf 10625756950164884619280)) (node (lf 55531042021443) (lf 981901277469032532) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321377) (lf 8486367067296275890234) (lf 15101321377) (lf 15101321377)) (node (lf 3309887) (lf 792708304429416456) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 114358605185036) (lf 10000343173)) (node (lf 33538393350181) (lf 1080992562489983082) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849485) (lf 116561923440680) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726093) (lf 8634085138372831739968) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 123155772432480) (lf 7453340372176197894166) (lf 1140957193)) (node (lf 12550856883) (lf 1080969471201902616) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 918844286689673260) (lf 6107586627) (lf 6107586627)) (node (lf 958549) (lf 1080987069562355808) (lf 958549) (lf 958549))) (node (node (lf 120409073885339) (lf 954863185621057590) (lf 7674737335355692335136) (lf 120409073885339)) (node (lf 106115691405471) (lf 900819991501799478) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 918844287360761910) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 101165405528090) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 1117002667811340360) (lf 130853024677926) (lf 12013854883)) (node (lf 117111747289221) (lf 1080987066341130336) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 1026932877709574202) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 7453277314084833198088) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 9060024331) (lf 6494019607249497178132) (lf 40134926082057)) (node (lf 3288719403) (lf 128653330300952) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1080983764853276712) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 1035940077903855688) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 105562444922920) (lf 114359276273686) (lf 10134659219)) (node (lf 101717107957927) (lf 1035944469373550616) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879316) (lf 1117004869317623852) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 893021) (lf 8855419056655101018196) (lf 893021) (lf 893021))) (node (node (lf 720662262378037388) (lf 112162669387834) (lf 11408850980) (lf 720662262378037388)) (node (lf 11806208975238779502624) (lf 1026922980091658298) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690034767) (lf 1117004869988712502) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 7453115184498247565320) (lf 3260711) (lf 3260711))) (node (node (lf 56628540153895) (lf 128656551764074) (lf 12349472816) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 112161729118248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076771388835266596) (lf 8855419042361449857082) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 7674737322161552801800) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 693631310845132812) (lf 1106053)) (node (lf 58827831877675) (lf 1117009265149542484) (lf 15973417070) (lf 58827831877675)) (node (lf 114912455598217) (lf 1116992771199516712) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857387704486) (lf 8412616123096857378880) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1206973497100812292) (lf 109960491499544) (lf 7010456384819777716246) (lf 1206973497100812292)) (node (lf 35737416605737) (lf 112161729118232) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 8043600165833586163756) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107217) (lf 8855446071655795523656) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 864785695783780396) (lf 7453376403172240179226) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 100066027552808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843413) (lf 8855464070661142249516) (lf 1843413) (lf 1843413)) (node (lf 3514795) (lf 9150593986731289870426) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 954868683447631936) (lf 999913472794427428) (lf 10671579287)) (node (lf 13624713411) (lf 1035937875927810120) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 8634112154473037873206) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 6272586614173472079880) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3457393) (lf 12349177868) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1117015861950873696) (lf 130855037943876) (lf 8633859947400709554314)) (node (lf 8043708269824413548682) (lf 1008911876090232872) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071986469458493610) (lf 8486457142587358347328) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647185) (lf 100066028249142) (lf 7453232285785140805654) (lf 647185)) (node (lf 1080969475564880044) (lf 900822184887795736) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178579145) (lf 8855274919476792344620) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007699) (lf 1053958874728317012) (lf 1007699) (lf 1007699))) (node (node (lf 1261025489527668744) (lf 1053936880133685292) (lf 96767761055776) (lf 1261025489527668744)) (node (lf 35738356244535) (lf 900814493943660588) (lf 35738356244535) (lf 35738356244535)) (node (lf 50033349713947) (lf 8633913996089433210934) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 9150621013826612281444) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454623) (lf 981894678989979720) (lf 107763280150566) (lf 123708011454623)) (node (lf 11953940559313576148996) (lf 1053958871507091540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101206689) (lf 918844287629197370) (lf 15101206689) (lf 15101206689)) (node (lf 3440961) (lf 9127100424) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 82473304375316) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 1117024658312331376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 126457528238120) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177901) (lf 8634103152771341254720) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731785) (lf 126454307012619) (lf 7674728322658879438870) (lf 2214731785)) (node (lf 12550824083) (lf 1035937872303685656) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 8412616112101741101100) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 1080989268585611364) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 981884783653765174) (lf 111061412429856) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 1008906382558887990) (lf 12953575583) (lf 12953575583)) (node (lf 15101305051) (lf 8412616117599299239990) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 101166479269930) (lf 3293467) (lf 3293467))) (node (node (lf 1017911383730471075) (lf 116561923440651) (lf 909828291207708714) (lf 1017911383730471075)) (node (lf 7822338331541218279556) (lf 1080989265364385892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 1117004870257147962) (lf 15772475619) (lf 15772475619)) (node (lf 3244363) (lf 882806691161735176) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760605869319544422404) (lf 123154362793995) (lf 891813891221798932) (lf 79791760605869319544422404)) (node (lf 4228243499) (lf 100059182333976) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1053965465221333032) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 8043735289215570313288) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403111059) (lf 116557292929064) (lf 87971265249306) (lf 10403111059)) (node (lf 105015642841255) (lf 1026940568519524376) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916741) (lf 8486457131592242069548) (lf 14295916741) (lf 14295916741)) (node (lf 1941725) (lf 8634085149367948017748) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489035404) (lf 981886982408585274) (lf 11811553316) (lf 990879889489035404)) (node (lf 106115691389089) (lf 1116994972639232058) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321435) (lf 8486457137089800208438) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 7231790284410349322248) (lf 3457321) (lf 3457321))) (node (node (lf 819750800901554310) (lf 131955086458891) (lf 7453376415266868084784) (lf 819750800901554310)) (node (lf 127007486189767) (lf 1026915279751708712) (lf 127007486189767) (lf 127007486189767)) (node (lf 15839568098) (lf 8634085135074296856634) (lf 15839568098) (lf 15839568098)) (node (lf 3277151) (lf 8191264170624869285896) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 7674566187574735667212) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1080983766665396314) (lf 7453376422963449479230) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 954865381221548072) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 9150485886046581620800) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 123154362794008) (lf 6493974572352735019030) (lf 95118293049477)) (node (lf 62126769446953) (lf 1026915279751708696) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750363153) (lf 8633895976193365557292) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507124990160) (lf 8855464086054305038408) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10256524826167014998022) (lf 112161729118219) (lf 8781559990880253329434) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 13691486248) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040033) (lf 9150620983040286703660) (lf 2040033) (lf 2040033)) (node (lf 3211529) (lf 9150612001129799385178) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 1026926277485690944) (lf 6494019617145101828134) (lf 14966579351)) (node (lf 14161600707) (lf 116561924030548) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348640) (lf 9150639002936354357302) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391803) (lf 6125039683181291503624) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 7674728317161321299980) (lf 4630585349)) (node (lf 1417261) (lf 1080989263955099748) (lf 114362497499206) (lf 1417261)) (node (lf 8634058124478159274122) (lf 1080969471201902632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 8265123235300205346880) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695883) (lf 109961632866376) (lf 7453250300183650320406) (lf 1695883)) (node (lf 3959873587) (lf 1053944574500093976) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823360118984) (lf 7822284272944942678060) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 679987) (lf 1026940575498928218) (lf 679987) (lf 679987))) (node (node (lf 10404224882845061103626) (lf 1116987274916986924) (lf 909828290536620064) (lf 10404224882845061103626)) (node (lf 35738356211743) (lf 1008900885000749100) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610379350171) (lf 918839889314185270) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 8855491124144743727206) (lf 3195157) (lf 3195157))) (node (node (lf 1008911880453079196) (lf 1026930675263766600) (lf 108862791794726) (lf 1008911880453079196)) (node (lf 117111747289283) (lf 1026940572277702746) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 8412616119798322495546) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7305658325498614562824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3416479) (lf 7231844334202947633172) (lf 188423)) (node (lf 130303739125901) (lf 102265050841112) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 981901273039798312) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 9150620994035402981440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5436088337) (lf 131951865454704) (lf 7674737329858134196246) (lf 5436088337)) (node (lf 1458324) (lf 123158993305624) (lf 1458324) (lf 1458324)) (node (lf 1728707) (lf 9150485875051465343020) (lf 1728707) (lf 1728707)) (node (lf 25233924212) (lf 1117019165116268646) (lf 25233924212) (lf 25233924212))) (node (node (lf 88521223397525) (lf 1026920779927552054) (lf 765703198936973348) (lf 88521223397525)) (node (lf 12819292335) (lf 1080963976596946998) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 9150485880549023481910) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 1507445) (lf 3244321) (lf 3244321))) (node (node (lf 55528088969221) (lf 123158993625184) (lf 7453367404769078444074) (lf 55528088969221)) (node (lf 8412670172896167501956) (lf 1117019161895043174) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 8486457139288823463994) (lf 15772442787) (lf 15772442787)) (node (lf 3342675) (lf 7305766411889671651336) (lf 3342675) (lf 3342675)))) (node (node (node (lf 109960357789828) (lf 9060024344) (lf 7453367392674450538516) (lf 109960357789828)) (node (lf 11879702699) (lf 13690535960) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 1080989262411497512) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 8634031099575349706824) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 123154631229480) (lf 6272640667264605274138) (lf 1220629)) (node (lf 828762948696850582) (lf 1035951066443415576) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510330671253) (lf 8265123224305089069100) (lf 121510330671253) (lf 121510330671253)) (node (lf 1949886) (lf 8634103163766457532500) (lf 1949886) (lf 1949886))) (node (node (lf 4228128799) (lf 1026922978950807610) (lf 909831583300042788) (lf 4228128799)) (node (lf 106115624272032) (lf 981890282352754752) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321423) (lf 8265123229802647207990) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 81372987424776) (lf 3244331) (lf 3244331))) (node (node (lf 8486322024707295297670) (lf 981901273039798279) (lf 114361021104176) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 1116987273641295912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 8855464078357723643962) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 114358336749576) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 7453232280287582666764) (lf 1597575)) (node (lf 129204361732267) (lf 1026943869403299936) (lf 111063425695806) (lf 129204361732267)) (node (lf 12175328513094792527882) (lf 1035930175722176552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176133265261609002) (lf 1026932878112227392) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 774704907278172292) (lf 128651921014808) (lf 7453205264187376533526) (lf 774704907278172292)) (node (lf 91882494649641645491159056) (lf 864791188308672536) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12396716473473078771728) (lf 7379535393577343860780) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132506990543024) (lf 9150620998433449492552) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12282224791) (lf 954857688331354156) (lf 936836688792289312) (lf 12282224791)) (node (lf 104466155454618) (lf 125354795368488) (lf 104466155454618) (lf 104466155454618)) (node (lf 136354475966664) (lf 7084387493895012302902) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178765) (lf 9150666044325327929434) (lf 3178765) (lf 3178765))) (node (node (lf 53328528793625) (lf 1116998269764829248) (lf 7305703377987562766374) (lf 53328528793625)) (node (lf 8338874188302428700867) (lf 126457528680550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321437) (lf 7822284280641524072506) (lf 15101321437) (lf 15101321437)) (node (lf 3326269) (lf 7305631303900850290696) (lf 3326269) (lf 3326269)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 7674755338759085572108) (lf 2483200005)) (node (lf 59926672416811) (lf 1080990363466727526) (lf 122059750096976) (lf 59926672416811)) (node (lf 114912724082829) (lf 981894675969933352) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 8855419045659984740416) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 116558702665812) (lf 855785094336987158) (lf 1433759)) (node (lf 1499315) (lf 112163071459352) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 8486367059599694495788) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1117012568046501978) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 900819990092513334) (lf 7674728328156437577760) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 1080958479038808108) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253867162) (lf 8486367065097252634678) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 936823497136144392) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 1080973869248479239) (lf 8781559997477323096102) (lf 2885984291)) (node (lf 112713432342661) (lf 1117012564825276506) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024067) (lf 9150485882748046737466) (lf 6913024067) (lf 6913024067)) (node (lf 3293509) (lf 7010528434717234380808) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 3539325) (lf 765693303332306964) (lf 1237127)) (node (lf 1062946280693907596) (lf 116558702215192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 1080980466318344232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929839) (lf 954875284611039304) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812111379) (lf 100064618266664) (lf 8191264178321450680342) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 131955086458904) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 1026932876770050092) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 8265123246295321624660) (lf 1007675) (lf 1007675))) (node (node (lf 88521223348365) (lf 1080963975456096310) (lf 11140382756) (lf 88521223348365)) (node (lf 35738356162593) (lf 112162669559866) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 1026932877441138742) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 630578717038575624) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 125358016593931) (lf 8191264189316566958122) (lf 1368103)) (node (lf 12027628456416746422278) (lf 819749693805658152) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 55531981545509) (lf 8265123232001670463546) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473749) (lf 7453367386077380771848) (lf 3473749) (lf 3473749)))) (node (node (node (lf 352267) (lf 100059182202887) (lf 8191246162823429537812) (lf 352267)) (node (lf 11745452199) (lf 126450682626072) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 1080992560946429992) (lf 14966989007) (lf 14966989007)) (node (lf 8855513644349823500462) (lf 8412697192288196706376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981044251920580612) (lf 128652189450280) (lf 828755800259641370) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 1053967664244621336) (lf 16711622839) (lf 16711622839)) (node (lf 1728663) (lf 8855419034664868462636) (lf 1728663) (lf 1728663)) (node (lf 3162371) (lf 8855473099850629562452) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 1080966174479351866) (lf 13153894436) (lf 6375596059)) (node (lf 4765294659) (lf 1053947876390813760) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 8412724203990356328502) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 6493929528659879837704) (lf 3375405) (lf 3375405))) (node (node (lf 26940786647049) (lf 1008922873824018516) (lf 909834889216999492) (lf 26940786647049)) (node (lf 44535120453641) (lf 112162400288808) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012121219110) (lf 9150620990736868098106) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539297) (lf 81373255860236) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286739) (lf 3506533) (lf 7453160222693544607756) (lf 286739)) (node (lf 1400875) (lf 1080980467862077524) (lf 999910180299456586) (lf 1400875)) (node (lf 14027399367) (lf 1035927976698888232) (lf 14027399367) (lf 14027399367)) (node (lf 127008828350631) (lf 7822320312737077985344) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 105562176487448) (lf 114359142055956) (lf 1663115)) (node (lf 16040583343) (lf 837764092583575576) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 7379517379178834346028) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662171696) (lf 8412724213885960978504) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14295474325) (lf 837764098019508268) (lf 7453340374375221149722) (lf 14295474325)) (node (lf 34638710399003) (lf 1117021358502264856) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967005335) (lf 9150593961442522431532) (lf 14967005335) (lf 14967005335)) (node (lf 3326211) (lf 8412724223781565628506) (lf 3326211) (lf 3326211))) (node (node (lf 10805829783) (lf 954868679756480519) (lf 936859778536783908) (lf 10805829783)) (node (lf 5570617411) (lf 981894680399265864) (lf 5570617411) (lf 5570617411)) (node (lf 14967070879) (lf 8634103147273783115830) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 7453160220494521352200) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3375473) (lf 7453277316283856453644) (lf 1597587)) (node (lf 129205167055019) (lf 1053965467167572064) (lf 8191291225207982391364) (lf 129205167055019)) (node (lf 129206375243971) (lf 112163071459368) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962027) (lf 8043735284817523802176) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 139275) (lf 10470121512) (lf 936831191234150422) (lf 139275)) (node (lf 105564995961004) (lf 1053942375476805656) (lf 105564995961004) (lf 105564995961004)) (node (lf 132505178595529) (lf 8412553061706957799468) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 1008922878454530132) (lf 974931) (lf 974931))) (node (node (lf 18143619751945) (lf 1035922479140667403) (lf 7453250305681208459296) (lf 18143619751945)) (node (lf 4362575917) (lf 819749700650844204) (lf 4362575917) (lf 4362575917)) (node (lf 52232909905995) (lf 8264979114614571089974) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 8855491120846208843872) (lf 3162383) (lf 3162383))) (node (node (lf 87046201075363972919787536) (lf 112163608944712) (lf 7453340380972290916390) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 1008922875233304660) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305041) (lf 8633941019886220738618) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 855758700152127496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 6493929535256949604372) (lf 13221568645)) (node (lf 26941055082509) (lf 1080992562758418538) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 119860458373160) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726061) (lf 8855446067257749012544) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 125354795368459) (lf 8191210135125922136086) (lf 2214731789)) (node (lf 12282388643) (lf 1116998268757737496) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 7822320301741961707564) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 1117015866581385312) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 954863182198259723) (lf 108862389141536) (lf 120409073901723)) (node (lf 12953575611) (lf 112162401124406) (lf 12953575611) (lf 12953575611)) (node (lf 6510321755) (lf 7822320307239519846454) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 792721503602212896) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 1117002668079775816) (lf 828759099868315690) (lf 15235080355)) (node (lf 125907840311429) (lf 1117015863360159840) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 1035940076964331578) (lf 15772459235) (lf 15772459235)) (node (lf 3408201) (lf 7674638242969750470664) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266635) (lf 7453250299084138692628) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 131951865233432) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1117012562409111592) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090855) (lf 1053954476413370440) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 109960223064104) (lf 122055857782806) (lf 10403094675)) (node (lf 105015777091751) (lf 1053958868151468056) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308434414017740820) (lf 8043735273822407524396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 892989) (lf 9150566961834990714964) (lf 892989) (lf 892989))) (node (node (lf 990879889489084564) (lf 112162669420602) (lf 855780690384781348) (lf 990879889489084564)) (node (lf 1441187619047604256) (lf 1035930179346415674) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034719) (lf 8043735279319965663286) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309863) (lf 76974940848136) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 128656551526411) (lf 7453340386469849055280) (lf 88858040197222780681601030)) (node (lf 13490512067) (lf 954857684640038952) (lf 13490512067) (lf 13490512067)) (node (lf 13134604257418382180388) (lf 9150566947541339553850) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440987) (lf 8191246156226359771144) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 6493947545257412608012) (lf 1138821)) (node (lf 58827831894059) (lf 1008926172358901850) (lf 7305793463174249873470) (lf 58827831894059)) (node (lf 13490495625) (lf 864793387331960872) (lf 13490495625) (lf 13490495625)) (node (lf 127008761233574) (lf 8486403099391829803072) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 9887652990688889487364) (lf 13691314200) (lf 7453178242589612261398) (lf 9887652990688889487364)) (node (lf 62125695672361) (lf 954857684640038936) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434569) (lf 8264961094718503436332) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107185) (lf 9150593976835685220424) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30238247673875) (lf 900814492534374444) (lf 7674755346455666966554) (lf 30238247673875)) (node (lf 94905178124558541550665754) (lf 102265050841128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1745097) (lf 9150611975841031946284) (lf 1745097) (lf 1745097)) (node (lf 3547567) (lf 8486529214475047567450) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 981890280943468608) (lf 13959299108) (lf 12819095707)) (node (lf 14161584323) (lf 1053952274437324872) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 8855473083357955145782) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 7305604282303086018568) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3482023) (lf 7453340366678639755276) (lf 872488965)) (node (lf 8633913991695816810634) (lf 1117015862219309152) (lf 7674755370644922777670) (lf 8633913991695816810634)) (node (lf 8634004080183119200394) (lf 1026926274868150312) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1062978719843958954) (lf 8634031095177303195712) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 81605370723245044590002182) (lf 102265051471930) (lf 7674593214670058078230) (lf 81605370723245044590002182)) (node (lf 131954281685166) (lf 112162668757016) (lf 131954281685166) (lf 131954281685166)) (node (lf 132506252353741) (lf 9150422824656682041388) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007667) (lf 1080980472492589140) (lf 1007667) (lf 1007667))) (node (node (lf 1269787) (lf 1080958477629521964) (lf 855785095008075808) (lf 1269787)) (node (lf 35738356244527) (lf 112161730035756) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357961290) (lf 8855274924974350483510) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 8855491123045232099428) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454621) (lf 981894679258415176) (lf 7453376409769309945894) (lf 123708011454621)) (node (lf 112713432342723) (lf 1080980469271363668) (lf 112713432342723) (lf 112713432342723)) (node (lf 1013431976714698912) (lf 7822320309438543102010) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473729) (lf 1071931485487136776) (lf 3473729) (lf 3473729)))) (node (node (node (lf 882786900221427845) (lf 3219847) (lf 7453178241490100633620) (lf 882786900221427845)) (node (lf 90673421238059478307602444) (lf 10469310488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301325) (lf 128656551526440) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 8855464081656258527296) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 128653330538602) (lf 8191237156723686408214) (lf 3288473609)) (node (lf 12416606357) (lf 1080973869248479256) (lf 12416606357) (lf 12416606357)) (node (lf 14295916739) (lf 8486403088396713525292) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 1117018065604640868) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539944263818) (lf 1008906381149601846) (lf 8781559994178788212768) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 1026920781068402742) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 8486403093894271664182) (lf 14832853205) (lf 14832853205)) (node (lf 3326235) (lf 101166881923120) (lf 3326235) (lf 3326235))) (node (node (lf 55528088969251) (lf 116561923891284) (lf 936849888971980842) (lf 55528088969251)) (node (lf 8412634141899923931268) (lf 1117018062383415396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 8043735281518988918842) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 891813890416492552) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760605869320014209030) (lf 10470088728) (lf 909828289731313684) (lf 79791760605869320014209030)) (node (lf 7449468971) (lf 102258474024984) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 1080987063388209192) (lf 6375989323) (lf 6375989323)) (node (lf 16175194319) (lf 8265096218100487585864) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 116557561364520) (lf 765696601867190298) (lf 12013723795)) (node (lf 105015642841239) (lf 1080983764853276696) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804037) (lf 8634031084182186917932) (lf 14832804037) (lf 14832804037)) (node (lf 1933532) (lf 8855446078252865290324) (lf 1933532) (lf 1933532))) (node (node (lf 1302559) (lf 981886982677020730) (lf 107764488110116) (lf 1302559)) (node (lf 106115691323553) (lf 900825489059938368) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 8634031089679745056822) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 7305577260705321746440) (lf 3522857) (lf 3522857))) (node (node (lf 1035923583015338118) (lf 131955086680176) (lf 108863462883376) (lf 1035923583015338118)) (node (lf 15503794375) (lf 1035922479140667432) (lf 15503794375) (lf 15503794375)) (node (lf 15369781444) (lf 8855446063959214129210) (lf 15369781444) (lf 15369781444)) (node (lf 3318163) (lf 111059801817096) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 855760899175383052) (lf 1138823)) (node (lf 90068884532267570048622602) (lf 1117012563415990362) (lf 108864402407486) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 981886979388424232) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 954875284074168384) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112710479093893) (lf 123154631229464) (lf 828750302432985110) (lf 112710479093893)) (node (lf 62125695639569) (lf 1053936877918584856) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 8855256905078282829868) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124990128) (lf 9150611991234194735176) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10256632915856673923078) (lf 112161729896492) (lf 101165807468576) (lf 10256632915856673923078)) (node (lf 105015911211163) (lf 116558702215208) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040009) (lf 8855491092258906521644) (lf 2040009) (lf 2040009)) (node (lf 3227913) (lf 8855473103149164445786) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 1035933474257109003) (lf 7453250308979743342630) (lf 14966841503)) (node (lf 15235342531) (lf 119860458913882) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600452128) (lf 9150666024534118629430) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3440955) (lf 6493974564656153624584) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3424627) (lf 107761535320076) (lf 1409392645)) (node (lf 26941055131685) (lf 1117018061242564708) (lf 122059079008326) (lf 26941055131685)) (node (lf 114912724082885) (lf 1116998268757737512) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 8412697187890150195264) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302663) (lf 109961632899144) (lf 828759098526138390) (lf 1302663)) (node (lf 3691405347) (lf 1080966172666970136) (lf 3691405347) (lf 3691405347)) (node (lf 1080987069898670284) (lf 8043645201829859950636) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 111830139851395718072385586) (lf 1035947774753685594) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404368998033136959498) (lf 837769595577647158) (lf 12349341728) (lf 10404368998033136959498)) (node (lf 34638576148527) (lf 1026915283510263852) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 7822284278442500816950) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 9150639029324633423974) (lf 3162391) (lf 3162391))) (node (node (lf 123158188531870) (lf 1026930672914726923) (lf 7674755353052736733222) (lf 123158188531870)) (node (lf 125907840311491) (lf 1035947771532460122) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806339) (lf 8486403096093294919738) (lf 6778806339) (lf 6778806339)) (node (lf 3391811) (lf 7453232278088559411208) (lf 3391811) (lf 3391811)))) (node (node (node (lf 319495) (lf 3441021) (lf 7453205263087864905748) (lf 319495)) (node (lf 130304007577741) (lf 105563585773592) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1008922871206674472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 8855491103254022799424) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 136349911933048) (lf 8191246163922941165590) (lf 5436219409)) (node (lf 1507476) (lf 125358016593944) (lf 1507476) (lf 1507476)) (node (lf 1728659) (lf 954875282731991084) (lf 1728659) (lf 1728659)) (node (lf 2039992) (lf 1080992567120494698) (lf 2039992) (lf 2039992))) (node (node (lf 88521223397517) (lf 1053942377423388726) (lf 855775192826560548) (lf 88521223397517)) (node (lf 12819292319) (lf 1116992773615976502) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 954875283403079734) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 909831586185822270) (lf 3277089) (lf 3277089))) (node (node (lf 55528357404677) (lf 123158993657952) (lf 107763548586026) (lf 55528357404677)) (node (lf 43435608825923) (lf 1080992563899269226) (lf 43435608825923) (lf 43435608825923)) (node (lf 8634112179769926238370) (lf 8634031091878768312378) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375445) (lf 7453340364479616499720) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13422895238) (lf 2684551179) (lf 107762072190996) (lf 13422895238)) (node (lf 11879702695) (lf 116553870016536) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1117018059967332392) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 8855392028460266979400) (lf 16040943791) (lf 16040943791))) (node (node (lf 46730922074131) (lf 126452897726504) (lf 7453232287984164061210) (lf 46730922074131)) (node (lf 855785096552431766) (lf 1053965465221333016) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990909030104334484) (lf 8412697176895033917484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1818814) (lf 8855464092651374805076) (lf 1818814) (lf 1818814))) (node (node (lf 6375612447) (lf 1035930175722176523) (lf 891820483057057828) (lf 6375612447)) (node (lf 106115624206496) (lf 1008911880117026880) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843423) (lf 8412697182392592056374) (lf 1843423) (lf 1843423)) (node (lf 3260715) (lf 5903633718300100444168) (lf 3260715) (lf 3260715))) (node (node (lf 26940786663461) (lf 981901276059746388) (lf 130853695766576) (lf 26940786663461)) (node (lf 1646665) (lf 837769590141796392) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 9150611983537613340730) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440993) (lf 122054918258696) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3244399) (lf 7453250294686092181516) (lf 1204363)) (node (lf 102815948431523) (lf 1026943867054456843) (lf 8781560010671462629438) (lf 102815948431523)) (node (lf 113813212455107) (lf 1053944574500093992) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288167125515646877738) (lf 1035940077366984768) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 918820095354028164) (lf 131950455947288) (lf 87970996813846) (lf 918820095354028164)) (node (lf 106114751783085) (lf 112162400288792) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 918836590108164140) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 8855491107652069310536) (lf 974965) (lf 974965))) (node (node (lf 819742003734659206) (lf 981879286095626284) (lf 10737713184) (lf 819742003734659206)) (node (lf 104466155389082) (lf 126454307012648) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794139) (lf 7379535399074901999670) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 8634103170363527299168) (lf 3195149) (lf 3195149))) (node (node (lf 53328528744465) (lf 1116998270033264704) (lf 7453277330577507614758) (lf 53328528744465)) (node (lf 1613893) (lf 128656551936106) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 8043645209526441345082) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211583) (lf 7453205256490795139080) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 8191264172823892541452) (lf 4630683653)) (node (lf 33538124898341) (lf 1080990361923141643) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793849541) (lf 1008916274136809512) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 9150566950839874437184) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 119857237516378) (lf 882806692101259286) (lf 1695903)) (node (lf 1532083) (lf 954868679756480536) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 8633941012189639344172) (lf 6107603027) (lf 6107603027)) (node (lf 15168323762) (lf 1026943874033811552) (lf 15168323762) (lf 15168323762))) (node (node (lf 120407194837147) (lf 112162400952374) (lf 8191237162221244547104) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 1116987276057837612) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253801626) (lf 8633941017687197483062) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 909804098395127820) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 1080973870792310856) (lf 8191291208715307974694) (lf 2886000675)) (node (lf 117111478853765) (lf 1026943870812586080) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913024035) (lf 954875283671515194) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 7453250292487068925960) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3383707) (lf 792714901499183124) (lf 1368199)) (node (lf 129753983303820) (lf 123155772080152) (lf 129753983303820) (lf 129753983303820)) (node (lf 8707854107422429315212) (lf 1117009263874179112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897103) (lf 981896882375311432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812127763) (lf 100064886702120) (lf 111060741341206) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 136353133035544) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51132995625029) (lf 1035940076024807468) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007725) (lf 8412697198885266473044) (lf 1007725) (lf 1007725))) (node (node (lf 121506840682645) (lf 1116992772206690358) (lf 792726996127137828) (lf 121506840682645)) (node (lf 35738221944865) (lf 954865386053599290) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832738461) (lf 1035940076695896118) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 6272523563778688778248) (lf 3162407) (lf 3162407))) (node (node (lf 30239321546787) (lf 125358016913508) (lf 111062083518506) (lf 30239321546787)) (node (lf 98531217785703672605851654) (lf 837764092583575592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426180) (lf 8412697184591615311930) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490133) (lf 8191237149027105013768) (lf 3490133) (lf 3490133)))) (node (node (node (lf 614411) (lf 100064618266648) (lf 108861583835156) (lf 614411)) (node (lf 12819226795) (lf 128649974317080) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 1117021358502264872) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 8486484168583169130568) (lf 1974385) (lf 1974385))) (node (node (lf 10182981044251920580612) (lf 131950724382760) (lf 7010528444612839030810) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 1080989262411497496) (lf 16711688377) (lf 16711688377)) (node (lf 1827015) (lf 9150566939844758159404) (lf 1827015) (lf 1827015)) (node (lf 3195139) (lf 9150621005030519259220) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 1116994971229945914) (lf 909835981346619428) (lf 4228112407)) (node (lf 5033730115) (lf 1080969474155085888) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 8486511180285328752694) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 828744803935240200) (lf 3391789) (lf 3391789))) (node (node (lf 1333091880732508196) (lf 1008922874092453972) (lf 13154844740) (lf 1333091880732508196)) (node (lf 44535120437257) (lf 954863182198259752) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400238163494748198) (lf 8855491099955487916090) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 675616912335618060) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p37197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e8c0fd931101be04dc3a3884f0f3e0cfa9d1cfbf06120c7c68e535782f601ec9d1931101be4d5c7df901f019e00bc09b8745109a1c74046535784e2015c0bd807b06124d5a988c27100ae01ec85a900706124b3c11d9311042d4e8e138817b00f607ec1468fbf1f0e0c2406f93a2a757191c12e53a98cd21be29d3d3a721ee0b6c84753a780f605ec9d093a5a33e465c856901d04d20c2406f823b274704ec10b9347a68e1d2a9d0c07b04e20b6c85c8f87216a401c0678309037e00bc11d93430431023e3f78725011d1e963f787a4a6af4b3c09d93570ecd4e7e138817b06124b3c1a08763107a1e829ced1a305b6430a9cdc17f25c11f3e3d387cea73321343a253978072022a9cac0db0242044a994d3290431499e0429266a727035c23480aea723010c941472d8e5a02ba9b0c05726c14e3e23d80c2a71b11f40615307a60e023a9c5c11f002201c29c4c7bf0e254e1e13592cea70b1f043e5c84f0f954e0e0428275018510c60438430886b021c21a538187fe12629bec17b00f64df29bfc2db25c14df606f82db25ed4dee10c800702694de6017808ea6ef4c843ba449b8fa2126a398c731015d4dd6279851ca6e7014c0928114a6e30cb40d1536fa6421f4a9b6c727015d4b4e96981e8a6cb4d94057483590aa20d435b536b80a607e40198066a6d30c2419d5367824a03340fd826725c14c0e2c7849ea5c3014c98187ef0ece079c003800325c14c0e029871b0e7e4c0a9b2c72d0f4720843d15363846a0a9a9b0c0df02f201f418482db026a4d2c9afd2f90e914ba600580af25d21bfa9aec7ef0ef11eee41e87baa6b7039499647c58f4e1f129acc7a526af1fbc3a65307a60e02ba9aac729015d4bae18480af25d604d29a9c27b0d294cc699880faa6a34cfc1b4534fa646068a9a6d3210e414d2e06f8112842701f41095349864e0a341b4479590aa1e529a3c8210eed4d1610a934381164d063bc87ef0e494cfe42187aca67b09dc0f646d18da24cee375884110aa214a3b6c82f0ed94ce605b92fc8da71b0425f85490da51c3638687de8fcb21543f25337852a0d8299ad2f90ee9210e42288428e5f1cbc057531381ea0b4a3ecc8550fb14a563b8929505311e4e0df9313259d1c461b087110f254cce0d78376a6631cd44278714a65f11fc06152cb81624b2a996c05d03260ba408f532b86da06c2994c0af25d21dca993c84d0ee14c9641e8762a6471d54990c83d0e2d4c5e02b81fb262d4bde02a80af25ee046298fc85f0f254c762d681b6a6371dcc97f829aa633011403953178062019a38fc84f0e3d49ae35b86eb24d620ca96bc6b725ae1ffa98ac07d00ae06fc9829313842a4c463b0930f909e1dca986c1af06f14c2e02b9304a61305c4057808d260f1c9c426871c8e571cac05747c3815e0f7c395883d0f854c160df81e8a607019c0008112a603022c14c871f25ff213c3c452fd808a01c297dc47901854be641e873aa5ef1cec41e872aa5eb02040ae92caa5e7213439b52f190421d2a96ed2dd0ebd4bbe0bc8112a5db21343af47bf909a1efa975c74725d3213c39452e78ea20692966c1a3015e4b343a8414f8106053a972c0af0e561c0e381873b02294b8e072811e8e7b1cf44108764a5c3044c03392df8e6e4b764268712a5b703ec3a992d9909e1cd296bc85f10654b4604292d0a513021c94447058e0a1d9a96ac04300e1205e42a8816a5a71d9c05787050e5d4b4613f822ea59f06fc0f34787853202bc3c392cd909a1c9a965c049013920b6343870b8e1620b2964c3fd0bf54b1e023840c82a7020c0a952c58cd61bd23c8c493253d1c3e3878790a58707140e386bea583077416e46d389ca1f7c369870d8e1a212295fc6c70d9d4ace95987928e13210c38487ad06c14aee14483608f630af416945978dd6165c95d88528f531fe438687b106c51c4638887a8a57b1ea43c5c85f0f154aee42a87f4a5731ad416f52b787e60e7295ac5510ddd20de41b86b68fb721143ed47438e1a1d0a3f1c85f0fc54ace42f883ea5631adc3f38845106d4abe18e831f059608b2956d2a90d7d4aae15180c2a553009401385d6a54f072c140822ca54b09fc11552a384fa08b2263c4bf098e0eac00587b9109a1bf2950c6450aa210a422b529f8d9e164c94ec843108a1fda94dc011004e0f3294cc347063949de1c99276a52f021c240839308694a564268786a52702fc0d9407380b601ca948c8210e794a3e15f82d0a51b02d405d802aa5171bac401884510ad4a262418434a50f061c0d852858aae1172941c05b00e1103e02d840f00e54a062ab8460a4ff194c377527d88fa12e293dc371055d49e624c87bf109a1f4293bc087090210b293ac5ab0ddd167e2cf86ee8b43062c0d985a10ddd100e23d806108060e2c1fa440d80b6103403952738dd60d8442988550f5549c6329926f8abe1bba936c52f0dd61f8c935c85f10a149a63119267850208ba932c1c30455498e36086d10bc24986420880190aa200292fc24924bb1bac3c1882f10b1496e32992598aae1bba92bc5470a61495625280c2a4a703cc0a652518d72183c305828503d91b5636086d4a49f1b04926c6c90da5492e5bf832316d54926718832719e1491e26784d10055491631e82910d15490e36e82b5065a0c8c1865241852218f4124523f83ca07fa367c6c10d9d) (ReplayFast.packedGroup 6 0x33c3c1d331262d1d2e417878281b301c414d80d900ba1d2c02b81bf26223e44874938b209e039408f8195222205d4067807d04d24ecc427877326714ece39480af08e6140c88653af8092020496593bf013d4e2e06781bf00fa09a409393170e2621343b89338a62306fc02b807d04d201740bd830904321dcc42787290f3e4ebc9c580e5023e06549d980cf015e4c441ae914b08e6140c8a1531182f64c429d9c17b04d24ecc7cf53af84d206fc06e9356a71709a403e81bf061208643b9884f0f3e05ec9d990568e9709a487b912302f60c249de429d909e1dcc9e040d980e20a6c06c829c8e93033c98b40d9837e061c134805d023e009c06c80e526ae413c3a481830e951d267c8803103f6033c0df807d04d201743a49339842a1d8e11b90f28e9714048884749837e015c03e87750ee620f442787010e2e1d8c394800b00d64c1405783d907ee17d423183f522190a76038829b1f6e43dc184817b030e09a402e811f01b20394831829d0062033c029818700fa0d6c0db81350e921d2c41e88210e2e1ddc10b828d00d6140c2d691af07fa46da14ec29d03fa456a3a3c64f0ddd0a7601880d9061205ec067805300fa09a409a87490e8e20f442787170e521e2403580af053a0fdc231867f091e4ebc8db440d8102027c04e925b036501c614d805d00e2440c8cf91c900f605ec1848271037e08643bc87ef0e9a10349ab80dd267241a29a5c05d030e047a206c07b01b204d2038c29b04d24d2c9c5910100f6103489380d306ba42e480f8071005a458c0fb824726014ce699c811ea77f194c12d538b84d201f40df840d21724e2c80890e9047608543b9884f0f124d9c9bd53ad819208ec9c9538b84d206fc9cb805d271607dc08f933926ae0374830539781b24d5a9c5c26900fa06fc18482190ee6213c3cf817b271608ec9d99012a71709a403e830904321dcc42787890eea20f43ae937b27154e4e03e830904321de43f7872526ae0004045537b84d24dea9c5d0132726446a9bdc0d306ba0a629acc23b046e40629abc07d02f60c249ab8134a69709a48cb90f700fa05ec184840d2246034c85c901d0476085c3bc87ef0e4a1d349e152ff80fa1d5c3a98821109e1ddc3a3937aa173010c038c05d00e11d9e97f8772881b01740c3938a85370a6c3b391a723ce441c85c91d280eb484402d8075081a101490c8467242942e69c8902f22ea099c03d81bf047608543bc87ef0e4a03249cb47678ece440c8cf91c9217201ec0bd830904e206fc16d93ac8ecf09a49c8934b26b2440485a901f00f60b6c047d1630192015c0dd81f7048e00e40f3808f0ecd4d66134807d037e4d648479007061208643ba883d0eba4efa9e1c08b000204d29dfc23b037e42940fb9393807207629acc2db037e01f402b826926b2404411d82150eea20f43b192cf26cf07dc879535985b605fc0df807d04d20c249d6534b84d2465c87b90ad203a01f40bd830901be08ec3d0c2170ef21fbc3a681348e7705ec02b82db26950a6e39d9367234e479c88391d31fae431402b826703f601ec0df80cf02f20a6c092812322721e84838429b82f2033c0df807b03f6099c02b829a8e6f037c0bc8713109a1cdc9b94751819e015c98b8713109a1cdc08a429b893a4c5410a85f50eea1dcc41e884f0e2e1ca43c4806700de02bc14d803507b64d6224ec23722e9069e9c984690b1e1c9c42687510fa2069c148849c8f43057497a8793046a486c10a8773109e1ca43c4939305321e8490c413b80f604ea9b3d367233e465c87b90ad00fa0c240bd80df277e04d29dec35d277a1dcc427879f06794ef603e826927794f0603e93bc8e071c0c3ba53bf861201f4134874b10421ddc9dec219277706f48ad53b981be05ec029830904d24ede08c873f276b1e941a05365a6ca0d029b3c73b26ce0b6c86f53b386ba0cf29d8c07b02ba04d406e904aa75f16b425c536784e2015c9d78f912206440484780cf03f601f40df817f26ce4b3c97090e90ec6048c41e904f0eea4bd411a8214a75f09c403d817b275e05ec13891c9216a3efc9b381fb019e449c970812320ce05743c986f6a74f06e49d0c5a90ddd1e4e0c585a503651cee9d3873b0f26467c8cb8fb721ee4074134807d26870c24067802f04764d0c10b531184d20cf23d0c35b0b5a06e23c9c2db2742423a39dd3a70f264e9c988807b02f61cec8cf9197203a09a4184823b2752085a39dc17b00f6015c13887a1239242e418481bf01be086439d87748f4309c40bd807b0f424ebe18481bf275b08649d4c773109e1e7c1a047a182f642d47df901f26ce449c3d093a9031616940db53a982f609c406781fb26ce449c017805700f647749d485ad23b64e4c393884d22c61d640dd824703b14ea68ee827126fa118c2b2847308d236048ec91db2752101c25c47a181be09c402b817b06b61e829d3d1a723ce441c8e98fd7205e099c03d81bf019e4e9601793a384764d129acc48f242248542019218a6234e9c9888793a1ee3e4488190112202015c13881fb00f208ec3c95311a74e01ec0bd93a502f601ec1389311239242e418481bf01be04ee09d9357a68e0862988c27100ae05ec9ab835b26b207ec98880df0f430cfc3d0873b907a1cec08c536989a6150a9acc17b00f63efc7c3830926d2037c9ac813aa6af09c40bd807b26ae)) (q (ReplayFast.packedGroup 6 0x1bfc0358123218a1c5c3b3872a8e2f0f5c38b474d85b21d343b1c1f703f63eaa3a6c1bf04ce476c3b0930f04320854184876286774ea410c429d81ba215a10bc07105b243dc8d39197233e0c24136817b053a407411d93a9042d0a7687b91a702f6465c1368309233e01c416c93911f6e1d34891835d06760a743cf474da1ee4ee4856818702f60c2492b874d02ba418a92bc26d03624f041ad87770f460cea3a6d0f701ba05ec1368309026a4ed43a641a781ae069a920c183276d1c0e0c087028e8b09943a2485f84da4e4a42ec0792601216e03c930690b3015c96944c7818e4c22262c4c5098d215e136935690ab015c9cf485381a24e02428c4692605213e138937c909b05cc9ca484580c24e3a41ec17326e520e603c9378906f09ac98a406b80a601aa033c05300cd01b6029806c80d3014c034406f80a601ba30fc6d90c3d187636c861c8c371b6430d452f8db614ba2f1c6c30bc5179636185e4826b01ec09a41e780ae079a049c0790125085603e8214826f01ec09b43e180b20f821efc05907bd022e03c808a883b01fc20e43dd80b20f721f2c05907c90f8e02c83e2827301ec09c41e980ae07a208cc0550231045602a8114822f015408b411380aa044a20dc07f0835023603c808c812301e404844e78d8a139a274c6c509d1139636284e4843301f410c430d8dba0c32299c6db0a6514c636d8530905f1b6c92b43118dba0c42187c6dd061d138e36284e2842f01f410b4825864e49022f3c6c30bcd177e36185de8bc31b0c2f0482380ba4bf240dc845106d203e422880e8f1f21143c7476b908a1daa401c84510051fee42a8838871321541c4477f90aa1dfa380c83d0e011d7641e875c8f6b21349b646fd909a1bf23d9c7b50f651e6e3da879a8f0b1ed43c2476f8f6a1dba3fcc7fb0ff11fae3fd87ea8fbf1fec3ef4815905e206a408c82f10211f2641787c8900b20bc402470790be1c1a405c85f10291e9e42f880a89931e9c26448218f4e20923f8c7a70fe11fbe3f788228fdb20843f6475790421d5a37fc84f0dfd1d6e427875a8dd72174375483b90b61baa41cc8530dd520ce42886ea8fab216437547b790ae1baa35bc83b0d6d1e7641c86b68e0f20cc35b44c98faa13221c4c7b707110ca63ce832880171c1c00547018e02002a37fc6ff00151bf637e800aa4a70334029934ea3bb0c240bd826d0675476e02b9386a3ab037c02a92ee8ef305c48ea477380be4cf23b8c18926551d7e04292a68e6b02149514729810a4a92216c0870859029604080a48143020405041ed80be07b2217c087085d10ce043843283eb017c0fa41f180be07c20f7c05f03dd07ce02f81f284670214119422b810a08aa116c085045908be042822e881f02149324231810a08c21fac08524d10a6e03083f4823f017408f407780b601da04fc081013d0276040809c8147020405141518106494a0a6c0830299052e041814a81b3020c0a840af808e103a03ac287265d01c614d8071234e479c88391d300ae099c03d81bf01b244e40b880d30e6a40bc11d82150ee61de442787ef0e521c94057808b005a00bc01d80751fad1cd68f380d92272441c0b891d300f63d647ab90b91fae08f439a90708e8b4a5410a473581ca034c02e811f032a486c24e81bf04ce015c10a8773109e1ca405784730e2f140c90a423d83f6034c0b881bf00f6099c02b80dd024e476c018931706be1c4c38a8717109a213c41e86fd0e8a1d7c3b887350eaa002c8ea8137260a4b3c10a80fd034a16f4262830b0d9608f42a5926a81b3474c0df910700f6479c13391ed20e2036481780c9047600dc9a240d9a3da41c488390b91fae479c8e980d90ecf05f4280921a81b300c40fd80cf01ba06fc03d826700ae140c28092150e4e486a038c29b00e203643b391031f8a467c8e4902704e206fc06293930f4309048b5476784d21e848ee90f71f22404488090e903f601e411d81bf042a1d9c9bd51dd84d201ec8ee92e31f7e407c89380cf03f600bc1ae93012717091c8b1534fa69e019a971c05702f601ec134805d061206fc9cb8219023e1dcc3bc8195109e1fbc394872525c6033c05780cf00f64e2c11d9378a71740fc239850320714d0e02b936b00ce00bc80c52e384d24eb47b251dd80f609a48cb8fb7268640723d0c7a12202465c7df91ed20ce47748f8c1bb22c51e0e067803101ba1e0a8eec1fb019e015c0bd807b0062037413485030a0247648ee872788e602bc96987270e52213442787130dfe01ac1ec800a8f4347b4134807d0f42413c87b8f91202200c40df80cf27451e868f6818704d201740bd83090f42047c13481bf272d1e8603e901d20c608ec06e87a0a3db061c834c05d25c50366038829b01b2440c7e2919f239201ec0bd830900a609c40df82190ee61de442787ef0e521d343c3912b019a02bc8ea906901ca017408f819523e211cc28191eca3ab01ec06e81348f0f01740c39397023d0366038829b01b244048cb8fbf00f605ec02b81fb23aa449c1ae91db0f0e419a99cc5d300551e1e024835d04d21e1c0199162a3b7033c093934f262d47560c3919723aa0d6c8e681b70a2a0c028eac18700ba047c0729067006200440fd805702f601ec1348787819e0204281850123b2477423980af0f0e1c9c11a884d01421c4c03583fd07f6476c22691d4a623) (q (ReplayFast.packedGroup 6 0x41e438987c507fa4bbe035800507b94a8e0b880d3033606fc132807d010221d452792a3042a08d497752a380ae1dd4987932126aa1d249a0403da3764e44038803d1f2243a40c4836d036e1034827885f0062423c09180db26213f763da92e689371ed424d483780e246ec3a6932b26e6034c0b881bf00ae099403e937725463fac9ad8f8701be3eac23181bf00ae099403e8237106e085498085f50eea197c7f886f11fda11cc7f18403080e3f7414d804106f61c02951c081037e015c132807d25464dde397935d042a08dc7d552a388c611a4233846b1fda3f8c7f8819700c24a8a9b9c04925054b6e96d81a4a6bf04549af8136a6b305c43ba8777261e4be4978875726aa04dc0d285651fda1bc47f88475022a3f8c2848f86a683118c840846908d6420c842819725454cae9c893408e9b46ec01e874d03f607dc0df932b0eca3eaa995c26526b208549ae87252656032480c532ba6564a0c016808b20311d360fd81f727223eaa393c15d0361085e15f8320807b46ec0df8265042e033c01e87270e9a404a969c46908d64b4c81f530780ce00bc8155305837e4bb499392b983ce086416c830306b11c9e01e8217237601c439380cf037e099495c902b0312015c03e836d26b606dc803858d02f216b42d2903d207e11a497ec72d0fda15aa969c6f120851c9e8dd81bf042e01c495c803d0e4e40aa95cc0cf04ca1d3603e93a48e4f06241b691d2807b00f439391348e8b1c149694727807a01c403e8265237606fc10b80cf25721c9c82b935b213a05e43a280bf032e452c02480cf260a058c3a680a125fa452422886eea5fb033c0df805704ca01f4234872f26ba4bf410a474d837e015c132807d046a026c10a9301261e19fc9aa847308d2450c8a4840709691d169ad909d01be05e43a282d90e9a476a3a2d35b213a0204067874525fb08dc88d474581be05e40df805704ca01f441b82150e8a4c043bb930f06b64bc49aa813525fa0c0c05c8358a60b012404e93bf013d1c9e02b80dd0062048c84e85030a02450c8a5817d0e4d4b3e09a934704314ae601e8217268a446a83ad14908d611a48a786f1229500f610b80cf237606fc03e807103124c1401e930720de048c8618189259e0bbc1694389a64201aa01ec18906da06dc0df8265007a1c4c976932703ce086416c830306b20a1c2d286f2807b06241b681b102ba06dc2d680cf065641d406e8031024601ac01e83ff07120ff411b90a50a0645fa1c4c1bf00ae099403e8837042a4c043ba93250e02079c2de83d90d961a042fd880d10260e2438792b8807b00f48c35075819e06fc8309081046e00cc41b930100d617d434083f707fe0ff4842907520f2121c9b6c38b05354b3e967811ea60b4c149b3d171268b033c132823724ad4c160c4836d036205743c1d305046e1e0c8305305819e06fc1329257042a41843ba93210e91085e8dd9305268a035c0648f65207a4b1c81981bf04ca4d6480c82150082085a9a2c265268a3d9411d91e71f554d160df826526b208549ae8725250600b4022808b1ff600f480c5305a68a4c1238dc71b0ee94d3e1ac82870de54d16038818923764e4420693419ee200f47d5485f85d2217a99ec6631fe14cc622880a0a65f064c8345309a0264c2482b532b9eca4c247b8531b89621a7298bc18922054c560c481b0a61300dc0455307a5ea057411a874506b606c2982d3911f3d4c0e256869ca603099498d8214a5fb118c32f80c3050e453a01ec1bf04ca08dc01e8214a5df02842af8166a5c71f4424c475d8c8a1bba01ec1bf0eea1d7401e52d388e61cba967c0ef05a54a9e327926ea54b476c39e91d4a5470a1c061403d807a076294ac58d0a394a4606f81710e421c7439192f927321d5c089813503460b64181835b06b149a60b8803124a5499638786b6a4af06f4019821526ee019a8f8ca7f275629aa8f3c039037a476604593410429474e0d89103836e15640b543918dd61ecc1b1438f87220e3c35f485fa65a03bc190885d86b20a1c3cfc5770de512769988066842f1dd4047c75d03b101c603882d9042e023c24e4765808a4a0a38bc26703ee032401c824710b90d760fb9162811f01c410b871722020d74047901e8ec31c5438f808c811f01ec16c808e8e9b1d949488118811f099c0474717842e099c1ae807105b206fc38b9011047608543ba932526ce079a38bc1bf04ce1c5c3ba8777264a1e8c0f381f722ea07dc0df91dd051a0a4c42f90188e374c948ed471784320854184823b205d0d7610b807106ba0b6424ed1e7220605ec8e483d7861209b40df833a86bb4e4410b8071093a44048e98fbf02f60f5c89382d923a607ec133835d23e2079a1aec35d0eca1e8c19f43d784ce07ec0678717030e474c0bd807b05b2103483380dd23e2061c20690670062033c0fd826700ae079c3b087050e361cbc03586ff07ae140c8ec440d809205742064717a3a605ec16c90b525c2048c833804902ba4ebc206449d842e099c9c8807105b206fc38b874d1fae07ec8ed8761261e127410a474d837e099c16c874d03f63e7c7c8835d061247743b3c219261e1e7a3a6c1bf04ce0b648ed87610eca4c3c3d18219061243a41ae8175067d1c5e0df807d04ce015c16c874d1fae441c0fd80cf23b61d843829325261e1c6c10a823525ea41c406e80310e92) (ReplayFast.packedGroup 6 0x4b8416d80df0ec645d298ad027014102460488771846a495c8ba409180920274050816324a61bbc01a84552421001e8dd8039000e02447c88771211e216488253118cea1bca3b8c2790ee2016c13c826b037e01f402b9311054e0abc11a864d042a1dd498792f926aa118c98a91152222065c3b290e9209e4c8c16c884ca22b11dc23491150d22443a991c0c306b2020419081650d7618bc468531580b609e40c493148ee305cc874836f220a1dc49418823012a0a9a98ad0b901854c461b59104a6033e1c7e8935b25de3dc418180dd259d024613581bf01224c043bccf871fa2069e0c9836b26b64bbc7b8830304321ddc9788779034e3e7a980cfd106d6037c13c826b037e01f402b91e71f3e4d6438151e381f61bba8eed1e326a91c0e8ee82a681231c0c13581bf01224bfe1ae9170a5cf4bcc97350b9801e4a0a7e2c5c70bd5024613c836b054e08d4048482386de3f12381c26b037e42e43819391202605c44118ffb01ba4b3c181902b25df064c13c836b05d20d6295cc641207f19a4316470384d606fc02b91f32722401c81580df04f20dac1538235042a1dd497c91d505b24b3c381830320ce40fa381c0df0e0547ce0b88179213942e68f990b910b240aa395c26b037e01f402b872b0e5e4c949ae92b8a58f05f490351f3a3ce47c69c89006a3cf06241b7827904d606fc0bc80df259e0c0c1ac82d923aa1ce48f1c2a7261e477611a8214800f46ec135800722c73e44895d3911fe340441ae90f282730dc48824007a37606fc09c8ff11fae215c003800122c53fc6135835d22ea09ac1ae81bf053a4d84852882320c13f8e16c83408a1314243b290708a1309ac0df830904321dd43bb92f90f461cec284928706e2449c83745098eca412a09cd1bb04d606fc03e8057007244ac8cb91dd1fae3d947cf830926c2020497f82191f0e06943bb930f00ba4bc49aa813908c615947f681950a12030c7f1827b08ea3fc2895d1bb04d606fc01c91dd1fae3d94184885726c2086406e8f870eee3dc40c387a302ba44aa8eed1bb037e4e44817885726c2037480388231ff547668fc81bf10ae037483751c9889e1bba8cfc17b02f243128cbc17b02e244e28c3c6930ddd45ae1b79314a2c71c74046512b8362449e1ad837123ba0b648f6939ca20309ec37a50b5a16a0a9a86fc5ab216b095c3775067832e0d6280fc55b0ddd001e184826d27324c9c80f80070431409e32586eea03f0c240bd8134a03309b41ae915a9f8b09e47dfc2a7055e3d06326825e9e7f0d1406148378d760b4a3d0c279032e4e323b0c64b24dd1d4e08580e905a11d361be83dc807b191c12f4039807200f48f14745834a023438f8752807b00e401e91cc881b0e3c1e84405805e494a064c2ef0d7d01c62e3862e807b00e488291bb037e099c01e823b042a4d74064807d00ae00e43a68171081a1cbc11e802d00763f448fe92c7240a119c900840500e500f601c9105007240ac3a6817101a601f48dd826700ae00e403893911fa207ec01e8127024a41bc861819301ca047c28082d90a06481c8ed87452401023e99181a4807b07ec9b3403980e200f401c919f2392409c135808f2256031c8b5835d8482479a047d1c9037e09ac813808f1f8a1e8411ec02f018a4762047c36d03121dc40db85590eca05aa01cc03d00e246ec133803901a608f48809011037e08ec10a87752642023c827935b211e0d747c881fb005e0494033435d84ce440480881bf011e1d94827408f81a600dc047423d86ba08f480f8761024e0494833935b21691d8601781fb01a61d463b08066847b099c0df823d005e103211ec1fb1e7e3d0411e8ffb26b6401c092934520310d763a88fbf06ba20dc85a8859a65a0044941483782421d94833435d8ea20d743a8901f271647c23a8c0d304ce410411d91e72315024610a935d0e4a0242206c0d3011f08ec8ec4039a376099c01e80392202404411d80c923ce43ca01cd1bb007a1d3480f80c922c606ec12381f70072022c0478720807b47cc9c88071007a465c8808fbf019e1d44833935b216a05e406f840d224e458c09287638ec64daa206c18908191d4688080dd00621d44893812726211d4688080dd0e6e42d40bc81230ea11d8e38992f302291cde1b68189034f217c0db403da72246ec3b1803c81f7058c227809e80eb00fc07d403da72201c401e9187034e00f48dd8071106e01d49ad87370f07049486f4737a6b601240b893450f0608d4050844d214a4d140699179006a1cdc033478381a606fc02b826500fa08549808775261e19fc99092f926aa019c0378463000200d41fb84b5089a20f4865407582e2034c0df826500fa02043c18127024a412c02e81930a02140c841907908e621642fc807521094a8e01483cea3131ed439887130f8a4bba0d3d1bb27221d8c9c88071007a069c8c3cf912312413c9ad908f024a461a8c4c127230f4d1487941a7807a46ec0388837034e0044024932d0f06049c092904a834f05c406981bf00ae4a8c9ad81a7024a436c852826500fa08dc019821526021dd4987932126aa123c03541a7837e015c9a2817101a6099403e9187214a4cac39b81a700de46241fe84ff22fd4cae132807d042a4c043ba930f26424d54247806ea54705c4069805704ca01f404092a3024e0494840904b00ba4d0428187b50e62)))) (q (q (ReplayFast.packedGroup 6 0x37403791230242468c856885710b2469a037c03922b6418c87b81bd27220a7441191a6800f477c003911280db01243bc91e2800f001c03780c52082001c03780cd237600e40369033014e19848a640a780da001c03780d1019a46ec0558039014e44e41848508814f06fc97a815d046a095c10a877525f24c948ed82d923da029c056939d23f102b61b892750371029e90c873b21b501b6003806f237600e40539033019a453406880a9015602b4837920504f20624040884501560dbc9828713006201b41fb80dd0e6606fc05491e7259e03f48618303240213741ac83fb05de1e1c8fe40ad86de09e40c493050e661c4c39b80ad006201b41ec82790312020442283f7006203741b781bf23ce4b3c07e90d3060613741fd835921960b8c3c3c04b089a0e3c1e643d98e6e479c86d40ada3ce412a053c00700de034406691bb037e029c0558057015a44e482b91490612037401882190eea4c84992870106f6446c0fc806d26160fdc1ec85f52206450a056c06f237602b40fc906101ba45d40df8856815b001c03780d1014e02ac8dd8039015a1e1c83780dd006247e40df8057061208643ba9321264a1c04036930b06f60fdc1ec85f5220648023c3c0d1015a0dc440f8187036e49d412b869305611c6e0df83090f0e086416c871a903f02ac06880ad014e207c06e8031243a06fc02b830904321dd499092f9264a1c04036873b26160dec1fb83d90bea434c881c47b0535207e8389171209502b60df9219053a4202037d113000e46ec01c806f015a474c3b28f65018e3e7c7e8935b25951c9e0c487268ef3095c998466182ba45aa056c1bf0156207c0568f65018e3e7c8f38778815b02b4330877aa087410c06380d52079410e80980cb22911dee81580c722691986056836f0312198488192868cc3479c86140ad84f206fc05680ab06d6216441182af054e495c0b2867f046a193410a87750ef64d7497c882125a64b7406380d5200e40f48ea869103ca198482152dd8e4a404c01b8092a5a740fc590481fa7223dc47e880ab01524b4c7cf80d51fd603740df827906d6069c7c3881f25f2045240fc0ad01561dd440f8215046a0ab433f869126794b4e7e887372597479c7c350f390361f9c297406f800e43cc03791d30eca3d940638f9ea3a74e447f74509863e29ba037d0f3007246ec00380ab0a1201bc8c5c7651fa101be055876506e23f5c7b291d30612032c0c38feb036e0c7c93a806f1569142607a808902ba14248c58fd0a1e746ec0df800724d243cc9c892a5a4ae037442b902f018e44e292bd057018e3fea879d1bb23b246ec0df8039000e49a41b89257272243cc0c39102a4d33f5c14e8f70a4af48740df93610ec543ce03b8371037e02ac879918b036206e414e80cb017a486425882aea31706fc3a891d3272240bc8c59006a3a706fc7eb8f8723170c2439d9335043145fe38d8218a2e30b6c95250f38a123dc241cc66f0de51d5e99281e6880b0dc40c391d2834706ec9b592dd03cd024615e82d0800f001c8ef406f8c8e19041584007a37600e4003809100de49a4037910504f209ac1b590f326d6068c389816f2609068e13c826b00fa015c92b936b046a1c4c15687b5260a44540cb911080df01bc0b88179080a07e40d19170880b1014037917102e205bc13c826b26d61c4c982836f22691016037817902e205bc13c826b06d64c14389936b0347429439b911a80df09ac0df81a300de07e420291708e334b4c81e440586d609e41538235042a4d743928839208101be0d1806e86731c4c23487b480df01bc98387150e3e40ac017808c80df06fc135806f2595068e8bf903304d60ce438981bf264e085411a821906061c643ab92ed23b60b6498a91350346101483741a384f2068c1ad82ad23160d62991c05d0326030a98ac3390e2609ac0df93272597085411a827906d60a9a8c5c0492596058c98a517f84f209ac1b7818906721c4c819930486734dac8c54091800e024401c91bb220e45fc93483390e264c8a19cc26b037e4bb499391db067208628bfd10722fe43a4934826b037e4c8c389871925da4c9c3ab91db26e20862991d36b21e54af622891c8a2ff44148bf926983f243ca8bfc371220e09ac9bf908f030e06dc8bcc5770ded40e61ae9174812346ec0038091206707e48c54fe39fc647b23a8c1870ea11dc614e90608ec70a74825475186e206c2048c00723761d8c086809102f61dc4817802f0ea11dc60bd8f591eae465c13581bf00fa015c3b892f520e2037401880670e261c5497693270dfa4b648ed930b043216f4365830b01fa130435b870f05bd01be135807d00ae1dd49879321264a4d54033806f2616118c01a802f07ee0f6c2fa903326da40e2048c0392376001c3b19179012204341448a7122fe45d28cfc6450c5d45fe13581bf24ae4dac11f871325da4c9c8ed930b04321b2c18582df093b4af41b0440581ba00c424e409186b6467c048917f205e101489c517f84d606fc18482190eea4c849a1409186b609ac8bc913924d20244838517984d606fc03e8057061208643ba930f26424c949aa936b00ce01bc9858463006a0fdc1ed85f522f24db48bf519f86e2467a970c64524dd467e8fc826b037e0c2410c91710eea4c849b5476384d606fc3b190c5061208643ba932126d642923b1c26b233e) (ReplayFast.packedGroup 6 0x19fc331430ba0ea049437885aa832b058413581bf00ae01f48cb8341017a15ac08681950e32486489c8f571eb2486c234858f0e5e1ed4396870526ba1f443f68219042a0c2c11a849f23b64c2c36582df0f1a140c2b492150a5217dc41a449f80ca0aac33f849e8e3306fc02b80ab0a061c642348473245d1c6691c8467246115ae8cb823d0f0609ba1ebc6030d7d0d068cb826b00ae01f41a080e5023e0b6428083d7243244e490d84690b1e1ed428187d1242a118e1fe8498880f0c2419d4341a32e09ac0df8057047a0c2405583411fda037c09282db2482452a1a0c1bf047a465c02b80ab04de049486d846709fe434a137c1bf04d60c2410c87770f460d0484e423da27204948624161827209bc07781bf00ae08f414e81390a02140c0b040efa65a4bbc0778320880b09ec061426fa0de049c89a423da0e2049c89c413982724274093904a8273048c0929056805b09b4037826b000e00e4016823d209e118c887813904de02f405f8189030e062c883908f2222101488a84730b5a12e4203910c88c708f4827826b0272118c883818904dd118e09c826b04de02f40c5911108d210140c3908e880b09ac0df805700fa05fc8ee426f836205747f8423d824644148478371030e06dc2c685ad0b4a443c888823d10be441a11ec46904d6015c03e81830e5a1fb40c1856a805b00e4136806f000e00b4231840504de00e4003806f04da00b4202846304d606fc98e80bd02de061c0c587190b5a06e40ae902f26c608f238cc1bf00ae02ac38c90dd08ee438439dc691055d1c66135830900ae037c16d92412475101613581bf06de1012231c039000e01bc136802d04d606fc231836f031206c40ae815f0e320dbc0c481b704f240ac377823d0b4a08d4156868f0de51c66016836f031206c40ae827904d606fc02b807d26b61d9c0bc91dd03120dbc13c81b1005a057413581bf054e1c6411a823c88c7118c13581bf00ae01f439d80bd02de061c0c5876324321de490d4703a6ba1c0a3b1c26b037e015c18480ab04321ddc3d18fed06830b6c1a0473b84d606c40ae873b04d606fc02b830902f602ac42b821901be1ddc3d1876304f60a9c11a823d20811d9e803835d21491d8e1358fe30b57436c23590e088c709ac0df840586e21d9c8fc402d805a118c09a81870ec60dbc0d881b70b5610123b1d1d908c700b41b8826f06e2118c98e4509810205aa231c1bf030e062c23180dd0246215c862446384d6015c838904b0f0e420a0b0d071210641e40bd8473015500b6016816106de06240d881b70ab210160b5813504f2020499184630af64b1c13c90330e5504d609a90c282c300b48ec4135824641ba016c371005a06240d881b70ab205ac1b8802d031206dc13c81b10ab242d2016c1bf005a04d48388123080a431209ac725080a1d8a016c37102c20044016804b026a486483891752422048c0fc83ff218a01ac0c3811f0e260b6497691da826b09ac0df830902f63edc10c80bd0eea1ddc0d8932525e23eac09a93b101ba1c6c0fc906082c30dc413581bf00ae3dc47db9071024643143a881610dde095c28480a09f6f09ac0df8057061205ec055821908c61dd43bb932525e23eac7db818703163fb686d846921b93ede04081b1018601749d84fab82460b6c83081f923b53dc603e80bd04f606c40db81610b1a3dc490c921f08d61694377921b04ae05f405087b508aa1f4442992109ee305ec055935701ba420423590848e4b037c091885720e109b613687251fdd207e2ae86ee8ee33e7c0b88f7102424c0493447258e4a1cce20880768e4b00e4003806f0eca09ac895826b037e015c3929391103d1c9602d807d25aa4a0c007802d0e661cec13c836b10b20a9c8f98235042a4c3c9ae93550e4a4d04984808b0242401a136c06f04d606fc01c826d0ee21d947c88fb71f5609ac02b8189030e062c7eb8f871fda1e1e18480df05b649023b8c1bf0ee23e44934836f04dd1dc6135912b04d606fc3b8426d807201bc13581bf00ae1e1c3b28f911fd609b47db8fab836205747b2835d1f553ede1b78fd70ecf0c243b39126903f4bfc8154787807201bc3c38fd1007201bc3c39105007201bc3c3881f272247641b79316903f45ac8ec478784d6458c1b880fd04d606fc02b807d0ee209b40db926904f2069c7c381790b4a3fb43bcc46923b909b60b7818903163f5c1368fec8ee34e4441187330e7740e4817473390ae1dc406e835d1ff503f60df8feb221e03f484045098c960ab207ed39110460a7490c406f800e43dc0378fb700a603f489180cd024e04948d19063215a4d6c28091a7237214242398503235d19861cb83950d7d14268918171277602aa07ec06f1f6e001c01c80fd01a203148db901d0a12418c2d0d2f50092095c8f145098246468c856837107b3061c98e40fd81fa468a171c7c507b909be0c4931c81fb01bc7db8039000e43dc02980fd20c60b8c80e837107b206240db81b10ab21bbc8ad827906ba09bc8de868f24f50f66171901d2032469a171c37125ea057439382570b4206c40dc91a724ea456c8dc816f236e06f4136c469015503f602990f701ba048c8d190ad06e2061c0db85ad0b4a46dc8dc817d08d203f442f91a681fb01f413692ea80df1d9403740ab80fa09b41849328814f155c22b406f800e456c0de90f720c6)) (q (ReplayFast.packedGroup 6 0x41be2a88f5880ff01fc23787b4a0c707e40dd81d8a0c3063c18b814aa0af18ec7c3504f8b6a498a825c5e7208749843675041864e0d8a3bcc4d30ef117962da85e4a07b3fc406180830641276e4d183a713b5180e3018300a07316d44ed50338d8240be9278327267540ae193829124e5407634390198e16211a809c7db1031180e0c48515036d0f8e24386f28433119c1fe821907c50e5e27f83970de6180c14d46098c1207d2808c27906b1401e13c82a69ff71fe441d4ff1810a09fc0614fed850607b27f5c58102a53f8e07881529faf01549724fd18b9e1afa4f1c48113c53efe0c7831704fe0d627dbc50d0a260f327d5c25701413e7e2af809b02d93e464028f878b6617827b8c7a70ffd3d962aa86ee9eb3134c29e4f5781ce052a51fc3bb0bd528e617e82f29463190437749e387260a6a4cbc80310310f56324869c87970f2c00a83d492ef1f54385868a924f1aec2f848f98fbe20ea466c5470b290f6631b83d890b3051410b48578fb220042ef86b109c5214615f82d490470f0c27b47ef8faa205430f47ed878617c23e8c22306411e8e2e386288f3b06bc1ba47878aa210a429d47838aa61de23bdc7f50b251de60a2853c8eef4a7436747758b9600aa3b8c7df10921b3a3b3c7db09c91d8e42086ce8ea31fd43fb87d90e77210c27287378d4e1b3a396c5cb0b9200aa395c80b10651c9e27284e301ea0e7c0b684610336122c2cd4725899a14ea38dc5570eb91c6615080c2853b152414e47058ce219bc06147038ce2030a349c6cf0cc74cfc1b141ab8356030a2fbc843249d16ae08382d48b430a44125457f850e19f22b5c67d0a670a1c37b45298c661bba254c2230c55127e2a286ee88c71bac35186ce880f171c2f6424d849a101c3774411857e0c6a203c8cd0abe278a202c2a50d3109361268a3f0c96278a126c633049a278c322864f147228c41ecc07f00fa0aa2126c67f049a20544f186330ca619143278927147228c436c86c30faa0c941938977132e0afc1a386f70dea0c6c14084890cf90936319807f00f201f437489e30ca619143278927147228c42da861f103a1e1412681d311f10d06367833d9086206219dc7970617210c36742a98b6a187a14ec4bf0a6509be2af80c3010205a2136c5510a8108f62fe88110f39060e025809e82f705ec0bc823c82f705ec8468181221105ee0bf817b0306424a11ec17d02f6431a10cd38900d5069e01b8055018e022c42692f30e39061e2e6862882a315640b6413984f61a4423f867c826b15fc089c4d30a7503f60c680ed029503be329845e815b14e40a840ab831a047a054c17f05b6044a038c4d30a9a15b429d406f81ce06140aa814a80db190c03840638296053c079853a800f001c8ef40398556030425a402d83161012003c007007201bc01680a900c6033406880c5015645248099135037e01b4874813920ae0a740779138815702ac0569105015a03f42d0902a81fb02b409a902b23b202040c3827906de4c8c0db84a921be0ab2056c37101fa4044056904f02460f6484740fd86e209ac0df80fd015a069c803935b23da40bc16c830922fd069e06f85ad036e062442b902e815b4bd40ae8257015903f60df83d90b5a06dc0c4872520960a7486240aba07a48141b880ab21b6048c84092f502ba095c9d340aba21e09ac39b871b243102a601680a901563e44874805b018e4b5480840ab815200b40378007007202ac11e826b037e1dc407e841100e6010c3bd40fd80b64b540b28077254a09e41b582af0d221a4c256862d173d02ae054802d208608649c880d51fd502a605580a9231502ae0549105015201bc01c80ab0b5a47641b78189036d02ae01680a904da02a49c88fd0815300b4054806f04d606fc88980ab01fa47b49ad876505b2101c7eb40fd80720dc4037826b037e02ac0c38751036e156407e9269272205aa07ec859034d02ae055806f037e00e407e823d8eca3fba07ec3710b5a06dc0c4873324d102ae01680ab0336035482193911fd502ae0168219015600b40378039231602a43b283711f0e3fac0658f650e4e09ba055c02d043200b4037803901563f449c8826c815703f406580a906e208f405580bd031209bc9c88fbe84df09ac0df8fd706120b6c19d40ab86e202ac0d881b704f215642d286f310460dc4377868f04ae0ab2136d205019640aa11ed1f11f0d08667cf9391208502ae0df80fd019649a49c88ffb053a40ba016c00704da00b405590e9024e0494882904f211e4d6c0b0c5010ded02ae016826d00de001c01c8161015608649ad920884331e0c8a640ab81561bda0b7c09b02d102ae0168039000e01bc13680ab02dd06562ea9338815714048cb826b037e015c11e8309015608643bb87a304de049419e835b09fe434c23a90e104f61cea0b7c26b037e015c03e819504f20aa40b78193032e453409290c31fda1cbc1b58702855306540b0826b00ae01f418582a926b6481c89a920502ee11a42c785030f6a48043e88462855309e413581bf00ae01f48f9914d024a436c8618fed21ba0dac39787b50e564d743e88065042a214411a867f05510c2e280819504f209ac0df805700fa47cc185872f26ba1fbc10a8235093e0494861836b0de20aa41a090e0893f06fc135807d00ae1cbc9ae8215046a1fbc13c913506d61bc4154914f0683) (q (ReplayFast.packedGroup 6 0x248e2d986c324d5247604380830aa614fa456c02103d909be13788ad221e2532468c6bd05a522b60408083115a3dec46849059ff61652468c8ad120a25244a889410d8a151c4aa83250dba0204041816b01ea42d2137c8ef1159001e003891d04de22b2454c557124509be4548007123a275c8a588c511823d943648309117209bc19286c10dba021c04280830c8a234410686cf21fa473442085250ff5275e4548007123a275c46288bd21fe152451050ff84de1b24812c325204940fe32b86f89423190481f49d7800e24744628557117124767c688ef123a157c4eb49fb8fbe138a48ec8ef12a21b24040808302d603d44ff90cb0da62842464c6490ddd001e45491431192001a137c087010a09ba464d14b064a1b0436e8087010a3e344608547249a21043fd826f8c7218fc468806d1191001e8a1800704de15142a58547219627ea137c26f03360c9436086dd010e020448e87f90b36122c92788410ff618cc4ef855f08b909be2c680b5016602c400b808304de455a003c309228622f42a5891d0fbe1fe4003911303360ad419286c10dba021c042837506564444468806d21fe2322889c54b010e0204041859b0b2a122c2b1853f118212fc271839f08b222e2003c8bd0a9624743fc87df056a1b2436080070aa222e2003c6ed117a152c2c68087010223042b084bf09c60e7c22d848b0b36066c1ba832b2226001a8a1c3250d821b744aa88ad1f1a25242a5883b0fbe1fe42a58081010645340cd816902ca154c8a1514d8a9616542b1914d1283157c4a0514d8a96021c040808302d614fc8a1c0f522c544362d985faa1ff18fc8b550fb8ff643d642086d4a1df17343398630a1734444845c657201b0cac37a491d864a1b0436e88491076493c4aa430985fe43bc184900d1153247445450258dba3e9a491c64b22fd247e2b187510b29247648286c911de3e34491891d0a961b3c42088490fb21fe4812819b0b2a158c845854b010e0204041816b0a7e247a845c55f122d4096040808302d205942a9891f81ea43c448f501790521a1c807c6570de940368a18fbd0ca622e27dec081010a097a7d8c081010a194412f48a781020214152911486130bfc8778309126e22c47c688a712d53e3604080831ef715744bac10702d523be040808311dd229e36480810106229c4b786d301ea05ac2af8966914f154c865473b810e021431c863f12f201b44ba433b8a9a280a184c2ff21de431439d8309114e0cec0429164867702cc01081ed010a42e48cc808503f240947bd836b1f7a0b6c45643098612431417f90ef0e76083437688d11172156c8a6910c8613431417f90ef001e0cec1b8836d25060c2480680b3004207b40428083211643d487d90ff1f1a0b6c8074309801e4a0c1b683710e7602cc01081ed010a0c2480b88a7204a3ec40fe9194a04b07e40fb8fbaa02f02cc01081ed010a45548af91611f46403e0fd88de86130db41b880810612405c12082372049403680680810106090411b900ea02f405c11d9166a2ff021c04084af08b90cee86282ff21de1cec19d86eea2eb1b247d3c6c10da10cee456833b11a2191445c433b856a1b24192820d1f4e0cac19d4fa7846a02cc1bb82ab0c9622e2510c8c11407021c04185710a7d23d634786f486770cec186473b8102020c39d88ef8ab206bc0b4473b801e4a0c059802103da0c9436e80b50162005c040808322ae157c137816b06e20db407a81070dde18cc32788ef0e76254447a8fa7144123be059802103da23bc4a48a031f4f074c7d3473b8a961cea886c087010a44328b8c6c90da51cee360883b0f6e1f7c39d516ba67649328abc3250dba1b0404080831282275c926884313be1edc2a2854b02d6041c4e749df810e021431c863f13bd3e9e042900d22c20c248ab8fa703f6459a8b0d16121420b6c8aa516389ca12fc4a6514b810e020c2a7914aa2b71a9c272514f865645e2877c98121de23628a6c01f001e042a877d13521dd43c625f84e4a1df450c49a83250dba0204041816902d606bc07a8a2f020e1bbc50686330d8a152c86590b514314036040808501064034877823b21e1452e2668540a2870204042808304b2097c1b891398dda05a289ac55f13e544ae2b18530a24f122c891c7d50e161a1288dc6470ddd4456326825c8f3320543cc482d905a1f52395c8150c3914b612e80b3055d07d6395861c800f235445682b50dba02cc04380850042020c192863d22221bac468879b0c5e173418785b103ea49ac003910f0a5a2302889c5450dda444c4549111207e2342889c6ed01020214152825ca2231b74192908c8d131f54385868893bf27a403689dea21f021c041909ca07f021c042903ea21b18bc884c6bb05a924b68848a470c7a24b2884c6350c7224c2883c5b50bc1441636e908ca1ef0d843d690e990861b52870c32b0ded437e36482df0d9e4376387884a92ab021c04286390c7e25544ac50d389721172865c0870106134c2a0495580da2552863c70d09c9431600f80b1023d430e05982aaa16b12fc3b3c7670f6d23e647c84e2a15b1b043678841214b20043fd86ab0bc1427626985810a85424e13e81c303dd423e02580a0a11b18e41068833263e0c32842c1c903961afa841c6bf03960c82840c7e50fea1652397c07d04ca1cba83ac05703761bf2838c42f086a) (ReplayFast.packedGroup 6 0x2254249889ea2af0bf47a2515580c2017c02d8fb522a745640fe919ca29b253c51181e511e5414e82490531ed6017402d8f7f82423dfa829c05d2092016c7cc5049a0a604940939048a0a7414c0919096a28713c43775133817612e432584b2a1cf439c0929152a1cf017487348e391e60684471511383ee3f2287fc05b1f41413609281272099408e4d8888b0342260a461c06100be19ac30847fd8dae145c17f87fc910f112437747fd817643fc3fe8887118621bc88990229187016c0d089b1118601947fa80bb2225221e05d8983110e019445990fd222712e43b084b2a1fb016c7fa47fd816e06dc05d805b22a212e487e87fd1306444c44350fda26622523fed1510b321ff43d990fca267016c4d8911380ca3e8287ec05f00b63e8489290fd03f60d9c348900ca1ff02dc0db887511e6238c0d09151017612e4259864b24de229287ec05f00b6286650c8fa0a16f0d1c1bb50b58aa61bba846c05f00ba0d3c816c2c505f1408e02f805b1fea47040fc918e9fd7018402e805b21823f3c09291329ef719447a6c92705a13d1602f805d057a0bd27a1c6510be529360fc8ff4948f018402f87d38b8a183a3bdc9030ef5126602f805d06920bda1c4c49907121f4a021c04300e50eae232841b07561eee3dd87cc94834a3414d4a3d8b9a18c250cd12d03f64492504c0bf036d280e221838d085914e629c815293df0d1c7f549d7a58607b24bec4d507361afa4bdc551084204d24bcc17901be04849af495d834224be33186d482df1b1c36491790f3e0a1c0b7892f1bf625f44bd89791a5d24be8bc879f050e1b241a7895d06a6256c36389d71b1d235627287db0f5905be8bc86c9060605bc46a855916aa0d2492548d582de0c8c46a83250aee1e7c8bc86c70d9224bc4f7927f198127be1438935069a28646c7492f82de0c8c8bc86c91ac60d2471148d5933623bc46a416fa2f21e7c14386c70d9205bc5048357125e290451e8f350cea030a497d1790d921b1c3cf816f14120d5c8bc879f050e19e43398a45148e030a0b7ca0322f21e7c143832b0d8e1b2435486a30d8242344978d8f12ba256c64b86791ac6155c061818f031205bc5aa492f925e155c2ac8ba0925f45e41ab83490d521b04351832b140642343cf85770d8e24bc23f8679090a16bc68981b11da6026c3299284925f45e435486c10d460cac501908d125e24c493f89ee925f45e43cf828706ae1aa436086a30656280c846892f22f21e7c14389eb018529260b4815101ce054a497c0c3125e49c44694a099b1e19cc6c94a038f3e45e436386c90a8a14345048a0309a615dc7ac879f00e212148bc818f050e29242858061018529263cf848522f20a1c9914a15890a18941cd842e94130a1c50a85491ae2282450389791df928561438d791e2e284c50a89789487134c51fc6a90d4a14f429d812f082a0c3c3cc861a947706ac49b4a378faa205430d4a2f902a1fa250cc95b13af19e406149798cf20d5c061497580be07bc01080c292df210440085de92d716d42dd8ec892cf19ac379495589961afa4a6c3a7128316d42ef49378ab216ba49ac3490ded241e269853b13c6142a481c63b0a9623fe1d3885691fb1bb40b481670092028222fc42908bd23ee2e285ea91c30b0c08182d491b319642dd861a84bb194c04d825c91630ecc1e0802a906f18fc19381d3051a093a052c04b01491abe07a82d6827720243b781fe807b02cc01081ed000e229c184803d12ba23fc1218a40807b001c45383090102021409d803d0d5d1cee13785e08d5f23ec05a80b311fa19f432c920c8277001c4538309016a02cc04380850276474490486af0cfa28ec30c920c827702cc00388a7061202d409d86af0cf904ee059802103da090c09d920c8d5f0204042803c84df200c415413b810e021432b865902762562121c1e5234904ee323862c800f001c4a08981106e0c2449b86c9218a22c419586cf04de1b2436089070e7602140418841107e1e2c12187fb0db61abc36c8f4d1e863d1416e826b037e05e406f813a848725f448380b30102021447082ab051e408c12191c69163001c41b897d061224dc48390c50166008446c88e084df09bc4b988ef1161236614781ed055642dc8cd82db23c120de1848007128226043608937120e1cec41b8973249e09bc42088d90ff6020404291d1048640b246cc6d9142225e241bc0071152259a137c54b0a8e25ac8a5896e800f09bc28a826f000e23bc46c426f800e250413789f30ab60204041897511b109be0038941126a0c94517826f056a1b741848a0d0d8a152c4eb8a19106e293431e87d5102a240c524820d22220cac37a86570c3a16c42da8a370c9e293451780b5129a28fc25c494d810e0204042845b129a0eec24989c692a31b2c2dd926a9207021c04286450c5e16c42e6926b0d96290a41bc0071282275c517826f0612021c040864b106e11742af88d8906f192c5068a190a9624d40438085095a240c0368a4912a2138c272839f01ea20dc2f54951841a0c9415a87dd0fae205498f8955201a0c32481c903138e283449a8023001e28dc1e883a712a1255632b820d0c72255430e4a19810e020c25e84bf04da2862510c5ed0d760b424ebc007128227ca4aac5bb0cd6290a4a8c1d322dd253610691ce8bcf074c2f3494981ea13924a0c3090dad))))) (q (q (q (ReplayFast.packedGroup 6 0x17486c92350e2e451c092806110ea07e48c2408b848e022a38bc5ad2265139e7b7800100c24892246c8470da900061fe83fb1ede48a41fd8f6f22f60fec7b7848d0b5a00040929140891b00041fe83fb1ede0fdc02e848d20ee139c09290d089cf1c5c89991410e261bba246c061091900062ce8f6f07f60ff48bd818108e6139c914886100c2017c02891ad000247ac348861110b648b2273cf6f07f60ff405d83f70b3a11cc8bd84e7097248a2273c1810b1a145428688a111221b5442087d909ce130c25f8569822a15a43f88740a2f70174868506d897a1afa38bc71722f53dbe1fb80bb003a00348bf8f6f079a13cc83683fd210e3edc259506d80b60fdc00e800d079a13cc7ba4f6f87ee3dbc8364f7780ba016c0bb81811eed41b68cc83f720da421a8ccd17f00b60ff47ba517f80c245fc83f51838e621fc42b4517f87ee00740069182a2ef0834921513b8e1a1b52871c06100ba1ae4285506d8892112c37747b58d7a142a389c0b702be06ca000c0cf03f6099c3da8fd70e260004033444b8176112c8b784b4834707e40d1503582fe4dfa7f9c5570799216e2fc889a8f131d6c3c443db801a422405041e984ce06ec123885b01160f6c390932503d11676836805b206a16742d18ff69edf13cc8bb459da06a3dbc1fb805b003a0034871859d1fe60fe48c18fde8b3b3dbc836903521c60fdc2ce913b07f245fa8bbd177233545fe02d86ef1fc245de279913ea27740d487e49db93b6272a871d03500b6018483685771fcd41f62a490f0a06b41b481a907d07f60ffc03090e30b4648da871c06100be017491991b121aa16948a280cd024a05cc8bf9180a0fb3dbc836903521c6168c2d2913b0b3a41f428680cd07ee018402f805d0dde44fc8d583fd219246a48cc9176a357033402f805d219a46ac8bd919982e645fa89fc01d001a0f4432783cca2770fdc030801d001a460c89d83fd2279438e1fb801d001a438c8cc83fd2306489c2d6913ea333018400e800d2446460e27983d1079a193c8cd50e3a0fa018402f805d019a438c8d990d702e645fc8c150e3a0fa0fdc1fe90e30b4e1434915918d803a00341e887470799438e066805f00ba438c8df8173231a45fe047936aa0fb0fdc00e8019001a41f427983d1079a4a9c085507d80c2017483e83fd244643242d2917ea0fb41f491390cd0b4a049489e507d8b4616b48678125227d41b681a91b920fa1ff47b783f700b641b2844c64d0ddd41b6836851d09e23f841fc91aea0fb42248db506d87ee4dd27b7d07d20da018402d8f6f211340d48dc507da0da01842bb907ca0db0fdc05d919907fa0fec84390772112168c83651b9912a0194479483da5be20f28b5c6cf217f1c1c41f503580b616341e190bf0ffa40d47b983f7017645aa81ac58d206946de02d80611fd146be7fa91a7a2661bba8d1c5b50c6e17828cec6d5114140d685f9034a31717142f6503587ee40d489983f72315444e8898fb8a3370064006926f021540d602d83c31fe9131e03d84c68e2f02dc02f913d235622740d9837102ba0d6c8f48717206943062d985dea17f42fc1e190c107ee018491a913323171ff48a1851ca1830f0c1fb87fd01760fec860922922d712cc8999131a03e1472860d0bf07ee1ff49ba50bf87860fdc05d919b07f6421c83b906d896644cc44349eb82e6494a44ec0b7036d208e85f8125226112368ff83fb24050f0e1fb87fd00c2016c1e1848d1f9e45ac411937520d9208e1e1805b00c212347e7805d2182048c07a8822892b1154377448da3160ffc1e1848d092a124c1fb87fd00c2017444e919d13d64dd4864917f824a44ea4f5c7fd016e018402f805d003a00340d981b702aa057c1b689eb0dde45fc1e790c92352483c427910a93d71bbc327864913d5467644e918b0786018402e919d024643628cec3c32337018483f517f8c66192c8bf8a4b146a16d44b786d4913b462c8cd882387fe0f0c24983f70ffa228444786d51082211c4008811113a226428e84cb0ab6208a44ec89f233a226c335889ca33b1b1c2d985ff0bc607e443a489d80c2017c30985b10b9a177c31b889ca337462c1ff87fd1142223c83986d5108221243ec87f9233616542a58891020e21ba8cdc0f50b2213a480f8890a31701841e1805b1fd14566329809b08c10f0e3fe84932316292c36a88490ff2210440089eb07f20ff41fb805b232a3f849ba8f75233613bc1e18a3522b204842ca86e50bbe1bbc2da917ea3370fdc3fe851ca3170fdc3fe851d00b60ff41fc8fe109de0fdc377916f803a00343258649079d439e1c2841a91c702dc00c926f02991ff68b087fd016e01748b781b70a2e144447189b1204626a48cb854b0fea1f648c590e70b0226b48788123213d462e81180b7036e43fa471c0b7036e462c87f9195024246644718019001a042c05c806100be016c00e8fe91f723eb41fc81f71fc23f241e68761055d466602d8f74a32f152c2ca519580ba016c7c5518b80c201741fe90d9024a451a8bfc64b0c8a29128b7c7fd22de41cc447926f10dd45be28b888a8bcf18fc2f34f918c7e074c7c85073a2b2192c4474f6d80c23db41fe83ff20e53db6030805b1ede0fe47b6505380ba016c829410f8222043c974516b87fa0ffc8fd51678e261efc1ee516387fa3fda8b0c2ff0dad457e32886eea2b3) (ReplayFast.packedGroup 6 0x3f5c8f582730d2248b20f4c55b09ed01d600081150246019c1fd80370b1a168c8a080cd00e904560008067006e07a409083f700b61674245811483d300dc033800107ee07a41d0851d0ffa0ce42b190e2874303d426584f70aba21ba19cc3f700b614442ce8891226617ac44c83a71fc107a60f48515114107a601b800101b6019c28688910daa21043ec81e907f2119c045858d00b6224c2b68fdf030215a20f4c6d5108e1f24200850d1122223c1d3889901ff193c92c408b8a9212fc2714037806e0fdc00080ff0116048c08ac05b1fea1c5c7d0408b8116144404580ff006e0e7c030805d1122145444a87fd0a96158c28584bd09c61f643fa859a81170fdc1cf801d001a228408a83d10a3a224419c85550115045607f803700c20174276850d112a467442487f90786166207fc037073e000406d83f7024205cc0f4858d074214748ce84dd108e04543e4873925b2100401880fe8787158c28543a183d21634000812103360fdc030805d003a00343fe85630a22142c1e6913f09a6238c37780c70f4907a60008121112a14540008121112a0fdc00e800d114214341e881e906731b1c523889a83d30fdc000812111421434448801d001a0f442aa839f01171b3c42087d900c201742bb8a470a16241c25e88930a92138a01bc001006e04841e180d502e6036c9738114806f019c1fe83f7006e022c87f80b700b6007400681b303d20f341e784ef0dde19440508f6683d3016c2af86ef08aa3d9a045c03700ce0ff402d81e901163d9c19c8455035e1c4a045c3f700ce0ff402d801d001a0f3c7b3800d067202840d786510e2500de03380010f2600dc1d0850d09de07a444e83710dde41cc06583fd00be016c0288fb91f92022c7d641e987fa43fa045c1bb04ce07dc04581e90e4204443ab43a187ee0ff489f801d0112213400683a1079921361fb913f003a00341e6848b016e2134942855f036643fa38ec71d070a41d2426c01d001a0f3489f845c907b3fec2cd472f82e6034c7eb421384264d74397407582e6036c973807524551e9607a816510dd1e4e35780008e93112c05d844d0966155437740c7803a003422980c6874310fc37742ad82e6036c08a407583020452033c06124060fdc000807500ce1c5c1564339816e00340d9809f0b521252156c2ad0742048c430879306da22742d2812300c2017c02891b5246a47bc91b826701a21d240c083388f270e84030805f236a48d48f7921704ce03440fd90348e830db48bc471f85220c9c1b44717817602dc38b85ad036649bc25942ad8e3e0dc41fb80610e2e0ab439fd22507fe48d2156c0b9003a00348b782ad0ca619441e7471f86e21c4e9d0889c80cf019c273c061228d077e0ef874880cf019c1e180750002049c06680310742036c0b992da878716341e143a180c2017486c406780ce018491a41df81b620f2063c4ef079902a62a8845c80cf01d40008127019a00c41fb80bb016e018400c80c7096612e427387130e3e156c2af85510892053443188bb01520e840338721067e40ea033c127019a00c4030805d00a24c8403390d925f2036c42681df0e0102a605c80b700c2017481890c922160cfc06d92910e42483c97c80a88e3f01848c38127006240ec8f7833f269a1d22389c0bb07ee44cc8e484b289cf018402f91b487b707e48b440c7818e0fdc08cc5a707b5031e03a8001024e03d40a8886e80eb018402d800107ee01747e78f8501b604647ce812102e6045497c875500ea139c7f285a70e3e031c389471f8b1a016c030805d1f0a05cc09081a48e270f6c7b144e78b1a016c030805d1f0a05cc06d8121022a4be43aa80d5034901d602d806100ba3e140008fcf02323e740b980db0242045497c87550e720fdc03a8fe501aa06941e1c58f078501d605d84b325b21c7c02d806100ba3e147ce812101b6139c7b1844d00ea3f6a273c037067f031c046411980c2016c02e8f8501b6139c44e835b00b6018402e8f8506da3f540bf805f1f6a0dc47e1826705b6046439f87a5067d139e030805b0b5a01747c280db0e2615641fb850d09cd1c4e02f806100b63ed402e8f85016e00643c981b103663f9c1b8836d0b5a06047e18fd51fca099c06b82db08d2213c97b8f8f10ce40b40a54555803a00342aa8ff289cf46343a040018002139c7b683f7017612cc899805b0e263dd27c1c51d1ee7156c7b7c4cb09ed3db67b780010e83018402d8fe90b3b3f841fc8ff489cf00047b7806100b6139c7f4805b1fc2016c2ce85ad1f4116761fc90fc89cf0004030805b09ce3fa21edc3db0ddd139e1fb80011ede1d042ce86ef0ac6066c2d783db02ee016c7b380c709cd0f6e05d845107b612d242dc06100be183a3a0c019001a169c2aa855902161d023f8c05d00b63e0c1fc8f888e83016c7b68f7289cf3dbc000859d0a2a139c1fb805b1eea3f843f883f91fea1bbc286805b1fc200ec2b183f721c617bc4ed80b900b601442578653087602341558fef0e3a3f24133807e89cf000402f805b1f710006030805f000246d43a084e710b641ee2d386ee90b7139c1fb87410002018483f80bb09661c4e8a1919a89cf1d0427383ff0002018483d918103f21c4a047c125011e019a3f8c019001a13c408585590a391c4e02e806121aa21d409291450dde16a4389474189ce0ffc00083f700c2)) (q (ReplayFast.packedGroup 6 0x222e000888aa4d30b2c18d52638036073411280c2a4bb151c7735257810600848ee525384e20b6c09180cf2735493615f85aaa353120c8d452418aba041c7b7523b8b76196430e5239a4460c74919c18902cd48c613a82aaa45f020c042831ea45b0b2c01582cd82824772165c2cb059a00aa284c0830a1148ae0db8168a42f0c7c0429216a44f030415550a7a52e10c4853850aa44b0d1c1ba5223836e059a90fc6db0db23c6a90ec6db0db238ea231c84b08c5486e1488360a43309d41165217868e4abc18f921585021bd28efc2c5069e477c17c521186361d7c35f520f871a10ba8f9d1f30c7218d4671520da41a3c6431c8cfca41b18d431e8cfaa3f747ec31c86351a35482676c863919c929062e585c51481481e31a86391a090636327818c8f031e043d6836106d20cac0cd831b02da081c044824aa40b0b141a7831ca4070b141a7831aa36b1b6c8da52018f560da28fec6c70d9236328fdcf3b0c7a34628fcc54b0a8e3b8a1e1c02b05960f0a8f9d1f31dad10ce1c68432a3e718f467051f1a3e218f431d8d0aa3e33cbc31f8d168cdb047c28540378c7e00da13bc66d0c2209dc34b51e99d7a151c76351e7809202728f1cbc70a8e2ef28efc339063520f6193883ca3bb0c8418e827f0459476e6be85471aed4766325901ea3ab2dd42a38b76a3a70a3493951d18c921a528e7cd670a8e35a28e6cce70a8e33a2202c64d08092e965d28547174d47260cd86628e131c2436751c78c6e410c4a051bf8c7e1fea403c3a7100e25024fdc3a711b2201e4fd8806a37b15640a68320a3771b2c9584cf9897e33e28dcc5491d6946de2a4854b1e112ece2a4854b176546d625f88f8a367074c93151b1864e1b428d7c327107546ae2a4854b1d6546a624286f2a26744cc40351a78a962d328cec7a7107d466e2d986c724c5466642092be8eeb17cc2f683c70ee9465619592baa31b4d4c34e483d834220f28c2c7b3269123e636288f8895b12b434a51818d861b428bfc6570c351f262a987c8a2b318dc8ac517b8512122c34e516f890a030a8b4cecb0c7e33828acc63919b92e665ca854b1731454e144825aa28707dc1b0513f8c6e3b3a899c7df09d1442e1cd85d6a1ff0cac37c414989b6052429e50fd88f210ba240c34f0ded0e4e1c98481085d436e25f884ea1b31b642da8637219f4a2c2f04a378db216d431b8a368eef1ddc2ca50cd9032200c4a050c9865a198a4e2c001138942be0008982937700044dd50a7817e047a848c275046541d631d90faa0e71c9c36a506389261a1281dc3bb10c140d626a802aa0634d4436742a98c6e0aa2816c48b10c1404e1cd84348e4f157c42088490fb21fe439350098e321a62802c48b0d09213e36c85bb0d8e45aa1a0c6c70682213a0c6c3bb11f503b60c680ed02993fee3fc859a9fe70d1c37b4fe7a02613927f2c97d08693f7e414868489af135c35f4fdb89ae046c2854fd790ae21023f9c7e30fe51dc63b884e89fab37bc82b8dea9f6b166c7ced29d0da9198e331924e9f1f0f1c2f84f89895a0eec2094f6d8f2a490a4cbc9970bc13d8e31a8f32949309d41574a45800222d24d4c001135128d636187ee94670a0434b49ef838609f411947ef8db218dc2da87ee92df3cec31d8f30819b033431a863714690336519863b1489023e066808e871303441c4494d8ab229221d5c37f0755238e0c889ee8433034410c44958916125246cc6371299117e2a8845e913700cc83148678c964c0a3f8c5530fe10b960e282e4867f119419f48618abe45622f2c6370bc9213e31a88d88c130a1430447798aa61de2055c0ed0155101e32484068f47190c3d1443f832210fa056c191015903ee02480fa8ebf189c3af440f84fa103a426c431085e13341c684f68fe3051429f47c9828a1e9629e86bd06411e4e0d789368eaf13fc3054749a4ba092a3a2c3490de91cfe41486868e7b074c31f8f868e7309dc0f9473583a618fc1008f8710021da2172c2e503e11c7631d85de8e2f171c32185ec8e271a2c80c86d48c070db4301459d857e0c721f0c37d07c116662c08f588ad32d7c1918b728aab14e42aa863b1d95155676b85398c6a18dc76644ed99de18f4780449587fa1cfa225c3a7187109be1378686887f03cc29c41178e7a045a1edc1911ead0f0e35f838f07431744015433f86fe106a19cc1c30e6909ce8a981fb07b50466076932c822b19142e984270c51031e0d881b7054e0abc03cc559211101d6025809c80cf01ec06f817925d100de36385b312de1b3a000c03700ce00048ca83f700ba045438b909e8003046402e803700ce00041fb827300620fec1fe8339018e01d48d390e480eb0174376855111c601d422490d080eb017c02e8075215e4024848843f00f20cfc06e90db0e3a429a063c33907ee0e84063844f00e90e861fb83fb00ba0e843a490d08743125403a433987ee0ff402e80bb096643920c0c55f02d9046601b806700020fdc0c0827307f600c42d385a30b5a163402e86ef0232112c84c90cf200a033409381770e8909ce01b9194830300dc0c0919483bf0af416a418180ce00dc08ac05d07fa439203ac05d0fe20fec1fe90cc806f019c08a83fb07fa00dc91483f70e2e000408a812310c2019c1fd803701b603d41fb80bb00be01d425c84b31ee614743fe9141235a060423980cd03be) (q (ReplayFast.packedGroup 6 0xac49c58ae11eb54c9e28286129eb74ddc77184f909f61bcc30786570cfa11fc0db8f5b271d2b862a391cd1cda2b8462a8edf264e4e229c7d373271e4e4a7adc6c31ce23bdc2498f5aa7274e1c395c7d50b6a1caa9c7c2b124920c9c5478be703420a54896538b8562381c7158cb5157e38c46148fc7271301940e98fa4a6ef47e47719376a7030a5468b537f8b761b2c32c936383ca17f29aac6f52663122437b4fe58b0a108429f4ad3890a3f92568c3510dea0a042084781a6861e023e3d33125b51e063f393630f024aec75a4781a6c61e0495d8eb888031f1c2004781a6c6145c36c937f26aa1b0c3f3915915a21ba42a292bb057e397c5698c471d4a3364032828d03a6041c102876b0f014d5615f8e1727023862568c2bf15a24d549c0c54f020e051491c537f8db24d8c3f3854b0d86456495d9354a6c71f9c9bf8ecb0d861f9c9bf85470a3e4d8a9bfc7e70a2e4dfc8ac9380a70f151c36d8ceb18b2461457153818a8e1b6c2888ad0a6ff1b148ac9381097e1b142a3880726fd4e062a386db15ae3874625918519b94dfe2a386db1c0a33145649185187145668ac9168a6c745a49b1537d98e6461457e537b996e074c6154aed8a961b1457653798d8643629b1ceb90db64d8a576caed18c633dc8c28e36a6ef3bd47178cef15ce4dc462d53739dbe339c7138c5526e22b82568cad11c2e335c6228ea926e31b0c8c25365850a275a9afc1e5051e46828d7c6d90c7246ba3f3d2bb254e1f9a87dc6c121f54d4662a832705221b64916930f0daa16449a853458e161eba94bc6c50a9643ea546c0bf09651f9e3f382bf151a23240ad82d4a42b0d1c208921504592a3632492968eaf17143ab49138cae4baa3f3d24d23560afc54687e71226485c1a3812f0822485411681cb1fe61afc2b184bd1d6643a4298522d8d820c9c3fd88290f560a447d3934912ee1a1c93986c902ea11ac06a865d26c91fa68b88d388fcf2a3415f91f3249a46ac4899217068e04bc2088207242a08b40e582d502aa0ddc14486f50cae3fcc35f8563097a4db4752882f0fd21f9c38586871e011f9e3f387e91086205436786a50c39244e54691f3249a244c7568eb919c2388436d86c1057e4ce492b924d23560c9c817883b259e255c3ef922d26bd244e36c8a8d0d8247cc92691ab1226335c9a28e16a61f0a543894913951a49348d5930f057e495c99c8913245a4db69b886d4a1d343a43f3530f951a47cc36c82bf2672495c92691ab26da26149169373261e34d29b9c2bf24ae4ce44c2922d249e4dc642087d926bd4db6360924d23564d12987d1df0d7e141c2404a8d951a4c3c9a18ec6a61f2a3475992d3249a46ac75391f31d8a1b1425f8cdb1c364c3c1939367906649cc3f1832b0b3a1bdc097912a951b2a3475c8a8d26ce4d0c75e53678db22a349268ea523e649348d586c526a92bbe57786c51dc92a3692691ab151a4d9c9a18ed8a6574cac2c9483d8d8a20f29b3d24d1d5a1b6c8f986c526c733846278e21230a2b6a990cf011a2e395c5828c7d0d8a4612546c2bf2672495c546834708220ce49a189f1245a1afc37a8ff30502122479ec5050c1e19f2546d24d151a335c546924d15a22a349b182bf2672493475891f323560ac428b84bb00e63974622806509263cf49b34fc785220a3c6144a8d9f8e2a347e3936326422b7a9b5c32b040e1042990d24d2356145c99053238cae1a22990c6c523e64c8c9908abc9f8f4d8c92691ab1f8e339462986c50db647cc8c28e249f8f0afc99c936b17ca145c15884bb00e63314659806509260a547e3536b857e0ac499c91f3249a46ac28b86c50db612ec03993671872309c249883ca6cf1b6c14791851c0a01942498fc6a6c749348d58eaf26c6338a991c2bf2672493499153638d8a1b6c8f993630f6e0c9c7115363857e1f6c9ab907ca6c313541f3839ca0334064345535f8d7e12f49acc4e526af03d416a468985220c9c3445355988e336456991851c313196148828f18552bbe67e8c6515de38f48c2c327034246143755353890610c29a6c4d50d7d4d1619390faa647171435f84d526454d0e15f82ff05a14d06148882ca6430c9c990533d85fa1ec299dc7e30a614ce608282d4a66b46b40578fb8a6631f9c3ed808aa6571fe4418532995c24b2c993cee50522339a992d2d9009605aa990c6d90ff620a49928cc52642337a992c291248a1a1c24986591cc94c8e1e685eea6431964831531785221a1a98ac39f11f1209e36584bf04790f061e085ee8f4f1e9c413530f99b60a3c624530b85220a3c6165217868e485a984c483085d4c1e2e292f2a60b19242f553038c164c0614281eca5ff1bf43dc83aca5ef17142f752cfa3be4b3c90152f387de182a977c5630ded4bb6324918aa5d7158c37952e78c9217ca965c1a106d146ae8d592caa5cb0a441b452df8ac6259a96ec5631fe54b6e25f882ea5b302840b552d5802600a41e652d38db61b6478452cf869e0b1424086f50ebe141c35f52cb9d4e151c7525297a52e17b2963c5c50d7d48b62e585c924594aee2c08778a5630c9c3db44ed89da18d431c8cf09dc71b6c36c8ee2a17f42fc95f52af8d921b1c6b652a5851e25da94ec28f04914a5e35d85cb23b94a462a585491e194a1e1468360a50b3c3425f8ef0a4f7152c2a48e34a1a7020404380b521a5) (ReplayFast.packedGroup 6 0x20ba2f2ccb51852149e0e981d1a4c21b52088d389257604442ce8411025e081c0e88cef19ce32d46458a8f0342493c0ebc8411092205c15b87f90552149c2ca41d18822081c2ce812f25763b8c36181d71a6e35bc4a189471ace0c9c8d788330fde1fac4058c651aae195c2af87610df635c42b182910e921794417897715ca00ec0e884930989075e95d8ee30d861b240eb91b11c5d075e36492bb1dc61b0c8d886c90822081c2ce812f1316261c713924f1082205c15b82a90a4e385c3b08e3120821e440eb81d1098a471a15bc7e5102e14c463282138ac640fa088d2bb1dc64e24361830306563b9c8c28cef123232d464585b50d922a3c0d0924f103a20fc424884b0f161fe43d9859b0b2a0d9c2b280d702220adc36841118d6a0b7c16e81110a4e187c0df8212856f1b2465a85b512321b0c18181a1249e20744208849109620d43fc87b3056e166c2ca83670ace159406b821318ca1a0466b87612491084e1328212a30b0cac95d8ee327121b0c8c28d37064e49cc1468bfea30b1b0c95d93891dc61b2436883270d92461419381d3185146169c490409dcf339c713832724e60a3462a4aeb88024aec77385471e0633cc77193890d8628bc7198aeb230a317a517c2bf242e0d1c7f9812f0dea10442b186572422081c25e8c65145e14c29c4c63f0c6e33ba930d261220d4dc69ab86d2a6cf1b3c420935f8fb24d62578caf119fe3c740d083271c7148fe18082d2a083413c717501786024a3a40ec819103a210c3d9924f19e641047194aef874e3982418c8090ede48fa200d343106210043f38ebf08021f9c4188e411a023c7c2af90271e420a445778f07202e49347745017864e18e436c86c50a9212fc9b34831a686144480b84011dda20c43b08ec29063405c2008e451a0618fc3618f2715de4b4c8db8830a02f405c57785112686100466d8ea7235618dc36c86c30a2e4d7c3ea880511b239829afc3271c354c861f78610a02f4d0c288855f204e2bbc2009321202e4dc46748549097e4d7a9b8c63726e215247148eef05224b2c88381d318ad4dc631b86d90d864dc486c81d3106230b29b8d37903a631ba80bc40115de157c813851126864c843748ffb097e405c9afc9fb0a2e332a994c637052a09bc88350178802157c8139343202e0c9c7238c2d2616074c6168637220e20243b7820500ca145c70553218c6e38d467a8f0b064e0a449659107259f074c63052cb901220043d9882925170d8491cd08b0d0d0b3601282cca3e349cc1468c48a2d30c9c939902b051a31ba841c09703012bbe269814515dd42064019056a0c70a3462b501795820c9c5494ffb99d20c9c7144fe78c6649bc8b44fdf825e059a7e3c41508b13d6e1d388f89dcb0bf436b499785221a242c78368848b16d43438239048a265c63247c79fce31922f2c41505220c9c36186eb0f0a093c04488250faa20142f28619073e1f1c3444ee185220c9c9654e73a1024b6a71cc7fb0f564b92707d1f10c6a18e431b8d0c98eb152c8e64c658b6a1872621cae1220d2bbe15f8ae9a1064772572c6d925162502570c78510111d2619382910e9110069a184009307152c2a38ee49207152c2a38ede880314442004781864e0a449228597a68a0d82200d2bb0801121e1d391b48803100428b878124de192c31987e7090e1b142a5859713062bbc99084bf15c2201c4814ae199a62b3c4c9d1851885260e36d86d91e31240e57f8d0d230a31d22cbc4870f0249bc32582b108022b8428b8633259e1f9c2cb4831864e1cd6148902b0ff60cac80b45978a961b145688c6508220cac2cb873520561dee36d86d91e211cd65f68ccd152a019414a80771f91165e2a586c50b2e0a447a9902a8b2f152c2cb86570de64e242b187350e77124c3bd473599a2196466745979eb62a2c5f181a1052a1a1c9a28366890f145c3c0926f0c961f9c967863315a210047719377090e195c37993890ac6165c77b8e7715d235c46788c5d1dfa01940f287348b2f19647398ced15ca3b847798493064e06842a386c30b2d121e24386e90a8e39b47729329268a418a243c2b1090e3bdc5748cf126e23172243c4870d863d447e38cea890f121c24986890d0a2a3c41881a11ff5121e5658cc7230a30ea200c5170fce1e0493786330c961cec2438ac31c9a395c6198e11074e240c032849308011f1e2458458890f1e04937864b05621f9c31985170e76152c56892cf15c2050409e811f025e020c63284111326121c37993890ac616244c186591c72383c72583a70f8d121e7ef86570de248e44c181f308fe121c28584bd26be38347258c2f1a76124c0f291c0a6bf152c4038e0f1a664d7c61249939c9e384c4c98e3ca7131bcc27c84ff13ae184291cc6570cf2260a7efc54b196e32c465d8993897e201a4c1c9831326030a4c1c9831eb7124c684c9031fbd260e4c180c298cb0c5c116908509f21bda39dce071c5638c465a8e2f092616d46148fc703a61cec3454ae18a2e1e04937864b0c66157c3f382bf15a2167491c91dd06420cac1a980f5040e0ce484281cb097a4c6427c84fb0de6183c32b8ae10d8a152c27287dd0fc21f7c40a870b0f663d6c68493890dc61b6c1b08cfb18ca3c629c4c83b26420c9c8318cd09a1346bc30e85b50b7634227adcf5b1cae418c7084f5b8c3a16d42dd8e4a95c3)))) (q (q (ReplayFast.packedGroup 6 0x1cda4faccf3141638cc193881d0fd23c1449b829103361a1c9a28364932f4cec419498b95c2093a4c3c10d130715643774487864e121a4bbcebd0a923ac209ec353027a0c724a3c3a71cd5250e1a889198ce21bd240ec7050de51ffe1a8831b05021be23f7c19b126d1fae32c823e8fd3128406147e78a160fbc28e410d857e04323ebc5491ae91e469a990a68ef71afc1d0c5cf07411d7e0a2831c8e131b243684703876a13da368c5b50c6e46ca30bc48d0bc110062a58c54821b16ac08643398c6e413a181ce3f064e33fa15bc563082a14ba112c77f0f55084e26a8fd0822318fc31b8d18821b1f9c086811104263ba43f382bf044a485c0a28f07251e0b5417d80f522e235f2112c7e718d21f9c6808f1f0db218e41128f070a92390450f8a1b060648b479087611d7d089615f8a1d028a154c2ce832106a63afc7f28ff08427044408687e70426485c0a28903044a0d1c15f8411242a072c9b6429da0da1392112c7e7021a084c90b81451dbe240c097834702220afc208921503964a3c17d8d6b249e21043f286bf1fe612f48954213822204343f3822504261f9c14e9205028a1d7c67b429d857e152c648924f10821f6495d82b719ed084e08887e7021a08942a586c10fce084c7268fe725761dec9be42138a961b043f386d90c720a741938339069e4814901812f028a081c3688aed0d4a1a9c10943398d821b6431c91af0fbe40bc15f92bb1aee0ade25f9358853b10043f3829d240a05143af8e36853b4aec71b82bf1a761b242a584bf0d9e21043ec84e501ea48fa112ce2b19d608944818ea9028a48146b5924f10961ecc193859d0ec20cac90d8ef6844b38ac6758ef50db218e41128edf0d824e1a112c6c1028a48148178d6a8223043420087e71df21f9c2008f23057e044490b812f028a3c5416a80f520fa1f5c3f192dd25b504463f384011a1e3cc431c86d91e46152c3628e51064e46bc3fd87eb0f564aec78a84bf02221674208812f040e0a7496d82131d9e185c3b089971e650446193832b24e60a3463b410d821a006e90b8083242a006c112410d8672044408692bb0e06340c67a86370a9212fc3848c8f069e4814901812f040e0ada384c111021a1c0c95d8cf5057e0ce436493708e070ce408892bb021a4b4c361863f0e0616740978709064e1e4478491b70fdd1e4620882070c7e1fa42a491ab0ec23c2c96787908fd316d41938411040e18fc36188331016403c30e47098822081c2ce812f2576391471a8549097e0ade15b90f48e070d3c95d92d30e060c9c1a7832b0c7e1b0c38487e90ec246ac8f847e99e1615248b44709864e18fc14887370a9235d436487088e6f1b0c9394703a57638d415f82d501ea1fa219cc10d13fa27fc39b8225868e1bd490b813d1fe6162438182bf242a104490881cb044a0ce479e47919886209239bc10d1c523fec9c48ce91dda044495d92d30e6e10441038ea70ec23bbc1488c5703a6310c12447379c524aec195834f1ad21b2439b91ab0ec23bbc3a4c2910e111cde1a78d690d924602088d2bb021a4b4c2008f291de23c3494292910c6e044451784011e5216d431b8d070d8639242ce8411025e081c109c327235e20cc3f5880b0a62084c30e4111821a100477892bb08020d1c724832b1e5218dc9488d0725a61b0c763902b0ec23caa086c10d0221075e33589670d2e1e8434a410d857e04341a38ff30dea13e4908410d83ae100439b92bb057e1d7c65b901723be2a4408681a10daa21243a1935702511cde20081d70e6e104410392bb0e921ffc3c8875f10391e46193863f0a961b0c36c87908fff075c20087370ffe1d2631f87490ebe4aec71d92bb243a152c807823e905f04bc96d448d900a123240ecf190ec23ae2403c7611c411ffe95d875f1c7a1d8470c47c7857e0c8416a820701ea1f1a3a4c327252e1ab43a4475f897e1d2615f854b048b0b5407a81ffa18e1b520ebc2bf257610043a4859d082207fc3af82070a9604bc67f84bf1a3218dc15b88290dea346431b82070cae2b4c0eb8685073e122c67282d50abe056422c41ff8e921044103859d025e100495d921f0a961b0c31f81ff048a396478d83270fdf12fc41d86f70fd644aa122c63f0a961b0c12283270f2320cc405900f18c907fe31f859d025e4aec90f854b0d8607fc72c8f1b064e12fc3fd883b0f561fac29892e50ac6163c99186fa83ff4aec90f854b0f2207fc71f47918cfe18fc20882070b3a04bc2a592bb0d860c9c8d788330fd6202c63286570df6158c96d8af08ebf346c3b08ce48e93100439bc34f202d1a062c486f2859b0c0416841ff83fe08fe31f86c3047e1fec41990d91052202c343823718c907fe31f854b097e201c70a899d057e0b3492b86570cb239541f78c3703a60a3c88387ff101220043f1876f105207fc34581dd0916184c71286b90ba2173c2af8ae9005604bc04b83bd1f8e0a722f2cf1d0ec23af2122ce5b0ec2389211fc2451052200440b9107047e3192088c2bf24ae044490b83471fe604f437a84110b1248543af833924c5075e8668c6482232bac9c492bb060604442a391f9239a46ac4fa8e2713f21d849a8898282232bac95d8ee3271210043f38111069e4814901812f040e4ddc9b985e50d022a3c0d081d70da91a063618327235e1fec9c987eb1082195c37d85630e6e) (q (ReplayFast.packedGroup 6 0x18041808a2e8c03423437a897106564ca22fcc8c305e90f7e030805f00ba183c35d82f885eb1804030805f05ea28b43fe856321c6183a17ac2f5129e00044d88a2b141e287431d85f90cae018402d86c90d9e211c38586870d0a122c209839f112a412c1ef91f685eb28ac5078a1d0bf2195c02f805d22ae0af451682f505f63f944c851f7851207dc8aa43df945617e432b863b0d921b3c423870b0d0a1a1c14b80010c0217d4436846723ee0df493c83dea3ef0a2c14b86c90d9e20fc3c58841100218ec82585df039e07540fb86b30b6e043c1704a0f948e180630087cb945a000428b89b08c0328ac51185f9017602e433e86570d8e000436789b1108e1c2c3008991052a1a1c319863b13aa28741dd8fc48c0317e405d80b90cfa288c36386cf108e204432b8841237e45342fe85b3143a190c41f878b129e1acc16e85bd0d6218043f280010c2a0cac37785450dee158c2c08a0f0a5e11b41ee87c10f9610722fcd1f70bf24df451186c70d9e20fc3c58745129e453480682dd056a25c41a386f48953191c254537d80be018430845f980be01843088a2b13220a5405c82af0bf2288a8fbca2d25d61ff22fcc06100be47dc8f785f923414dde1cf848b08254ca61918360a37f0bec24c4fe58c761b5414a901c855b048415640ef813603ba4fac63713e931962a88fe4976718dc6324ba597662e924a0c63712811fb632787ec88bf191422f50498a9a41223d2c5530f4925463289262821f0154087485f8db2254222dc19310bd116622d86ed08b101a61ff803500d1429636191be9b1b1b0c8524937853e030a349c577126d12862bb85ae835706ac25085770d2525662a693288d271a4c2d74957809a4a6c08545338a661bca250cd61095e12842ab848b12b2255c8bc93510a2a34fc6ca86d5108e1c2c6c653738cf61bd280cd0190d9d4db614a9272827304e437c535992ce19ac96287a10d2d47f60eb92c49b1b364c922927f19290f3602683cc8d27155c6b041aba3fa2d4c9b68d930b4a1bdc379828726b234fc1958657033625644ab81ab0cf2363495f8693108e1b9c3858687052a30229b8c19b125d4db62d2895912ae1bcc37b8839050e06ac5a951fd8a2a3652349d1fd0d254d9e193829106c94d660d78b52a6a700b41b95351869a0d2c061533b86961bd413d9332a65315c42d7532384c2097c14f8232808f011c039522b8106020491544d78106021c2a042c7858e135a972c32d06c14b4e2e483b90bd53dfe7bf8e18a59f15244e952978aa64a5a8dac54923693df609381211ef905460d78150a52f2b4c2a081350322030a943ce5d0a963982942c47909650b261e482c8a4c7172c2f65261830a054a92bc18902c9492626a839ca47f097c13082a1046548de0b68169020248da91ec20d049141262b68f589eff152470b4f6ba0923e647bf8f6a899f0ee426784f6a46f020c015522d9d62152c763522b816248aa90ec15302d1486e0cb831ca42f0504080816aa42b32d42a58cb8a3e3152c2cd51df8a96385a8d9c0b3054d1e960a187a4a363134c35f51af84ea09ec315518d84ea08aa8c2c0bd054d46067f182d4a2e30afc169516986da16728b1c3251f4d44ae0c78152a20f315c0f28eeaa1eb0a9413050db84fe08ca86cc399085943361939286a14f0a0c0f7506d82a6059a178c2bd05e1413e15e86bea083109422b503f827e14f2784c69d1e121a5a817c69d201f46341534ffb82020b4a7f3c80b0c393f461c58e489f8f06849a44f5ba46e458c91e4f3f856a1b0486d4f3d8bda1aec2e485cb05aa3c36080802a9c930b04161802a85930ee472442c7858e0b2227ec4fd0d7d213e360884e9e17134c5694f0988fe12ca164c2c9005511f623e84b29dcf00044734edf850a07ba724c1071c692bae57592229c770b5c16a82bd060138d647082d5058200aa6bac32d0646198a6b3c10705ad310e7e991e503f64692578c04d079a0af41c74aed823a142a074c0e901d61afa575c18b02cd03be2af80ee95a7154c29d4a91836e0592517c8f3129e090c51147a589b614f218fc5c70c8e088c3158a2f028a154c3d286f1063d28be9538a2e9497124c72f4a2f8b8e191c111862b0c5e1214216838d0be1287e1a18f3e8fe31e0c3f88a1b89b210ba4fec43b0ddd27e61d38ae4932f12fc2a48996921f0004487461f840e105430f49f58b6a186a00dd24d003504461a3831a8037006c08847378a923562088c2bf0e6e044247ac5e50d0d1ffe25f86c926cd1cde39b86cd05991f1e84583608ef31b0c83a4737821a1a261a791788bcb195c3cf4111857e0442243c34711ea0dda137c57712cd0446088826f021a0c0c2f28977090e180e1a39178890f0434289810d0606456475e8ce51c4a121c73545e5822209bc75843038ada1de2137c515021904f60e993288223495c08685770f3e4aec09e91790ffe195c19583470a261454088921f13ea09bc68c8e591e363a841938549097e3d6a137c10d24ae15dc09e87ff0f3e195c8bc832b068e145408889f5021a45e428a81110a260d1c3cf865725760c0c2a485e51c7e33fc742829104de2362181c761257604342bb91790902145490f8111027a495c3ff834706561e7c32b86c3060612fc3e38603126e122c3f4899d12661a24525460382aa180c16943038bca38fc1818cff0522) (ReplayFast.packedGroup 6 0x4fde31386bea0e312143129070a7eb15b40a9474d87f21d329f9c3230e214fc68428232a7df496c25c437f88ca0dfc20e53ed80b6030a907c189018d01ae068806a886f10dc90750a38b4a142a47ec64b11f9400e36c93ec89374afc8ce849a8bff13ec35f449b8b6617fa134c26909353ffe7ff8241046e400a7ffcfff0476428a81fc553207d4fb636d86dd1bc54fae2af8456a7d315ec41c5173a2e646940fc8fd2a7cf0c840c7831aa7cb1ccc0ec447d889e11f2959d2b3149d013e35d82cf05820b0c1ce804f00554d4e2a58b16a5672c6c0d08b1081e303c40a5523786462d6a882c2ff1c0923161938b2c91830ff41fc8fe08ffb1904508866926a61bcc34a85630b461ff245ec323056a0cb488248b9864a083414887109153493c9599242802f005c0408023001e00842a288b9246e23042a388a891730204041914b27ca059445e854b115322e445488c49e8302040428f40a59f05bc7d349cfa59e273a179c2fb06920bca9f2d14b002e0204011801f001e00840858553246d44d689a922aa7c7020404293aa895b192c25653e1816602c41ac92c4a0bf090411d905e946f1b0c51b4a3d810e021451e4fe78d76182a3bed23d041a3f9c3be502b8c7a40aa897c20d0e21445698f9242a17b020404291149f4b44bc09290bc9ec302040418165016206dc2ac85089ebf085c01e4f5d9ebe3e947ae82371ec13e9611d82411f493eee05980b1000e0d627d1c4f307a11f163e28730842f021404182169ebf3d7c7d182471f754ed62e693b4a7bf0f4c20947758c9e1dd22f5c64f0bd53da65b1854b16bd09b601384d904da3da429d53dd9762152c5e353db8a962ea29eccb610a922d7a9ebcb610a8e2d8a036c085010e01b29eac22327a7027c12f53d18db218d47d353cf8b021bca416c6c110594f3631d8686a79710544fa53c9914e001a9e3c70f102510f621e847909691326264800a889b11340c1406981a201a2572c63715c94f162c48838a6c7191c2e6862aa6ab1b2c9b153538c8219a49a98694a3a319248e89353a73a1a5a908d17b0e721a5a18cc2ff0631062e0c58ff286330d1c9aa86f726a61bd2056c319015a48429a9d35324494f0e2e693c18ce618aa8a9c323065a490c1b0820722a54ef619693bb8dba0c8c939429385120a4a570c54301fa142a412d1a315c220929dcc4f90d7d4ec60e991a2a75f0a0c4eb53ad81d200aa52fd3ad14be49bc56a43db84da0f6c29d53ad95aa194c549864515ee4ec457c93af275a2bcc53c81d3051e468c4048785247a2ac40868a5ea47b0c9491e52c38d7e184c176d2c305d94ede10f8320a76b19cc30552a380264a8a176c28305da07b29d8c89703c64ec29d9c28305ce275a9d8d1fd0c962b52246c1d3091a468a9d7d3ad15e6078c31986370c762b5457b8af90b9a199c4c88967258a108c0cb8ff0a75b2b54327918aa7531dcc9d3c2c105a14e9615893a38ca2462a9d0c6510bd91d5e3ab86f2a6b30c8c97242c7858e00aa244c66b0c924d6434a402d891200b29cfc6730de5486e2c586f6a2bb12242418186a227064490d49218ce618323c4c4d321b10a660f2892083b307648898fac83b307640fd81f922d907668ae81fd234106f60678265037a00cc11b81fd05321e240ec539d8de61e8437a47bb86fe10743dd83aca087410c46c539b8c9e17ca9cbc55d09ed029e25780a68ccf199c0c35395884a0e72062c0c500d51cc60ba80d50e614cc6998867ca7270a04119538f8d9607942fc4711a4860cb4388538ba3ca07dc8d25387a6a21bda456c8ad018507be96181eea70742141154317831e0c5c031507fa10e0ff483f537da10a1ca2994c25305554c2631e863b19994bf605f84b4a41f11e49074bc180222f0297dc0270022191432183cea4f30ad41874f7da70610427b4c1910295287650e8f7d1ed12f0601383ce84fb2f0453181a116f5070e0e1827d03d911de23b846b0b25283e3218a0e80af015402b82e0867f1a1419f89f4a3ef193412d5195885209b229ec54d0ae214f28bdc28503e5455e2a78598a29b041c3d850e18156142a863c6b90a7a15041cd9308a0971f843ec87b30fea0da48bd859aa08f1bcc2c08fe5890610b27c4c2fb0f613dde17d8090852720541494d098b023c2a517c7fb120a1eac2b190e106c51cae361872a844f089c10d810c830b061404192fa945b49640d94a2b830a052a513c64b0ca60ac2511d2c303e1236e042808104b2236a1c2c46d070a0f72117c22f0456072c3144a1d824e04948234a0f8b8e18aa4ead1950d3126c63348696932319a43154971892618ec684494fa1120432070c0e101b61392490c2b505b923ce1fd9228912b152c3bb486d80c20174433c4d30b02142a30bc63f0c2d1f2e09181211f41078e47981e30f95180686386ce8bf30ad419682dc85eb205c149cbb3040e096a0f1c5f914461b1c3b1800113620bd40f18601054a0a4a300c2f5100200044d885f91446018402d89210e7a28747c489d483c70bd400089b10172078c153829390ce27520f1c5f914461b1c367884b0f66211c408899105ea21b402f805d00b6014430086570cd2289c2dd85fd0bf645340f1908d12e20c8c15e82f906561bc41b08363052607ec0cd8ff71eee11cc97e460185ea19342fc8a230d8e1b34367884b0f66264402f86970512))) (q (ReplayFast.packedGroup 6 0x15bc29f51af8326047a016c6f5005a1bda8c1c16502da154c895446d88da4e141c250b3926a0d2417d90b280eb155c257807492f319442f9895111611d5635d860c80eb117403a84568e5f15c437b46638442073224ec32d093a4e3a156c6c315c906968d782ae830f0e2c1f1829a81b719cc0c340d38312486a03ec32d056a493c33190df1082212c090817701b60ab43ca87b325f2490c93c83610eaa01f4132897901a61cbc2b281a4889b1134130452b8312504a237c63b1b8901ee03d852b08de460a24dc6c70935512e36e90faa8930abc12c5447865a49e2a22d05b0f96427a956c0f1255a052a5bbcb730a962ddaa21cc4b0c763142a20caf30c6e2bdaa1fcee90c6e3bb2a1ec73308c150ee0d08b629b27362431b8d9295fb2bf457f863716092bf631d863515f950e65e084f6a7d74fac5e1543794b22dbc0d08b88a86b03f44835411a09215b451585ae81fb140407e8f58a62f19a49e752978d7a4fc21f1c58907c548f631e9316881f17342075231a5c24a5a072c0e5282141c61cd907083cf09c40f34f6185fe3d82136c42504d9439e31c923c8633085c18c401b8bb2006a0ebc1d7258911b623690e68e9b119c3a651f78ca64ad2128c25124611c0e2ad8702814f192c05349218b9a2482062c2a523ed00be01780c4932319044c850f58c9a43d2392c54f0e4948fe0ae940a8ccf190433344638c9a48fa11fc6d9047d116e360846280cf015403341198232116a3f5c6d90fd5075e46181d6a37b15348de50418aa2410263ac58d18e929062e48a408a6b0644073815b0a6950c614181f2a85b259c0b992c4a7d729940d08b7c9f6b164c297848b082a4faa1afc35f1f693f5e7eb86d4a7f3156c93f53b38512122c345494f8aa6253a94ec64d103d4a5e938810ca42316042cc86f70232241a8f0c5b30b7e4bfa8adc6cb053116162c2883888fb11f4202510d8342465a878c1eb03991cee2a5873aa03b1b143b34fdfa03a1b3a298c4bf21e214c407a8fde8fdb17143f650b187f24432850c5b326a940061918fa69f9715c43794fa58c7a4a72318cfa51f95167e5bc863b16fd10ae94b842b0186160e2c1903e881f19cc0c386310c8e103a23ec59f0dde11f41304fff8d861b1473847898f121afa22fc5cd0ba208ca1edc42907b6136c085804d0092117a7d1c5ad09652f8e0268fa2951742847ff900084ef3b9413b41ef850607ba1b2c6490bd909de1b286d705fe321c5f1931904ee07648c290691516456c66781e521623ee40929125198a192c3b08a2ca2b7259c335904b89fe184213bc51106ca1b5c17f8cb115160b3c825915b27f2275ca188276a097331c07a84bd198a409c32591910ec2151466588c509ca0684825515ba8624842855c545204d0d961b28a8a9f6709e415548d5a24242ac0928fb286cb0d948b08cb086cb3b942888cc719a603d45f1931906b60ac41b2829522b632745f1851503b2332c0e181a10a96104419593b306ce12f446a515b852a321c07a8323065a0d843d587ad0fb21e3c28a81d9199607742a5915b0bf10d9614a8c87285a4a3c28a8c9d19960cb42a591e106ca4eeaa19c48b12b150c63258cc4a85f0a548f2542d8d8633343628cc7198a4c4e327901e9f8b4c4c272436583420cac37386330c6a4c246688cc50b8e1e1c5f18cc9052a0d943d587d91f8a1fb41cf808b198d50ae3218fc4a80b1bd4315832b280950a636e82b51069509e14a8be28f0f16042698786a32b265c35c919493d704944f554258d1e1bba4fcc63713f1508e9a8921b0e0950862bd941f8cf21bcaa0ec3bb273542ce1ba8373005a1bd25accb5916560c8c5944b59864e0c945ac4fd180c23f42225c44b189542860448fff2142091c85940258026009408541738506419a047c173011d506e012802925aa1dd41e85419820a04041d05417809a1032225c44b188950563348744a8274d3c37b5411a6b6503e90d811ea7ff36cc0d08d98a2cf4ffc2339166836b02c40da5035841a48ea075c0eb20694f1e14c93c726a91e6630e879906195036073814ca817012404f51c585660b5227ac6ed09ea249e49382d48fe716543f9852e9497292c75d45738c5e097c2428a02850315cc81f4115805208ac1188281022923f632688fc9317262c2f051c38e5a17ba8c9c6470446097a8c8c64b24b11cae31b872a9ff347148c981f91ff12936526911f2322163c8c74a4d949a502c0fc91250b1e470aa05cfa10b1e3fda526ca4d238150260828850a80f19a437a51099c920b521e2d1090bdd07a61e281e8878317141e05405840e0c3230bc1d30c2d4d161f787d2a2df01947e945978b2e1a1a814c32316c140861489367268a1a1a576c58b15d90a16043805f050a45ba11dc23b2052406c11b9020a80712ac94054018322054a978c1a1119913d61dc83c909ea38d2948c2c302020b5291dc6352475497632c8684a4af19442f8516d8022040496c5165821221424cbc429233d1df608482d48e9f4a4492e8ef08e471b144cb40cb8c7a19642dd877c811b11a4065852b026e1d3c97887cf0e46106c002808c847708ec8e5824122d908ee123823b22c946260c7925693df4ff44f741e785b6079a29ac5350299014e0299188a7df4fbc25a53ff87fa01aa9fec64704c101fe0bb807ea7f70c7411953f98c0e1afa302c6050d7d) (q (ReplayFast.packedGroup 6 0x13040cf819d02560a6428582dd21be016437881251fbe07dc7d7421980061bbc319828906d61bdc37a85630cae50942988fdf142507e64af894500061bbc05c80b7003221b44a581f902a6121c85b9329006107e60b380f5227641f20f0c003017202dc00c922506f221b40a9816911fa095c15541db946204320bcc05f00b61ac435984e505c204840918f9482570ad40f0833705b900263a68009070e138a088c10b1f110336030805f00b609cc8aa8fc303ee3ea2063c10b05a902ee1a3859c80d746fc0014031857e0442017ca0b01164062001c05b0172000c01782a700be0762017c0b90062000c05b80c7005e017c02d8053a23e00de7d081f9224900be44e802f0342078c01b864d003200347b289830216291428d8e3a806300dc326800100624c6c4c188b4806f000c05c805f00b60abc0ec4031805e000c44e80b700be016c0f181b703422862017c02f0a2e222a017c05306022274846888306461b74450888b10da224c28788910a9243ec437888f0c6649ba001c00310e9001632c923c80073b9c2898031113a0f7c77380cd016e078c0db81a10006122c287800501ea00bc2cd87f70ea2210c95f8a04805f152c476400580b61f2c82d4003913a078c0d080b7036e016c7d08469113a078c0d080b7036e00c445280010176018409180030eb21d6c3df93990e2a00bc0029059228a44f480a838502b245248758a0302f2037c095400580020184035800500664464004c46707b9000e44e81e3034202dc0db83890002139c01b8009000606ec8b3911c806f078c05b81b7113a068488f838903c602dc0db889d034211a4773850f09ce0f7c06680331136076c31f8037043228147a4854b107911a6773805b00c20e7c2094389913a099c0f181a1016e06dc02f912484cf144c773412b8a3e04da018c0cd11ee3b9c44e80310342099a018c3df0d8e1b3c4248743000202dc030805d025204ac0188523213606dc98e85a50b1a435486b84690711148e1ef86c70d9e21243a18129025600c400080b700ba148c0db931d0b1a439423383888a47017484f43df9202145c77340cd8002239c066851712010336461805f00c21844000889d0c1e16c452380cd136a2264287851321c628040f186f10ac606841ef88950d92254a066c75f0bb2017c03086110cae227491a80cd0c1e148c44f850f0a26438c50381e30de2158c0d083df112a1b244ad45238daa210442388010e16148a3afc00110b621b487186d5135a158c2bb884903c6408c3fc88cc8a47018402d85df26ee1a12264c52309911a0e36386350cb23f7a2b3c09b0ca609821b1c651130509a6818859b06c6035c341826880fb3e748cb405380a601f44c7889088e70c8ca23407d80a61b5c03e88a084cf144c0f141fb8a9214c203ec07d133a078a03ecf45113a014c437887f0d92493c42087d904ce03d48b88883064601f40fd426780a641f4436889283f7152c367884110921f643f287f910da224c36d84bf01163e9c1cf86331f6a223a029c823113a263c4d489bf03f6014c7a2894480a721a402e805b1fd6017c46a83f7249e212442587f90f66099c239851310da078c4fb81a10a8e159c84b8f990b360b6c068805306cd099e92788490ff2144c43681e325e227da0fdc89d137e26a482980f5104607ec28981e30a961d4488641ff857e1d7a0fdc563137e26a482980f500ba208c030851303c6152c28584bd03fd014e13381fb00a540664368a16937f26a436b889d017202dc02e805b01224a3c4af835912fe18c61968630935302dc0db899d8a26208a4c7c50f10471b5c411839f133a263c4688a44931f26a485780f5138a00044df898f108126fe000924f1e8a24f24c7c7d920fa263a4cec823073e1b5c4e2889d016e06dc0d8899d11a3041c4689396933b066c0008f45127a493c42587b3133a243c38f89bf2322268a4cec39f1ef6276c329927510c1208e7a286d7138a000449e86c90d9e21043ec8823133a26a2411c823016e14340db482380ba016c8579019135213cc7e68823111542be02e805b1ed6222a80cc6d7138a000449e86c9138a000436788410fb22676045898f90da26b24c4c0f520f9261602f805b188522ce2459018913b42bc28b85130a1e26740f1889d131244ec459886d131e12fc2a390af0a2e2674030805d0daa21044c285630a161af49af498590821f942a385310abe261292ec63524b948d6030805f0b9a19cc30948f38b7a478224ac4951fea23cc91a4fe78d761af430793651fcd3fa61928b2c918309fc94b4495892a23047f452d98ce61d5a079c0f325b1515e9bf87a78f4e1a1a247c65b091e1a12a2ac3572435508e4a186f50d2a1bcc1a9938ca1cf508c9a886f4a1bb0cb414c90dd257d27be0cb86f28b1f27bc12c45378f0a439a241c5370906436203fc58f00fd1f0e14682951a3511d636186c51df10b1e9a682c680b3016423a87c293fb10e44fe54538d7e514626d84d90055513e6cb8e5b065a380aa26cc8117ea0a4461b53ad855e030425c53ab8d9e210440b8fdf046e1872971c453030506fe0df826b042946f632385d5044218aa0f3c223275505fe8de85ae822f05fc16d811703cd01fe23280d500fe4b8a078c18f062a03c29c2c0bf09710cf695f833d24754be602d8045275949e622591fea0bf417c7fe456f8a9a) (ReplayFast.packedGroup 6 0x1a8c36f86e313621a543fe828909163a1422d929f0f66158c87f8360833b1b6c05d8e0902f21bcc0ce86db0db23a0405b828905223324323822309521bbc0f3862d0ba611147f2419d8db602dc0bc86f5065619fc0888e7b0176382436f86e306c21ebc385868b149648c45c341798db602ec70486d91d0202dc32b86730cd239fc741819d069e05e20cec19d0db61b6474080b70c4e10420cec6f70db61b6474086691d0619cc73f86570176382405b86a30d56067c1118cc9247a20ac40785fd03ba067435f850705f205e20cec6db033a02da0cfc6db0db23a043348e830ce639fc32b80bb1c1202dc18d819d858a05e2088c6db0db23a0405b819d022215ec988419d86a219dc37a41118db6044428a8e8482f3352461e812b8dbe1aac14a87a726a9044600086db0db23a044d780b702223a0ca0383530185044600086db135e044432b86f30dea065c06141218ba63f92088c6a30db602ec70486df1fbe0a5461e40bb800202dc36c86db068e48bc05d81110ae215f42bd8e810dea19dc06141118db604440908e850db23a0473d80bb0ac602dc1a386e10d461b7c37a94070cae3a0c7ef86cf051221241bb87f903361652090c001063202da088c5810175033632089b081773fcc05b40b99eb202ac48340b78dba1b646dc86db1b621e1c36e8dac80d749c464e4061a07e504a02fc7a90b35017600087c90f06087ca28405b8dee1bcc1958657061a1acc30e4059a4c205b2028c64b2501007636d926c801b0dbc90740038002041478640018006458400040098dba16cc36092bf1f4e2104400942909be4302000c001120201ac46e8ee70d92002407a850f00b223b2004c00104ce00044808ee707ee21d4006800303c6143c476801d06d601ac46e924f10821f643648865016e4bbc2a5806100be017402d8051253e225409381211ef23e147c0800908ce09c43e240b78d9201663698058803b078c00089011dce003443a850f11da000c02f805d20a6066c1b782f711ba1b2400e407d8d461ab430040198ca22882006c00d0a2600342878018805f06cc1bc4019800223b40178001003212fc02cc86d11e100660f1854b00d6016436788410fb2000c00c837903361ddc2b1807d1f89016636488dc803321b403586d511ba23c442086c90da61f9407a88a50032158c96d8895025e066c02c4019800621b405b80190dee3fcc1b6815300b3059c2af88e8805f0004480400d9dce000600689c5001a0004035893d0d92016405c81e3148a1564377802f0c8e194c32889bb13b6471c4da40b9801a4a5402cc001001a016401780b880b3003400080590173407c4d140598002003432989a2805f0004006806b127a243c01780b90556017c02d81d8805f00043248641136a1c244dd401d912a158c03e82d2801b007446b801d001a157c4f8401d801a0074437855f111d0076287886d001a00742af851303c601ac49f924f10921fe401785450006066c0af85950ac601f437b836d05a500be2af89cb0abe274492788410fca1f6441f86c90d82000c25f808b005e0afc7f992990ac620ba017c78b0fb2157c2a286ed005e50a44b2402f873e05e40f289e1246a23ec81c89e4803b144c03586c1001a15141fb80b700a206cc01788ab0d92493c420883f0fb21e2c45f88bb10c622bc83e84bf011603e407b942902f207041c181e50dfa232c3dc9235075a16d4467400d8a1e007400c800d00b2042c16a807d80c201743da4059803a000c00c800d0222158c00e8513005e21b40f180b703660164195886f1156235c364924f117620fc44a878b115e22fc15a86d302420b7a02cc0030dea195c37783770c660a24a1288d711561b247ef88d2805f02dc00c886d029a02ec001401d8a26078c001801d033600bc02c908d1fe625144af856300f90166017801d0336144c0f1800300b21b2492788490ff2033496e8894819b000c1a380cc80b3000c0cd8a0b0a960d1c436812b0dee285c8b48563025e39ca017c01d0a26078c02c8a0b005e04ae001854b033621b450b898506de1bdc2b185950fea1f64357907c805f01644bf86dd0a26078c505854b0d8a000c00e819b06da21b437b8a170ac612fc3f98595082a1fd43ec802f073e1bbc3198905064a24cc07789f080b3000c00e819b0a2601641b6812b03c6152c37b85631f3a1652095c12b00d62512095c1e3249e21243fc80cd90da1bdc4fb856311990166001819b03c6126402c8945249e21243fc886d13ee151c2ca85630dee0dbc4c2405983c6152c001819b00be016c62182d706de03d448f86f6803b01ac28981e30172018402d801d001a1bbc0fc80591142224409580cd0556461c464864b27bd04ae364854b0c66000c85b88830dba3e9c192887b019b49c444740598a26000c377863303c602dc00c81e100b2282c2a5886d142e1b6c25f80cd216e054c4bf816701ea4074192893324e227c2066c0030dde02e405b801906d61bd4a1282ab04a6095c208921c80b3144c00186ef03c201ac0fc863303c60fdc364886d00b227dc36d85471f4e0334144836b0dea195ca128fdf140d033600190b712d20c9448d927113950166436924f107e1e2c42087e50fb21b2400186ef0c6602dc030805f00ba016c00c854b04320ddc85b832b02a6059c47e80f520fa139450c80cd10d625b450984bd0d6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe146a982691d3619cc32285cd1d460af435f9259159e4ed4746895d0a0a43fa134c63b137a270437385490d8e4afc424884b0ff21ecc92c8e8d159e25740d0910d066215941344385816e0e143648e9b0d9e19cc9b18841040e3db20f3cfff00fe079c062437d861a384a1b7c0b721f50cbe05b9074861b02dc162c54920e9079e05b85490c8a0ae40f382bb03bf20ec3ef907d01ea077a0f3c549097e191405b81e705761fec37588410f360b14186924f1c290c3605b9243040e45d49e18e9c858b02dc375879b1a9e35542e680db0ce618ac20a8207003a158c37d832b1f4e1aa418642bb864649bc5b741e78a9212fc05b85b303ce0ad4365883524d6210419186cf1c29079e05b8d3303ce355215cc645016e36c46dd8dbd0a92085683a8d9924de48da062ce7d1d2e38340628e910c8a036c20a8549097e4e7c2b190e90a5d031673e8db506463a5474b8549097e26dc4d98615016e1b1c10a86010d9e3e9c420863d0fb21f94062808b0cbe00fc3dd92eb0a5d085674b86c71b6a0c8c73e8549136e26cc30a80b70cae086431e80c58d8e0c8c2a484bf0c021b3c42088470f2a1f64408808b007e031435985bf0b7a0eb48f087bd01ba4d741878311065e0852062c8350bf60aec15c837d25fd01fe0629161018a01fc7ff8e5f1b5a39747318e05097e15241628e670c6e0dbc772838687371cf40e9828d071314dc40443879c0a36b46a283871cca19aca16904a86df000431b85b50646152425f89a7016e1bcc37b89671072195c73283871a8a0d5c0fa8207041a0dbc662438786460ad442f42c5800236b470283231cbe15244d386690c82501c379832b032e048413f822f058a39849e2871915921a640d0848b00bd0b1600093e9271a4022117c27f045e0b149be436f8c9a1c6412d431781ea1ec2090d2b902422642062c07f1ffe02dc72f8e6b1b5a39747318549097e0e1c702839b062e19ac4b392c506de1d142b1832b1cce35142da86c921e616d405b881b0f2e031430c830d064a331432682a508f90c5e1cd84bf1cc639ac73285b30d8e0e2473380c50cae1d1418b8d448737269c15a83191a89031605b881b10322ecc103820d018a33121c4ce6b1cca1b1c73185b3097e50546a2942923310e1e0008e5f0a92398c6d689a71cd60c8c1c38967258a065c1b78e670c6e08643648d4506aa4f14061436fa58a19ac2e6836f0ccd0e1e73583230a92398c73286c7070e399c31b8218870f269c3348641019a044434a43858d8e16cc15a90be86df49dc16292c285bb000432086690d2a033450886f30f42501a088c001273901fe7ff81110aaa0dbc72f8dad1cce39742a484bf00fe381416e80b705fe0b5c07a876685bb0dbc6d682dd0dad01fe72e8e631cd23ffc1c280b7064639742a4883b0ff22b941c38aef00fe158c107d10d159101fe72e83230a922b941c38aef074a4de402080b710664c7c3ea8815134a2684379805b0cae08441078a372246105c24b81310e4601fc5174387816e15243ea870b134e2e0c17685630ab202dc2a488330fc61edc3ed85a50a610e1605b83230a9239a43ea870b1cca19641c1c3830d0d0dbe08885551ffe397c7358dad1cce39741b78e6287070a5461c436f816e152425f90fb0b6a269c1918e05063235143648337a8521d8a18cc00121650c5e15a884e826743fc1874131826204cc97442f7a49e3532176c0010de6508437b8657050e401451d4273897648a2088c1111ffe397c6d68e691cba398c2a482ec82230444133d3b5124249dc2074111822212f47ff80b71cbe39ac6d68e691cba398c73286c70a9218ec2d98273016e099c7d342c5a1b2120c9884111858a04442a28fff1b5a39a473182ed98721b5c88282dd0c7602dc14a9273065a0bf46a242dd86464412162c1110dda0b142e6867301b61bd493b92c2858b04442a28fff016e397c7358dad1cd239747318e65097e1b1c31d85b304e73e9c36385450646381495f8601108203d4a148f891a8904467ff80b70222105493b91a9085a0e6c35f82b304e6397c6d68e691cba398c73284bf0a9218ec2d9911b198a0c941538e050dde188437987450ac635148dd852e854f4d04489801c84e71afc339861305da1bd2138c0b72055099e192911b1989086605b8fa682233ffc08890ef2236397c6d68e691cba33147318e650c7a152419282191cc618f47ff80b70faa201439e844a843302dc04587dd0fb620148608db7199e0c943db41f9864a0c8c65841e78d8e4002088c1110dea078e31186ee833b19cc37a4147864a1b1c7d3411184fe1bbc32393828177012442840b78db206740a380b7022202ec4a78b8e828f14540a340bb822202ec0f0c5810ded07762a88429132e0c5c29f41478db206740a38e750db23a8405b86e100fa070607a8850833f39e44a38e96833b04442c08111262e02ec37b41958a9a15c435c853b0c4a3f2a0a3c14710a202da0bcc6bf029300040ca4147822202dc8b2800122ae051c2a7858102921c948a584cd057e1dec4be8907005641a48429202817702dc1a78111057e02ec2698179279e02ac9fb832082f3134c2c093cf0a161afc33a8396817704449e786d91d3e02ec708832b0cae05e202ed40900b905e636c86df0dc6310414a859682231b6c36c8e81033a3a0c3208179022239ec05d8e090dc2) (ReplayFast.packedGroup 6 0x3a4a11fc0011c1a00747318e95137201ac2b891f7199a0a443c38e93041a4fcc6a681f59f961bdc143835712f6030a098c2ed017101ae00e81f51b6a00746dd806b12c636bc6d681311b66152c95a91f70c8a32746dc82a7047d04c600085510ae214cc37b834d270e1fa48d4856f0f26018a035cdb51b7604c400e8fff1b3236b428a806b0c7602dc6d78db30a9647dc64e82c5a6820a9e32b93ce8263007409881f59b5a192c95a41319b7a36d400e81311b5a07d468f82658b0224d20fad1f70f0e32741628db8826336646da8dbb0c7636f46d7801d1ffe02dc6d681311a3e07d46d9854b04ca48dc83a42659b66152c6cc863b016e2ab49ff86d520ea2104424832710ae1fe464e8215873e40b42cd41f58002258c2b88fcb0dee47dc32b828706560d5c64e90210fd2066c4ac41318c7636bc05b86c90d9e2104423884b0e161ecc0988db30a963e9c42b9033246e0e7c64e886109160d7c38941318ae247dc64e92450e3e2d6c03fc48b0fdd0076098916100fe00740fa8761170907d618b813100fe00743258fff16b63b9410a8b8717162dbc0fa8b8c842b00049f091fc83eb12fc2d980b716262d1415a86cb24ca4e3a098c31704ca2e947ff807f003a04c410a81f517262e2c7f480b7165a22dc31f83190f6e17dc5a24215803a04c400088a7278a439a098c01d00fe08541328131062e2e947ff8b8b054e18fc596431780fe1d8400e413184ca085400e813100fd0c36119939304fe1bd2098c1312112151416e8fff0c9649bc1538637171d0a9e325926f17260aec325926f16de192c93780b70f6e20ec42187f9257e0a9c2458b89171a4b7c2c942a7816e1bac3d9864b24de2e3433589d5258904c6325813084cb00748c8807e84330054944421580fe00740fac64b03e9079e32293c0818b0acc168401d803a458400e80c51cee39c431d807f1b5e0adc7368fff042a331c0f385470a2a39ba0f3c1e71c0d031600e807f1ffe031410c41e7816e1cd206dc64501b5031615d8265018a3a0c7048cc905223b946a4912f1d0219140f342778712468a062c2bb0a920c340628e1319a618fc13b8d53117a3a7c322926f172109de17e8549097e02dc18b901c818b03142a484bf04ee0aec05b863b10664c7c15a8b2d16de4d0415383dd2486195c20a8b8f040e19143164277818a0ad42a482bb0abe49bc322827719620f7470842778a9218ec05b8833263e0cb4a23812f205609dc0b385150497034c91140c5816e152415d863b10761f7c25f80c50a920aec31d80b70ff61eac3ea874b097e34cc1be893b168a4d0414882a724de195c23886450dea1bcc6a8832b0ac60834572865d26ce092c391430d8a920aec05b8e951c1a3334984873484cb08d419b927117162e4432986ef0a8a49c415d863b04ca02dc5b78b13065a4db2132c4bf0ca61bbc2a28235057602dc41d87df018a0df210ccdb51b6236ec6cc863b0a9202dc03582650e6a3272062c949267901ae91b832700d5007603f80c5003a39b46d782b71cee39e4738863b13563ffc18c8d47061a331c1c3832b0432151c8bc8e6e843339e44d583191a8e1b2410c438793560c646a382b7070e39d4322926f17090e1e15a85b5041a44443cc85470cae1e7c737430d8d920e1c15bc325198e08569388b84803b031403f801d042a0adc7428ea30a92271c7ff83191aaa0ad41868cd507ba3a84322926f17250f7e15a85e50f310f7685c823e875b0c9466a830da4e22e4a15bcfff00fe031400e82b7042a0c3474189c30632354c3648549097e02dc7d386cf10821f641c2d4290bb6022a186c63b061a26bc18c8d490d920e1c66483850c8a3a043848c3c870b26bc18c8d490d9202dc1c24387816e194c1c2c6ef0a8a3e9a15bc07f018a007410a8325056e0cde6649271170d0ade03f8f77097e0c947ff82b706fa1b241c2833719a10e163649271171e0cde2da833686fb321c9388b44856f12fc374864524de2d1436486cf10821f94a1485b3171a036c15b939e842b36f44b183191a3e08546dc8265193a0b163848c1084cb49c45ad42158c8a07d69378b5a803b031403f8fff1cfa36d474b8e95003a18cc098d26f171500760ef8549097e26dc4d980b70faa20ec38587df042a3a4c10c86a50d92353449a87450aee158c32b8e870e460074891868703ea41f424b8419082e099410891b5007e04c210ac0b722ea35343a2867304321b1c74841df864a33349388b8a818b01fc0628daf1cee39c470381df0a8a2e149708e7524fe331c106821510490ae63888d4683bf39c47ff81df1b5d08560e98c3a83bf39e4191832e818b01fc06281df1cfa3a1474085b5170e49c466486171879077e7ff807f018a085415c82c51d4618ec2a482bb1d42385405b86eb0f360df40ef8d5486fb0ad419692432222081c66a8b930663194c04d825e858b01fc10a82bb1ffe031415c82c506f90a4e385863b05261a1a15dc1f90ca60aea162c0c5042a0ae42a480b706460b1474f863721f50b1610a8fff018a0b1415c424b84960ea426342c586460c3215cc5491d2a38347498269864602dc31a90fb1d2d085603f8fff016e36d46d88dbb1b7a36642a482150ca6327419382c4842b02dc10a40c580fe191406281e7a4de2e1a062cfff00fe031415c81e70c76384c31d8ea30c7e334c37384bf0c8a)) (q (ReplayFast.packedGroup 6 0x2495d857722f21204195835106a60074374854900c226bc7048e851a9207d63f491c90b5d007600481f5017207d4004857709023ffc74b8e0d1a9a1b2400e41f5801215dc24092bb1cd6397c6a282bf0ffd078631d8e68823f23145b740b9a4fe4b8400d40618a92397a00ec0b724de49fc185863325623332004c061001200742c280b90aa2134c2c09317279e1bdc4b3811f0a8641c41c9842f0f12142c01382ef235d02e603080090172007208fc18f0296136c95640c98ae214f450d853e80c3002400e80610ec2160408f4061801200743b0855309a616049e78d090dee259c0308a150192241a05cc5810171077e2a98a30827b0e4c2a1413386462dba05cc967286901ae00086f706ae207202dc4d322f20a0442e40098012458402d80b9001201ac5c292e11cea49c4663820d1c0e39dc14882b70dae0bf415c405b80121b5c00482ff00b62e44099805b030a02e403582bb003a3ffc05b813d1c1a18ec37587d50f0a20148fb8cb1184a18ec0e98fa526f217841038e110b62265a09ec13300b6061405c806b057600747ff80b7027a4c24162805b027a2cb20c2c54b171104f600e91f70171016e09980b91ffe49c402d8e951c263a34669863f159e152c05b899280b702e4938813300d60aec00e8fff016e4c2402d813d1c16152c375878524e232c415d926f0c8a309470881d3041a3e9209ecfff003a01ac05c813300b649c49849271030a152c6658787279e3a2c32b813d187d06160c2832b03c1061605b902b1996152ca1393ba80b749c498482bb016e3a1c666854b10664c7c40585810f0e016c7494157841a1e6205cc01d0b0202e400e8b83023f134c37b834d126a1bcc56985530f4a1bbc08f86210726142a099c515001102e67348009017214549434131800202fc97e8a3a81733974702806b1cc6007405c85710ac63ffc05b863b047e1fec3fa820f1cc102e6702806b1cc61bcc32b8fff047e02dc31d87fb10520e0a004c06b003a3ffc0ef8131001204cc2c08e7901723a3c2a583ad0aa249fc0fa8cd48173271c05c41339d46385409985810c7639e47478157030a33520fac55109a61e1c29d8ea1082a083451a4185816e152c13883230c760cac37d86572681055e73c854b02ae355419180b71066202c98f87b70fb6154426987870b3214ec750812f082a16d430d86570df60cac18786b509c613941cf80f506aa2e4c000809b1f3e2184077818502d5055e19180b710664c7c2a89447025e1662099c63b172600042b889c703ea38541918d55065a49c466a815702663a820abc5710aa210a40ca853f132e3efc37b41338b6a08341ef4009803a160409980091cee04c40ef806b003a02dc49a8d530d92055c746854b03f23e9c2a8852883f33a342a586e7064a1b3c66982651721055e4e180b98aa202e2099c01d0b0201ac0048e13064639dc00e81310aa2077c7ff80b702ae3a342a581f90d52134c3c385990a763a7c09784150c6e28dc4198657263e04ca0fcc0091cee3ffc00e806b03be04c40ab8e8d0a96384c19180b71f4e18dc3c38e9e82af00047098323138607e40ab8d5283f305bc191924f10821e54a239243025e081c29e9195097a3a7c031c5b52851002609881df00d600747ff806303f2160449a863b062e00246a386c90d9e21043ca881723ee1e1c6638e7500b7083402d40098c760bdc2a58d4b0d9200243678e8910824e7c74585b5238e137ca144317864a0c5c36491f7190d0c5e19286cf062e2102132c65304c90c5e40b855123ee0df43c38cd10b6a50a425e853b082a4f3c32b89f483f300742c08063003a04c403581f903bd099604d855110821c9c42b84bd073e14ec4308421097107e60fc82651c0e39bc37b832b12ba2b2a132c1f90c76154413286c70de61bdc32b832b05ee152c744939f09a628fc74542f78c760dba132c63b016e3e9c367854b108e382c38586f30cae4f3414a8c3e80c7007409885510ae20cec05c806282af3f2c37b832b050e0d5c3f4937112b1018e00e806b0262077c31d8063000207e419d85710aa21b1c3648fcb0dee195c195828702ae0d5c3f48265284219cc51d8a43171d09960008b8d12f628ea0abc57128262d14269828080c707e42b8863b0d9e211c38580630de61bdca098657031250cc342406380021b3c423870b067615c431d8fcb0dee0cac14383570fd225640cd806305da24bc5b7406380020cec7e585710dee0a1c1ab87e912b21b3c42088010c76018c1cf91c721822e3474c86751475018e2a892a10cfa1084632845902ae018a0fcd1f703f104c6735813105ee077c035801d1cd24a1c31d832f04ca0c5a197c325198a269c5c183190aa61bbc6a286470d92399c3678841102e4f3c6848657279504c60988e68862f02dc7d386c91a8904c600e82f703be39ac31d8571126a153419d8d4502622e0a17bc2f71cb904c692788470e1604c217bc1df05ee3814734806b064639ac7ff9287065d0bde734801d03be01ac11f8e6b067615c45c182f71a8a3f2c2698071142a413a17bc63b0d921b3c423870b05da0024732423f864638120efc06b003a3ffc7388e630aa208fc18b8e870a9614a474b80b703be1edc42189b906320bda18bc551137215c405cc935017209a60009421270d08fe706801d1cc639c4035823f1d0e3a542a582690f0e) (q (ReplayFast.packedGroup 6 0xc8c1938cac8eb333041928da88ea3193c95a474d992e0c94697474b821a3c9c7238d831a0a1c646f747358dba1b646ff472d8a962c6a392c32516151c8e1918327194d1c6610688a880b74aec02d444d8a9235da1eac44d07a91c5663a91cd0a9233d2050c0a1227117ae1db85ea8e27502c12f47118cea10b236fc0e90215197e36386df0cbd1c2617381cc8227044c50a93ce8e0b0d5448c41138b02044a37ec63d19bd1b7e31a863d1a211ad658286391531181e3038ec08d673abc2a58ec48d531944130466798de152c62e465f9e6a18e46894623818212da310c5850595113622685f28947128c0614619a55203a20d4c3570351185e65d83251b45181e2a58eaa8c0732f41928da48b07132c28541c189a6160a0ccc1c10d7d047608e81988bfb152c62444a7894e030a2fbd1ab22b23e9a2f2c3271949161608485848bb715242a58ddc8b7f004404a91828b7b000c0b645a78dda169c34a45978d72181c28545958dda1a5a1f6c3ed0c21164e2a48f1681b3039c06c422f8dba08ba2c2c103005515be2a48bb48acb152c754454da7b62efa2a1c0eb0d7d14f626a84168a47039c0854385897e0e12117c3252149023e019808e82af421411840b98902140405c40b78cd2190405b9406824320c439e4043865a055a00ec669280e1bcc0cb835904fe0482004c01d008600248ec822f1705076e94e855d03b50dbe0d090c8845f15740838a3121121bbc086864b0a46132c27b8bc103c314c499240b7845e0482021c0090a22010c5c880b706de151429e81e100861bbc00e8b8324fe19145c98b89165a2e3c36485470b6a0ce45c382a7275502de05b8043116e0c645a2436f86de010c5c842998b661b2c14c908b26a911c699886f486df07840218b9306de010c29e88b7172602dc18c8b450d921b3c4208801102e150c1a38031040e11c437a86570ce62ecc5c74471840e2e3491d8b8f044611c22a1c04300122d6c7f493f9170507860048633203e078229fc673201904ce96593b0823f132c20b40b7801214440218b930a7a1b5442487f9108220045c888b7026600242868b89286e132c05b8b830dd2047c2ad859b057e1df4329848b0d7e16c438e839f11c2115c20b8149082a2e341a08b8e8a7b010c5c541338012144409940b7808602da099c01d008604cc05bcb6f00862e2c00486c3016e2e4c5c88b8914b21b5431d907512ba151c4208b8306562e1c40b87870b021c945c786fb082a16d48bf453b8b0250d2099d23702663662284c6730df5133605f81b083c3078473144a982da012c7d5416b8b12030a021c009249a002428884a90012010c083816a89830d247dd832e888315f426041a98afa1bda0b5c55d0dde191428484cd272e1154220816b02da34240d492611fc61afc95484d10a6f030c197937289a31624a0f44cd8aba1bbc29b84cd09a2016422a8f8280b301640b545378aba06bc0a8816708aa114427b843f0f25010e004855d0dde010c32a81070aba1bbc265939725f64c9429885339a1218849e74531a25614a690d8152808700242ae86ef0c8e010c291c1070aba34249e784851099010e00481070aba010c0b5816d11c24982021c0091f1a12a40838f890aba1bbc021809504ae0b5492086bd1fa23f9c51181d91871146e050912b02d113d69d9886089cf0d549b944a98952144400440a9891602a206dc42901b5136e10693f2898f504c8c486f6898319f437d44a98012041c71d4131816202f405f818f031204c420c849988a244e223ec18f246500762868009801200749a1847c8913009416a4487a81a21421eed3c507b911f628e80090c060072238cb13171a1cf4596401d803a00249e28245042e250c06140018002514a234c00128450b1e00082c6805b00040164467800225e2215c0010855116e00091c2888b000488444218002506a075c00101d510660008a3a874300041d0441780021dea207c00128310f7e00084f487bb000487343c380021cb2027c001009d0eb60008f7c871300049c34387800212221c1c00123a10df6000926886cf00044564337800224da197c00126a10c5e0008704861f000479e430b8002287a17bc0011c910b2600082c885df00043f442cb800238d2162c00105950aee00083c2857300043ba42b7800222c2140c0011fe109c6000903c84cb000438c41f980024aaa061c001018507d600092548057000401541c18002491a0c2c00124a101864069354803b00740308b85001248c472e4061803a01845c240b9857e0d3c51c4061803a39c42ac80090172397200ec06116de018400e800924623812030c0611722018400e826503f218ec0c280091ffe02dca1b81c1023e38e459641c18c7608d48fb8b13066e0a540fa81c120f907d63ee87e10e161ecc0fa426580c22e0a122c2bf047f0d4c88986f683f32e2c030c009003a48c47348009003a48c403081e103f1083e2e9934c83f30afc9189287257639845648c391cbe068414a84bf26be1eac41481f5a4720d9a030c0092462398a00ec5150a3a00745b780610aae00248bc835306a20cac2bb801d03f22e4c00484810002155c45b81f5168907e693f811e80c32e0c00ec01d0abe39ac00e80090abe1514030401d80124aec00e81f90a92152c73d41f9803a00249188e6b0012018695d8e5f097e0afc122401d8002) (ReplayFast.packedGroup 6 0x41f4646481b9a7234dc69e86c70e551d2e0778d3486a31b24367884b0f660434459881b111e1d2c1a8832d0c7a2a5c4ae8d02911f2c146ff8f27109f06846ba481b95ce33bc7808ee11dd90d4645986c90e961b74196872b06a20d823a5ccab156a3b846f6452b8aae12bc8bc85770a56128230cc6190215085610a8df28d6b18e431a8cc0899b01347db436f8f3e15fc23f84cd09410cf608686d90d921d2c447872b0c721ad41b78cac8473205c36c86c9021a08e419e881b0c6a1cac65c8e43206a368240dc6d919821d2c31c872a867b32d47188e2d206a367211cc6c90d821b9c3ac88bb0c0616ec32c8341067a1a1c20a82391a12326c65b84bf28511dd6249925c8bf71d8470e45f790623e9a2cdc323064e327a264ccb3064a366a1d5c0f5109d0e8e428929705a900163648339238e01049278841102e0f642da88470e1620443ca88010eea1b6400d859b22ea15141d5800500120e8c40d80e3111e22548c884c8800b0fdc2a2801b0b360ce48e380410db2144c2648005111d0eae67691771ba90016002834124ba33a42a383aa89931bbc32581c10bed084632985fa81c7493c41f878b10821e5436486c1056a11cc45482112852015c07184c891f71c64196895d1a0123de54a9177156505ae2c5816a91db18dc47648f19f621944478477185ae3dec07a839f0ee123c62f686bb061d23b62da91c7073e03ba2fdc65905250c3e99c830e88db11b42fd48e986462d02467c8cf1685239e5bf81a1178918867d8865125a625442f983c90c41206e32c90b124b90e5e1f1839683d31af40f4433b8676206a260c3470981017648e805c8bd71b1c86e417d804205f215cc5eb05710b261649240877f3e341df48c18c764302028c4af00a109b62a8826c85e70af417945eb8b9217aa23ac6c108e90c4e18988c0867f18ec19f43ad8a9641ca185c30b07591c9e2a587268ae715cc31548dd8d964f1a027c6bd009d0f6e2a883da86bf1ba41af48d78c7e262a395c54b1f4d10ae269842a88431b64395417d80261082046c17d0119235632393d486fb48bc1be461f9b2618ec31a8d8681df0cc430f80ee87470e8c2db85de91a72de453081a1177d233e5a681a114a52336026875291871764461800891972d7c1928b30918b2cec1928b6891871ba482186a713f522fe1938323150d22ee2cd8cb5064a36722cdc32706463282096c8b70dd20c8ca1d8b6316821b543648849238e1d0c3fc839f0b3622941ff8f7301ea04b245bca570646295210ac3230dd21b9c6f688af156a215c0d082151b910b267c682c8916b22cc65f83251b4d22ce1938323195522c671083231b9122be6eb83231c5d22964528b70915b37641918e3091571b3c42086e90dce471c47f88950646385a453c32316d122961918b5c88c3194c04c804d04c2118414488b2914343ec03e8ee28e071af41678702913f01c41c9881c89af151426b89ce913b400c8d590fa91370e3c1e9c04d07a5226680190fa912b0e9c6df4893816206dc00b44df8d8216d48e384df0e0d22466c1854b1ae1223e7188d711e0233c438c8dd887433c6471e8d791bca1c6467e419987420662445d0cb09a6105a15dc2170575220e5a48549169521fe35e87038e0607a243dc84b0f66211c38587c785221f1c91e48759ad6152c6be47f5a36e1fd20f4c2c10b0a07a417b486fa48a164438f486d8e2a21b48db820d0bb521b63fa820d10d7373c2a38dd08faf473c2a587d690d3240c77447f5a3f23bb21a9c5530fe90d461488d02815b10442ce86f7015a1bd2138c35306a209c23fac3ef09a61fd2432c52b0ded218e5fb832517b91c963928b0e8b131bd42c4832e81e706bc2ac815101ce05a2074c6ed0d7e03a407947718dd21dc242fcb65064a2cda26cc4d916c9216e54a83251565213e77b907d25763c4a426d429108120f608687589063043430b47f196d60c9459e44d986462de209fc5cf07d20ebc26c9394819350842b887f1019204fca0945fd8bfa3112417d34526024c1a412c5491d75208e25f885e903b15b4336481b8ae25084379867b08310e560148395030920668a790cc90172d545eb8b3d16fe45dc5b548099fce0fa417b47ff97ce1c7c61447f78cf618322e0c5c30b824bfa3fac58121c23d6209cc13906ed09a631a8c4e83eb129419782690afa4dcc0fa47f387de43849b447ef975e152c5e2457fa2f215fc3cf47e987de25442e2930326891d5635e89d70ea91f8e19187be8fc31b243638d84831748940c581b28c07180c193832319511f2636e86d9183d1c8e8dc8ea8889b11346b546178e46185a3e2ce410a9638aa0e0c1c10b02504a3dfcfa70d921ef63638d5e8f0b1e145bb92e51ed11eee35d82c105861ee615b93048acb159475f47a996720c945b340c7804e005406340f181e2063c7ab82d28f4f0c946d043bf820e234416983b1877e0ec417b47a18f42356a3d2cd810a9635ba3d0c54b1aad19b60e084d30f4a19b23ccc2d105ae041417b479780060b523c4c789064e0c8c64147899a3a0c946424785a34e2d223c1c783192218dc64a47838c7218fc6c3477b817a08b43bd4489858212223bdc34508211dd69c48ceb0c723bd2396c72d26a6315a3b3cc79180e2fbc60e871918611d8e7978d891a1a37d438c8e4e8ebf0c948ba475b87720b042c247598eb2)))) (q (q (ReplayFast.packedGroup 6 0x1c2c4ca857705d9032636486cf108220044a0839f234616d431b810f0ab200144238811102e20fc36c86cd06021b046b3901705a20acc09481d3025a4dfc09f87fb09be32d471680ef01923dfa09fc6c90d9e210440091a30d9a0c046b3901705a20acc09488471022074c096937f05821aec35e8e3b12820e7c2da8637102e0864077813f118622ea10cc6c90d9e210441f878b01ea20044a0839f102e22ac00488f7131a3674716800307d20e7420a89f50552195c18292c10c2504b63678841100225041cf85b50c6e205c71180ef198104a63678841100225041cf85b50c6e205c41f86d9184e30a460780ef09be20c2087c6c90d9e210440086cd060208640878a570252468c5304129a51e22dc4838a54821f1b341808005043206e41a9810f11a644da087c6cd06020aec36486cf10961ecc4248743108e1c2c420881710021b6431b91a312820f640e781d5251e04b41d08295261e1a1c32e865b021e1e148ba410f864615a471d943b16c60e9407a8497021e04a21d0d24b0fde45d2096c6cd06021b2436788411002468c94782bb10961ecc1d08295025a241ca1d8368825b04b428780088743492c4838b6a86a708645bc86cd0602086436486d90c6e4a3c1a98b771f4e2d644528e3b0912194c3a98049071b097c848826086a71b3418082190576143c71d8009263245ba15dc1b9256644da10cc0050d921b3c42388110db21b3418083bf06a62bf46b383a1084a2bfc10c8af315c60eac987937f0e56124c2af809b0ca6122c57d832300121c9c22e8861156612f41c683bd242e0aea212c6cd0d921b3c4208817107e1b6436882cd202e0acc21288ed151e22fc26f9174884b1b24367884b0f66246c14a9359155d0e8636c86cd14f229dc3958323202e29ba1a9c6cd1202147436680051202224c1df86c90d9e20fc3c58841102e200436c83010d820fdc1a98e0f021a08642da91a312820f6436881cf03aa0e7c1668e3b0d7a0acc35d80f500ae20d4487855f098a48ac3cc83e7073a105421282a907421c5465188a1060a0a549dd43538d9a00144808893077e1b24367830106a60eac2af922b0a7218d4987848b10c20ebc3cc45398ca6026c42487f91dee3c8439381a1221a12fc6ba85631e2601746fa43ab8d9a1b24367884b0f661b64180853907560a549ac86cd202e37121d5c6c90d9e21043ec86b321f60c8c6fa83ab22e10d4e36680050d921b3c41f88471022210440b87d910021b6436086370b6a468c4a083d911da075416690171c760acc07a88350702246c14a937f123a137c83e8fa70646371c1a98dc0923b1b046df832d01c64eea48dc6b321f624161918dca92030c046b34893877e1b3400286c90d9e210440b8801107e1b6418088931c1e043410c83390b6a468c4a083d922ea01042a282cd24560acc3cc84df06f623ee0718c1491271b34364889318d206846ba90171835224e3678841102e1b64366863711da17f480b8fa70bef0c8c60943bf8d9a0c041df8d670a390efe36683010d92001444986d9077e23ec707810d027e1f142fb413f877e1b2436788471022210440086c10b6a468c36889051982243465a8c9b0f324dfca148cbd097e04fc9bd48fb8d9a0c041df86c911261b3c423881111f6393c715937f1c963874720809b0ca61c9c25f83531c6d23ee3668301077e1b2436788471022210440b88ed1c7603d4711937f1c2e23de36788410fb241f470f83531c31224e3678841102e1b346178c2d1ace405c6148c27181e152c4768831845e2f823c8c5451191001600286cd06021924510469987720bda2fdd117051207dc12d81c322410ce6191832717bd029e537871914d501462af88c8800b1b34180800500a2029c9478b7916ca1c6459b40a780a2001405390890aae2e6a053c00500a22de4366830111a635d49478b6480a3001402880a70432027c8c88dc50e32337210cc6c90d9e212c3d988410f2a043441888f711f6329c60d8fc71bd1029e03c80050d921b343678051253a027c42087950fb221243fc884b0f6619341668e3b22a60b0407a8dd3156637a4231907d221a05640b18ddf0ac63d6204fc6cd202d01462fd80058d921b6436683010c6e001404f8791249e471c19c8841073e205c9478b5922ea224c480891b0c96014425780a7082a27d432b8699230a401c516809d04321be248dcb151233074c5974901920e3da2449c50d0db218dc3c88005013e1b3418086c906724a3c5ac91751126241c9eb890104da07a41664907a49e212c3d9883f0f161b241968d750bf20d840fb92b29203304c0e98c9e8f23027c00286c90d9e210440084d7234508664ac821889af2cac0e98b10813f001436683011c760b4494782c108c601243a9809f0ab64222002c6370d921b643668301120e493c41f82cd202e1af415986bb0586240448d9191113e1e4448c86c9238e0e7c46886370db222ec002917509ae4adc3cc491b8d9a1b2448382cd202e24048e382b306020e7c4688761121f1b248e3924f10821b0436c85b5106a0e0441f8637121e246626f859b22e9243e9278841102e0f6436491c7067201042da86370db222ec8ba80e30bfa074c65049078d921b3c48088411002468c3b08905984e074c65949018d9a0b3471d90170582118c0b1908889eb13d42b34895968e47dc441488f9916) (q (ReplayFast.packedGroup 6 0x355c14a930f20fa1a0c2458d590676357a02ec6cd0602240402e40e38d9a0c043268983253a017431b87611ab9017636a88490ff221043ec86d901c621d46b58d7d21f6443419185631a5201748b889891aed038e36a8841102e200436c85b512820e7c94780ef0f4243ec1918d20818b1b5442088171002301431b85b512820e7c0778bfc80e700143668301127201cc69d8f7b0f320edc69a40738b6a18dc36a88411002205c4a0839f0e95001603980050d921b3c423870b0d9a0c040bb8635038a031411c8305251e038a11cc2b1285e1b24367884b0f664acc38f8b0a838b05dc0398005018a1b3418082b116220cf4595417780e6001406286c90d9e21043ca86cd06024a3c405413f8b8a2552087c3d70a15031603980c50d9a0c0409f86cd021d04fe71d88cd1ef5043e7d88e3b1ef61d6c16840a785a2013417b83b90ea501ce06286c90d9e211c3858073021e18d409f8177014e0a5498786870cae1e7c36486cf10961ecc08688bf27a20d841b4832d0b222ac2053c6c90d9e212c3d988470e1621dc053887314d60434193871f052248f4922858d06c2035432e865b066a3f720bbc6350d921b3c42388110d9a0c04328817726fe4c3c4c18239038a297c2498ac9111a3dec1db87988473122c81d87e915b1071657a8493159905de32886350d921b3c423870b0db2260c53c81770d160d7c39580c914ed05de245849314ea40ec539413f821e01cc00286cd060229c409f82b1067a2a2209fc0c50ca2260c0398889110a29c40878635018a1b2436788490ff2211c38586cd06022b0409f868b0d0a0a2c14b865b02ee032455f41778a9647c494f8177259904fe2458493157a40ec55d410f80e6031400286c90d9e21043ca86cd06022b140878a9922ee405c55b410f958a1b24367884b0f6621043ca8651251e454c55b40738d921b3c423870b027e01cc0878635060a0714039810f027e031436486cf108e1c2c11c863511e908e614880ff17c9043e039813f021e001436486cf10961ecc42087950d9a0c0411c830306a6206467889310f320fcc40e8cfd0d5e1b4a1a9c2b123ca0a344988d130f32090c01481f086071b345f99177202e308211cc073027e043c06280050d921b3c42587b310821f643ca86cd060219447d88e3b1ef61e64947915301ea0e7c1db8dd909d2227c4124073827e043c00286c90d9e211c385881110821b3418081c50d6a08e4181937f0a260d4c039828f11e901ce36c86cd06021b044848cb5121624346588799091e0194013801506f60fcc039881d1f9e32dc29e83e5097e1b4c15987c101f203dc41a85c30dfd0d4e1588cbd067b0a3c8f24303821e04fc0e286c90d9e001411c88470e162044366830111ca30a45f08799004e00542898073060614f41f982bf103a303c61583250a924f42181cc2518623f4c2dd86592592497211cc6cd060230d44cd8799002a144c709807322dd071609f8363018904fe08780c5000a1b341808239027e0ac4181942f021e08e4062813f021a0c0c36486cd06020ce49e885450bfa48ac3cc83b70a3a172436681c507ce1d9c924841506810c0e002883d067908e608780c5000a1b2436788470e162104366813f047214740e2d345105e071416642ed864a1caa09fc6cd06023ec47bd879907661472096c56714920cc2087c0c50d9a0c04064c8d11f1a0ee43cc40c5800a043c06480c50d921b3c423870b16f22f3431a83051639031609686c90d9e18dc064810f000a212c3d986cd060204fc94780c506064f441768295261e0da41b0848b03360cb44ac93d885db151494786c9162a0bb4071cb0f0e322c2a062d28f0c6e1b649259175018a038a09fc12d0d921b3c4208801234618dc064810f0d9a0c0409f830327a215145b884d705db1b341768e3a86074a3c3668b59114a38ec2ab82ed88c21d4a09fc12d0d921b3c4208801021e001471888d9027d04a614a928a819304b409480c9021e1b2436788470e160bb431a835306060e849e8830518b2306c2a4871918c647dc5f643a1a4e2185a1a9c2ed025a04a4064810f0d921b3c420879506060d4c9e88dc50e4611cc097904886a704a406483231b890c0e366830122e203d406482ed0c6a04b4094810f0d921b3c423870b10821f641818305852a23d2181cc5920fa016c63142ed825a04a408780050d921b3c42087d90d9a3bdc76682ed24b61d8a176c30122e203d483e83031e25086632e865b1fb904b6286810e82531b2436788410d9a0c0416882b3202e359c0648005102e04a4096821911da0ac4a1742198192001409486370d921b3c36683011ace405c16882b3025a0a5442587b3107e1b6410c917506c2137c1968dbe84331b2436683011ace405c08788ab027f144c004412d8c6e1b243678841102e1b640718fa70eb223b448240e38d921b3c420880112821b0436c85b5106a0e048d18041102e0f6441f84df01c63762094c6c90d9e210440089410d821b642da91a30d9a0c0416882b3106a0e0480b8d670082205c1ec8637107e04a409688ed067245d426f88fa825b1b2409685f727a104b636486cf108220044a086c10db216d441a83812346010440b83d9107e304c26f80e2825318dc367883f0db2317461084df2001032608780050d921b3c42388110192393c617863526fe392c36486cf108e) (ReplayFast.packedGroup 6 0x85c184409d8caa027422c43b5a4163f4c1ff91fe803713cc1da801a882b02d425c43e7a6320b5a1f2c6bb07390f1e35d85cf0ba2161416943bf851e0ef60e9827687730e9c89988d88767083467943ad8a922ef21d5d32b0d150e862dd865911b90dee36189f883170dec0c5438584f619f21bdc51717b10da637892c283172df40c58bd886c701345f180270215062e0c58bd686a34a4c25c418b8a222eb45c7851503162f0c1a88bca8317145417f818b0d8a0a2c1af83630c7a2cea1b1c8c517862c8459d8b6909261b74952435f9ef6233416b43538d8a1f5440283a70bbe1ac447c43518e76244c4b8434186821964236406b8aee01aa19ec8251d5d0cee75b85471d810cd6651854919410cce58c8549162d0c162b78ba88607159c198827527e1070695d81c08597322c2a58c8e852f23a45a1428b975a152c5e1425d9d5a152c7614239810214b210cc7d90709085625f8174838b12fc4264177a0fa022c07a839f124d05d636086cf108216d436c883505664d7a02ec05d06461792094c32d228617e2071cf410185035635d82c3058217c41db83c70055031643489030a923c1a053d39306261bd204fc4cf1ede0f2416540738a922dd202ec7a7197101467d8929105aa1aec16082b724ad006e0f482d2800b001400d8c091a7e2a9c36a884b0f66014464a9349034206ac6c04051800a006c5a98005003649c46b0401b800a1b3418086c90d9e212c3d9801b158629fc0288a97219a0cb49478ab480a3001400d8ac30d9a0c0453286c90d9e212c3d9928f156a0c8c19688a906c2081c144825d15b5006e00d86c90d9e212c3d9800500a2027c590805d00e614ac5cf4073800a4fac6ba8b6880bb229c5b4832d06c20a545eb4051803600145be401b8d921b3c42587b3000a0144039801b013e22cc05380c500ba035419680ff1b91031636486cf10961ecc0629349219a06841968dec818b32ac4278d02814f22cc36486cf10961ecc60f80c5065a01744ae8c6c803701cc02886c90d9e212c3d980050d9a0c046b380a700360d4494780c5229e0356866938106c103165f88c7d183e0a44972401b8d9a0c0400286c90d9e212c3d9805100e61d8400d8c731a16433419680e28037006c6278ce11b920cb486640a791660c9c00d8d0a80e7014436486cf10961ecc4208795000a1b3418080730ca23ec47bd8799251e454c1db8dc880e7001402886c90d9a0c0406280a701aa04a4329817500e605dc0e282950c7640c40d08214838b001406286cd0602014405380d50252194c0ba92590136194c79383ad216a12fc78c417798e618ec63e40738136194c364807302ee071410ad2591e3d0716364809b0ca601cc92c86c90d9e212c3d98841100228a47938a25052a4c3c81883611fbe122c235833310c21cc41cf8821218219920bbc65324b231b20bac6c918b63c0414a90310342496477641298d921b3c42587b3189e3b5c14a8361065a4a3c6e440d58d9a2402053c00500a21b2436786cd06020c8c6b380d5014e038e9478df2814f1b34180800501c6026c32983230dd21b9c42487f91082215c47f839f0012500c05340e3a51e22ba06ac0050d9a0c0494788b0818b001402886cd060201e406287611d8606844ae8d75065637242ce917102b64222062c079253a014419180050d921b3c42487f910821b3418080a7a51e0852028c00500a232fc40382b10d9a0c040028c33067a395a02ec6491305014600289990d9a0c04028805d014e3dec3cc83b71c41029e72b86c91c9a18ec6b38e2f1c42194c04d807313063912039c72b0d5a0eb202ec6c9000a1b34180805d1c9a03243b88e2e80bb1ba4373800500a2395c36486cf108e1c2c42086cd0602359c71788571c420e7c27a4051900e0016002805d14a6001402e8a9d14da1b5442587b300a22a14866934902ea18e436c832721f6211c385888110fa01cc554930f247a03542c8821880e7001402e8a6d153a0144366830101890146002805d153a29b40288aa914a60a543418aa500e64e8c5514051800a0174529800500ba01cc5518051153d01ce36a8841102e200431b85b512820e7c0778a9e80bb01cc36a884b0f6600140538b0d00ba4d24866914f119d0176002805d014e2c9a039c073014f017400286cd0602038c05380c5056204a414691e4825350bc64b40c5818a18e43c180511911031636c80c50db2359c0948327091a43ec43a91911ab904a63b08c88814f1b645ee83270c7243ec05385451192237c36a88411002359c6028bff128223642a58549073e2ff45fd8c0318021e6432584b12081038e02e80050d9a0c045fc8c8501c63504158833c81c72fe464286390db2123469d80c58c92261c3c4879121f5029e36a884b0f66211c3858c0b0f8e2f7202ec6cd060201740628e3b1ef63ec405340c5818a017400286cd060204a430f8b0d02ee038a094c6cd0602001402e80c502ee1b64094889521f618dc5a74177a51e23a2094c64d018a1b5442587b300ba001436683011eca06e4467928f11d20da42fd8b0c81c71b5442587b3108e1c2c0948b54818b0174039c00516850176366830100ba19440648fb11ef61e641d989830a39017603980050d9a0c0406280e30c3e01746b381771306194c6ae41778daa210440b87d910021b342da8941073e38ec07780f51ac6))) (q (ReplayFast.packedGroup 6 0x5b40b38095079e0e2c17d80ab0066041c16a8fe70b0607c447183de81af035c0278033011a0f2c32a881e81af00cc04683cb01ae191c40f40d78c2a0bec07e8009009e00cc04685e507962f0428680dd020e109499280ab211e05b402c836d07be10ac0e1826304762f940fe853900ca3f247d68fc11ece035c1ae40fd8066023492683ca81bb041c25d8a8d03b642245189325086e054c09a84b2811b00cc17f92410a3a02340d78692811b00cc17f92410a3a4ccc0d7842520f6013c04680dd0caa03f40a885bf087a4fbc22282d50d7611ec92440fd85fe00cc920851d20f6013c999808d01ba195497e81af05f60d6c197802921fa01c44a68255037a4fbc14184d103e5037697e8559035e191c29980dd2302059a06ec101020a146a046c2ff0066490428e8033035e42da027c42507b900ce019804f011a0dac21282ff22f2027e9ba851d0e060b52046c04f05fe023407f81ee811b013c17f808d24b6194c898408d80660dac357804f00660dac17f809f244e023204fc4af02fd02368bc84b8809f0234052804f00660dac21282ff013d02962798956811b013c019836b084a0bfc1e285ef0b9617242c281ba809f00cc02783cb0a1a13bc13686ef05f60dc495184e909e60dac4288009014a095c129864714b6045c05585010a0603f47ad8433011a41fc09381ac814b013c1e584f310a24a8c019918d014a0bec1b884e906d6296c0b08116811b3dd47fa8f671f263fbc06e808c822f045c0d38fad030609047e0404f80660dac357803306d6013c15291790975013e019842505fe00e405191870d22169c151851d087213c402782d484db461c25d41f98af215d40fc409f813e06ee8bc851c835b45441fe9146834f4134a2241839fb23e2c7ba8f671f420b6c0d3417fa3b214720bdc79f08fe15fa08bcffd0f96402a063c53d0055023e25d846c80ab17344aa40338066015407f805500660bec38b808f0a1a0b5442883c509121aec26780a50e8208c4274826c811f0154019850d12ae17cc97b85ef0dda1ae42e4874106ee4d6c04784ff220616ba047c5770a1501ee1b4850a80ab00cc17d80550e36496492d850d091201ec428800904621d042ab84e903b22c2c11d845508a21a142d7407b8066143402a925b05f60b3c063807b0b4a06b48f685ad25ea116404781d90d060a142cb85ff0c15023e0048b0b011e117408b83ff22fa091c8f54117a31e091c8fa408f9f5a3f241238f6680f70b3c019850d0912015492d92590e36155c21282fb06ee13a40ec8b0b00f608c411d8451094101ee38d8343068a0bbc0bf40558066163417d835b0a1a12241e5835105aa214435e82c30012023c1b685a5269616b42d48a2b214605eca089277022e070c4eb818304c6112c0fe83ff1f923e4c7f78f8b1fee035c02a807a822f0f2c0ec844b1fc245f486891ad20ee484c0dd8123022d023e1e5837709d24cb40ec844b1fc245f4868808f22810d46019850d09120bec3a0832f87960ddc274935b03b2112c7f090d12282049453a426d83b2187a0dec1d9037905fe19791dd045a15b4073817e837b112c0c1cfe122fa47ac0de91d680670bfc019818303df4c4c28e418383060b5417f8033084a1c0c28e41cd88ae278c24a418383060bfc9ba418385fe1474019818306da47641a886ae830700cc2ad810911c2132c167842506ee407c20b927f03de00241a381cd0b0a09b40c141cd8c8a4b440ec81cd09ee170e1cb849489ef114430f41838996042447082cf084a105c0f781d90c8a161432d84510cc21252019c42505fe0bec32e82d510a21af416182c10a3a027c004803306da1054949934b1f46177c1ef84f7030643d411590f50b8513de27b86ed0d390f7e0ec86b51fea48848fa908721ca494c8e0403385fe1974212851d013e00ca0fecff5231e07f48fa409f87be027a019c65d05aa0bec16085df03b200ca01ac4ff12cd00ce32e82d505fe147401a84ef10a200241bb82c3265a0b041ad863509761ad47fa918f22a2439401989ea8c6b42240528634806b197416a82fb0582177c0ec82ff0a3a197416a86bd09ee0ddc161932d06b6002435884bb0d6a3fd4914915121ca00d44f546b59892124c62846b18dda3c2232ec42505fe19741b69293096614749ba88e10b3a1abe00486f70d0b13fc24a468383e2071c2ff846c8cbb502c17f851d0212238427884cb26ea0ddc1678425082e07bc2ce865d0976002424a8665872e17fa32ec51d09960ddc51890f503b22f9411d92d120c22ba232dc32f0c6b1ca430fc23b161504c60cb81308bf73e3400d88d08bef17bc1e285cb0b92000a2f2c55d0abe0f2a2e1c1d90b85177e274841503d916563e58f8a85471bb42ca869505462a34422432f857e47743bd940c82730cbc09c45c384762f922cec3c50212116a16dcf8b05b63ee229cc53915a916469d493af06e515be10b800686270dcc1bc923f0626096229cc49315b914b61da800889eb12ec24a40878c5618b4043814889d31dcc7f6837687a3013436f40c7859e013406383d0887310e494244df804e005408544cfa4ae194426786ee853b03d4167829c89af232c3db44cfa5c64c8a20ac0bd03650ede32783b71e990ae625d84150571125e10b82bf0001123e83d82ef0ca911b624a800888c3013416b445da08a0ffc81b442585f6) (q (ReplayFast.packedGroup 6 0x1bca09bce1f1c32037e2d9837280b7037c06b83b31b8a1b7487d8b9b00b61c8a06fc3b3000a1914937819516ca0c1436e90fb065e2f3203fc0d7076601fc06f86dd1b961b746cd86a30d9e1b7443d8c9e81bf1de4967407f876a037c69086c91b961b3c423884b0e161ecc6cd8dbf0a92327c03f8dc081bf037c02d8f7e81bf001430a80df00b60cf206fc6d51082211c41f884b0e161e2c3d980df1aae1b24196874919ad037e3ca854901be1cdc644807f8ae2491403f871e81bf1b246ba82b511520cb423985f921be1d240b880df026e4d1c0df43b596e22e845a38b5d0d920cb43a48b2e83bb2cc42a48b32832b15c40ca81dd0ded0ece002871b04a90eb62a58de8875737bc2a58dd8873b36842a58d9c813f1de436d807d19cd00e601c809e86f30de431e863f1c9d0de6660863b19750dce36084bf22d50dc65c0836d83422f1a1b4d13f1db10d7683e8ebc86a34774a0680bd045a4f9a1a2c3230ff61bac3d5879b22a50d0e2c98efc866f466c19d432f8c7a2cda18dc32726810c4e9dd8b6c861740743fd873f1e090bbe54581231eb90b6e2ff849485470a449f9408d811a346c31d8d0e834f069c2ca8f7484db0a8c13641838c7e18ec68240338066060c59e4039807218ec54a42a987921a62050c5ad01410a8e19283271b550a1678285491e39078e18e831b02b6078a136ccaf0646330a131cf030766376a120c6bd07c907e60fc82411e6504562e981150269095e12f81630ddd09562cd84c8848318ec76d41fd83fa090477c4253875a2ec2039c07316e509464ef891684830e9c76741fd874e3ac209ec4ff027907e631d8ece83df16cc0f4c6c3219d02ae055932f0639076e8d190571e6d045e367811710821b8c36d86dd1b1a377a0dec6750d0106ee36d86dd1bcd062682b8f22830718f431d8b3683031b6c36e8dde82ff1b6c36e8de482a33cec9bc8f32822f1b3c7d388411002045a09ac427233d045e42f90570f5103ce6f983251a15037682b8b0081af035c31e863b19b9035e766863f19c5027e01c8a98811b18f431f8f3280e3031443682a90fe900e631e863f15fd00ce31e863f179900be98c82d4802301dc008401b84b2098432393f08023006c017850d00221e74986855911de260c04681310072496c3cc915f066e0fc40198070807323bc986808d1f661e72017c011005e1b5c28e402f803600446b3401b9eee006c01c802f07b900e601c801a806712d423f879e8037006c00882d705a2027c92d803306f248fc1308647062500ce00d809f24b60044286835f00220f2c0199278813f004416882c10d7a0b5c947809f06e60de42c8872925ea45cc30f409f9f6645e400dc09f00350276249863b0755013e32290d30291006e7bb801a805f085c85e80068037147401780110ab6409c00d80dd01ae278c2ad80dd05ae0b449898109009e07a41f884b908ae194c322809c81af0fcc06b40dd842e037400340d7878e07a44aa401b802200bc2ad902701ae132c008928f05ae0b4498988e1007a002408486bb058200ac00d8495073a107c25c40dd8ca6434a06bcfe705a100be7bb802f013f004436b408f814a1252038c3cb08d900be017851c80670b448b982c10ee500be00882d7006600bc008810300e2006486182d10eb61672038c033013e004425d8071057e0b0401e80090b0a023c1c583b4813f004416b802f00224ea416882c1012a45cc4758584805f147400882d7002200bc03882c1020600cc25d80110b0a023c1c5859d0a59023e08184f30b3a023a04ac3f31fcd01c600882d0805f02c401740339eee00ca027c4611fa100ce0198039854a15bc1ee403380220dcc1bc81890365004601984250022157c8138039035e143492c80ff24b6002402780710f2613fc04a8494809f004401c80ff24b200cc28681af009e025622a8181059e505a038d227035e27f495e82ab00e203cc89c80bd0616054a027c011006600e407f9259009e05442288094809f1094019801100724964999855f204e04c407f925b0e36040402780958f2613fc236404f835e168c247845108763c2c1a18153227100e6008842505fe027c04a401180661094027837106d600441ee80d705924a6c96a80dd0ab2260c8af8643007248643c9841109f215e42b680fd20d9037601980dd0021035e2128033009e00441ee837105f623c401c80950f2615644c184f90af2190c06b80fd8202041416783c30d7d00460278371006600442f283cb0dde041c2544011809e0dac1b88033084a02542ac8983011a03f40a8816704ae09447d5803905561e4c05e841100224fd207ec4250066013c04a808d06e2260c1b58101020a0b3c7d580fd04a6104400481170d0a1e4a08bc559096a11e497e8135129903f64c180390caa1e4c0a493b8811b15648c381f90f25013e01982fb009e023407e81af0ab24ccc4c188c9026217a4321811701af035c0b341178a1a0b3c9a683cc81fb013c01980dd85fe0b2428e408d809e00cc17d808d012a06bc2ac93331306059c23e864301af214416a889f1fc50256019924105fe1472046c033009e1094080810508b5013e019842505f602342f283cb1782143406e804f01fa035c08b836d269600241e5850d020e0b541ef82e50b1e3f9c04a8fd0822f035c0278009006602342f283cb1782143406e81072546) (ReplayFast.packedGroup 6 0x6ec8f1828300da11f218dc1dd17450a0e31e8b3e83bb07745918b7f16aa1b24367883f10961e2c3d98283219a0cb45b541dd80262d640ee832f060a1e1c5cc831b0dba366c15883010a9d0cbe0ee801305622d641da832f21f6475419dc301285d0cbe0ee863d164e2d64927884b0f662cac14a8361065a2ca218dc53d21f50aee19d8b4727ae17ac5b842a98f6e210c8ba92bf180d0776009816f86020aea036c5c700da0aa4a15405b8db60cba009c01317b614341d98bb10d8a06ec129879f0cae016c59f831b1701016e25a842680270ecc2868b590b4a1b74009805b091607741e4816f096a035c7d341dd8b4a1b74360879f0cae0ecc2868b590b4e0774891405b8aee219428684a10aae016a009d1790656004c0b78b23096a1b3c41f884b0f161ecc14190cd1c45004e2d286dd0d821e7c32b83b30a1a2d642d3801303ba20b43db828f052a210c9278c848027169c2d286dd0d8215dc432879f0cae0ecc2868b590666004c2ab91270b5d004e5ac85a70d82169436e850d07660ccc3db88430c86171c8bc8577269e064c432879f00260c0494186df1ed64afc53e45a78f3e45ec158863d1616144c1808077188516968bc832b0b4a37ec6568c211b524afc99f90cc8b4b14341d993d90f3e195c5ac85a50b4e1b6c2498de1182e04ac69245a78d821edc42185a7249e320c68e828d1059169e3608bdf0636303a2d2c63d1651168e32682a104fe096a28dc6c90a35018e36086c90d9e2e7c031884087830f0440441dd8666220c0ee83c90d9210522cecb59076a43ea2cdc45520562e022cac5b503a607a22c9c22f164d163e2c78d208b23493c8ce937e8b1f1b3c42388111b8e4dfc6e544af8ff620cc3d5880d263e454c296415186020d7a094c6c3086a1fec3db878d0f562034401852d0252054217ac2f51bed0e869d381f085eb3cc47998f2d1b1612bc1d040618b6a0bd4030458d81ea47122c1c63b1ac515e60dc92b321d915be3bc8dca880b0d2c1a684a7080913b664c8d150d9615ba26bc6c120062e943678841108e210c3ec881109da3e9c26b87f10f52231483e857889db483483e84ec8af316ec1a0407d8dba1b6403e8dd68aeb156c72c43778c86498c0f84283998232b4689938f192d07ce39c81f305060dda092d11f215204947d6457183e607622b7cc991a2a32bca14880d26fd15b676a855b851e196434388291056205c407903526fe34c22a7c2951e9d14f637e863d1912327c2f58cb289ef13dc628453b87861ee229ccb8109b72cfc14684da891f00143e48c7f186e2fd49ee8639091d14b60028d431caa396c9bf8e5889b72db45ab84db17b1123e63f8c5f181a308c10686c5091d146e19e8fa688832ec45b68b570d8a4ef220ac28f1fbd0dde20a8376817f02f405f834d0881109e2138ce4866f2e8c19b8b9a89ef18f45f244578ffe3172210d01d08423c0a087c79f0aee043a21dc74f0376115c72843b3a2f241240c7885c826345e44c1851302610a8e21d8b80850b076c14285491af6379c1518e3e8307060c1d944efa7d6196413e44e98aae0dba21ac96f0c6e3d8a0bdc17b0a2615fc004840d07c64c6424a40dd84da02343db880309d209b404680dc854733fc45c8f1a83b7376c6b98e3319e63c1413182a282a3076c0a840758c9601d49448839086912be2578e5089d3394472a90571cb50476061816b06ae0472267c475011a2d640dd825317b62f3c5ea90810f6d132632786bb1f1e0bda25ac71b087907f63cf91790aee4f14338868d1f76106206ec7d5100a03740c8419f83fa067a215c6690856501a257cdf7065a362a254ce511e6237dc6c588bd1a1d124e36d86dd1b3d090612082f6891f10ec88a8832810f021c388862e88ff0e4c33644579e2a37dc77c84bf08ad11f623e86c3179d11f621d8a690ff60db49004351804a0d4223dc6b90f3e45e42bb86270232142c28983968313132c287943881bb03740d08f2503123caa0c8c26d07220644a2740dd96120374581413d8b02134ca0986f70a16063c09e44798a02504a22ec71711e2043222dc5a510c90d761ae8e2488b34224326816304c10d764bb921f08ea373419187b70fb60d7475844578646407222ac6dd0db23802228d26725a21bd2222d32d281d10fe55c8b0915362aac56388b9160d10f62bf91790aee02fc9a7443b86462db2216d02b167d08ae895843f0df5064637583910f661c7c657832d1931004e00a80130cee19d4115842d0c5d053e0a7818f03221bda213c63d1db50ebe16a84450d76109c1d7936088730afc42887d102b2464a09bce1d026e385a21bc8d50092464a219c6e70ef22e6a215d0670de5109650e90511f2e048c84a441f8a722b22154c2a912a9104682f905c87ff400c8d5915907fb095487d43f19fca1bca1f2c1a116690f7e1ef8617030243ea1efc3df0d4a1a8c363860303d10f7e36790ad108220043ac861720ae180a039c0730da90f3e36e8dca80ff1b54360807396b201fc03981dd10f60f265d78549177501fe42187b70db61b740bf8d9f10f6328a02dc07f00b50f1e339939f02e61bd21dac6dd0db62d821d9cf210c7a340219ec6db0dba3702197cfa722ea1b1c695417989960b3c081810902f10c162a7850f0a7502de3349317016d06fe36d86ad09ca373a0cac6dd0fc505c633480b7816e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c05880b3218a28449e481b5250600141808359133e26044b086311145062e094801323b201ee009801d000a2e8a031d0850619007e21585a3280d004e009801100c60fbc02d850f0316003c00f80b1218a0c2408581b305a60dd435e86bb00f5062e009806302ff053c268816b0711053e1a59372812732ac6518ca7042a3282031c01300b607cc031831b029e0044287809317b605fc36086d5108220fc3c58b6b047a2f4c5918baf16aa2f145dd8bcd0d8e0a9c10c872a8127004c01e805b03e6018c18d814f0022143c0c583b505ea0c1c36e850f174a1b5410888410fb209fc36a883f0f161b742878ba50d920ad419d83b30daa20fc3c582b50d92015c42087d90dba143c5d283f706da18ec3bc8fd7045e0a9c1d483a5049a2f443d48bb720fa0dcc07a80f70b721774380872101260ebc04c901a8317004c00880630a1e0c6c1ad82972006062a18dc787050d084636a8841108e0c6c5a78b510422164a18dc6dd0d920ad419d859106362f241ddc5b506e50ed65d2847503762db45ea8bcf0b6618ec5d88bbd164a2d5c25f82b50d9650a4935878d054d09fe5a78b4b16a241f436385b304fd0ece5308a63054e1de21b6cbc9176a231c1afd07d01160dcc01f80f711e50cee58e8b1f01be2c62183cba5255e1b3c95786dd107e2d243c58ba9162e2eac31d82a71f4d0bd65af81f30daa21045b38b65161e2d845a087d90d8e16cc19d829fa0fa09fe2c68372847b004c02d801100c6143c3a8827f174a0a5c801830d047a2f6c36086d510822f5c14f8b3d0c721fc43fd429f86be4efc14f82bb86d611c211ed0030022143c1ad818b8576062c5b68bd50cb216ec5de8b2516ae2ec425f82b50d960794362823c85770044287864f05761b5442088470fb2204417a830702ee0c6e5db859116950c1e0bb8b1885eb2c5c5d5937f16910aee36a88410fb22eb40bb8bb8852f004c0088063077650aa031c063174505be1e982d4822f00441f793b480c70a5c009811709a200441f793b51fce084c217816f00c616043f9416f89120612031c2970026016c0b785610dde2d745a386dd0c662e643648fa7064a2e545cb84bf165e191c0318b9a855312fc6e04117822e2e8a14bc1290025045e08b8b230daa20fc3c58dcb052e160437b832b16aa456c5e942978026016c09481171b961b5441f878b079e2c8c0f98561029e1bbc3198b5517321efc1538bd2822f05bc08b8581279e1bdc32b832b162a0a5c5a3924f107e1e2c8ad8b9c852f34846e2924f108e20448508dc6822f004c0b7812900b61584377814f03e62c54319833d17321efc08b8647168e1b24927883f0f160a5c1538b9c852f163c6e44117852e217c3648919022d0a9e0f2915b060e43e20b7cba30026004413f882f02de2e82149c73522e909fe094848882df004c02d803d025205bc143856104fe1bbc8af863305261ea44628591052f2d041928b268527400c5cc90fa850f134c2c093cf0dee0a1c33e83e3090a2b8213fc01300b600f4094816f0f9209a45cc86c10ac2457c39282a883e331543958c6082df004432185c70dde158426986bf05820b0c15b942a8253143c008405b8a260042009c01300b604a40028bda80b705bc5c081f102de016c009812908aa09fc18081b9226e0db4534427fa2f214341d9832b08ea496c129842c80b705bc02d8b80838b0a3c661405b82de016c00981c503e21fb40a884da83e305bc5d141c582de2c9202dc0130b8a19cc1e38a0f0f46016c309416f80260014094c5cd0ce60f1c306405b80b604a413f82af02de13ec9be416fa4ae110c354412987e619cc51e85cd0a12141426486be80b70fcc33990468027016c5ed805b0546004c0b784b503e20a5c0e28e511b5639546a18c370d8618ec36e85b30d960ad493581290f0e0aec71f84bf1c65071602d801302de12d414b81f10ca60a8c0e28455086a2db459282f50d862f643ea82930cb212bc6c84297a7ba0c148f141f18c4205420e2c16f096a016c3c3871723c62f3c31d8b25052a0aec220416f9746016e360800500b605bc0f887870e2e0aec14b8e531a8236a47278e3d1c621b1c95f85b303890a5e5aa86c90d9e20fc3c58b6b271e2f4a0f8c05b174107762c18d8882df2c8c02dc005002607740b7805b054e1e1c38b849323aa0aec2cf81f1052e206a0f8c0050d92493c5bd8fa7108e136440890a10cae46f40f8830104850a9e5b8805b82de077400286c1052a016c3c38717054e0aec5d2831b21f613648148569052e0c8c25f86c9249e2d9c420883f0b661f64383858d09c90c6e36d86dd1ea6349439c833a8577132c287830114460f9c8b942a7852a1b9c31d87e10d9e212c3d9836116ca0cb45a7405b82de0a540ee800500b62e6438b832f114a43ec351833d054e3f7a02dc16f03ba0014265830514461c5c15d832f06360a5ca25805b1a490c6e18d833b8db61b747a581e51bc10cbe31d846f1d9217ac6ae416f82de077600980050c8e1e7c1d9925b0dde19dc38b8545055e077419d84931a6a0a0c18dc6c9114a3e9a141c63b1c390776a218c2703ba146c5fe41dd86462c3a009c013000a2f6c009800523f62c940ee8e550aea330a0eec013000a136c592401383ba2f6c0ee8b8100260774592831b0f0e2cfc14791e30506110400981dd164a0c6c3c38b3f051e) (ReplayFast.packedGroup 6 0x53c2fa83f70082215c1d483a5026204dc15a805701e207441ec8175039e12f425f84e10986275c75d89d30dfe002c3e087cf07c20cfc32b84770c1a106c207907881e31b3c42087e51dae3ae44f489e715b61b4c25f837301ee16e4078800b253e14bc3e78491083904de6e482151b8104c66278215188d010636486cf108215543608c451b7e272475289cd1d5a16d40e891c7285201040e784c4822f03246ad80c9019a001401f812901be03e436490031b860ad47538eb307763b0a07cc01107ee060436a88410fb235743648ea91b8a277475a89d915ae3b2c15a80e18da6022c1b980f901ee170206fc11700090336002803d07ba024c00280c9007e033419e80df1aba355c3de86d510821f646af8d590b660a7a06fc6c9067a46ac01e801107ee1b3c4208847107e212440087d90fca20443c587f901be038415a8057053209347608eab15b23adc1b9907d011612fc2da85b90b6e03e407b8ed10e0206f43e6811581e24a7c1bf852e81e3158c1c440e180220fdc1ad8dcb0ade370c6e38dbf03ca1cf485088c1074a126c194847705c5037e41f878b10821f64364833d1b8a0ad402b8ea91d92277475a835f15ad033619e8c1317fa0ad43648c4b188a313406f8c46812704a40024051866a024a01fc0050022004c01f93a30b8a0b24003809b04ce0f048f990030d7e0e543cc805b2356014436a88410fb2033407086c90e9a2272070d1ab23e6458c67140cd81c23762028c005002200fc2e280132746001c1e086bf072a016c97986570f32099c04d91f30592014406680f1113a0c9464440f1a3561b24927841510821f6466b80e1853a0b52066cd210d92105464f4051a356400c60980cd0d92218c44e403f800a0044009803d007e4a44233403f807e03240098005007a04a48d58051013647cc07080f11a26363c192829281e31b1c07883250e9a345c6788f3f19f903c68f9900323563e9a070c03d013601446e5409b802219243dd830e80a3400c8d5867f23e6014403d809b0cfe47cc8d580e11912164467040e18d8e409203dc115028e2f745f38be91e7e2fc2028cc131b8e34842c88dc8807f03240098005007a04a41bb801901c200441fb82dd01e2014401f91ab00f6322466c924f10821f64321817680f71b7403d40e18026001400883f7019200f4094837700320b740788051007e4abc8d5902519ad00fe8d58131026e358c76982b50d9204c40f292bf108220fc3c582e100ae1f6436491ab0d823aec4f680e1097e41f40459429007e23ca09bc6c10c7a1bf43638c891222245466c82b503ca493c25f8841107e18043ec94290f16138c170803f01c223ca098ceaf0c7a335a028cdc7235636fc15492bf10821f64271839f285500662e3801100324a44028942b059e198c15b411597de1d7c60340f198261b7416e84f7235643ec1928be481bb195ca0240cda2c62f92064c05b0009026e87d832519bd01ee19290fa8053458c67740278ff61e349c7401d9bfa1cf4657401b80ba1fec36d86dd1bb900566188c2d1852303c5f086c705d9001600983010036001400e8027226a00544b3858b036e075c47e81531fc63fea00ac01b0026001400e8761002a0da41808d67200638946e68c53064611d44bb87fb0f1a35949c78ed4804f004c00e807903fa260a00ac013060200746b3801b000a19244c191350f3200a401380150a76147200ec01b2006004c0028301003a2404064809b08ea01ec89a874f022a10d421f826d0952033406e8e59186e165466140dd83420642066cf291a0e1654638409b8026157c4808301031a03fc32790d301350326009801d1202006c0028301019201ec89a87990b9e0e5435f8fe707d20e2c0cf91fe8193004c00e890100360014180807b226a026e3cc8029105e147203dc0cd00250076009801b000a400c18083a1003a10d47aa809b00f644d4064874f01e2037408ac79909aa0c0a06ec3011eaa0ac49c580dc81e331ec6068c23186e317c6338c7f056a0c8c41140c9860217ea04dc301003a006c0028f55086a01ec8f48e2518a63b6c14a8dcd27760cb46b2407b803610f200ec013060200742af80ff24560edc3cc401d8036004c18080c9000a00640ed86c504da10fc8fd82852006314c06687fb101a14b40c881a11d8d006e009801b0ec2007200dc3010026006c2e68673078e184c51e83f30f31006e00980cd0602026c89a80f1003601ea078d1350602389476d8c53052a479415886470f32174c0d2409b8602004c1d080cd013603c42af86452456006c1588c43272202bca1e40f18026033438b809b12020cf418083a101e2045415982cc822b46ac08a8d350d9204da08ac1951a42090c6e340f1a34a03c476981e503b903c619782828137004c06689010e2e4b84078401b8c8a026c3cc84d50ba604d410e81a5003503c68d59443184e065460940cda2f204c442e407b822a1e62009c01300f6443c1ee801300f64f3c33885810dee4c5c180835901e2064c837813c80f7004c066826f03660f7400980cd04de19ac0c5807b095a1472066c013019a4f2406683dd002503360c58013019a400c00282a304a62ec403d852b16da2f540f98151179e2ef45ab8bd9097e0ad43658637124507ce0028539091d06d6244830c819b004c215940704f203320c5c013031616044b383048367)) (q (ReplayFast.packedGroup 6 0x3e615e90852126436c9c986fb0a020be2011c23b03b2236a010c0210046175a07bc64f0bd903ce9cf848321dd03c66728ed51db2314c712839b1b99038619990fb1649037e45290fa81bb0e3c0b740cd8c460aba064c16105f102fe0ec8b1480b7181476f4031800a3e2471d4005800a0afc02d80310599016e00282bf019202ac05f8105042e016c10f821b000603ac330816b0a15016e06480bf000a0afc947830100b60d1c08681e30de902fe00280bf0b023fcc80b40bf800a032405f90168193214400240bf857e4a6411f940c816f0ac40ec409b8f86396c04bc7c30389024e970810c80e30c9c12482252199016633c83ec80330afc19093e7090d004e24a84130011002e18e85350ded0016002801912f61e1c2c080130ec219b400580110de60fbc2b5403f8aa6050c8b640298cee19d40614019800a004c014803f003101067568bb31d5100fe00980050c8e42d2014c013000a00a40ef8018807b152c66b40298052004c00285530dde14cc32a4029802600142a986ef0c860066684858108fd002e00981c10009001e32190b4800b0014009801924e2001c0bf800b0026001400c92710abe1d743b091fb254e06ec094847500521d3c01e803f00a201642da807b0082346c78e8d971e7201c49d840418b6a06ec0208cff097e13b203dcbf519021fac63d4059a3f63cdc6ca8f1b1a320ad436584bf064a248a028d1fb18be33cc7818041864a165201fd1fb18460104657403da3f631dc7968d0f1e62156c7994029800a004c00c9271000e157c3ae8761002200a405f857b2676030a00cc005001600644f9817e8033004c002800b007e00644788011007a014401e8c5300b219341528ed51aca3b3c76c80610cae101437a405998a6373423a81bb1daa359475e8edb1d623b644b5865903ca0ad441340518022041c2ae8f6f076216aa00cc0df0026001401f8647103e006423a800b0376314c6e68ed51aca3af47588ecf0b660ad436584bf0d6e20d4387880d053100667d893a306ee006201fc00b19ca014401f80c900160162038c6cb056a12fc96b405998a637348f481bb064a482476785951db101460058ce5000a004400580c90026001c094803f013601442e283c10d7e12f490491e9037637341928eb126ae407202bc8170ff61b143508f0304c61872028cc5319ca3b6c904856d1db101067018dfd0ab6380201fc0b70192002c02080df084e00fa020c00b1aca002c672800b1db6002c002812918a601441928eb1051e1b1402882b5001603242e3842700821bb48f481bb0faa20cc385931f01ba1a1a028c00b1b990106064800b0dde18cc32180df007f314c8f481bb1b9a3b3c672832503a607bc76a402991de06bc3c981f50962129409c84c126661be433b82aa80170014009803f0abe1d7480192a70ec249c4707800724de0044020800b0052014404987d70daa43ec42088010fb2015c0388325111e32546468c8b01ea250425f839f26be0b0c02c83ef012e111c120407199064ec4696405780ae0c946498c95191a322c363821480af34ac36380cc80a3302c6018c0110c6151c3bc40298abe06bc28c84ab03561e4c36a81d10ac621043ec87e50052074c5ff81fb180100a664681fb1915002e0208005002600fc2af875d20064a9c3b092711c1e001c00880c900f6053c094807100a200a42da82b50bea1b2470786c107ee1b540e88841108e20fc42481d303aa073c400881728521c2c3c587f90e2a25041ec84bd0702015c26289d719ce33d467e84e109861bfc00584d107de1f043e783e1067e195c23b860d0836103c809907880530ad436487f500523e9c36783251082340c67d8a97125624a43ec87e510ae12fc83e837307520e9407b85b9001613443e7811480a301c43648e0f01c2383c293805081c31fd46eb8ded156a378c6ff8cab0d9e1b4c147841503a6211c32b876d0de608142b181270eed01c636490031c1e1b04367884101c20ad407885b5285201c45f3837317d101c640b9003064a08bc0f8852100e103c63fa822f17e1038660a8c1f182e176c10a407b819201040098005007e4a9c3b0855f0eba49c4094807b01c21b2436086d51082211c41f880110221e2c14c80f101e616d49d88cf9285103ce3fa822f1a2103c6676848d1df5038603d86c9019b383c36a80511082074c40081d11f0e37e203dc6c92006383c36788410f2a205c06682b500f61ba4038886d03e2149418840cd9842305460e8bdf183e176c3f54041800a004c01f855f0eba400c953876124e2383c00880411a52324419280cd23b643ea066c519089a43ea020c005002600fc2af875d20064a9c3b092711c1e001c360801107ee1b240208129018a1b54420883f0fb21e2c06687fb10b603cc07882b5064a015c4928cf701c233aa078cdf5194e105432b85890de503363608c1b17da0c943fd40418abe06bc28c84ab0f261b542b1857b0afa21043ec87e5102e14dc02081fb1e26377c67b8f0f206a3c42020cef31dea31642c88ef6807f00140088013019a053c01f93c9258a19ac1a692f30eaa129c207869b06d60b4a01fc0c9000a033409491ab00220fbc01f86d51082355c6ac84bf1fce4d7a01fc117007e033406f86c90d9e21243fc883f0f16211c3858841102e400c00280c9002604a407c84d10862155400883ef2356) (q (ReplayFast.packedGroup 6 0x35c8d5833d00b209b462980490875016606b83fc80af407462f402b816200aa000c017000a0af416a81051eee06a40008055a36600aa000c00500d6015400281a9002e0af416a81050b563ddc158802b000205ea015c085016602d44ba802a800315643ae81a913060af416a810502020b440a4800102a61e7c2bb81bd0cee015a000cfcb0e5e00041fa870880af028420c4055802e260c00282bd05aa16ac95386490c86144c2bf8af1016a17da027c29d1175012680e87d51dfe3e4467940458b9a079c0794037810a008a00bc017000a481415e804501ce0124048803705d608fc0a691b10b02165a01bc017000a481415e834f006d01269019205069e0af48498037806e0be2022c851002d00de07685810901008615e8745126a0bcc2838604802f001400b8021057a024417380338dea1bdc27c86048043005c0028033009e122401094550e0a4f1413789670cd642242c080450ac2173422f93bf006e118a010c005009e02447bb8e3b0066005c49080550042134c2c080568043013c0028f77022a00cc71d80171242015428e805907de008435c8aed0c2219ec06140218066001400b804f1eee38ec010892100aa2e948018489061a03d423a904f0c1a1b7c25e86570092097c12c86330ca60a2406f88a5061501567bb81150122122415e917909ce06d49ad810f01d60124a24404f8066005c027866b264209bc28e404f806600c40128017000a2484118804f09a61604048805500af1f9c9ad86f6809f013c35c8017004224840188033004a08c40028f7700aa400c23a8b59174a383c3ea88050b3a2f3c5928b3f27622f6202ac0051eee005c15e9179021e0464048404f8062001401986df001e005c010860d0cf219ec49080d91eee013c0dc811c809f383c0028f7700e645e2022d327209d00ce0028f77002e0af44aa80550ba200cc3be88e1033202042318114806700147bb8017057a25542e884cb00aa084c0ab8031021216148d9802ba506008e04080228043005c00282bd027e008409e82d48043001415e8017258e134c09f92ed1eee00c4093811723e601fc5d140178042005c0188025214e3b7c37a4021802e001415e89550996071c02d90a70de9005e01593c5000a1c14a2a80310066005c01282330042193412f8131006f02041324021800a00aca2a8705278a00c400b80330042186400780c2804300c400b803300561924010941d256a147426f8074804300c400b84df0066001401594551eae4f142178021119242742b0402189be13349734017806600ac01884cb0212018c00b864d27f24f4a00bc0051eee14340dc803300564f1418282bd12aa00c4a2a8705002e02448ec915900424fb4064935b009e011456f837118a600dc092404f962a2e6c48c8336809b44b489281f7223d01168ac8b591131005e0028f7716b214340dc8033060a400c018810902060af44aa802b26260f0c12880168067001401593c50e0a515450880c2805700cc018802b008a009402b861900920134329838c809b001415e8031008a009401584df00ae175c8d88619009201340198f7709fa0be486d813104be013c376836e80af00cc3288045005600147bb8031057a01b428e85f3283a01342918651004a015c38990db04ea4fea02bd40b0d5101160158005006600c4310850d09960af44aa8f7709e213cc28780f92632002409c8653277e4eb40e6402b800a00c415e802b236216049e786f70c4a0d5c7ab9368805700c406c80051eee00cc08a809102f2049c02281b9004a191c15e820f0a3a015c047825f013200ac1aa811a811f015c01980051eee0454048803102f2049c022851d01b206e40128647057a083c10e802b055e0982015c099005604740b583eb1fb5015e01980051eee0454048803102f2049c02282bd1136013ca0593fc809f22945d2833d0a3a11d41448765019a104c28182f90656013c0fc8136809f2e9487d90f708662dfa022c179004a001415e820f24b611ec44d92f90a26053c0044033800a3ddc5ac8031057a00cc0278e0f00ae137c01286190bae01148d880b72006038202bc033000a3ddc1588b5900620b6418284cb0a1a143c06c80f903724c6405b92b3164a15e47d09129224a44b488f8b11019e21541358237034625745f5404f80660a1c0188033009e00147bb806d0a3a0fdc5ac80f5174a400c04791fb164a2f6c5ec8bd5012e196434380571051023e5d2859d0cbe135a036c51309d20dbc4ab86ed0be5013e00282bd12aa143408181090a1e4c4c1e18a412632269c15c808e806700147bb82b100620af4107806d009e042c28e8033236216041ed8147017e10247ed4033800a3ddc5d2814b006616745e78b2503a62cfa085c025056245e42bb8513037a1ca498c829b016e3f6c08580490c3d013e15e820f12aa1434081810909e2143c2ea928d009e4c64004829b096e023a036c06d024d032600282bd0191046e17c850102361bec01586770285053e323847b20f60b6a0a5c033099e2e941ef41478b0203249e78357142a052c9b44143855e4f8a09cc4bb0b85005e4f9801721f501ce1958072822f193c09c407388ea01cc129811681e7173407986be827b194409cc5c507a217c209bc3131c4904c612d82590ca204a60248618824f171c1e8942a822f2f6c2cd8b3e822b021404080b32891) (ReplayFast.packedGroup 6 0x1e5a000c005057a005c000801d002a085c90292030282006ca04821f018d006e1a7819d0219005600e8005002e00542af801b1eee48aa00dc017002a1d840028319025a00c200ac015221e005400b80490202041c01c40158036001400a8705278a51540714015803600740008005002e005401f82fb06920084178403f810a48ac3768238802b000400b8049081e001400d93a3057a084c00181eb0c1a195c3cc86630aaa400c8788207020a040420b84bd01ea007401f91ab0632010421d8015084101068d586d510821f6440b829d0081012600283191c7500fe083855d05921df40c4811e8037001400b82bd003600fc2d58039802e154c00e8001000a0af444584d3236234242c08105142a1bec3f382e90f61006e018801d000a0af400b85ab01063ddc058801b01ea44d40008085008a09448d58255114100c60028001057a084c00b8031081e000c0f589210c1a499c878402387ae004a00ec0050d12005c00e80790002508400284e703523ddc08a80c2803b001400b89830002007401c864508a23ddc513942109ce06a415e82d105aa45e43b280c305ce008a01cc983007209bc32a40398ce61e7a00ec017000a0af416a80f51306190c32884510002171487882d11eee03fc99c80e9258e12f416486330ab2222c2a19003139e015c136901d1419006e0408a90802b37341918e248003001400b82bd05aa0004902920302b605540ac8689002a04348448005057a005c16a8001240a05540ad815924061a2400a8227069e11c200ac2170452083c2de4001802e001415e82d5000200543828f412112056c0af93c50239005600080051eee005c096804f002e00542a9801d0072000400282bd05aa16ac7bb889b0092431c0ac801b0eca033428e8d090726104a00dc25903960c3200ac01d0072000400b8005057a0b5407a85ab1eee04b42aa801b0b62013c1ae91ab0aaa400c87d91ab0aaa1b5442088470fb22044385801509ca41f435385551d6a3aec75b8eb911fe0d0200dc0051eee013c15e801d0072005c16a80f505a216ac2aa835d0aaa46ac80190fb23561b5442088470fb21c2c14e8015915a006c00a82951c2d013e00282bd003a00e400b82d5020a16ac0bd40398002005c00282bd05aa0414080864700721d847a08669216a052431486bf07320fc201cc0170002001415e82d5020a04047bb8115029246c400b8005057a0b54080810500023ddc08a81490c8e083c16382210662021a00ec00111e2005a00dc6871d5a36fc32c83231c59005660983231851000600b8005057a0b5407a85ab1eee000401c80150ec2006c00e8051009e4824078843a80a3001415e86bf097a000400a801b002e16ac3b0803905aa03d47bb922d2412115402d401d802e001415e82d5020a04047bb8365226a0f0a00dc039000a005400b876100020af42d58f77003600741ff804f8aa6044a00ec005057a46c400282bd002e00543b080390036456400082d505a216ac7bb91ab2276013a00dc005002a005c15e82d5020a04047bb8365078602c402a40158072000400b8005057a0b542d58f77056201b400d855300a21ae40ab8015003a16047ac806f02b244b411d8a9b1a0e068466140158b62147c70782b101ea1b54423884b10221c2c3d98059002a01cc03a823b00f734142a58cf080eb1ae42a9939102b202dc2a081c7221501ce3748073242a0a5487b86870656195c2c086fa80e7154c11d81590b3100563708667002a01ac437923d18d61964636406b97d6152c5f340599c1e01f487d883d116a017402c860280a3006c024c005057a46c200ec09b2899006e01c806d1c1e005c00282bd0b5611d47bb800105aa03d480180490d7216c40ab801b04da1d3c21d883b0faa07a43ef880500d600740e9805120fa33fa035c07b18fd006e8018e0f05621b54420884710221c2c00d80c50e2a21b43fa848d2396199c148801480371f648018e0f21f6006c41e88b51176180c83e80598eea1b1c1a04049802e01b400282bd0d7e12f402c855f0072400c70785ab08ea3ddc00082d501ea0b44035826d0e9e0122035ce0f02021b5402b8841108e212c062886d10021dfc38587b300d501b60028f770002005c15e82d505a201b42a9922b09a603f2027c0f500fa013a036c0051eee000401c8017057a0b540828101200601b41e19135245624b42a2855f07f901b607b8017000a0af42d58001235600e48f986bf097a400c7bb82d501ea0b4402b805b84da407475840578daa1c3402d4039802e00e43b08a310aa605c2027c04f21f500e600b8005057a000401c82d5020204147bb8553245605248d84039800a3ddc1588017057a0b54082802b002e001415e85ab0e2e11d47bb800105aa041408080f502921afc25e803904da02343a781bb009310ec024805680731c5c00282bd002e0b54080810502921afc25e80590c8a157c0008f7705620b442d586d51082211c42588010efe1f6438587b30072016c062871500d6081c31581bd047619dc0ac815d023901ae38a86e900d6074c39e8fa5068501ae38a86e10dd2199c00a923d0e3e168432b819b011208ac0b4405b81ea0a7445d90fb0dba06fa01cc0051eee005c15e82d501ea0b442d586e70dca0de40c18039053a068422b934919e2027c6754059802e001415e85ab08ea3ddc00082d501ea)))) (q (q (ReplayFast.packedGroup 6 0x33a45d385671d4d00f628b8000803b000400e91611c51007603480711ad200f46e8832d000e1b740218ee90d8600740254069803a01c46b4803d1ba20cb436e80071de21b04025c0a718ad010e0388d69007a374419686dd064e001c83180431dde40ac9f983610d3e081c10687ad1dda1e3c32193c3220e17e2021c0711ad200f46e882b5064e27fc3fe838707063bb477586570b76010a00ec63d1dde18e4776863f1dd200f403890631ad237449f98207003900f6000804b1dde08d43fe803c8097012c62b86db1dba01c46b493cf0db23bb432b867302563baa025c007064e315c33f835b046a0ac4148804b00d23d44061406983a61c5c774404b846a00f60868ba6803f38a40038c570096374436e8323003e3bbc01e878b271e01c46b4401f803e0002025cba7008235a400085d9087250fc7768c571c52007c77780298cb20a54a2b401f9c52007c1918ba71ba248c4753401f9c523b946b486c30bb2012ca1f8029003d012e326800700d2012c6e84069a112001c15f885100160cac0148eed0db249cc1448459174d00a64288029087210da033c1d700e5016e9038d030c7a3c9a02cd1731ff202fc13d82ba80a301a49b7809a809f1454000403f800a0d9201ec6c30c7620ca01dc647273e4f0c339915d0dea27bc1404007807a00ec035800700a200fc027805a807b016401e8067041a00ec04493f3051a199c003864b007a01640448067041a4fcc1468051216a01b2033c03b0122001c02887f5009e031a02cc03b00a200f411a8091021a001c06683ab009f192c85a403b80a200f411a8091021a01ac00386e50dd200ec1ce80c90522033c953813300f500ee0358091000e00f4028803b009e4a9c02c83bf0f8900ee0448091056a001c01e80510dca1ba4148832d27e60d84106820b04121eac3d687af10021dfc3ca876b0f1e1c2c953847301d203ac0e988370bce08143c085e1247a00ec068846b0d4a16dc03382de8123001c97080508113001c01e823500a201c43eb80930122037c07088910522038c054887503a60ef404487a501b60362054c051254e001a044c03d01be01c407088910522014400382350fae024c04886e50dd2415c2d980cb1002235c3d288290112191421480a90d1503860288761000d037e038806b01cd03660388d6d0a9635fa027c06b009d01c67728000800f000401e806b01be17f414691ab00a21ba403881d30aca3b943d080e106c21eac3ca800701e101c601e806b01be17f414691ab00a2151437286e91dca1e84070836100e21eac103877f0f2a093c044885901b211cc09780d702d103c603580df007a08d4028810d04ba45dc06c40ef851e074c09040ed82761cf2075cf1f0a963bd2074cc6d0a96316a067cc190a963052064c051007a08d40868dd70a9637b2063cf010a963c9a048cd230a96349a03dc3ad1ba500f601e806ba2c2000201ec0010122485477282cb019201ec03586e900a2033c01e8093018e0cb499b87ab0f2a11cc09785450b31024606780c900a249c404840e79a6e152c69c40e397fe152c601409181223b943d040918d6617f406f82950a8a014488d825d0dca1ba416c922b01c24cdc3d687af101e1c2c9bf86870c0e195c03a86f30dea0414207858701c602443fb835881c7051415f93b7092d0386028832b065a07fc06c40dfa3be386a06ccdc30a9636fa06bc0d3036d033e02891ab24e21c52064c54521120322066c5db10d5032602887610079031e650854b194901465cc854500a21d1c2a640518e5a2e945cc91f700a2074c06387ef051e1b94374849f0c8a0a2c13b91a31ed24b2c01c8b76818f42ac5cc40bf9ff202fc0ec40c591ce299a061c63d20564dac92f40c1a722076202bc5512421006e17780570821005e32885c7063e088ca15801b132e005a05fc08f070902f65c88009254e39a2021c639008502e60d68fa0813f145c03b40958a02027c37b407585aa3f9c27f885105ae000416a8fe7011a01d417f8095282502de0d08a2e812b0b5c16a82c3088a034c0d3408d881201da03ac2d50002214416b82ff1fce023403a80d309fe504a046c2d50d76000442882d705fe0b047f3808d0c1a19ac27f86f7012e0764527408d8c12024203ac00105aa3f9c42882d70586111404a808d0d7a0bfc8418074814f0c9c8e9407587de145427f86f712ce0cac04b93af0b7e107c0ec8074811b0bfc17b80b11ec206c4941808c814318dc36182ad0faa0e7c40a80ee813f064c23c409b88ca214a04cc3151fc5025e13c82ae80e30a3403840918dea05cc379408f81820aba046c1a710e1022e3488110810f404437a4085836e020e05e82ae8103116c0dc407f8d861b1462c407d941212e203aca6b14e21e045404073a86245ec37a4047a632011c1e2406f8ad61bca036c06d18ae1524630406d8a8e100202dce470a9638c202ccc290a9630b2028c0511669015e7fe905f048e419202ac63b06a500f601e8cda80a3152c598403fa4f600fa027ce2f0a96391201fce270a8e38a2014c6450446464c04c803f01020b141be93e704e200a4211862c80971b741a240498392029a020c0b9000100fe2e9813480734d0c000403186b609f2006c279001900ae007802a804337740458dd0803b19a4507401b844615ca00bc8d50096464a00ac6cd0001001635d85c90b96) (q (ReplayFast.packedGroup 6 0x477405d85228037007c00791e7000245849c8801f001e006c37780a3089e40ba00dc00122c2014417e80950a22007c28a8029001e192c04380368033000402882fd00e614448b0800f0a2a06e400f87fd00321bbc813803d24220074228808700362c5201bc3cb0372076400a92b3089601ea00ec2bf06a2214200dc04d047600dc5284019801e00042888489003e1ff4376801d0a2e003c000805105fa006c15f8851003201840728866803700a4004800100a20bf4376851122c2003c28a81b9003e1ff404a801b282600ec27f85810dea158433880392366022c03b849506c601b201cc69d0056128a00dc00122c2014417e80950052002437680730a22003c28a81b9003e461403b8f090d3a07642248b1d002a4acc021910309be006c1d3807a803f00043fe800f00a20bf48b0864d21123ef401c866f0ce2013c1328245003e097c1c6806309d6122200fc64d00023ef40eb90890ffa00a4007801f09e204a200fc00121121ff4028864d1f7a458417e802903ae00e4338804f272219bc1328245012a034c04580670a2a01a40d3801f0b162932034c1a70029013e326869d04c2096c07d83a28053003c324802907aa00a43248fbd070619bc84483650b9617cc203800f04ca4b8c122838c805300048b080292366461418b8382807f4acc05c403787ca2caa014c00100a219242f980af05fa4bb4039800f006e1a7434b840b0ce200a4122885109460292014c00100a20bf432485f30d3a102c9768073015e076403486970ce2100c01b83650d724584007804f03720254285858b094602940d3400f80024584014800f007e4bb48d9802a801f00a4000805105fa45840488079001e02c405980b523664a0c1b380368123013c01480010c821444086809f009e1d84000809101ba145c9e2800900c212cc24a40878002014417e9161230a021a048c00100a20bf416782c30dda4584044807e810f1a3c043405580aa14a2044c1c10a6101fe125816680f3000402882fd00ce01e403f93e50d3901fe000802922c2022c8074079800242d43fe802913060434801876122b21bbc2ae854522c2005403f8c27067202dc62440298ec201443269089103e3ef401f8029059e058c44d825708b2022c3b28051059e19347de80010ffa1a5418b824508c6072c024c5ff0a2e11b2014c0010c9a3ef401f805105fa019c0eb802900f2458442882d508560b041618049071a111412d939101160004028916101ae0bf4428842b02d6069c00a8a4d003f007c57a407ba1323e6c091905480db001c0d388b714c229741bd8a6480c34f1433080350535014636b80008053193415086710d2d007e5608aa103ca2bdc44b8af3288201b4549801f00522be200fc1e50bea01cc2dd864d0072195c00f935500c2203440982890d22205c3b782032382014430d40398c9a1bd4379803b00724222036c28d03a603b201cc6ed08d1009e1918026802b00545419161149e00545418ee514da01ec036805f009e29d40348a7b0c7600e43618a71011229fc36c85b501421bac535810d0f3645dc5374089949e4b8453a407b809e293c53a8879000e041c43f82d480db293c3b08a74808b24840e18044807301b45358327064a00e2036c06d149d00e6537803914e101b69388a7480d3293c9538a74808706e4959804280bf2c8c00a8c810a222a0404480bd009e31bc62e86c5000e01b461a80691816068403d86dd06460cb41c8805f0c6649bc35a4089802a145c640407b984248c4628406d802a45846404069802a3b94640405d8c9e035202ac18f0131012e0048b13254e30e201dc6f1032e404434b4021800e015400b4011a1763f24091906a8017000428b8b630076002c6d98973002200540028c191b4237c41b28ee51bde349c02e82951bd6079403485f1216a0e7c01087dd0eda012a034c00b0c9e370a01dc51100d1002e6f48c190022000401d800b00ba022201dc0111b4230646d982fd0076453455881b9287601940368f9880770bf46d98c191bd2005c1d38ab100ca00ec7e6806da6324cf201dc2fd057a1184206400b9b8600546f88093183200546f8806d194a074c0058511007501b60368ded23ee377493893d727f2005c25f89fa80db00543fe8df080bb01ec02e806d012237a2036cda100da37bc14a8ab127460ac404d8db3008e01947e4409b831a370a048c0010a2236846f782950c76001c96580911bde005c38e83a70127145c6d940918c761b0c35585b524e614fc6f640899bde349c6f580ef194a01ee6e1927116c500ee00b83a7156200ec60c80651f5a02bc8be403b802e001c60c81d3194a01d401d80f5077237b2036c973070d01a600a8df08097012c101400b9a4e37ac2d9806910023f542f18dc3074e4764005406983ca1da4100804b80ca2ac200dcbe7003629da021d14722820fec7d0401fa1423dc4860401d845a4864519401780023b94005c00122c227fc00e8ce900163bbc32681d71dd6005c774801d003e33a200bc01d19d223c45d3400b9ad238a40218ee900160c8c6e8845d174d002e00e8ce90ca2315c14a800b23163bac1b0849d0f5a3744407801726fe3bb2005c01d19d20cac1968dd122be0afc00582d48087001c7148d6918ae0a5431d86c3277a374415f80430bb20b5401e867f003a33a47539417275a21845d34043803a) (ReplayFast.packedGroup 5 0x6c00483cb00224eb400682b1017249c4062809d11a500460ec80110029006e000805105fe01c400793a10bda0ac437681d9244600540408424803300641cb85ff059e01d200cc0010a223f9c1098019258e05f40c2401997c601d2006c071001e00340428f5f0059005e00784ff07c601ba005c0011dca00048b08001003601cc00c800b1c822b046168d391c8607942888017004a01941d393348037006400580010dae00048b08e410a22001c00b807501ea0b3c0228e450772009200cc00100e2006c3ab85110cf600640f692f70a2e05f200cc00b00d630b400c801d008e076200ec01b00d6002c0c68e1a803701ac03880190016003c0398e47185a34e472181e5003e46849858cb88033003c000801b1dca006200dd16127490066005800f000201cc02882ff1c860ac46168e471e861c5c0578e450cb20162005c00f06b600dc0008ee500360064005807303b202bc3b283c48017000400e801b001600642888007002e009c3ab867b001e4b649d1805b0b8a0c8c36e89d70bde12f498a40278fa602340ec401b8002014417e801d06b600a401980352722035c013801b05860b52013c00100a20bf4014807300320d6c06b801d0072013428880170d8a001c00586dd001e00c446980c50c76009c5a64039801e00de1578097220100d600082fd00e600641ad800f03b2023c04b86f5070a19dc15740338002014417e802900e6144400e801906b60b3c01e80092632505c01081d88053000402882fd00ea00a428b931880530144000801d00320d6c01180258a2e0022011c00105fa01d41678511001e0fdca0b84d10042076401993af0972008a010c3f700020bf40078083275a1a14a09401d801e0d6c00e8ad1055d007600c801d0002027c56880410ae1007e06086a8803b010415f8045003e00740208021246201d40008511057e037435c800f0a2e17fc004931909e9008e35c80490001008600f86b9000201042888ad100ea00940f684fb0c1d007e00e80010032145c0008ad10082275c15f86bf0a220d6c1cb861100ea003ca0b931900464eb40ec401d80320d6c007800127460ac4086805b015a0cac00f801d09ba001c36280a71669007e1ad81b90db23c9c9f582951e8d006600080191dca300a00cc01900162c6c9188c48803b144400b401996360cb4191835b001e017c000801d06c200649388c48803b0c8c36e87ab0a2e14440258007002e00843628c690ff64a9c38b8268803705b40b284c70aa6500200cd30b17d5003e00c866b0002014417e800f0a2212249628fed006a184200cc00100a20bf40398511003e1ff40078489003200f400d82bf10a2))) (q (ReplayFast.packedGroup 4 0x40425d807d0a6212649374005800600240068665000e0a24017800100a20bfc038804303b2008c039400380e2014433280070512000417f800f008e000c97b939b000a17ba001c0510002011c17f80710cca001c144851100320e3c039802b03b20b540be804700060f34005864f110d0036003828900e2000428882bf10a202ac3328867001a1c5c22e835109be457c7a186a908a60f32006c851263201c402882bf0cca2b4400382890002144417f800f0012505c24a80110975001e03880510002144417f800f000e003415f8ad110a2199498c801b0026002425d93ad002348c4244804303da0762006c07100a2000417f800f012a003427f84fb011a199437b82cf012e4ebc008400d800e01c4028800105fe006c004800d059e3f9c172801d0e6600e48fa91eb07f247ba00ec00100a20bfc03880950042004200dc0070002014417f8071001e011c7a192f7273617bc158800580e600ac25d81d9000a002a006c02f000e01c4028800105fe003c009938524fa504a003c00100e2014400c818700e602bc28882ff001e001c1c782d5079a505c32792a70e2e1bbc0dc84490016076402c805309de0312005c1b9007e012a003c00100e2014400c818700e602bc288800705fe002c00786bb059e0b0c15f844510ce1ed402a85630b16) (q (ReplayFast.packedGroup 3 0x25400186bb059e0b0c03a807300560014023871700ba17bc2f693a10572076400b86ed0016219c0f04005800201c40288003059e01d403982ff001a02540038289000a06e403b81d900d10016002807100a2000c1678075001e002400080730586003400382890a220bfc03b808900fe07642af844b0d6a09ca002c07100a2000c1678075000201cc16182ff001a025400382890a2202bc1e5818703b2015c3da801500aa069c04085e515d5000e000805105fe01c40068095000e0a242888003000a02bc00c9417081a01cc99c81d9037201a2002c0030002014417f8071001a02543328867001e001403b82d50026) (ReplayFast.packedGroup 0 0x428a80010a2e001c144807100a2000417f800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37197 : (runProg 6 (evenMask 217) (s37197,get4 s37197 0) p37197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h72 h76 h82 h84 h90 h94 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37197 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,Z6905,(R u1 Z5 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z4566,(R Z7748 u28 28),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5094 u84 84),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2638 u52 52),Z5582,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3991 u76 76),Z7158,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z4765 u76 76) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),(R Z5190 u84 84),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,Z5683,Z2888,Z2888⟩⟩,⟨⟨(R u90 Z472 90),(R Z4182 u84 84),Z7337,(R u90 Z472 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4892 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5292,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3321,Z5783,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),Z4416,(R Z7547 u82 82),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R Z4989 u14 14),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5490,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3530,Z6755,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R (R Z6980 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z1056,Z4652,(R (R Z7789 u52 52) u116 116),Z1056⟩,⟨Z1899,(R Z5112 u84 84),Z1899,Z1899⟩,⟨Z2748,(R Z5604 u38 38),Z2748,Z2748⟩⟩,⟨⟨(R Z296 u72 72),(R Z4042 u76 76),(R Z7203 u82 82),(R Z296 u72 72)⟩,⟨Z1212,(R Z4806 u76 76),Z1212,Z1212⟩,⟨Z2058,Z5225,Z2058,Z2058⟩,⟨(R u57 Z2935 57),Z5703,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z547,Z4226,(R Z7413 u28 28),Z547⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z4917 u14 14) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2300,(R Z5420 u38 38),Z2300,Z2300⟩,⟨Z3375,Z5840,Z3375,Z3375⟩⟩,⟨⟨Z777,(R Z4469 u38 38),(R (R Z7586 u52 52) u116 116),Z777⟩,⟨Z1714,(R (R Z5009 u14 14) u38 38),Z1714,Z1714⟩,⟨Z2484,Z5514,Z2484,Z2484⟩,⟨Z3609,(R (R Z6791 u52 52) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R (R Z7025 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z1082,Z4700,Z1082,Z1082⟩,⟨Z1956,(R Z5134 u84 84),Z1956,Z1956⟩,⟨(R u126 Z2800 126),Z5632,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4092 u14 14),(R Z7250 u28 28),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4831 u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2091 57),Z5244,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5733 u38 38),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z631,(R Z4328 u38 38),(R (R Z7466 u52 52) u116 116),Z631⟩,⟨(R Z1579 u63 63),(R Z4952 u14 14),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2346 u125 125),Z5440,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,Z6079,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z827 1),Z4503,(R (R Z7625 u52 52) u116 116),(R u1 Z827 1)⟩,⟨Z1754,(R Z5037 u14 14),Z1754,Z1754⟩,⟨(R u57 Z2524 57),(R Z5534 u38 38),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3644,(R (R Z6827 u52 52) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3895 u76 76),(R Z7089 u82 82),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z4745 u14 14) u76 76),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1976,(R Z5165 u84 84),Z1976,Z1976⟩,⟨Z2848,(R Z5656 u38 38),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z402 1),(R Z4136 u84 84),Z7282,(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R Z4860 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2145,(R Z5264 u38 38),Z2145,Z2145⟩,⟨(R u62 Z3182 62),Z5763,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z693,Z4364,(R Z7503 u82 82),Z693⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z4971 u14 14),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2396,(R Z5460 u38 38),Z2396,Z2396⟩,⟨Z3500,Z6720,Z3500,Z3500⟩⟩,⟨⟨Z922,(R Z4534 u38 38),(R Z7688 u28 28),Z922⟩,⟨(R Z1789 u43 43),(R Z5060 u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2582 u52 52),Z5561,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3715,(R (R Z6861 u52 52) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,Z6912,(R u1 Z17 1)⟩,⟨Z1025,Z4580,(R (R (R Z7757 u28 28) u52 52) u116 116),Z1025⟩,⟨(R u108 Z1853 108),(R Z5098 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2658,Z5590,Z2658,Z2658⟩⟩,⟨⟨Z247,(R Z3999 u76 76),(R (R Z7170 u52 52) u116 116),Z247⟩,⟨Z1182,(R Z4771 u76 76),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z5211 u38 38),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2902 u64 64),Z5688,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u90 Z486 90),Z4201,Z7367,(R u90 Z486 90)⟩,⟨Z1461,(R Z4901 u76 76),Z1461,Z1461⟩,⟨(R u107 Z2233 107),Z5298,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3333,Z5819,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z739 71),Z4430,(R Z7554 u82 82),(R u71 Z739 71)⟩,⟨Z1680,(R Z4995 u14 14),Z1680,Z1680⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5496,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3546,Z6759,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R (R Z6990 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z1067,Z4659,(R (R Z7810 u52 52) u116 116),Z1067⟩,⟨Z1905,(R Z5117 u84 84),Z1905,Z1905⟩,⟨(R Z2766 u125 125),Z5610,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4056 u14 14),(R (R (R Z7213 u52 52) u82 82) u116 116),(R u7 Z304 7)⟩,⟨(R Z1230 u84 84),(R Z4810 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2064,Z5230,Z2064,Z2064⟩,⟨(R u57 Z2941 57),(R Z5711 u38 38),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4237,(R (R Z7432 u52 52) u116 116),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1521 u14 14) u26 26),(R Z4923 u14 14),(R (R Z1521 u14 14) u26 26),(R (R Z1521 u14 14) u26 26)⟩,⟨Z2308,Z5425,Z2308,Z2308⟩,⟨Z3384,Z5848,Z3384,Z3384⟩⟩,⟨⟨Z787,Z4474,Z7605,Z787⟩,⟨Z1732,(R Z5015 u14 14),Z1732,Z1732⟩,⟨(R u108 Z2493 108),Z5518,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3614,(R Z6799 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R Z7043 u28 28),(R u65 Z66 65)⟩,⟨Z1098,Z4716,Z1098,Z1098⟩,⟨Z1961,(R (R Z5141 u38 38) u84 84),Z1961,Z1961⟩,⟨(R u126 Z2809 126),Z5636,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4100 u14 14),Z7265,(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z4838 u38 38) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2105 u43 43),Z5250,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3022 57),(R Z5738 u38 38),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,Z4332,Z7474,Z644⟩,⟨(R u127 Z1586 127),(R Z4956 u14 14),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u62 Z2354 62),Z5446,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z6331,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z854 65),(R Z4513 u38 38),Z7637,(R u65 Z854 65)⟩,⟨Z1758,(R Z5042 u14 14),Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z5538 u38 38),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R (R Z6837 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z163,Z3935,Z7122,Z163⟩,⟨(R u7 Z1137 7),(R (R Z4749 u14 14) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5172 u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2853 127),(R Z5660 u38 38),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4146 u38 38) u84 84),Z7301,(R u65 Z421 65)⟩,⟨Z1373,(R Z4865 u76 76),Z1373,Z1373⟩,⟨(R Z2162 u44 44),Z5270,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3193 62),Z5768,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z702 u94 94),Z4382,(R Z7515 u82 82),(R Z702 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z4975 u14 14),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2423 u43 43),Z5466,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3509,Z6737,Z3509,Z3509⟩⟩,⟨⟨Z940,(R Z4540 u38 38),Z7707,Z940⟩,⟨Z1794,(R Z5065 u84 84),Z1794,Z1794⟩,⟨Z2592,Z5566,Z2592,Z2592⟩,⟨Z3738,(R (R Z6867 u52 52) u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z6926,(R u65 Z21 65)⟩,⟨Z1041,Z4624,Z7770,Z1041⟩,⟨(R u108 Z1862 108),(R Z5103 u84 84),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2664 u116 116) u123 123),Z5594,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4010 u76 76),Z7183,(R (R Z271 u14 14) u38 38)⟩,⟨Z1197,(R Z4776 u76 76),Z1197,Z1197⟩,⟨Z2038,Z5216,Z2038,Z2038⟩,⟨Z2914,Z5693,Z2914,Z2914⟩⟩,⟨⟨Z499,(R Z4209 u38 38),Z7385,Z499⟩,⟨Z1472,(R (R Z4908 u14 14) u84 84),Z1472,Z1472⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5303,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3341,Z5824,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),Z4442,(R (R (R Z7564 u52 52) u82 82) u116 116),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z4999 u14 14),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2469,Z5501,Z2469,Z2469⟩,⟨Z3579,Z6773,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,Z7009,(R u1 Z37 1)⟩,⟨Z1074,Z4675,Z7820,Z1074⟩,⟨Z1921,(R Z5122 u84 84),Z1921,Z1921⟩,⟨(R Z2771 u125 125),Z5614,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4068 u14 14),(R (R Z7225 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z4819 u76 76),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2073,Z5235,Z2073,Z2073⟩,⟨(R u57 Z2945 57),(R Z5715 u38 38),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,Z4244,(R Z7445 u28 28),Z615⟩,⟨Z1556,(R Z4927 u14 14),Z1556,Z1556⟩,⟨Z2318,Z5429,Z2318,Z2318⟩,⟨Z3390,Z5858,Z3390,Z3390⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4486,Z7613,(R (R Z805 u72 72) u76 76)⟩,⟨Z1740,(R Z5019 u14 14),Z1740,Z1740⟩,⟨Z2507,Z5524,Z2507,Z2507⟩,⟨Z3618,Z6806,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z7071,Z88⟩,⟨Z1105,(R (R Z4734 u14 14) u76 76),Z1105,Z1105⟩,⟨Z1966,(R (R Z5145 u38 38) u84 84),Z1966,Z1966⟩,⟨(R u126 Z2816 126),Z5641,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4108 u14 14),(R (R Z7270 u52 52) u116 116),(R u7 Z341 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z4849 u38 38) u76 76),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z5254,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5743 u38 38),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z650,Z4344,(R (R Z7481 u52 52) u116 116),Z650⟩,⟨(R u127 Z1594 127),(R Z4961 u14 14),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2382 126),Z5450,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,(R (R Z6525 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z871,(R Z4522 u38 38),(R (R (R Z7650 u28 28) u52 52) u116 116),Z871⟩,⟨Z1762,(R Z5047 u14 14),Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z5544,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z6842 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z3976 u14 14) u76 76),Z7139,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z4755 u76 76) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R Z5176 u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2860 127),Z5666,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4158 u84 84),(R Z7309 u82 82),(R u65 Z430 65)⟩,⟨(R Z1389 u123 123),(R Z4881 u76 76),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 Z2175 108),Z5274,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3257 127),Z5772,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4394,(R (R Z7525 u28 28) u82 82),(R u7 Z707 7)⟩,⟨Z1649,(R (R Z4980 u14 14) u38 38),Z1649,Z1649⟩,⟨(R u127 Z2430 127),Z5470,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3517,Z6742,Z3517,Z3517⟩⟩,⟨⟨(R Z967 u84 84),(R Z4546 u38 38),Z7720,(R Z967 u84 84)⟩,⟨(R u107 Z1802 107),(R Z5069 u84 84),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2611 u82 82) u122 122),Z5570,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3757,Z6873,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R Z6953 u82 82),(R u65 Z25 65)⟩,⟨Z1049,Z4644,Z7782,Z1049⟩,⟨Z1888,(R Z5108 u84 84),Z1888,Z1888⟩,⟨Z2735,(R Z5600 u38 38),Z2735,Z2735⟩⟩,⟨⟨Z292,(R Z4026 u76 76),Z7194,Z292⟩,⟨Z1203,(R Z4781 u76 76),Z1203,Z1203⟩,⟨(R Z2052 u38 38),Z5220,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2928 u128 128),Z5698,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z519 u43 43),Z4213,(R Z7404 u82 82),(R Z519 u43 43)⟩,⟨Z1490,(R (R Z4913 u14 14) u84 84),Z1490,Z1490⟩,⟨(R u108 Z2279 108),Z5308,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3355,Z5832,Z3355,Z3355⟩⟩,⟨⟨Z754,Z4456,(R (R Z7576 u52 52) u116 116),Z754⟩,⟨(R u65 Z1703 65),(R (R Z5005 u14 14) u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5509,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3594,(R Z6783 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,Z7016,(R u1 Z41 1)⟩,⟨Z1078,Z4695,Z7834,Z1078⟩,⟨Z1952,(R (R Z5127 u38 38) u84 84),Z1952,Z1952⟩,⟨(R u62 Z2781 62),Z5627,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4080 u14 14) u38 38),Z7242,(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),(R Z4824 u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2081 u72 72),Z5240,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u121 Z2961 121),(R Z5728 u38 38),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4320,Z7455,(R Z623 u14 14)⟩,⟨Z1565,(R Z4932 u14 14),Z1565,Z1565⟩,⟨Z2334,Z5436,Z2334,Z2334⟩,⟨Z3424,Z5866,Z3424,Z3424⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4492,Z7620,(R (R Z810 u72 72) u76 76)⟩,⟨Z1746,(R Z5032 u14 14),Z1746,Z1746⟩,⟨(R u57 Z2516 57),Z5528,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3632,(R (R Z6816 u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,Z7077,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4739 u14 14) u76 76),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1972,(R Z5151 u84 84),Z1972,Z1972⟩,⟨Z2826,Z5648,Z2826,Z2826⟩⟩,⟨⟨Z387,(R Z4116 u14 14),(R (R Z7276 u52 52) u116 116),Z387⟩,⟨Z1341,(R (R Z4854 u38 38) u76 76),Z1341,Z1341⟩,⟨(R u121 Z2126 121),(R Z5260 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z5748 u38 38),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z683,Z4356,(R Z7494 u82 82),Z683⟩,⟨Z1600,(R Z4966 u14 14),Z1600,Z1600⟩,⟨(R u126 Z2390 126),(R Z5456 u38 38),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3488,Z6579,Z3488,Z3488⟩⟩,⟨⟨(R Z885 u26 26),(R Z4529 u38 38),Z7667,(R Z885 u26 26)⟩,⟨Z1768,(R Z5052 u14 14),Z1768,Z1768⟩,⟨Z2560,Z5548,Z2560,Z2560⟩,⟨Z3708,(R (R Z6854 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3980 u76 76) u84 84),Z7152,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z4761 u76 76) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),(R Z5183 u84 84),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2868 127),Z5670,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z455,(R Z4171 u84 84),(R (R Z7330 u52 52) u116 116),Z455⟩,⟨(R Z1393 u123 123),(R Z4886 u76 76),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5287,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5777,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4408,(R Z7540 u82 82),(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z4985 u14 14),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u107 Z2434 107),Z5485,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,Z6751,Z3524,Z3524⟩⟩,⟨⟨Z973,Z4559,(R Z7735 u28 28),Z973⟩,⟨Z1819,(R Z5089 u84 84),Z1819,Z1819⟩,⟨Z2632,Z5577,Z2632,Z2632⟩,⟨Z3762,(R (R Z6883 u52 52) u116 116),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,Z6906,(R u1 Z6 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z4568,(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R Z995 u28 28) u52 52)⟩,⟨Z1845,(R Z5095 u84 84),Z1845,Z1845⟩,⟨Z2651,Z5584,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3994 u76 76),Z7160,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z4766 u76 76) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z5208,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2894,Z5684,Z2894,Z2894⟩⟩,⟨⟨(R u90 Z476 90),(R Z4184 u84 84),Z7347,(R u90 Z476 90)⟩,⟨Z1447,(R Z4896 u76 76),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5294,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3322,Z5784,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),Z4422,(R Z7549 u82 82),(R u7 Z725 7)⟩,⟨(R u1 Z1669 1),(R (R Z4991 u14 14) u38 38),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u107 Z2440 107),Z5491,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3531,Z6756,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R Z6982 u28 28),(R u65 Z30 65)⟩,⟨Z1058,Z4654,Z7800,Z1058⟩,⟨Z1900,(R Z5113 u84 84),Z1900,Z1900⟩,⟨Z2749,(R Z5605 u38 38),Z2749,Z2749⟩⟩,⟨⟨(R Z297 u72 72),(R Z4044 u76 76),(R Z7204 u82 82),(R Z297 u72 72)⟩,⟨Z1217,(R Z4807 u76 76),Z1217,Z1217⟩,⟨Z2059,Z5227,Z2059,Z2059⟩,⟨(R u57 Z2938 57),Z5705,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z548,Z4228,Z7417,Z548⟩,⟨(R u62 Z1504 62),(R (R Z4918 u14 14) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2302,Z5421,Z2302,Z2302⟩,⟨Z3376,Z5841,Z3376,Z3376⟩⟩,⟨⟨(R Z779 u14 14),(R Z4470 u38 38),(R Z7591 u28 28),(R Z779 u14 14)⟩,⟨Z1715,(R (R Z5010 u14 14) u38 38),Z1715,Z1715⟩,⟨(R u108 Z2485 108),Z5515,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3610,(R Z6794 u82 82),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,Z7026,(R u65 Z62 65)⟩,⟨Z1084,Z4704,Z1084,Z1084⟩,⟨Z1957,(R Z5135 u84 84),Z1957,Z1957⟩,⟨(R u126 Z2803 126),Z5633,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4094 u14 14),(R Z7251 u28 28),(R (R u71 Z333 71) u72 72)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4834 u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2093 57),Z5245,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5734 u38 38),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z632,Z4329,Z7468,Z632⟩,⟨Z1581,(R Z4953 u14 14),Z1581,Z1581⟩,⟨(R Z2347 u125 125),Z5441,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3437,(R Z6195 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z849 65),Z4504,(R (R Z7630 u52 52) u116 116),(R u65 Z849 65)⟩,⟨Z1755,(R Z5038 u14 14),Z1755,Z1755⟩,⟨(R u57 Z2525 57),(R Z5535 u38 38),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3645,Z6832,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z158,(R Z3899 u14 14),Z7101,Z158⟩,⟨Z1129,(R (R Z4746 u14 14) u76 76),Z1129,Z1129⟩,⟨Z1977,(R Z5166 u84 84),Z1977,Z1977⟩,⟨(R Z2849 u63 63),(R Z5657 u38 38),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4138 u84 84),Z7284,(R u1 Z405 1)⟩,⟨Z1368,(R Z4862 u76 76),Z1368,Z1368⟩,⟨(R Z2157 u44 44),(R Z5265 u38 38),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3183 62),Z5764,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z696,Z4376,(R Z7506 u82 82),Z696⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4972 u14 14),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2401,(R Z5461 u38 38),Z2401,Z2401⟩,⟨Z3501,Z6724,Z3501,Z3501⟩⟩,⟨⟨Z924,(R Z4535 u38 38),(R Z7691 u28 28),Z924⟩,⟨(R Z1790 u43 43),(R Z5061 u84 84),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2584 u52 52),Z5562,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3733,Z6863,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R (R Z6915 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z1028,Z4582,(R (R (R Z7761 u28 28) u52 52) u116 116),Z1028⟩,⟨(R u108 Z1855 108),(R Z5099 u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2660 u116 116) u123 123),Z5591,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4002 u76 76),Z7176,(R Z268 u14 14)⟩,⟨Z1189,(R Z4772 u76 76),Z1189,Z1189⟩,⟨Z2030,Z5212,Z2030,Z2030⟩,⟨(R (R Z2904 u52 52) u64 64),Z5689,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4203,Z7370,(R Z488 u76 76)⟩,⟨Z1464,(R (R Z4904 u14 14) u84 84),Z1464,Z1464⟩,⟨(R (R u107 Z2241 107) u123 123),Z5299,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3335,Z5820,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z740 71),Z4431,(R (R (R Z7555 u52 52) u82 82) u116 116),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z4996 u14 14),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5497,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3572,(R (R Z6762 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R Z6995 u28 28),(R u65 Z34 65)⟩,⟨Z1070,Z4662,(R (R Z7815 u52 52) u116 116),Z1070⟩,⟨Z1911,(R Z5119 u84 84),Z1911,Z1911⟩,⟨(R Z2767 u125 125),Z5611,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4062 u14 14),(R Z7217 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z4811 u76 76),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2067,Z5231,Z2067,Z2067⟩,⟨(R u57 Z2942 57),(R Z5712 u38 38),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4239,Z7438,(R (R Z571 u28 28) u44 44)⟩,⟨Z1553,(R Z4924 u14 14),Z1553,Z1553⟩,⟨Z2310,Z5426,Z2310,Z2310⟩,⟨Z3385,Z5850,Z3385,Z3385⟩⟩,⟨⟨Z788,Z4476,Z7607,Z788⟩,⟨(R Z1734 u38 38),(R Z5016 u14 14),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2495,Z5519,Z2495,Z2495⟩,⟨Z3615,(R Z6800 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z7047,(R u65 Z68 65)⟩,⟨Z1100,Z4722,Z1100,Z1100⟩,⟨Z1962,(R (R Z5142 u38 38) u84 84),Z1962,Z1962⟩,⟨(R u126 Z2812 126),Z5638,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4102 u14 14),Z7266,(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R Z4839 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5251,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3033 57),(R Z5739 u38 38),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z646,Z4338,Z7476,Z646⟩,⟨(R u127 Z1588 127),(R Z4958 u14 14),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2360 62),Z5447,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R (R Z6443 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),(R Z4514 u38 38),(R (R Z7641 u52 52) u116 116),(R u65 Z856 65)⟩,⟨Z1759,(R Z5043 u14 14),Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z5539 u38 38),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z6839 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z164,Z3943,(R (R Z7126 u52 52) u116 116),Z164⟩,⟨(R u7 Z1141 7),(R (R Z4751 u76 76) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R Z5173 u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2856 127),(R Z5661 u38 38),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4148 u38 38) u84 84),Z7302,(R u65 Z422 65)⟩,⟨Z1375,(R Z4866 u76 76),Z1375,Z1375⟩,⟨(R u108 Z2163 108),Z5271,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z5769,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4384,(R Z7516 u82 82),(R Z703 u94 94)⟩,⟨Z1637,(R Z4976 u14 14),Z1637,Z1637⟩,⟨(R (R Z2426 u43 43) u63 63),Z5467,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3510,(R Z6738 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z958,(R Z4542 u38 38),(R (R Z7710 u52 52) u116 116),Z958⟩,⟨(R u107 Z1796 107),(R Z5066 u84 84),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5567,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3739,Z6869,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,Z6940,(R u65 Z22 65)⟩,⟨Z1044,Z4638,(R (R Z7774 u52 52) u116 116),Z1044⟩,⟨(R Z1867 u116 116),(R (R Z5104 u38 38) u84 84),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2665 u123 123),Z5595,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4018 u76 76),Z7185,(R (R Z272 u14 14) u38 38)⟩,⟨Z1199,(R Z4777 u76 76),Z1199,Z1199⟩,⟨Z2047,Z5217,Z2047,Z2047⟩,⟨Z2920,Z5694,Z2920,Z2920⟩⟩,⟨⟨Z514,(R Z4210 u38 38),(R (R Z7386 u52 52) u116 116),Z514⟩,⟨Z1484,(R (R Z4909 u14 14) u84 84),Z1484,Z1484⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5304,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3351,Z5825,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),Z4446,(R (R (R Z7566 u52 52) u82 82) u116 116),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5000 u14 14),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5503,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3589,(R (R Z6777 u52 52) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,Z7010,(R u1 Z38 1)⟩,⟨Z1075,Z4678,Z7824,Z1075⟩,⟨Z1922,(R Z5123 u84 84),Z1922,Z1922⟩,⟨Z2772,Z5615,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),(R Z4070 u14 14),Z7227,(R u71 Z325 71)⟩,⟨Z1235,(R Z4820 u76 76),Z1235,Z1235⟩,⟨(R Z2078 u72 72),(R Z5236 u38 38),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z2946 57),(R Z5725 u38 38),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z618,Z4246,(R Z7446 u28 28),Z618⟩,⟨Z1558,(R Z4929 u14 14),Z1558,Z1558⟩,⟨Z2320,Z5431,Z2320,Z2320⟩,⟨Z3412,Z5860,Z3412,Z3412⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z4489,Z7615,(R (R Z806 u72 72) u76 76)⟩,⟨Z1741,(R Z5029 u14 14),Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z5525,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z6808 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R Z7072 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R (R Z4736 u14 14) u76 76),Z1106,Z1106⟩,⟨Z1968,(R (R Z5146 u38 38) u84 84),Z1968,Z1968⟩,⟨(R u126 Z2818 126),Z5644,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4110 u14 14),Z7272,(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z4851 u38 38) u76 76),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5255,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5744 u38 38),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z651,Z4346,(R (R Z7486 u52 52) u116 116),Z651⟩,⟨(R u127 Z1595 127),(R Z4962 u14 14),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2384 126),Z5451,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,(R (R Z6527 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z877,(R Z4524 u38 38),Z7654,Z877⟩,⟨Z1763,(R Z5048 u14 14),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z5545,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3691,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z3977 u76 76) u84 84),Z7145,(R (R Z189 u72 72) u76 76)⟩,⟨(R u7 Z1148 7),(R (R Z4756 u76 76) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z5179 u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2862 127),Z5667,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u84 84),(R Z7314 u82 82),(R u65 Z431 65)⟩,⟨(R Z1390 u123 123),(R Z4883 u76 76),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u108 Z2177 108),Z5275,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5774,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4396,(R (R (R (R Z7529 u28 28) u52 52) u82 82) u116 116),(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z4981 u14 14),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2431,Z5471,Z2431,Z2431⟩,⟨Z3519,Z6743,Z3519,Z3519⟩⟩,⟨⟨(R Z968 u84 84),(R Z4548 u38 38),(R (R Z7721 u52 52) u116 116),(R Z968 u84 84)⟩,⟨(R u107 Z1805 107),(R Z5070 u84 84),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),Z5573,(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,⟨Z3758,Z6875,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,(R (R (R Z6957 u52 52) u82 82) u116 116),(R u65 Z26 65)⟩,⟨Z1051,Z4649,Z7784,Z1051⟩,⟨(R Z1893 u38 38),(R Z5109 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2740,(R Z5601 u38 38),Z2740,Z2740⟩⟩,⟨⟨Z293,(R Z4030 u76 76),Z7195,Z293⟩,⟨Z1205,(R Z4782 u76 76),Z1205,Z1205⟩,⟨(R Z2053 u38 38),Z5222,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2929 u116 116) u128 128),Z5699,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u107 Z535 107),Z4214,(R Z7405 u82 82),(R u107 Z535 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z4914 u14 14) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2285 108),Z5310,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3357,Z5833,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4460,(R Z7578 u28 28),Z758⟩,⟨(R u65 Z1704 65),(R (R Z5006 u14 14) u38 38),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5510 u38 38),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3596,Z6785,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R (R Z7020 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z1079,Z4696,(R (R Z7840 u52 52) u116 116),Z1079⟩,⟨Z1953,(R Z5128 u84 84),Z1953,Z1953⟩,⟨(R u62 Z2783 62),Z5628,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4082 u14 14),(R (R Z7246 u52 52) u116 116),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),(R Z4826 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2082 u72 72),Z5241,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u121 Z2962 121),(R Z5729 u38 38),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,Z4321,Z7461,Z625⟩,⟨Z1574,(R Z4933 u14 14),Z1574,Z1574⟩,⟨(R Z2342 u125 125),Z5437,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,Z5869,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),Z4498,(R (R Z7621 u52 52) u116 116),(R u1 Z814 1)⟩,⟨Z1750,(R Z5033 u14 14),Z1750,Z1750⟩,⟨(R u57 Z2518 57),Z5529,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z6818,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R (R Z7080 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R (R Z4740 u14 14) u38 38) u76 76),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1973,(R Z5153 u84 84),Z1973,Z1973⟩,⟨Z2828,Z5650,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z389 1),(R Z4124 u84 84),Z7278,(R u1 Z389 1)⟩,⟨Z1358,(R (R Z4855 u38 38) u76 76),Z1358,Z1358⟩,⟨(R u121 Z2128 121),(R Z5261 u38 38),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z5750 u38 38),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z685,Z4358,(R Z7495 u82 82),Z685⟩,⟨Z1606,(R Z4967 u14 14),Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z5457 u38 38),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R (R Z6681 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z888 u26 26),(R Z4530 u38 38),Z7673,(R Z888 u26 26)⟩,⟨Z1771,(R Z5054 u14 14),Z1771,Z1771⟩,⟨Z2566,Z5549,Z2566,Z2566⟩,⟨Z3710,Z6856,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3982 u76 76),Z7153,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z4762 u76 76) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),(R Z5185 u84 84),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2869 127),Z5680,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4172 u84 84),Z7332,(R (R Z461 u14 14) u26 26)⟩,⟨(R u90 Z1421 90),(R Z4889 u76 76),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5288,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z5779,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4410,(R Z7541 u82 82),(R u7 Z719 7)⟩,⟨Z1659,(R Z4986 u14 14),Z1659,Z1659⟩,⟨(R u127 Z2435 127),Z5486,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3525,Z6752,Z3525,Z3525⟩⟩,⟨⟨Z976,Z4560,(R Z7741 u28 28),Z976⟩,⟨Z1822,(R Z5090 u84 84),Z1822,Z1822⟩,⟨(R Z2634 u52 52),Z5578,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,Z6895,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,Z6909,(R u1 Z7 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z4570,(R Z7754 u28 28),(R (R Z996 u28 28) u52 52)⟩,⟨Z1848,(R Z5096 u84 84),Z1848,Z1848⟩,⟨Z2652,(R Z5587 u38 38),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3997 u76 76),Z7162,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z4769 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5209,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z5685,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z4196,(R Z7356 u28 28),(R u90 Z483 90)⟩,⟨Z1449,(R Z4898 u76 76),Z1449,Z1449⟩,⟨(R u107 Z2226 107),Z5295,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3326,Z5786,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R Z4426 u38 38),(R (R (R Z7550 u52 52) u82 82) u116 116),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z4992 u14 14),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2441 127),Z5494,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3534,Z6757,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,Z6983,(R u65 Z31 65)⟩,⟨Z1060,Z4657,(R (R Z7801 u52 52) u116 116),Z1060⟩,⟨Z1902,(R Z5115 u84 84),Z1902,Z1902⟩,⟨Z2757,(R Z5606 u38 38),Z2757,Z2757⟩⟩,⟨⟨Z298,(R (R Z4050 u14 14) u84 84),(R Z7209 u82 82),Z298⟩,⟨Z1223,(R Z4808 u76 76),Z1223,Z1223⟩,⟨Z2061,Z5228,Z2061,Z2061⟩,⟨(R u57 Z2939 57),(R Z5709 u38 38),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,Z4231,(R (R Z7421 u52 52) u116 116),Z551⟩,⟨(R u62 Z1509 62),(R (R Z4919 u14 14) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2304,Z5423,Z2304,Z2304⟩,⟨Z3378,Z5845,Z3378,Z3378⟩⟩,⟨⟨(R Z780 u14 14),(R Z4471 u38 38),(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z780 u14 14)⟩,⟨Z1720,(R Z5013 u14 14),Z1720,Z1720⟩,⟨(R u108 Z2487 108),Z5516,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3611,(R Z6795 u82 82),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R (R Z7029 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z1087,Z4710,Z1087,Z1087⟩,⟨Z1959,(R (R Z5138 u38 38) u84 84),Z1959,Z1959⟩,⟨(R u126 Z2806 126),Z5634,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4096 u14 14),Z7259,(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z4835 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),(R Z5247 u38 38),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5735 u38 38),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z635,Z4330,Z7469,Z635⟩,⟨Z1582,(R Z4954 u14 14),Z1582,Z1582⟩,⟨Z2348,(R Z5443 u38 38),Z2348,Z2348⟩,⟨Z3441,(R Z6255 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R (R Z7632 u52 52) u116 116),(R u65 Z851 65)⟩,⟨Z1756,(R Z5039 u14 14),Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R Z5536 u38 38),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,Z6833,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,(R Z3903 u84 84),Z7107,Z161⟩,⟨(R u7 Z1132 7),(R (R Z4747 u14 14) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5169 u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u63 63),(R Z5658 u38 38),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4140 u84 84),(R (R Z7285 u52 52) u116 116),(R u65 Z415 65)⟩,⟨Z1369,(R Z4863 u76 76),Z1369,Z1369⟩,⟨(R Z2159 u44 44),(R Z5266 u38 38),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3191 62),Z5765,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4378 u38 38),(R (R (R Z7510 u52 52) u82 82) u116 116),(R Z699 u94 94)⟩,⟨(R Z1630 u64 64),(R Z4973 u14 14),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2403,(R Z5462 u38 38),Z2403,Z2403⟩,⟨Z3503,Z6725,Z3503,Z3503⟩⟩,⟨⟨Z926,(R Z4538 u38 38),(R (R (R Z7695 u28 28) u52 52) u116 116),Z926⟩,⟨(R Z1791 u43 43),(R (R Z5062 u38 38) u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2585,Z5563,Z2585,Z2585⟩,⟨Z3735,Z6864,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R Z6918 u82 82),(R u65 Z19 65)⟩,⟨Z1032,Z4584,(R (R (R Z7768 u28 28) u52 52) u116 116),Z1032⟩,⟨Z1857,(R Z5100 u84 84),Z1857,Z1857⟩,⟨(R (R Z2661 u116 116) u123 123),Z5592,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4004 u76 76),Z7179,(R (R Z269 u14 14) u38 38)⟩,⟨Z1193,(R (R Z4773 u38 38) u76 76),Z1193,Z1193⟩,⟨Z2035,Z5214,Z2035,Z2035⟩,⟨Z2907,Z5690,Z2907,Z2907⟩⟩,⟨⟨Z493,Z4204,Z7377,Z493⟩,⟨Z1469,(R (R Z4906 u14 14) u84 84),Z1469,Z1469⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5300,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3337,Z5821,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),Z4432,(R Z7558 u82 82),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z4997 u14 14),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5499,Z2454,Z2454⟩,⟨Z3574,Z6767,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R (R (R Z6999 u28 28) u52 52) u116 116),Z35⟩,⟨Z1072,Z4666,(R (R Z7817 u52 52) u116 116),Z1072⟩,⟨Z1919,(R Z5120 u84 84),Z1919,Z1919⟩,⟨(R Z2769 u125 125),Z5612,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4064 u14 14),Z7221,(R u7 Z306 7)⟩,⟨(R Z1232 u72 72),(R Z4814 u76 76),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2068,Z5232,Z2068,Z2068⟩,⟨(R u57 Z2943 57),(R Z5713 u38 38),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4240,(R (R Z7442 u52 52) u116 116),(R (R Z572 u28 28) u44 44)⟩,⟨Z1554,(R Z4925 u14 14),Z1554,Z1554⟩,⟨Z2313,Z5427,Z2313,Z2313⟩,⟨Z3386,Z5855,Z3386,Z3386⟩⟩,⟨⟨Z794,Z4482,(R (R Z7610 u52 52) u116 116),Z794⟩,⟨(R Z1735 u38 38),(R Z5017 u14 14),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u108 Z2498 108),(R Z5521 u38 38),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3616,(R (R (R Z6804 u52 52) u82 82) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R (R Z7051 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1101,Z4724,Z1101,Z1101⟩,⟨Z1963,(R (R Z5143 u38 38) u84 84),Z1963,Z1963⟩,⟨(R u126 Z2813 126),Z5639,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4103 u14 14),Z7267,(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z4844 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z5252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z5740 u38 38),Z3071,Z3071⟩⟩,⟨⟨Z647,Z4340,(R (R Z7477 u52 52) u116 116),Z647⟩,⟨(R u127 Z1589 127),(R Z4959 u14 14),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2377 126),Z5448,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z6455 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z859 u82 82),(R Z4515 u38 38),(R Z7646 u28 28),(R Z859 u82 82)⟩,⟨Z1760,(R Z5044 u14 14),Z1760,Z1760⟩,⟨(R u121 Z2544 121),(R Z5540 u38 38),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3665,(R Z6840 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z165,Z3947,(R Z7130 u28 28),Z165⟩,⟨(R u7 Z1143 7),(R (R Z4753 u76 76) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R Z5174 u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,Z5664,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z424 65),(R Z4150 u84 84),(R (R Z7305 u52 52) u116 116),(R u65 Z424 65)⟩,⟨Z1378,(R Z4877 u76 76),Z1378,Z1378⟩,⟨(R u108 Z2164 108),Z5272,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3207 126),Z5770,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4390,(R (R (R Z7520 u52 52) u82 82) u116 116),(R Z704 u94 94)⟩,⟨Z1638,(R Z4977 u14 14),Z1638,Z1638⟩,⟨(R u107 Z2428 107),Z5468,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,Z6740,Z3512,Z3512⟩⟩,⟨⟨(R Z964 u84 84),(R Z4543 u38 38),Z7712,(R Z964 u84 84)⟩,⟨Z1797,(R Z5067 u84 84),Z1797,Z1797⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z5568,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,⟨Z3754,Z6871,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,Z6941,(R u65 Z23 65)⟩,⟨Z1046,Z4640,Z7776,Z1046⟩,⟨Z1871,(R Z5105 u84 84),Z1871,Z1871⟩,⟨Z2719,Z5596,Z2719,Z2719⟩⟩,⟨⟨Z290,(R Z4022 u76 76),Z7191,Z290⟩,⟨Z1200,(R Z4778 u76 76),Z1200,Z1200⟩,⟨Z2048,Z5218,Z2048,Z2048⟩,⟨(R (R Z2925 u116 116) u128 128),Z5695,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4211 u38 38),Z7387,(R Z515 u43 43)⟩,⟨Z1485,(R (R (R Z4910 u14 14) u38 38) u84 84),Z1485,Z1485⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5305,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3352,Z5826,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),Z4448,Z7567,(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R (R Z5002 u14 14) u38 38),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5504,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3591,Z6780,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,Z7011,(R u1 Z39 1)⟩,⟨Z1076,Z4682,(R (R Z7825 u52 52) u116 116),Z1076⟩,⟨Z1923,(R Z5124 u84 84),Z1923,Z1923⟩,⟨(R u62 Z2774 62),Z5625,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4074 u14 14),Z7232,(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z4822 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u72 72),Z5237,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u57 Z2947 57),(R Z5726 u38 38),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4248,(R Z7447 u28 28),(R Z620 u14 14)⟩,⟨Z1559,(R Z4930 u14 14),Z1559,Z1559⟩,⟨Z2325,(R Z5432 u38 38),Z2325,Z2325⟩,⟨Z3413,Z5863,Z3413,Z3413⟩⟩,⟨⟨(R Z808 u72 72),Z4490,(R (R Z7616 u52 52) u116 116),(R Z808 u72 72)⟩,⟨Z1743,(R Z5030 u14 14),Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z5526,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z6811,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7074,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R (R Z4737 u14 14) u76 76),Z1112,Z1112⟩,⟨Z1969,(R Z5149 u84 84),Z1969,Z1969⟩,⟨Z2821,Z5645,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z343 7),(R Z4112 u14 14),Z7273,(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z4852 u38 38) u76 76),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5256,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z5745 u38 38),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z679,Z4348,(R Z7489 u82 82),Z679⟩,⟨(R u127 Z1597 127),(R Z4963 u14 14),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2386 126),Z5452,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R (R (R Z6561 u28 28) u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z880,(R Z4526 u38 38),Z7661,Z880⟩,⟨Z1764,(R Z5049 u14 14),Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z5546,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3706,Z6849,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3978 u76 76) u84 84),Z7146,(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z5180 u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2865 127),Z5668,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z440,(R Z4164 u84 84),Z7320,Z440⟩,⟨(R Z1391 u123 123),(R Z4884 u76 76),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2180,Z5285,Z2180,Z2180⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z5775,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4400,(R Z7533 u82 82),(R u7 Z713 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z4983 u14 14),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u107 Z2432 107),Z5481,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3521,(R (R Z6746 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z969,Z4557,(R (R Z7725 u52 52) u116 116),Z969⟩,⟨Z1814,(R Z5071 u84 84),Z1814,Z1814⟩,⟨Z2613,Z5574,Z2613,Z2613⟩,⟨Z3759,(R (R Z6876 u52 52) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,Z6965,(R u65 Z27 65)⟩,⟨Z1053,Z4650,(R (R Z7785 u52 52) u116 116),Z1053⟩,⟨(R Z1894 u38 38),(R Z5110 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2741,(R Z5602 u38 38),Z2741,Z2741⟩⟩,⟨⟨(R Z294 u72 72),(R Z4034 u76 76),Z7196,(R Z294 u72 72)⟩,⟨Z1207,(R Z4800 u76 76),Z1207,Z1207⟩,⟨(R Z2054 u38 38),Z5223,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2930 u116 116) u128 128),Z5700,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),Z4216,(R Z7406 u82 82),(R u107 Z538 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z4915 u14 14) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5418,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3372,Z5835,Z3372,Z3372⟩⟩,⟨⟨Z765,Z4462,Z7581,Z765⟩,⟨Z1706,(R (R Z5007 u14 14) u38 38),Z1706,Z1706⟩,⟨(R u108 Z2481 108),Z5511,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3604,Z6786,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7022,(R u1 Z43 1)⟩,⟨Z1080,Z4698,(R (R Z7846 u52 52) u116 116),Z1080⟩,⟨Z1954,(R Z5130 u84 84),Z1954,Z1954⟩,⟨(R u62 Z2787 62),Z5629,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4084 u14 14),(R Z7248 u28 28),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4827 u38 38) u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2083,Z5242,Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z5730 u38 38),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z628,Z4322,Z7463,Z628⟩,⟨(R Z1577 u63 63),(R Z4934 u14 14),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2344 u125 125),Z5438,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,Z6009,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),Z4501,Z7622,(R u1 Z817 1)⟩,⟨Z1751,(R Z5034 u14 14),Z1751,Z1751⟩,⟨(R u57 Z2521 57),Z5530,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3639,Z6820,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R Z7083 u82 82),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z4741 u14 14) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1974,(R Z5154 u84 84),Z1974,Z1974⟩,⟨Z2829,(R Z5653 u38 38),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z392 1),(R Z4130 u84 84),Z7280,(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z4856 u38 38) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,(R Z5262 u38 38),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5761,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z689,Z4360,(R (R (R Z7499 u52 52) u82 82) u116 116),Z689⟩,⟨Z1614,(R (R Z4968 u14 14) u38 38),Z1614,Z1614⟩,⟨(R u126 Z2393 126),(R Z5458 u38 38),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,(R Z6717 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z917,(R Z4531 u38 38),Z7675,Z917⟩,⟨(R Z1787 u43 43),(R Z5058 u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2570,Z5559,Z2570,Z2570⟩,⟨Z3712,Z6857,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3989 u76 76),Z7155,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z4763 u76 76) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z5187 u84 84),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2874,Z5681,Z2874,Z2874⟩⟩,⟨⟨(R Z462 u14 14),(R Z4176 u84 84),(R Z7333 u28 28),(R Z462 u14 14)⟩,⟨(R u90 Z1424 90),(R Z4890 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5289,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3317,Z5780,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),Z4412,(R (R (R Z7544 u52 52) u82 82) u116 116),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z4987 u14 14),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2437 127),Z5488,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3527,Z6753,Z3527,Z3527⟩⟩,⟨⟨Z982,Z4562,(R Z7742 u28 28),Z982⟩,⟨Z1825,(R (R Z5091 u38 38) u84 84),Z1825,Z1825⟩,⟨(R Z2635 u52 52),Z5579,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3764,(R (R Z6899 u52 52) u116 116),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z6911,(R u1 Z15 1)⟩,⟨Z1023,Z4578,(R Z7756 u28 28),Z1023⟩,⟨(R u108 Z1849 108),(R Z5097 u84 84),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2655,Z5588,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3998 u76 76),(R (R Z7165 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z4770 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z5210,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z5687,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4200,Z7364,(R u90 Z485 90)⟩,⟨Z1450,(R Z4899 u76 76),Z1450,Z1450⟩,⟨(R u107 Z2228 107),Z5296,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3327,Z5817,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z736 71),Z4429,(R Z7552 u82 82),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),(R Z4994 u14 14),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2443 127),Z5495,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3545,Z6758,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,Z6986,(R u65 Z32 65)⟩,⟨Z1064,Z4658,Z7809,Z1064⟩,⟨Z1903,(R (R Z5116 u38 38) u84 84),Z1903,Z1903⟩,⟨Z2758,Z5609,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4052 u14 14) u84 84),(R Z7210 u82 82),(R u7 Z302 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z4809 u76 76),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2062,Z5229,Z2062,Z2062⟩,⟨(R u57 Z2940 57),(R Z5710 u38 38),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z557,Z4235,Z7428,Z557⟩,⟨(R u62 Z1515 62),(R Z4922 u14 14),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2306,Z5424,Z2306,Z2306⟩,⟨Z3382,Z5847,Z3382,Z3382⟩⟩,⟨⟨Z783,(R Z4472 u38 38),Z7599,Z783⟩,⟨Z1726,(R Z5014 u14 14),Z1726,Z1726⟩,⟨(R u108 Z2491 108),Z5517,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3613,(R Z6797 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,Z7042,(R u65 Z65 65)⟩,⟨Z1088,Z4712,Z1088,Z1088⟩,⟨Z1960,(R (R Z5140 u38 38) u84 84),Z1960,Z1960⟩,⟨(R u126 Z2807 126),Z5635,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4099 u14 14),Z7262,(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z4836 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z5248,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3020 57),(R Z5736 u38 38),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,Z4331,(R (R Z7472 u52 52) u116 116),Z641⟩,⟨(R u127 Z1583 127),(R (R Z4955 u14 14) u38 38),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 Z2351 62),Z5444,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z6307,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z853 65),Z4508,(R Z7633 u28 28),(R u65 Z853 65)⟩,⟨Z1757,(R Z5040 u14 14),Z1757,Z1757⟩,⟨(R u121 Z2538 121),(R Z5537 u38 38),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3653,Z6834,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z162,Z3915,Z7112,Z162⟩,⟨(R u7 Z1135 7),(R (R Z4748 u14 14) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R Z5170 u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2852,(R Z5659 u38 38),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z418 65),(R Z4142 u84 84),(R (R Z7290 u52 52) u116 116),(R u65 Z418 65)⟩,⟨Z1372,(R Z4864 u76 76),Z1372,Z1372⟩,⟨(R Z2160 u44 44),Z5269,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3192 62),Z5766,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4380 u38 38),(R Z7513 u82 82),(R Z701 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4974 u14 14),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2405,Z5465,Z2405,Z2405⟩,⟨Z3505,(R (R Z6729 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z938,(R Z4539 u38 38),Z7699,Z938⟩,⟨(R u107 Z1793 107),(R Z5063 u84 84),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2586 u52 52),Z5564,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3737,Z6866,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,Z6921,(R u65 Z20 65)⟩,⟨Z1038,Z4622,Z7769,Z1038⟩,⟨(R u108 Z1859 108),(R Z5102 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2663 u116 116) u123 123),Z5593,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4006 u38 38) u76 76),Z7182,(R Z270 u38 38)⟩,⟨Z1195,(R Z4774 u76 76),Z1195,Z1195⟩,⟨Z2036,Z5215,Z2036,Z2036⟩,⟨Z2908,Z5691,Z2908,Z2908⟩⟩,⟨⟨Z496,Z4206,Z7383,Z496⟩,⟨Z1470,(R (R Z4907 u14 14) u84 84),Z1470,Z1470⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5301,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3339,Z5823,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),Z4438,(R (R (R Z7559 u52 52) u82 82) u116 116),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z4998 u14 14),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z5500,Z2463,Z2463⟩,⟨Z3575,Z6772,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7003,(R u1 Z36 1)⟩,⟨Z1073,Z4668,Z7818,Z1073⟩,⟨Z1920,(R Z5121 u84 84),Z1920,Z1920⟩,⟨(R Z2770 u125 125),Z5613,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4066 u14 14),Z7222,(R u7 Z317 7)⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R Z4815 u38 38) u76 76),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2070,Z5233,Z2070,Z2070⟩,⟨(R u57 Z2944 57),(R Z5714 u38 38),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z599,Z4242,(R Z7444 u28 28),Z599⟩,⟨Z1555,(R (R Z4926 u14 14) u38 38),Z1555,Z1555⟩,⟨Z2316,Z5428,Z2316,Z2316⟩,⟨Z3388,Z5857,Z3388,Z3388⟩⟩,⟨⟨Z800,Z4484,Z7612,Z800⟩,⟨Z1739,(R Z5018 u14 14),Z1739,Z1739⟩,⟨(R Z2504 u128 128),Z5522,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3617,(R Z6805 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3868,Z7062,(R Z87 u82 82)⟩,⟨Z1102,(R (R (R Z4733 u14 14) u76 76) u84 84),Z1102,Z1102⟩,⟨Z1965,(R (R Z5144 u38 38) u84 84),Z1965,Z1965⟩,⟨(R u126 Z2815 126),Z5640,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4106 u14 14),Z7269,(R u7 Z340 7)⟩,⟨(R u90 Z1317 90),(R Z4846 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2117 121),Z5253,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z5741 u38 38),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z649,Z4342,Z7478,Z649⟩,⟨(R u127 Z1592 127),(R Z4960 u14 14),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2380 126),Z5449,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3449,(R Z6495 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z868,(R Z4516 u38 38),(R Z7647 u28 28),Z868⟩,⟨Z1761,(R Z5045 u14 14),Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z5543,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z6841 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z166,(R (R Z3974 u14 14) u76 76),(R Z7131 u28 28),Z166⟩,⟨(R u7 Z1145 7),(R (R Z4754 u76 76) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z5175 u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2859 127),Z5665,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4152 u84 84),(R Z7308 u82 82),(R u65 Z427 65)⟩,⟨Z1379,(R Z4880 u76 76),Z1379,Z1379⟩,⟨(R u108 Z2173 108),Z5273,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5771,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z705,Z4392,(R (R Z7523 u28 28) u82 82),Z705⟩,⟨Z1640,(R Z4979 u14 14),Z1640,Z1640⟩,⟨Z2429,Z5469,Z2429,Z2429⟩,⟨Z3515,Z6741,Z3515,Z3515⟩⟩,⟨⟨(R Z966 u84 84),(R Z4544 u38 38),(R (R Z7716 u52 52) u116 116),(R Z966 u84 84)⟩,⟨(R u107 Z1799 107),(R Z5068 u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z5569,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z3756,(R (R Z6872 u52 52) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R Z6950 u82 82),(R u65 Z24 65)⟩,⟨Z1047,Z4642,(R (R Z7780 u52 52) u116 116),Z1047⟩,⟨Z1885,(R Z5107 u84 84),Z1885,Z1885⟩,⟨Z2731,(R Z5598 u38 38),Z2731,Z2731⟩⟩,⟨⟨Z291,(R Z4024 u76 76),(R Z7192 u28 28),Z291⟩,⟨Z1201,(R Z4780 u76 76),Z1201,Z1201⟩,⟨Z2050,Z5219,Z2050,Z2050⟩,⟨(R (R Z2926 u116 116) u128 128),Z5696,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4212 u38 38),(R (R Z7401 u28 28) u82 82),(R Z518 u43 43)⟩,⟨Z1487,(R (R Z4911 u14 14) u84 84),Z1487,Z1487⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5307,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3353,Z5829,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),Z4451,Z7572,(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R (R Z5004 u14 14) u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2478 u64 64),Z5506,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3593,Z6782,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R (R Z7014 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z1077,Z4688,(R (R Z7830 u52 52) u116 116),Z1077⟩,⟨Z1951,(R Z5125 u84 84),Z1951,Z1951⟩,⟨(R u62 Z2777 62),Z5626,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4076 u14 14),(R Z7238 u28 28),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),(R Z4823 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2080 u72 72),Z5239,(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨(R u57 Z2948 57),(R Z5727 u38 38),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4316,(R (R (R Z7451 u28 28) u52 52) u116 116),(R Z621 u14 14)⟩,⟨Z1564,(R Z4931 u14 14),Z1564,Z1564⟩,⟨Z2332,Z5433,Z2332,Z2332⟩,⟨Z3422,Z5864,Z3422,Z3422⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),Z4491,Z7618,(R (R Z809 u72 72) u76 76)⟩,⟨Z1744,(R Z5031 u14 14),Z1744,Z1744⟩,⟨(R u57 Z2515 57),Z5527,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3623,Z6812,Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,Z7076,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R (R Z4738 u14 14) u76 76),Z1118,Z1118⟩,⟨Z1971,(R Z5150 u84 84),Z1971,Z1971⟩,⟨Z2825,Z5647,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),(R Z4114 u14 14),Z7275,(R u7 Z344 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z4853 u38 38) u76 76),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5258 u38 38),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z5747 u38 38),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z680,Z4354,(R Z7492 u82 82),Z680⟩,⟨(R u127 Z1598 127),(R Z4964 u14 14),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2388 126),(R Z5454 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,Z6577,Z3472,Z3472⟩⟩,⟨⟨Z883,(R Z4528 u38 38),(R (R Z7665 u52 52) u116 116),Z883⟩,⟨Z1766,(R Z5051 u14 14),Z1766,Z1766⟩,⟨Z2556,Z5547,Z2556,Z2556⟩,⟨Z3707,Z6850,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z3979 u76 76) u84 84),(R (R Z7150 u52 52) u116 116),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z4758 u76 76) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R Z5181 u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2866 127),Z5669,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z444,(R Z4170 u84 84),Z7326,Z444⟩,⟨(R Z1392 u123 123),(R Z4885 u76 76),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2187 u122 122),Z5286,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z5776,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4403,(R Z7539 u82 82),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z4984 u14 14),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5482,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3522,Z6749,Z3522,Z3522⟩⟩,⟨⟨Z971,Z4558,(R (R Z7732 u52 52) u116 116),Z971⟩,⟨Z1818,(R Z5088 u84 84),Z1818,Z1818⟩,⟨Z2629,Z5575,Z2629,Z2629⟩,⟨Z3760,(R (R Z6881 u52 52) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3821,Z6976,(R u65 Z28 65)⟩,⟨Z1054,Z4651,Z7786,Z1054⟩,⟨Z1898,(R Z5111 u84 84),Z1898,Z1898⟩,⟨Z2744,(R Z5603 u38 38),Z2744,Z2744⟩⟩,⟨⟨(R Z295 u72 72),(R Z4038 u76 76),(R (R Z7200 u52 52) u116 116),(R Z295 u72 72)⟩,⟨Z1210,(R (R Z4802 u38 38) u76 76),Z1210,Z1210⟩,⟨Z2055,(R Z5224 u38 38),Z2055,Z2055⟩,⟨(R u57 Z2933 57),Z5702,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4224,(R (R (R Z7409 u52 52) u82 82) u116 116),(R Z540 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z4916 u14 14) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2295,Z5419,Z2295,Z2295⟩,⟨Z3373,Z5839,Z3373,Z3373⟩⟩,⟨⟨Z776,Z4464,Z7582,Z776⟩,⟨Z1712,(R (R Z5008 u14 14) u38 38),Z1712,Z1712⟩,⟨Z2482,Z5513,Z2482,Z2482⟩,⟨Z3608,Z6787,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7024,(R u1 Z44 1)⟩,⟨Z1081,Z4699,Z1081,Z1081⟩,⟨Z1955,(R Z5131 u84 84),Z1955,Z1955⟩,⟨(R u62 Z2790 62),Z5630,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4090 u14 14),(R Z7249 u28 28),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4828 u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2089 57),Z5243,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5732 u38 38),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z629,(R Z4326 u38 38),Z7465,Z629⟩,⟨(R Z1578 u63 63),(R Z4935 u14 14),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2345 u125 125),Z5439,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,Z6077,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),Z4502,Z7624,(R u1 Z823 1)⟩,⟨Z1753,(R Z5036 u14 14),Z1753,Z1753⟩,⟨(R u57 Z2522 57),(R Z5532 u38 38),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,Z6823,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R Z7084 u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4744 u14 14) u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1975,(R Z5155 u84 84),Z1975,Z1975⟩,⟨Z2831,(R Z5655 u38 38),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z398 1),(R Z4132 u84 84),(R (R Z7281 u52 52) u116 116),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z4857 u38 38) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2141,(R Z5263 u38 38),Z2141,Z2141⟩,⟨(R u62 Z3181 62),Z5762,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z691,Z4362,(R Z7501 u82 82),Z691⟩,⟨Z1620,(R Z4969 u14 14),Z1620,Z1620⟩,⟨(R u126 Z2394 126),(R Z5459 u38 38),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,Z6719,Z3498,Z3498⟩⟩,⟨⟨Z919,(R Z4532 u38 38),(R (R Z7676 u52 52) u116 116),Z919⟩,⟨Z1788,(R Z5059 u84 84),Z1788,Z1788⟩,⟨(R Z2581 u52 52),Z5560,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3713,Z6860,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3990 u76 76),(R (R Z7156 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4764 u76 76) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),(R Z5188 u84 84),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,Z5682,Z2878,Z2878⟩⟩,⟨⟨(R Z464 u26 26),(R Z4180 u84 84),Z7334,(R Z464 u26 26)⟩,⟨(R u90 Z1433 90),(R Z4891 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5290,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3319,Z5781,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),Z4414,(R Z7546 u82 82),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z4988 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2438 107),Z5489,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3528,(R Z6754 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z4564,(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z992 u28 28) u52 52)⟩,⟨Z1831,(R Z5092 u84 84),Z1831,Z1831⟩,⟨(R Z2637 u52 52),Z5581,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,(R Z6903 u82 82),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37197 ok37197)
