import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s35969 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8191291225207982391364) (lf 90117)) (node (lf 55528357437477) (lf 105563585773592) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 8634085132875273601078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 909804095509348364) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79790579942186610048679940) (lf 3391851) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90673421238057828838834188) (lf 94568469332008) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448523) (lf 8855419050058031251528) (lf 14027448523) (lf 14027448523)) (node (lf 893029) (lf 6125057705276382412822) (lf 893029) (lf 893029))) (node (node (lf 10134659219) (lf 125353386082328) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1008923974744932438) (lf 12282388643) (lf 12282388643)) (node (lf 14967038151) (lf 5682263782215928414216) (lf 14967038151) (lf 14967038151)) (node (lf 2023603) (lf 7453223284083444187168) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 1080963975187660854) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148527) (lf 1080992560946429992) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321435) (lf 999900281473581064) (lf 15101321435) (lf 15101321435)) (node (lf 3293449) (lf 7674728331454972461094) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 123151745089560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 8412616119798322495546) (lf 14027399367) (lf 14027399367)) (node (lf 127008828350631) (lf 8191029990041315360788) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 3506545) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 900814493943660588) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 8486511200076538052698) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 828759098526138390) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312389) (lf 109961632866376) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 1080989265364385892) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950551) (lf 828744803935240200) (lf 16711950551) (lf 16711950551)) (node (lf 16712130743) (lf 891800691847708704) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 1008911878707740736) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 7379562415175108132908) (lf 106115221553312) (lf 106115221553312)) (node (lf 12986944728738600452128) (lf 8191264170624869285896) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277077) (lf 7674737340853250474026) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 1116992771199516696) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107553867) (lf 8634103149472806371386) (lf 6107553867) (lf 6107553867)) (node (lf 136355549855972) (lf 7453232284685629177876) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 647179) (lf 3219847) (lf 647179) (lf 647179)) (node (lf 16040452263) (lf 1035927980323160118) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1071931486360158216) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 7453376400973216923670) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870385950048390) (lf 131951865454704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1107986675685277846) (lf 1008906378532012072) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825607806998102042) (lf 7674566185375712411656) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007675) (lf 828759099465662500) (lf 1007675) (lf 1007675))) (node (node (lf 35736342700049) (lf 1117002667811340360) (lf 35736342700049) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 8634103141776224976940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 7674512144379207122956) (lf 7181475939) (lf 7181475939)) (node (lf 3244321) (lf 8191264192615101841456) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 1026930672914726936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315529797) (lf 8412724209487914467392) (lf 7315529797) (lf 7315529797)) (node (lf 131407411962027) (lf 7674737328758622568468) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 117656804573195) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 981890282352754752) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810581) (lf 101166881873968) (lf 1810581) (lf 1810581)) (node (lf 16175177937) (lf 7453250302382673575962) (lf 16175177937) (lf 16175177937))) (node (node (lf 10404369013426501148682) (lf 837764098019508268) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 94905178124558541550665770) (lf 1116998268757737512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305051) (lf 765686707604766728) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 7453250308979743342630) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1035951066443415563) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 8043645207327418089526) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134604253569890156580) (lf 7305631306099873546252) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195179) (lf 999910180299456586) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3211583) (lf 8191291226307494019142) (lf 155655)) (node (lf 11611185315) (lf 123155772080152) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 9150611981338590085174) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238163494748198) (lf 7453376395475658784780) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 79791760605869320014209030) (lf 3539307) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 109961632350248) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 9150593976835685220424) (lf 13893198023) (lf 13893198023)) (node (lf 15906726117) (lf 7453223278585886048278) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 131950455947288) (lf 14161207443) (lf 14161207443)) (node (lf 12416606373) (lf 1008926173768187994) (lf 12416606373) (lf 12416606373)) (node (lf 14430036119) (lf 6493920521460625080328) (lf 14430036119) (lf 14430036119)) (node (lf 135255098540210) (lf 7453232291282698944544) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 121506840682637) (lf 963872583899070522) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732417495893667069982) (lf 7896026213243641315372) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070935) (lf 909801896486092808) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 7674755353052736733222) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 131948911853592) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512009) (lf 9150485882748046737466) (lf 13490512009) (lf 13490512009)) (node (lf 9076870067985174806694) (lf 828750302298767380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3020038157) (lf 3473779) (lf 3020038157) (lf 3020038157)) (node (lf 7449485359) (lf 1026915283510263852) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 9150666047623862812768) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090855) (lf 101165136592918) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 30238247673875) (lf 119857237516378) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 1080992563899269226) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040009) (lf 7674521149379438624776) (lf 2040009) (lf 2040009)) (node (lf 16577781975) (lf 8191237162221244547104) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375596055) (lf 1053947874981527616) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 7896107278036934131756) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 5534689831825006821388) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 101166881423408) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 981886979388424216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 9150639005135377612858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549839560) (lf 7305703368091958116372) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1302667) (lf 3441021) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 864793393506025530) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 936830094608564244) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171728) (lf 8781559988681230073878) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13745439023113) (lf 100064886702120) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 1116992771199516712) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 7231862342004387381256) (lf 122610245066955) (lf 122610245066955)) (node (lf 893021) (lf 882806693040783396) (lf 893021) (lf 893021))) (node (node (lf 10625612834976808763408) (lf 1026938372113596502) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11953940559313576148996) (lf 9150620983040286703660) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772459235) (lf 6124994649384040972300) (lf 15772459235) (lf 15772459235)) (node (lf 3227941) (lf 114361557975102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1008923970718318616) (lf 1417261) (lf 1417261)) (node (lf 12249124504285399777292) (lf 8855464081656258527296) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1071986469458690218) (lf 8781559987581718446100) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5435957257) (lf 10469179403) (lf 5435957257) (lf 5435957257)) (node (lf 105564995961004) (lf 1053947876390813760) (lf 105564995961004) (lf 105564995961004)) (node (lf 1761367) (lf 114361558327376) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 936849887898239002) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 102814874558611) (lf 1008900883591462956) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550815914) (lf 1053952271081603112) (lf 12550815914) (lf 12550815914)) (node (lf 15101304989) (lf 7674611221371986198536) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 7453277330577507614758) (lf 3252619) (lf 3252619))) (node (node (lf 6644097059) (lf 1035953265466703883) (lf 6644097059) (lf 6644097059)) (node (lf 56630151012419) (lf 8412616117599299239990) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789605) (lf 738667308863750156) (lf 15369789605) (lf 15369789605)) (node (lf 3326251) (lf 909834881834975294) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3326271) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 131951865233432) (lf 15369281669) (lf 15369281669)) (node (lf 1477224663142154308) (lf 7379562422871689527354) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16577847527) (lf 8781559983183671934988) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 3285391) (lf 109960357789828) (lf 109960357789828)) (node (lf 130304007577765) (lf 125354795368488) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 8855473093253559795784) (lf 16040714439) (lf 16040714439)) (node (lf 15906676909) (lf 7305658333195195957270) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 10470121512) (lf 1220629) (lf 1220629)) (node (lf 12349489316) (lf 1080983767806247002) (lf 12349489316) (lf 12349489316)) (node (lf 135804653068487) (lf 7305577260705321746440) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147495) (lf 7231916398394055458848) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889489084556) (lf 1035930175722176523) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1441187619047702576) (lf 9150404810258172526636) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967038159) (lf 7674728314962298044424) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 909828291207708714) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 900814488306286616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646789) (lf 8265123232001670463546) (lf 1646789) (lf 1646789)) (node (lf 16712081639) (lf 7674566191972782178324) (lf 16712081639) (lf 16712081639))) (node (node (lf 774704907278172292) (lf 3375481) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243495) (lf 1116987276057837612) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 9150666049822886068324) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 936849887629803542) (lf 16175194343) (lf 16175194343))) (node (node (lf 84022336846697872777953286) (lf 125354795655268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 837764092583575592) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189259) (lf 7305604282303086018568) (lf 52233044189259) (lf 52233044189259)) (node (lf 206716307161204) (lf 8191264183819008819232) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14966595743) (lf 963880280480464968) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 8265105209906579554348) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 6124985642184786214924) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490073) (lf 936849889374634032) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 1053944574500093976) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053955576127045770) (lf 8265042170506912530496) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 109412288176133265261609034) (lf 936849887495585812) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (node (lf 62125695672337) (lf 1008908581582143546) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 909811795379175450) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792661942320) (lf 6493992588950267789338) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1261021641035644936) (lf 109960491499560) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136352328261814) (lf 981886979388424232) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 6272640657369000624136) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1941725) (lf 1071957877390688292) (lf 1941725) (lf 1941725))) (node (node (lf 123705863954589) (lf 1080981567373705302) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369576645) (lf 7084387493895012302902) (lf 15369576645) (lf 15369576645)) (node (lf 15504007363) (lf 7453160222693544607756) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 936856486981271620) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 1035951066443415576) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376005711) (lf 9150666030031676768320) (lf 6376005711) (lf 6376005711)) (node (lf 1941613) (lf 7453178242589612261398) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 100064618266648) (lf 1204243) (lf 1204243)) (node (lf 131954281685164) (lf 981894680399265864) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232641372183) (lf 999906877268279364) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007715) (lf 7453367395972985421850) (lf 1007715) (lf 1007715))) (node (node (lf 120409073868947) (lf 1080958477897957420) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816283967642) (lf 1080981565829988392) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034767) (lf 7453277314084833198088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 1053968763756265483) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 8265105215404137693238) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369543845) (lf 7453232280287582666764) (lf 15369543845) (lf 15369543845)) (node (lf 3178801) (lf 936857579513495614) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 56627600613411) (lf 102258474024984) (lf 56627600613411) (lf 56627600613411)) (node (lf 13490512069) (lf 9150449853951027707962) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 7231799298206673846292) (lf 16577781927) (lf 16577781927))) (node (node (lf 221195) (lf 3408241) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 136349911810088) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465225) (lf 8855446079352376918102) (lf 5436465225) (lf 5436465225)) (node (lf 62129856929871) (lf 828755799991205910) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 151734014066692) (lf 100066028249142) (lf 151734014066692) (lf 151734014066692)) (node (lf 12349374612) (lf 1053965468576858208) (lf 12349374612) (lf 12349374612)) (node (lf 9076798001593970114710) (lf 8781316786604770230280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 882806692772347936) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 1116994971498381370) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 8264979109117012951084) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 7674737322161552801800) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 7305793452179133595690) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1116987273641295896) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 9150566947541339553850) (lf 14027399305) (lf 14027399305)) (node (lf 16175112393) (lf 7674584206371291693076) (lf 16175112393) (lf 16175112393))) (node (node (lf 139275) (lf 3473785) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 963870386285101110) (lf 11879702695) (lf 11879702695)) (node (lf 131956429430990) (lf 909801899371872264) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943847) (lf 7305793441184017317910) (lf 16040943847) (lf 16040943847))) (node (node (lf 100615985488019) (lf 128653330538602) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 837769590141796392) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 828750301493461000) (lf 52232909840411) (lf 52232909840411)) (node (lf 2040055) (lf 7453232293481722200100) (lf 2040055) (lf 2040055))) (node (node (lf 999887088878043286) (lf 1035937874518523976) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14161600707) (lf 8855419034664868462636) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 666609714825691148) (lf 15101206689) (lf 15101206689)) (node (lf 3277083) (lf 7674728336952530599984) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715875) (lf 1008911876090232856) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436432453) (lf 8855337980866691924032) (lf 5436432453) (lf 5436432453)) (node (lf 131407546245323) (lf 7453367392674450538516) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695919) (lf 9060024331) (lf 1695919) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 1080966175620202554) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728709) (lf 101166076616740) (lf 1728709) (lf 1728709)) (node (lf 132507192107185) (lf 828753601236353050) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 32437673615379) (lf 126450682626059) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638576115755) (lf 900825483422728232) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 7453232278088559411208) (lf 1810525) (lf 1810525)) (node (lf 2015470) (lf 7674737337554715590692) (lf 2015470) (lf 2015470))) (node (node (lf 1008911880453079196) (lf 1035947767908483083) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026930679425286276) (lf 8633913996089433210934) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8634112179769926238370) (lf 6272586616372495335436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375401) (lf 936857586492899398) (lf 3375401) (lf 3375401)))) (node (node (node (lf 22541666230281) (lf 3408231) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538393350181) (lf 1117018059967332376) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731147) (lf 8855401035659521736776) (lf 7449731147) (lf 7449731147)) (node (lf 7315742765) (lf 828750302432985110) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812127763) (lf 117656804573208) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 1053952274437324872) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 7305541231908302716936) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811059) (lf 8781559990880253329434) (lf 811059) (lf 811059))) (node (node (lf 8043618171440365453450) (lf 1008906381149601846) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244535) (lf 1026943867054456872) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 882806691161735176) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178761) (lf 891803990382592038) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 10469310488) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 9150548930943806783542) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808365639) (lf 7674638245168773726220) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359031) (lf 7453376426261984362564) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 8781587035567761784900) (lf 155653)) (node (lf 55528088969221) (lf 109961632350232) (lf 55528088969221) (lf 55528088969221)) (node (lf 8486466157489772093574) (lf 8855446061760190873654) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 65427854647335) (lf 7305793435686459179020) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 79791760533807327459983364) (lf 3441003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 100066027552808) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 9150566955237920948296) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 6272631657866327261206) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 126452897726488) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1026938373254447190) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 5903624711100845686792) (lf 16577716439) (lf 16577716439)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230797) (lf 1116992772206690358) (lf 121506572230797) (lf 121506572230797)) (node (lf 34638576148511) (lf 1117024657037197352) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321431) (lf 1071957875511640072) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 8191237165519779430438) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 125351036780568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 8486403096093294919738) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941351) (lf 6272586620770541846548) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 963864888726962220) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 9150621008329054142554) (lf 6510223433) (lf 6510223433)) (node (lf 13503521126143666798638) (lf 7305703369191469744150) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1286293) (lf 109961632899144) (lf 1286293) (lf 1286293)) (node (lf 34638307581975) (lf 1117018062383415396) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711868617) (lf 7231799291609604079624) (lf 16711868617) (lf 16711868617)) (node (lf 2023655) (lf 909815090625626144) (lf 2023655) (lf 2023655))) (node (node (lf 4228112411) (lf 1008911878976176192) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 8781559980984648679432) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162391) (lf 7674755355251759988778) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 864793387331960856) (lf 1400875) (lf 1400875)) (node (lf 7181295691) (lf 9150611983537613340730) (lf 7181295691) (lf 7181295691)) (node (lf 131956832239816) (lf 7674593213570546450452) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 385055) (lf 3375485) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1053942378832674870) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 666609718516678668) (lf 5839151171) (lf 5839151171)) (node (lf 8855513644349823500462) (lf 7674737329858134196246) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963870386419851398) (lf 136349911933048) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 1026920777309929512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 8191075019440519381000) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007725) (lf 792723698531827748) (lf 1007725) (lf 1007725))) (node (node (lf 53328528744465) (lf 981902375571374166) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 8855464070661142249516) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 8191020978444014092300) (lf 6778806339) (lf 6778806339)) (node (lf 3277089) (lf 107764488110142) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 8633913991695816810634) (lf 1035937872303685656) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436383245) (lf 8486511185782886891584) (lf 5436383245) (lf 5436383245)) (node (lf 131407411765419) (lf 8191246162823429537812) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 123154362793995) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 1008911880117026880) (lf 132503030849709) (lf 132503030849709)) (node (lf 1613973) (lf 101166881923120) (lf 1613973) (lf 1613973)) (node (lf 16175177905) (lf 7674611231267590848538) (lf 16175177905) (lf 16175177905))) (node (node (lf 85232590957989897410068490) (lf 864785695515344940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665754) (lf 963880277192015912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810651) (lf 7231889363602151653384) (lf 1810651) (lf 1810651)) (node (lf 3187075) (lf 7674611237864660615206) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 1053965467167572064) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 8265006136212335362102) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 7453205258689818394636) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244331) (lf 999913478834339920) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3244351) (lf 8781587036667273412678) (lf 155659)) (node (lf 15369281699) (lf 125354795368472) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 9150620988537844842550) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911075) (lf 7674737324360576057356) (lf 16040911075) (lf 16040911075))) (node (node (lf 9195012228) (lf 3162479) (lf 9195012228) (lf 9195012228)) (node (lf 130303739125925) (lf 117658213859368) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 8486529204579442917448) (lf 14966972619) (lf 14966972619)) (node (lf 15906726061) (lf 6272640665065582018582) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 136348502523928) (lf 12013756563) (lf 12013756563)) (node (lf 12416606357) (lf 1026940572277702746) (lf 12416606357) (lf 12416606357)) (node (lf 16577650839) (lf 828743704423596040) (lf 16577650839) (lf 16577650839)) (node (lf 991349) (lf 6494019613846566944800) (lf 991349) (lf 991349))) (node (node (lf 121506572181645) (lf 981886982677020730) (lf 121506572181645) (lf 121506572181645)) (node (lf 11732412989545260630046) (lf 8043600165833586163756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245099679) (lf 936823494652968968) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260685) (lf 8191264187117543702566) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 136347495235608) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 8265105217603160948794) (lf 14027399365) (lf 14027399365)) (node (lf 16175128805) (lf 7231844334202947633172) (lf 16175128805) (lf 16175128805))) (node (node (lf 3020005381) (lf 3506547) (lf 3020005381) (lf 3020005381)) (node (lf 3154468903) (lf 1035922482765021228) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 9150621013826612281444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194347) (lf 882806692101259286) (lf 16175194347) (lf 16175194347))) (node (node (lf 30238650343447) (lf 119857237549146) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578646) (lf 1117021360918298730) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950537) (lf 8191029983444245594120) (lf 16711950537) (lf 16711950537)) (node (lf 16577781943) (lf 7453376406470775062560) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858207) (lf 1080969472745799744) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 8043681230626878980140) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212065) (lf 5682263784414951669772) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293463) (lf 882806693846089776) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1008908577555300376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 9150666026733141884986) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 7453277320681902964756) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 3473789) (lf 1433739) (lf 1433739)) (node (lf 26941055115281) (lf 900822190525055034) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728659) (lf 720658412006014998) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171696) (lf 6272613645666841002010) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18143619768329) (lf 102263909990440) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622839) (lf 864793387331960872) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 7305649318299359805448) (lf 122610245066907) (lf 122610245066907)) (node (lf 892989) (lf 891813892295540772) (lf 892989) (lf 892989))) (node (node (lf 10625756950164884619280) (lf 1035945571099918422) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13490495683) (lf 8855491092258906521644) (lf 13490495683) (lf 13490495683)) (node (lf 15369789635) (lf 828744804203675660) (lf 15369789635) (lf 15369789635)) (node (lf 3309861) (lf 122058139484222) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 1117010363385823256) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9150611986836148224064) (lf 1695823) (lf 1695823)) (node (lf 1071986469458493610) (lf 8191291198819703324692) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288604689) (lf 10470121496) (lf 3288604689) (lf 3288604689)) (node (lf 131953275027628) (lf 1080969474155085888) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232641470535) (lf 111058526748734) (lf 52232641470535) (lf 52232641470535)) (node (lf 958563) (lf 999900282681540634) (lf 958563) (lf 958563))) (node (node (lf 120407060603027) (lf 1026915282369413164) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550815898) (lf 1080973869248479272) (lf 12550815898) (lf 12550815898)) (node (lf 1810589) (lf 828759097586614280) (lf 1810589) (lf 1810589)) (node (lf 3293443) (lf 101166210334758) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 1053967666459263076) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 8633977046484216512566) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 7453223273088327909388) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391789) (lf 936856480001851454) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 136349911810072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477224663142154248) (lf 8043645209526441345082) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040911047) (lf 6272568606372032331796) (lf 16040911047) (lf 16040911047))) (node (node (lf 13422895238) (lf 3309935) (lf 13422895238) (lf 13422895238)) (node (lf 130304007577741) (lf 126454307012648) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 9150639012831959007304) (lf 16040845519) (lf 16040845519)) (node (lf 1080994218402152620) (lf 7453232285785140805654) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1243006692703223812) (lf 94568470077484) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12349489300) (lf 1117012564825276506) (lf 12349489300) (lf 12349489300)) (node (lf 122609976533143) (lf 7453151213295266594824) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 7305703374689027883040) (lf 8121147479) (lf 8121147479))) (node (node (lf 990878240020267148) (lf 1035930178205564986) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047702560) (lf 7084387488397454164012) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14967038111) (lf 8191237149027105013768) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 936849888971980842) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 1008900880973791256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 8412697184591615311930) (lf 13490495625) (lf 13490495625)) (node (lf 16175128777) (lf 8191075026037589147668) (lf 16175128777) (lf 16175128777))) (node (node (lf 85771370446980) (lf 3408249) (lf 85771370446980) (lf 85771370446980)) (node (lf 7449468967) (lf 837769596718497846) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353737) (lf 9150666053121420951658) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058031) (lf 999900282413105174) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517438318590189256710) (lf 125354795688036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 900814488306286632) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 7453178234893030866952) (lf 51133398278219) (lf 51133398278219)) (node (lf 206716307161204) (lf 6272640672762163413028) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10671579287) (lf 981894679258415176) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 8855401020266358947884) (lf 14161584323) (lf 14161584323)) (node (lf 15101305041) (lf 6272559594774731063308) (lf 15101305041) (lf 15101305041)) (node (lf 3162395) (lf 891809487940730928) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 1080966172666970136) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173398212746) (lf 8412616123096857378880) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 109412288176133265261609002) (lf 909808493555859476) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695879) (lf 9059893259) (lf 1695879) (lf 1695879)) (node (lf 35737416572945) (lf 1026922980091658298) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698569923) (lf 792721503602212896) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792527724592) (lf 828752501724708890) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1261025489527685128) (lf 117656804573224) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1531963) (lf 1008908577555300392) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 828753600028393480) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1933532) (lf 909817289648881700) (lf 1933532) (lf 1933532))) (node (node (lf 123708011454621) (lf 1117010364392734806) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495621) (lf 7379535399074901999670) (lf 13490495621) (lf 13490495621)) (node (lf 15504007331) (lf 7674521151578461880332) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 999906881764573252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1053965465221333016) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 8265105225299742343240) (lf 7449747535) (lf 7449747535)) (node (lf 7584194667) (lf 6051252714582900473878) (lf 7584194667) (lf 7584194667))) (node (node (lf 1543675923) (lf 102263641554968) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1008916278163537992) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 999906877670932548) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007699) (lf 7453376403172240179226) (lf 1007699) (lf 1007699))) (node (node (lf 6862900449933387776138) (lf 837769595577647158) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575931) (lf 1117010363385823272) (lf 4362575931) (lf 4362575931)) (node (lf 53332690001951) (lf 7674638242969750470664) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1080990361923141643) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 8486466144289054965814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497435301) (lf 7453250294686092181516) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211569) (lf 936859778536783934) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 105557411561496) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 7896107285733515526202) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 7305586274501646270484) (lf 15503777959) (lf 15503777959))) (node (node (lf 352267) (lf 3441009) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 819749700650844204) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223439) (lf 9150611998930776129622) (lf 6510223439) (lf 6510223439)) (node (lf 62129856929839) (lf 7305676347593705472022) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 151734215417860) (lf 102265051504698) (lf 151734215417860) (lf 151734215417860)) (node (lf 1499191) (lf 1080987066341130336) (lf 1499191) (lf 1499191)) (node (lf 1843415) (lf 6124994647185017716744) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 891813892027105312) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 900825487650652224) (lf 2214846487) (lf 2214846487)) (node (lf 12953518256) (lf 8633913990591875072044) (lf 12953518256) (lf 12953518256)) (node (lf 53332555735073) (lf 8191246156226359771144) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178773) (lf 7453367404769078444074) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 864791188308672536) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 8486511182484352008250) (lf 14027399305) (lf 14027399305)) (node (lf 16711983305) (lf 828753600833699860) (lf 16711983305) (lf 16711983305))) (node (node (lf 253969) (lf 3506553) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 981884784794615862) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670280) (lf 909801899774525448) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040943823) (lf 7453367393773962166294) (lf 16040943823) (lf 16040943823))) (node (node (lf 118209782145171) (lf 128653330571370) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 864791188308672552) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961290) (lf 7231844327605877866504) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039993) (lf 6494019616045590200356) (lf 2039993) (lf 2039993))) (node (node (lf 1318945) (lf 1035937872303685643) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8486511174787770613804) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 7231790286609372577804) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293467) (lf 7453376415266868084784) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 1053947873035026456) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436432397) (lf 8265105220901695832128) (lf 5436432397) (lf 5436432397)) (node (lf 131407546245291) (lf 7674728321559367811092) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 927837191354269830) (lf 100064618266635) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 91882494582086001678942224) (lf 1116994972639232058) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728661) (lf 792724801734443046) (lf 1728661) (lf 1728661)) (node (lf 16175194321) (lf 7453232287984164061210) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738740763) (lf 126453166161960) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 963875879145439272) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321755) (lf 7674593206973476683784) (lf 6510321755) (lf 6510321755)) (node (lf 2015454) (lf 7674755351953225105444) (lf 2015454) (lf 2015454))) (node (node (lf 123158188531870) (lf 1117012563415990362) (lf 123158188531870) (lf 123158188531870)) (node (lf 1630279) (lf 8855274924974350483510) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 6493947545257412608012) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 999907981276201030) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133852274697) (lf 3424615) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 1117019159478976536) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 8265123239698251857992) (lf 6375989319) (lf 6375989319)) (node (lf 7584194661) (lf 7305631311597431685142) (lf 7584194661) (lf 7584194661))) (node (node (lf 3422740499) (lf 119855827861528) (lf 3422740499) (lf 3422740499)) (node (lf 1466531) (lf 1080973872201597000) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 7453115184498247565320) (lf 14967038163) (lf 14967038163)) (node (lf 111830139851395718072385586) (lf 6272631663363885400096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539877081226) (lf 1035927978913873974) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244511) (lf 1035951066443415592) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393488019486) (lf 891813890416492552) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211529) (lf 909818389160509478) (lf 3211529) (lf 3211529))) (node (node (lf 15235113123) (lf 94568469331992) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 8634058111277509328950) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808365607) (lf 882806691430170636) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408183) (lf 7674737355146901635140) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 7674755370644922777670) (lf 286725)) (node (lf 10773096719422698307588) (lf 117658213859352) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489704943750) (lf 8634103147273783115830) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219142) (lf 7453367388276404027404) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 79791760605864921497911300) (lf 3457387) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 102265050841128) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 8412724213885960978504) (lf 14966989007) (lf 14966989007)) (node (lf 892973) (lf 828752501456273430) (lf 892973) (lf 892973))) (node (node (lf 10403111059) (lf 128649974185991) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1080981568782991446) (lf 12550824099) (lf 12550824099)) (node (lf 14967038103) (lf 6051198663690790535176) (lf 14967038103) (lf 14967038103)) (node (lf 1859763) (lf 7231871362397781671968) (lf 1859763) (lf 1859763))) (node (node (lf 88521223348365) (lf 1116992772475125814) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 6863008545114027376684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 882780298319216648) (lf 15101321423) (lf 15101321423)) (node (lf 3178765) (lf 7453376409769309945894) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 126450682626072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646791) (lf 8633977048683239768122) (lf 1646791) (lf 1646791)) (node (lf 131407143297191) (lf 7453178241490100633620) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 981879287236476972) (lf 3288719399) (lf 3288719399)) (node (lf 7583965257) (lf 9150612004428334268512) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143398363182) (lf 7453277321781414592534) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220741) (lf 117658214260822) (lf 1220741) (lf 1220741)) (node (lf 65425170161703) (lf 1053968767111741542) (lf 65425170161703) (lf 65425170161703)) (node (lf 1843401) (lf 7305586267904576503816) (lf 1843401) (lf 1843401)) (node (lf 2023639) (lf 7305793446681575456800) (lf 2023639) (lf 2023639))) (node (node (lf 6375596059) (lf 1026926277217255488) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 8855301941074556616748) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323032608) (lf 8191291192222633558024) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211543) (lf 8191264189316566958122) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3539277) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 900822184887795736) (lf 32438747504683) (lf 32438747504683)) (node (lf 7181262915) (lf 9150620990736868098106) (lf 7181262915) (lf 7181262915)) (node (lf 136354878750920) (lf 7453250299084138692628) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (node (lf 35737416622121) (lf 1080963976596946998) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761491) (lf 666609718919331852) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 7674755344256643710998) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 136349911965816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107986675685179542) (lf 1035927976698888232) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610379350171) (lf 6272631650169745866760) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007709) (lf 7305703376888051138596) (lf 1007709) (lf 1007709))) (node (node (lf 53330676293657) (lf 981902375839809622) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899512387) (lf 9150611975841031946284) (lf 4899512387) (lf 4899512387)) (node (lf 7181492323) (lf 8781316788803793485836) (lf 7181492323) (lf 7181492323)) (node (lf 3326241) (lf 108863999754302) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 8633913990596238000266) (lf 1053952271081603096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124504285802479684) (lf 8634085138372831739968) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 129207851638955) (lf 7674755343157132083220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731785) (lf 126452897726475) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 1026926278626541632) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832672917) (lf 936845487368699952) (lf 14832672917) (lf 14832672917)) (node (lf 132507057660081) (lf 7453277323980437848090) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102815008792731) (lf 900814492534374444) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178115550791936065562) (lf 981894675969933352) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853149) (lf 7305676339897124077576) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 828759099599880230) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 1080987064931844192) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 8043681236124437119030) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382180388) (lf 6272631652368769122316) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260715) (lf 1071971072872398928) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 8191291228506517274698) (lf 286731)) (node (lf 11611185285) (lf 126454307012632) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 8855491097756464660534) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007367) (lf 7674755338759085572108) (lf 15504007367) (lf 15504007367))) (node (node (lf 109960357789828) (lf 3244399) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125901) (lf 119857237147688) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 8634103157169387765832) (lf 16040714443) (lf 16040714443)) (node (lf 16175177957) (lf 6494001593950499291158) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 136348770959384) (lf 14161240211) (lf 14161240211)) (node (lf 12013838485) (lf 1035947771532460122) (lf 12013838485) (lf 12013838485)) (node (lf 122609976631495) (lf 666607515802435592) (lf 122609976631495) (lf 122609976631495)) (node (lf 958565) (lf 7453250305681208459296) (lf 958565) (lf 958565))) (node (node (lf 720662262378037388) (lf 1008908580172857402) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 7305793433487435923464) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 7453277332776530870314) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 837764092583575576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399365) (lf 8634040099078023069754) (lf 14027399365) (lf 14027399365)) (node (lf 16711999717) (lf 7305631310497920057364) (lf 16711999717) (lf 16711999717))) (node (node (lf 9887652990688889487364) (lf 3539315) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 1053936881274535980) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 8855491123045232099428) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 891813891356016662) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47830836387863) (lf 123155772399712) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512780695877238806) (lf 1117024659453182064) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354475983048) (lf 6272586614173472079880) (lf 136354475983048) (lf 136354475983048)) (node (lf 16577650871) (lf 7674737335355692335136) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805829787) (lf 1116998269764829248) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 8265042159511796252716) (lf 6644359235) (lf 6644359235)) (node (lf 15101321425) (lf 5903624713299868942348) (lf 15101321425) (lf 15101321425)) (node (lf 3326231) (lf 891813893100847152) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 1026922976333217816) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 7896107289032050409536) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 891813891221798932) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 3506557) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 963872585308356666) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698602707) (lf 936831194120192022) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510795824) (lf 7453205266386399789082) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18143619751945) (lf 105562176487464) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184567) (lf 900822184887795752) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 7453223270889304653832) (lf 122610245001371) (lf 122610245001371)) (node (lf 761917) (lf 909828290805055524) (lf 761917) (lf 761917))) (node (node (lf 87046201075363972919787536) (lf 1035945568885194763) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 9150638997438796218412) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 7231799293808627335180) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 891820490707484740) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 33538393350187) (lf 1117012562409111576) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 8855491103254022799424) (lf 5436465227) (lf 5436465227)) (node (lf 1062978719843958954) (lf 6272586621870053474326) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436088337) (lf 9060024344) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880044) (lf 1116998271174115392) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 47834326425623) (lf 111058929401918) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007735) (lf 909811792090742810) (lf 1007735) (lf 1007735))) (node (node (lf 120409073885339) (lf 1035922479140667403) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550750362) (lf 1008923970718318632) (lf 12550750362) (lf 12550750362)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 1080989264223535204) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 8855337975369133785142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 6272640659568023879692) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 999906875724562494) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3375425) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 94560953106456) (lf 1368103) (lf 1368103)) (node (lf 1477224663142137864) (lf 8265006138411358617658) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040911015) (lf 6493929535256949604372) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 128653330300968) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 9150666034429723279432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999))) (node (node (lf 1243006692703223812) (lf 94568470110252) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101167016476820) (lf 1026943870812586080) (lf 101167016476820) (lf 101167016476820)) (node (lf 135804653068439) (lf 7674512142180183867400) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 7453277327278972731424) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489035404) (lf 1053944576715079738) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1441187619047604256) (lf 7379535393577343860780) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265145767599913156766) (lf 8781532959386884407304) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260687) (lf 999900283755282474) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1053936877918584856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 8634058113476532584506) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 7305649324896429572116) (lf 16711999689) (lf 16711999689))) (node (node (lf 94567463469188) (lf 3424633) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449600047) (lf 864791194482769974) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751240) (lf 666607519493423112) (lf 123159329751240) (lf 123159329751240)) (node (lf 16175194319) (lf 891795194289569814) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517546408279848181766) (lf 126454307012619) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 1053936877918584872) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 7674539163777948139528) (lf 52232909905995) (lf 52232909905995)) (node (lf 206716307161204) (lf 828753601907441700) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14966579355) (lf 1008916276754251848) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 9150548925446248644652) (lf 15235326147) (lf 15235326147)) (node (lf 15101304993) (lf 6493920523659648335884) (lf 15101304993) (lf 15101304993)) (node (lf 3195163) (lf 909823886718648368) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 1116994970222805016) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173196812426) (lf 8486403099391829803072) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 109412288176133265261412394) (lf 936830091722735636) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1433759) (lf 10470121479) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 1035930179346415674) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569875) (lf 101165808181280) (lf 14698569875) (lf 14698569875)) (node (lf 16175194349) (lf 7453223280784909303834) (lf 16175194349) (lf 16175194349))) (node (node (lf 1261025489527668744) (lf 123154362794024) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638710399019) (lf 1053944574500093992) (lf 34638710399019) (lf 34638710399019)) (node (lf 990912328639266970) (lf 7231871349203642138632) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16577847519) (lf 7305793448880598712356) (lf 16577847519) (lf 16577847519))) (node (node (lf 105563922088092) (lf 1008926172358901850) (lf 105563922088092) (lf 105563922088092)) (node (lf 125907571875973) (lf 8264979114614571089974) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442819) (lf 6051225687487578062860) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 1071964475802632260) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666164741) (lf 3539301) (lf 22541666164741) (lf 22541666164741)) (node (lf 33538124898317) (lf 1080987063388209176) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302214727) (lf 8412679177889687191624) (lf 5302214727) (lf 5302214727)) (node (lf 7315742821) (lf 6272613643467817746454) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812111379) (lf 109960223064088) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1026930676673052744) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 5460866824533992112136) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007667) (lf 7674755346455666966554) (lf 1007667) (lf 1007667))) (node (node (lf 8043492070650799079562) (lf 900819990092513334) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124077) (lf 1008926169741606952) (lf 4094124077) (lf 4094124077)) (node (lf 52232909938767) (lf 8781442887394336833544) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1117019159478976523) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 8634040096878999814198) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062975421309026468) (lf 792710504392294412) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244337) (lf 999910174259494974) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 109955994943512) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 8043681238323460374586) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526599) (lf 7453160227091591118868) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 3457393) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 837764099160358956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965263) (lf 9150621006130030886998) (lf 7583965263) (lf 7583965263)) (node (lf 62129856897071) (lf 7453250300183650320406) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10537312403) (lf 105563586355264) (lf 10537312403) (lf 10537312403)) (node (lf 34638307680295) (lf 1117015863360159840) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761481) (lf 6272568599774962565128) (lf 1761481) (lf 1761481)) (node (lf 2040055) (lf 909828290536620064) (lf 2040055) (lf 2040055))) (node (node (lf 4228128799) (lf 963875882433953856) (lf 4228128799) (lf 4228128799)) (node (lf 12953518240) (lf 8855274919476792344620) (lf 12953518240) (lf 12953518240)) (node (lf 1585320401457348688) (lf 8781541966586139164680) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195157) (lf 7674728333653995716650) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 900819985864507416) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646729) (lf 8634085135074296856634) (lf 1646729) (lf 1646729)) (node (lf 16712081609) (lf 7231871355800711905300) (lf 16712081609) (lf 16712081609))) (node (node (lf 385041) (lf 3539321) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 1008906382558887990) (lf 11745452199) (lf 11745452199)) (node (lf 131956429430984) (lf 936823497136144392) (lf 131956429430984) (lf 131956429430984)) (node (lf 16040943791) (lf 7674728322658879438870) (lf 16040943791) (lf 16040943791))) (node (node (lf 819742003734659206) (lf 131951865421936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 828762948696850582) (lf 900819985864507432) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357961242) (lf 7305631303900850290696) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007723) (lf 765702100767555620) (lf 1007723) (lf 1007723))) (node (node (lf 35736342749209) (lf 1053952273028038728) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161633475) (lf 8855446056262632734764) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 7674737344151785357360) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 129205167022243) (lf 1080969471201902616) (lf 129205167022243) (lf 129205167022243)) (node (lf 5033730061) (lf 8412679173491640680512) (lf 5033730061) (lf 5033730061)) (node (lf 130307900137643) (lf 8191237155624174780436) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1140957193) (lf 102263909990407) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 900825489059938368) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14161584277) (lf 792724802137096230) (lf 14161584277) (lf 14161584277)) (node (lf 16175194289) (lf 6494019610548032061466) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404224882845061103626) (lf 128652189450280) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576050203) (lf 1008911876090232872) (lf 34638576050203) (lf 34638576050203)) (node (lf 761947) (lf 8191102041038283653128) (lf 761947) (lf 761947)) (node (lf 1949918) (lf 6494019617145101828134) (lf 1949918) (lf 1949918))) (node (node (lf 123158188531868) (lf 1026943869403299936) (lf 123158188531868) (lf 123158188531868)) (node (lf 43435608825923) (lf 9150422830154240180278) (lf 43435608825923) (lf 43435608825923)) (node (lf 13134604257418382426180) (lf 693631312589963276) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522857) (lf 1071965575314260038) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926016521) (lf 3457383) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307651620) (lf 1117021358502264856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731143) (lf 8486484168583169130568) (lf 7449731143) (lf 7449731143)) (node (lf 925805) (lf 7453205264187376533526) (lf 925805) (lf 925805))) (node (node (lf 5570224147) (lf 123154362794008) (lf 5570224147) (lf 5570224147)) (node (lf 1466515) (lf 1117002669220626504) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 7674476113383164837896) (lf 14430134471) (lf 14430134471)) (node (lf 2023651) (lf 828752502127362080) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397525) (lf 1035927976698888203) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 1053965465221333032) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913148743045081579550) (lf 909828288926007304) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227913) (lf 7305793449980110340134) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 100066027552792) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 8855419040162426601526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 56631493189671) (lf 909828289194442764) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424567) (lf 8191246189211708604484) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 8191264204709729747014) (lf 548869)) (node (lf 88255274378863047984037892) (lf 119857237147672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 8855464076158700388406) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 7674728317161321299980) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 79791760605869319544422404) (lf 3506539) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577771) (lf 105563585773608) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 8634085142770878251080) (lf 16040730831) (lf 16040730831)) (node (lf 16175177963) (lf 7305649325995941199894) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013723795) (lf 128651921014808) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1117010365802020950) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 6124985639985762959368) (lf 16577650887) (lf 16577650887)) (node (lf 1728691) (lf 7305658338692754096160) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682645) (lf 900822189115768890) (lf 121506840682645) (lf 121506840682645)) (node (lf 11732417495893935505438) (lf 7379517379178834346028) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321375) (lf 891787497708175368) (lf 15101321375) (lf 15101321375)) (node (lf 3195149) (lf 7674737338654227218470) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 128649974317080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 8855337977568157040698) (lf 13490512009) (lf 13490512009)) (node (lf 135805189808295) (lf 6493974571253223391252) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1008900885000749100) (lf 4228259887) (lf 4228259887)) (node (lf 7584096337) (lf 9150621011627589025888) (lf 7584096337) (lf 7584096337)) (node (lf 13503516619794991923246) (lf 8191147084731138834454) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 117658214293590) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 1117019161895043174) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040033) (lf 7453160220494521352200) (lf 2040033) (lf 2040033)) (node (lf 2023607) (lf 7674728328156437577760) (lf 2023607) (lf 2023607))) (node (node (lf 4228112407) (lf 1035933476472012864) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 9150449846254446313516) (lf 5570601027) (lf 5570601027)) (node (lf 15101321437) (lf 8781587002582412951560) (lf 15101321437) (lf 15101321437)) (node (lf 3227927) (lf 8781559999676346351658) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 963872580610506776) (lf 58827831877675) (lf 58827831877675)) (node (lf 7181393995) (lf 8855491099955487916090) (lf 7181393995) (lf 7181393995)) (node (lf 136355549855944) (lf 7231916391796985692180) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688745) (lf 1116992773615976502) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794259) (lf 936830094205911060) (lf 1794259) (lf 1794259)) (node (lf 62129856716849) (lf 8191264178321450680342) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768341) (lf 100064618266664) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107986125593821334) (lf 1080963973643681832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733373595) (lf 828752500516749320) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007677) (lf 7453277329477995986980) (lf 1007677) (lf 1007677))) (node (node (lf 53330676293649) (lf 1008923973335646294) (lf 53330676293649) (lf 53330676293649)) (node (lf 6778593349) (lf 8855473077860397006892) (lf 6778593349) (lf 6778593349)) (node (lf 15504023779) (lf 5682272791614206427148) (lf 15504023779) (lf 15504023779)) (node (lf 3178789) (lf 111063023042622) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 8633913991695749628042) (lf 1080973869248479256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285802479628) (lf 8855446067257749012544) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1071986469458690250) (lf 8191264177221939052564) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288473609) (lf 10470088728) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 1035933477881299008) (lf 132504104607917) (lf 132504104607917)) (node (lf 120960373522580) (lf 114361558278224) (lf 120960373522580) (lf 120960373522580)) (node (lf 16174948529) (lf 909828290133966874) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407194837147) (lf 963864887586111532) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 1026930672914726952) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843421) (lf 7453250292487068925960) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 7305703377987562766374) (lf 3227907) (lf 3227907))) (node (node (lf 3422871587) (lf 1117015861950873696) (lf 3422871587) (lf 3422871587)) (node (lf 47834057990211) (lf 8265042165009354391606) (lf 47834057990211) (lf 47834057990211)) (node (lf 15369789637) (lf 828752500785184780) (lf 15369789637) (lf 15369789637)) (node (lf 3309867) (lf 891820483057057854) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 128653330300952) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 9150666024534118629430) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007335) (lf 8191264172823892541452) (lf 15504007335) (lf 15504007335))) (node (node (lf 109960357789828) (lf 3260783) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390243469) (lf 123155772080168) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 8855464086054305038408) (lf 14966972615) (lf 14966972615)) (node (lf 16175177901) (lf 828753600967917590) (lf 16175177901) (lf 16175177901))) (node (node (lf 7748434236364146507923) (lf 10470088744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 1053962170041974874) (lf 12416491669) (lf 12416491669)) (node (lf 122609976631447) (lf 7231790284410349322248) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 828759099197227040) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084564) (lf 1026922978950807610) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356162593) (lf 8855256905078282829868) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 7453367386077380771848) (lf 14967070879) (lf 14967070879)) (node (lf 3162383) (lf 882806693443436586) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 864785690750451736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 9150548933142830039098) (lf 114912455598217) (lf 114912455598217)) (node (lf 15504023753) (lf 7453205263087864905748) (lf 15504023753) (lf 15504023753))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 1080958479038808108) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595529) (lf 9150639028225121796196) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090799) (lf 909828289865531414) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447000599) (lf 123155772432480) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 819749693805658152) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 7231817306008113594376) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 7674755349754201849888) (lf 2039929) (lf 2039929))) (node (node (lf 10805829783) (lf 1116998270033264704) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 8412616112101741101100) (lf 13356277955) (lf 13356277955)) (node (lf 15101321377) (lf 6051198665889813790732) (lf 15101321377) (lf 15101321377)) (node (lf 3424537) (lf 909828291610361904) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 1035930175722176536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 8043681241621995257920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830516477995) (lf 909828289731313684) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 981886983817871418) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 909811794976522266) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 6272631660065350516762) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1261025489527685140) (lf 109960223064104) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711688377) (lf 963872580610506792) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 7674584199774221926408) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 14020074998952721350716) (lf 936849888569327652) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 106113677910173) (lf 1035945571368353878) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543875) (lf 9150666019036560490540) (lf 15369543875) (lf 15369543875)) (node (lf 15772475619) (lf 7305586270103599759372) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 909834889216999492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1026943867054456856) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 9150639008433912496192) (lf 5436465223) (lf 5436465223)) (node (lf 1071985919098699946) (lf 7305604289999667413014) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436219409) (lf 94567060045848) (lf 5436219409) (lf 5436219409)) (node (lf 131954281685166) (lf 963880281889751112) (lf 131954281685166) (lf 131954281685166)) (node (lf 65427317907527) (lf 936856482887630916) (lf 65427317907527) (lf 65427317907527)) (node (lf 974947) (lf 7305793443383040573466) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 1053936880133685292) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 1026938369496236072) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034775) (lf 7305703361494888349704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 891813892429758502) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 1117018060974129252) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8043744286519220420662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 828753600296828940) (lf 15906676901) (lf 15906676901)) (node (lf 3522861) (lf 909835981346619454) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 100059182333976) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455614661) (lf 8412580091001303466042) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 828744804740546580) (lf 16577781959) (lf 16577781959))) (node (node (lf 106507) (lf 3375473) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 131951865233448) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 62129856929895) (lf 8191102048734865047574) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1243006692703223812) (lf 100066028216374) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11946721428) (lf 1035951070067343456) (lf 11946721428) (lf 11946721428)) (node (lf 135804116066455) (lf 8191020976244990836744) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 101165807681568) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 1080966174479351866) (lf 1302559) (lf 1302559)) (node (lf 1441187618913386528) (lf 8043618180232095678508) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1843297) (lf 7453376393276635529224) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 909820588183765034) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1080958476085461016) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712329) (lf 8855419042361449857082) (lf 1712329) (lf 1712329)) (node (lf 16712081637) (lf 7453223277486374420500) (lf 16712081637) (lf 16712081637))) (node (node (lf 94568470126730) (lf 3449251) (lf 94568470126730) (lf 94568470126730)) (node (lf 11879702699) (lf 900819991501799478) (lf 11879702699) (lf 11879702699)) (node (lf 131955422773448) (lf 666607519896076296) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175194287) (lf 909809593067487254) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546408279781031942) (lf 126454307315814) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 1080958476085461032) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 6493974564656153624584) (lf 52232909905947) (lf 52232909905947)) (node (lf 25233924212) (lf 7305658340891777351716) (lf 25233924212) (lf 25233924212))) (node (node (lf 14966579351) (lf 1026930675263766600) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8265123224305089069100) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 828743704692031500) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 7305793455477668479024) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 900825483422728216) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 8633977051981774651456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288167125515646877738) (lf 7305793440084505690132) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695903) (lf 10470088715) (lf 1695903) (lf 1695903)) (node (lf 62125695639569) (lf 1053944577855930426) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810643) (lf 936836691275677728) (lf 1810643) (lf 1810643)) (node (lf 132507192107217) (lf 6272640667264605274138) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 123154631229480) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 1080966172666970152) (lf 34638710399003) (lf 34638710399003)) (node (lf 999919527894007962) (lf 7305658325498614562824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16510730462) (lf 7674728330355460833316) (lf 16510730462) (lf 16510730462))) (node (node (lf 123156108132508) (lf 1008926172627337306) (lf 123156108132508) (lf 123156108132508)) (node (lf 15369543813) (lf 8412553067204515938358) (lf 15369543813) (lf 15369543813)) (node (lf 15772442787) (lf 6125012663782550487052) (lf 15772442787) (lf 15772442787)) (node (lf 3326247) (lf 909835988728627270) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134925950981) (lf 3359079) (lf 40134925950981) (lf 40134925950981)) (node (lf 59926403964941) (lf 1117015860944044056) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 8634040106774604464200) (lf 6375989323) (lf 6375989323)) (node (lf 893035) (lf 6493974572352735019030) (lf 893035) (lf 893035))) (node (node (lf 3422724115) (lf 109960491499544) (lf 3422724115) (lf 3422724115)) (node (lf 1499315) (lf 1035937875927810120) (lf 1499315) (lf 1499315)) (node (lf 12618104422856248672278) (lf 7231754255613330292744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 811091) (lf 8191264180520473935898) (lf 811091) (lf 811091))) (node (node (lf 8043618172539944263818) (lf 963870384875814966) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362575917) (lf 1117012562409111592) (lf 4362575917) (lf 4362575917)) (node (lf 105784551419033653416149022) (lf 101164197068808) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707))) (node (node (lf 15235080355) (lf 1080992562758418538) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 8855401025763917086774) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 7453277316283856453644) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 1071967769371164734) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 119852807553048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 8265042167208377647162) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526567) (lf 7674521155976508391444) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 864785696924631084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412361) (lf 9150666042126304673878) (lf 53331750412361) (lf 53331750412361)) (node (lf 61030076833839) (lf 7674611229068567592982) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1220755) (lf 105563586388032) (lf 1220755) (lf 1220755)) (node (lf 34638307680279) (lf 1035953269090599012) (lf 34638307680279) (lf 34638307680279)) (node (lf 2040023) (lf 6493929528659879837704) (lf 2040023) (lf 2040023)) (node (lf 16712130791) (lf 936849888300892192) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612447) (lf 981890280943468608) (lf 6375612447) (lf 6375612447)) (node (lf 12953452704) (lf 9150422824656682041388) (lf 12953452704) (lf 12953452704)) (node (lf 1585320401457348640) (lf 7674755336560062316552) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227925) (lf 7453376411968333201450) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732508196) (lf 1008906378532012056) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1663051) (lf 8855446063959214129210) (lf 1663051) (lf 1663051)) (node (lf 1117024664420122824) (lf 7305658332095684329492) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 1026920781068402742) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 936823497538797576) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 8191237156723686408214) (lf 16040911055) (lf 16040911055))) (node (node (lf 963857191810515078) (lf 131951865233419) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1107986675685277862) (lf 981884780365135912) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584816600607743361050) (lf 7453205256490795139080) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 7453250307880231714852) (lf 1007707) (lf 1007707))) (node (node (lf 53328528793625) (lf 1080973870792310856) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 9150593961442522431532) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 7674755358550294872112) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3342687) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 1008916274136809496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6241787973) (lf 8265123235300205346880) (lf 6241787973) (lf 6241787973)) (node (lf 131407411962059) (lf 7453376399873705295892) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 109960223064075) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491159056) (lf 963875883843240000) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1810629) (lf 101166210834470) (lf 1810629) (lf 1810629)) (node (lf 132507191877809) (lf 765696603209416730) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404368998033136959498) (lf 136348502523944) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 32439015923739) (lf 1080969471201902632) (lf 32439015923739) (lf 32439015923739)) (node (lf 794717) (lf 6494019600652427411464) (lf 794717) (lf 794717)) (node (lf 16510730462) (lf 828755801064947750) (lf 16510730462) (lf 16510730462))) (node (node (lf 1335331) (lf 1035951068658057312) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 7379562420672666271798) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604257418382426148) (lf 7453178237092054122508) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162411) (lf 936859785516154954) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3359083) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307651596) (lf 1117024657037197336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 8634058121173113978952) (lf 7449862223) (lf 7449862223)) (node (lf 7584194605) (lf 8191075027137100775446) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570256915) (lf 123154631229464) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 981902376980660310) (lf 12550856883) (lf 12550856883)) (node (lf 14430134423) (lf 5534689829625983565832) (lf 14430134423) (lf 14430134423)) (node (lf 2023635) (lf 7305649331493499338784) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 1053942377691824182) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 1080987063388209192) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195735) (lf 936849886690279432) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260681) (lf 7453367402570055188518) (lf 3260681) (lf 3260681))) (node (node (lf 55528088969251) (lf 102265050841112) (lf 55528088969251) (lf 55528088969251)) (node (lf 8486430125394151096454) (lf 9150566945342316298294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 65428391780391) (lf 936849886958714892) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522871) (lf 8781541999571487998020) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p35969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ca414c0c70f1e1e4c45f88af0ef220a4041800707d9115e0528456a33b01bc15c80daa333068c04c9198a3370c8c85c519981f20c8c88a5197849e00440ae5195a2321f8a8c8c46d00c60ea48c8519380c6464620683eea31b4634063518fa1f602b2855d0ab018d46363c9911901091e663cc80c6a317018c0a58132a3131934224518786f207228c2c31b045940f62cc903c8ed3018c3b45145829645128c1c78f018d46068528220a2df45bc06348a5918e229437d517f8dce0bba8bec063047200fc040517b86ba0e123fad1190fe945e61d783fca2ef052c072823b054a42e28bac38f05bd45ce2cc84aaa2e3065c06a86a507121b14875c38d05dd42e603190eb10ba1f5410f8011000a42e2875c0630f021eac87550d9a1b208928b7c795101b2244406516d8dce0baa8b5c6e705e145a607c81a101360d74191815d229a43743db50c1802e031c8608764a2cf21743f3516580da06dc282813ea2c71b7481f482f902620ba8b0c6dd05dd457e407915d90ba1eea87dd0fb018d456e3c880c6a2b30d74861c0c72186057281ec0c7095640f43c75157807a018c072808322ab1e740895153a23607228a8c06301ba02b4041914fa2321e228a6c0f9026109261ae8248a297156c260856f0a792276037889ca293026c124514786ee0b241cb4803918e200a8a2c06301ca066c0e4813121ba1f028a1c8910fc94506125913f815a44f63f3885d0f1944ee14782e8a273027c1479108a26f22d440c5135857208b2399c7330e9e22cc46388c48fb7227c3ed5133819e438a44ec2b9113944c683c859e90ab231c42a512f884212da882d0dd0fc522d645b88b4a0e31e5c06347df8fbe41c416c480183ca4414851477787221ddc400512d83a60e7a895d09b07411e763ce88c10ef544a624380daa24f092c892c0c721821f82891c8bf0fbd4486028904aa23f07943008226a23b22bc3e8511b8f824466457877ca21b019c11d910ca22f052c0e4511580ca031c86d8136a227234440051118b72076a887c7e121ca0b6a886c03d01011e1e4608786a13f427c16d502b8df61d3c81588a2a2171e3c3ef80c702b6093a856c5df0df642b4435510980ae02c2883c09b00ce079487791058496440e3e7910191821f8286cd0d90fa143fe0e983a0a1fb019c87750fb8f1e22fc3c250d381c209ec16d476f809a013c0c9476d905e031c3b787988ec71f343ea87630eda1de441690d2a1f31e4c0634769818e1e3c3c987630ed21de441490d3a1a6021287bc0c707de1e4c87ac8af105143ce3e690eea1e31f5442e882ca1df079411050ed875213c41f950eb8102000c09850e980a2412286ad0d5018d439e05682d90f0e439646087f2a1c7013c04550e1814a120406d50dfa1b6031a86bd0d7018d437645787a6a1b71e9c86cc8af0f25435e3ca9067026143563cb82dd0fef1db43fb50d3800e0fba84dc09f030a426a868c8bf0f45427604080c7213a1de2867c8910f71433620b83d8a16b42d43e650cb834204c2864c8bf0f99431e46087b4904b22fc41250c5818e430e3da90c191821e4285fc7bd039542f607590bca15742ac3cb50bd8392031c84e87bc82ef02840bb50bb820204f23d4c7a911221f4a85cc131010242de3d190b5917e1de2859c1c92163044c3df90af91821e72856c8d1114541560529054a157087c854c76d0fa9429e026808a9103231c44050a58faa031c3b6879682f702840bd50a383ca087a0bdc10502f5428616c909f818e1fc484ec8bf0f1d426e02a80b0913b07ac11647718ee2227284cc0530119425e050817a8fff1ac43ac47758eea1ffa84ac1f503ee1c22849c7110e61421e8438800a1230bdc189508b8e9e168484588c4902b416401b47778eee2052847c3930656423640a87f991a21fe2845c8c710c54226097832a914f229c37d47b18e3a1d623b9c7730f61214e4688852a10f2344458484d91a22132842c2e501b5176601880330bb1420e0fd82bf04c1420638d812f09ed41fe15e8260a0fb1cc483dc59d20f322d445b8864a0ef07bc0f6836ea0eb144c286810ea0730edc81c5073814a12241db8456a0e322fc3f8506f891e06dc2898594a0db035c0eb506b80e20ffc39483fca0d320ac833c8910f5141961ff90638c1a185c384506185f20c4282fc0cd01a600da82ec70d0bca416e3a7886f116e232282cc1ef03e21c2282bc07109120ff282ac48b08ad414e0d781d4a0a3124c06d504f890a41360d88594a09701ac045504980d610ec04750478b62411624284baa0870bbc06a81d8a08301ac047443580d610d4047503f87320bba81ec8bf108d40ee38e87230c7d40e60528489089d40de2db8752a06b16a43a945ab8362075c2d58752a06702941d89032885f120c0388417075e0ffa046c06b085e0232819c481089d40c6241842307f940be26784d10e0e40b418848178e9e0e4446288c7102d40b6108820b006d40ae46888c2a05307cc12f50278e161ccc2ef9025916621b6463886c895b12b406d47358e161c4c39a5023821a05d239bc70b0e6d4086385901f8e2a1cd280ecaeb06e62b6280dcaeb06ee2aba80cc4c9099600da5c0c6791701405e33f82cf0da540563a082f506f20dcc1b050138ab61cfc2b784c10a75403e251900e88cb19f42af8464a023087411f47318e161cc2807c3e50821) (ReplayFast.packedGroup 6 0x3adc03382a5047602647e381e501ce06841f4814b0292200479143e98f4e068407381e5013208ec152806707d22f42202c5f107b10fa607c81a101ce079404c823b054a019c01e910d0ef222fc3b087a30f9a442c00b8133044211ac1d183e909d23fbc03884048f4f039c0f2823b054a1ecc3d38f2297a3394c5e89107049617dc3f187e1115e23043be87910fe6020404480c705b601041f18be097a309ac8e8440580ce2f4420287790bee22fc8794bd181020224020840722f23fa23d3c14b01f2068404c806702be1edc3da88af11821df43d387d10f221efc04080892316088406381cb00820f842fb849f17a11ece0d080e703ca026411d82a500ce1ecc0a488019ca6061484d87c704d23fd412587e111821e443f991b505b220047f947b381f2068407381e501320a943d9824b0fc622bc3be910d22fa394c8e8c30f1ea51ece073809904d2426c729910d0ef222fc3d9815e971702645c54bfd8aae2ff47b48f611ab23b6c749809b06ba068c07c91d102b9477e3f088c123bb20241c351db861e3ce28ecc7c71f15442604d809f049e09340f1826922123ce28e8c0f90346039c1ae809b054e1edc3da87b9115e2304448879f0f7e1f94127824d000a09a48e88f09029646aa8e8d09b1c82052408951cf81f2068c1ae809b054e473c0ae45758aea04dc3d5916fa39a0e2a2bac57522de0e2a8e7c06301361edc3dc88af11221e9c3f2914d049a052c0a482691e12426c7204bfd8aae019c1588bfd064639c47528d271d3a02640d1823b06ba079412787e30fc21f9c45788c110ba1df43e8879110121eec11085f7239e3b1c8e88e7d23ab0e3c1c351d1834606c48e8838d03aa474e04c818502ba03d470e51d185620e1a8e7c0e7018e11ac8da847b08fe3b141c38ec11d9210bc1c78ebb1cfa0104042840723931b6c8bdc5b909752ff6158806717fa34cc7728ee11ce2039c11d809b03ca069c8bb90a321723b343e88149115e38943f1909b04d2092a5fec2b10132068c5fe81a30562027c7c68e9d1ace45dc11d80e71e1a42e40a48e45030a0154059515f83ba2fee2da87528f8f06c42d781d68aaf2fec2ab87c71ed23d846ac8edb1be20a9c04d913f86ba039c01d826f227e09328aec2a7070d20061c685b903b91f1e19191cf1ce1155e5fd880117f6155c04c81a30f8e3da47b08df1054e0d74137880f04991f1e0d1809900ce0ac43e38d711f1a3a946fb835d03ca03e406e803b049e1f8c3f088af11821d9c3d387d10f22005c09b8227018e0e8c1f484e90bee11ac7dd8c0180e210123e3c2b1034602643e38bfd86ba079459fc24f101f1f84460880907151f1e0d18e9d1ace37cc8bb823b01ce3c3459f915d03460ac4073823b217205247228f9122ee3c3401d806701323e9440785b91f4646d43c7830f117e3cfc3e381e104f60812407cfa5101e0ac403381a301322ff48cc846b0ae211ec2388c011f3e3e8c8eb841f09752ff62ba856f018e30043c791d7117e300c3c282cf01592cfe07c82b100ce068c04c852f071a203c7d281b10b5e2cfc2ca84e9071204dc86e880a901f03e41588067034602641c4880b101e22bc42e87a70f2e04dc2ba80c697f73dec7da8eed1f2e362475b8e0100ce0a9404c81e50476039c0d080f9007609bc12591070fc61f842fb88af11821d9c3be87910fe6005c04280c705b60f141ee8be189422f467f48fef085e3fca2abd1d50aae200676d8d331dca377c7708067056208ec04b826f1001155e8ea91c90132068c8e981a301320ac42ab8f8d1d4a0d740f280f91717058c8a1824e8aaf0ac403381a317160e345e8823b01ce472c5fd8df301f245dc01d8f0d0aae16bc1c4880b115e1df43d38085026e101c274873b0a592cfe033846b091e124c86c8f9f0c023e9a2abc557167d2f460d180991ace349c1ae917b01f2457c0b14b8b8562068c04c8b8b17c22f4411d8bfb01f2057c3da88c110120e225e8cd6706ba0db45e84be1871e2f845fd80f917fa3c348aec1b1220716bc0ed4bfd8562019c0d1809906ba45725fdc2b100ce026474e8dd106ba428c137910304992f8615881a3013208ec1648d671a4e0d7407c91d09717155c5fd8be123ae2ff41678b8b0d160a6a8ebc6ab0eb947568ea8edb064639c28eac0990346473c8e9cf691ec23a4c6f882a706ba03e413791d182c609348a1d1430f71473e04c82b106463a946938e9d1ba2039c1ae81e5007609bc89f824ea3933b9c7e391c523923dc28e6c85d101d472e1588067034645ec8e590a2a3930ac403381a301323e4475791c906ba03e48aed0a302c645743ea51cb8fa222bc40551c99f5e08ec6be45578aae471e37f875aa38b3dc41918eae9077204c41d51c3917e1eca8e0c09701c209ec8dfc045015946f605081b5235946ee0d780daa37307ac1095125a24a093a047c06b00a2023a8dbc633011d46d60778471018d46ce026904a8f2b1e54063516980ce45a28d8c429011d46be24180daa35b121406d5185827a007404547a191221e823c9c063018e018c3c988af0f4e461409851ab871e07228d4c09b2229469e41287788edb018c04e876d2321469603784210c36100a8c4c3a92311436686c80c6a3470aac8514837918220da8d0c0a3056e036a229c0a508a5467e03180c70f1e22fc3bc8085000a460286dc0c721b6)) (q (ReplayFast.packedGroup 6 0x10060388400880701c420143fd80e20ff2063c3b720ad02460298434811b02443be8f7b1f6a3bb47cb8067054a02640f2878f1e46066407587ed1c0209bc12587e10fce230442e87910f1a031c05680390076011c0468d888fdb3ed43c78f231dda06647cb80991d4a36243d987ed1ca51f7e3ef824a8fdb0404075806d027a05040db8ff50fda1fce1358f53061e3f1a3f6c1e5054a019c12587e111821e4406387cd88f614247f747b381d603d40a6803d0fd91e3e7cb81e51dda02647da82a51f76394c3c78e0101c209bc02191408f1f3eec7298eed1d4a36247da81af1f2e01b40a1878f034a14147fa478f807a08ec07380f503ca026415280670a1214147f78fc11fe91df604887f30efa1e3c7728d711ed23e346fb809903460ac41ae81e501ba093c3f3885d0f763ebc8bc90a31c9609cc1878f468f1f0a9c3c787b31db634cc6ef8ee11d9a08ec04b826f03ca092c3e6904e8f670a9c04c81a30f66383c6b38df31e1a039c11d803b071e43bc8738e4504f63cfc1878f90a177454c0404e0f80ce068c04c82a700da0d740f290f3049e04f40a087e1036e23043c890bb01ce031c8858e0f08f6142470450bb854e453467d47b381320a9c7b08d59227e37c23c7c7b31dc23d846b3823b01ce019c0d180991f7639140d782a700da04f40a18031003a042408390bb03c23cfc7c885090a1614147cf87091f4a11ec063873b0bd21e3c1a88213117e0e3413487f105b142ee11d80e700ce068c04c803d01ea0a9c28485051f3e3e947e0c47b018e46043c78791117e23043bc8765010a0f7c00b47b39f760a9c04d87b31c4a3b6c6998ddf007a0794073826f22811ece7dd81af054e01b40d1835d0f6604f415381e521e51ece04d8df11c8209bc07a87b29f7706bc78ac06d21751df63f980910efa3b946b88f691f1a02640d1835d00c60ac40f2824f0fc21f9c460885d0f221eec8868f1501ca031c8bc8e4b020201b409e8141036e3f0423d85091f7545e604c80f502b9443603681af21e604f23bec7f301221df47708f611ace02640d1806704764434786838f21de45e472251978baa00da8bcc10100aa0e3c153806d17a20502899c30f1e7d44360d78f6100da050c886838d1f22076c2908350a21b06bc036813d003a050c11d8067034602641538bd181ce027c28485051f3e3e9423d8bd121413cae01e80e70fdb455488647b5913e1fb23bec7f301221df403687b500ce07947958d331d9a44cc7128101027a050477381b71dee0674073809b054e45e446087e1049609ac8c2c30f1da945e63c880c708f61424779515d80aa02ca899c38f033a43be073814d22a64432795c1e500ce026c153806d03460d7412787e111821e44404913321de040409e8141036e45e407380c722ba0e3c798847b0a123caa8aec1a322b945e60d182a723aa34fa899c2a703ca03d43d350ef854e026c0f2835d049e1f8446088090346475471747b581360a9c76d8f0903460d741c791dd11821ed43f09196a1cb05343dcd03103911df63f980910efa1ee23e8c0e722191df60f281af054e01b409e8143003a00cc07881010f4e38943be81ab0fa11df6699803d0476039c0f2809b054e027c036877d17a2092a3e8c5051ded1df60f2806701361f8c3f088af11821d9c3be87d10f22005c04290ef018e0f7c20385f708d60ffc77947b981223b6c0d7806d027a03c400e835d0346026c153809f02ba1ee444887e5049a2f4613480b48167027c05947f3812201b43f98ee51ed23e3404c81a306ba0ac40f2824f0fce21743dd8bd10f4e03d48728e4a97fb01b40d7813c97a30264078815c8fe702441538bfd0fe63b8404c83e91e1a03ac1c78ea51be62f44028c03900a23cfc11b827b21cd4396899813c8fe70a9c036809b03ca0fa475290e51bbe3b34137824b0fc223043f9904f046e3b54028808aa29b0384885c26f2145439615381e521e601b48728237027a44cc04580510f4e03d471b50f381e21e9a872c2a7013607941ae824f0fc2230440481a321ca09bc8ea8de2a1cb0a9c04d835d049e1f8446087f3209e378c07090a381360d7412787e710ba1e343d380030159413e15380eb071e0b623d3c09b03460d743d34bfd854e3d8476d809b03460d741f48f0901d63a946f8826f17fa0932818c09b0f861efc44888c10fca1ed48cb4ea5809a2f46036808a8f9b43943f043e980da06bc8c2409187d21f347bd8fb51dda20047cb408d9fd201ac048808d083a3fcc2378fee900346cc7008801167f44847a94801854a02640f2826f04961f9c42e878d01c246fa3e6c7cd1dca3da47c68ea50fab02640d1835d056207941918b3e8f9b0a9c8d9880117a23b8474e8df30132068c07c8323093b12743cbd1211e7d1276070806700d6078411b827b008a087c3ea87cd10ba22fc3cb876b0f561fc40638017026e0b6c1d183e7093a13a47cf90311f452f46153809b03ca2f447388dd103460d74070826f049e2ff63f3885d0f1a1eec056800302b91e9e3d3824e97a30c8c0f2809b00ce0a9c5e88ddf04de092c3f188af0fa2428c11b8be1a096014476a4bd18646069c0f2809b054e0d7459f4801854e3d8476d8e931be2026c0d1835d01f209bc3d9c24d0f4f1f9c42e87bb02b91e8e0d18067064645322abc5b1209d0fa62ab8bfd1ef63ed47768f971b12) (q (ReplayFast.packedGroup 6 0x8ec79f91211acd0466046824d10023b843d38df3093a3e5c18d87971ace3e4401d80e1034602641528067023242a43c09071010a11ac20384991f4612d425b85b11f4a11fc36d8fa68233068c152831b043e089400881e11e7e442c01d80e101320a9403390ed0232456a876c03b01c243b43bd8119a15e046289ac509084a100a876d0ed0109442e1878e448f2f1e5c07082a5008a078413d821f0f9e441e3c380ac893b3e5c0d1809906360cf474e80f9093a359c11d831b01c20a940d1809901f212746b390b90292391401d90e71f6b019c10f87d32152419c3c09071026e11ac2748085002e101c1f083a307fa3e7a24ec2a50939200612682a50f4e023418d81e51002377c137824b0fc6447410f823704763b548908d329dcb4474707480183ca0a9477287e30fca4474406821f04763ed44008d889f6b0a941ae81a307153b96127824b06ba09bc70047a7849a02343d38ee49f1b052c6fb4ee586362f467da8ee503463e343f9c35d055a079440747a7a366093404687a71dc23e5c6b381a30fe63c341c78e4b1c8a0c6c7cb823b054a3e445e8821f21cf07848994bd1871e1f4c40683888fe70a9411d80e70fe606bc7cb81a30132019c18d87b31c8a03d401e90e703c23cfc02b8f91220e089483f90a921de1e040ed8085071a0d342038bd10a59441e02b80e7220e43e488c80852216427c88fc2690169442e20385f70d8a442639d8646a20f06bc877834903b543be2d785b91f4a11c47d150ed88d617dc20383e31f3e142420150e78f66391401e80e704760a94033821f0f9e42a43c0907108d602143b2840707460f748718f9e8fe73e5c0d1831b1d3a42e40a48e450f6701540c280b28f4f093415291b3011a0c6c0f287a721ce36247768f2304761ecc7078e530f9e44043f9824aa1cf0794152831b21ce08ec69f8d33071e0d747a38809849e440440450e783ca0a9418d8e0f0f9e1f4c880880d049e0d74766838f033a0e22872c72d067d1e9e0f282a506361e9c6c4823b1c1e1f3c880824b04d209ac8658f52a1c714241fe47a783ca0a9418d90e3046e08ec6a68d3300ae02cc0c287a701ea344a871c1e5054a383c3e79101049e092c1ae826904d63b54865c0570169203e407824e868b03d482b433d867a1c041a24f69a1e20fba126c08d06363b6c7bd8f611ed20d7415681a3219637c4137880f0499432e76d8f7b03463d84156835d1ed2023418d91b31ab2039c8718f09071e0e1486588091c82440412781e31e720c3c7b850e39db6473c74981af03460d7487290e3030a3902872c2ad03aa44241c687e5101a0e12871cedb01ea068c156835d02ba45bc3dd479380de1e4a2bac1ab0ae9436623f9170a197066487247df85461f7a851c2ad214542ee04b90e6a107019c8c0507f80ce4362832c07120c91db623a876c8ec701a43b15057855a1e9a124c09b049140a62389172a0470a9c8ba48d1813a4622467c2b123312336034911e919711dc87648c781ea455a462c09722a1230603591b6917f01c48d848b780e246ba457c19b2315229e0cd9176913f11bc8c948958556441a042c063010902060318080810f018c043408380c6020a044c0630111195639e86548caf1cf432b46538e7a194a328c73d0ca1150639f85408a771cfc29d45e18e1a17822f1c70d0bc5057604c815c843f019c10f424b8136092a0afc09902bd058e04c816287df01a41f740ad812e02b21f6c06907d90fce03483f287e301a41f8416181320582111c0670445089e03382268443019c110422580ce089209bc065026d04ce0328132826b019409a413180ca04c2232c4a708c9093e04d824e8893027422443618e820d8229fc73f0a7d14f639f853c86cb1d041b243638e820d8a126c09b0499179638685e48bbb1c342ee45df8e1a177a449c06d21c5224645b88a690f722dc43d484f916e213a3fec8b70ff91ebe45b87ae90df22dc437488b918e231241fc8c7107d1fae46387ea8ecf22bc3b347c9915e1f223cfc8af0f3d21a645f91828ec322fc3b04835917e222a40fc8bf1069207640f881c8fdf207c3f747dd903e1f72433c86910cd21464348850908721a4421483390d220ca442c89f110921f644f887c9083227c4204831913e20c2438c89f10e11dae468876a90ff234443f487791a221da409c8131129217e409885e9097204c425485d90ba224a3e5c85d0f95216e448885a8f8722443e1476591821d92411c8c110451d3e467874e919323343a748c5918a1d3a461c8c30e9d22b6465874e915723243a746fb915a1bea454c8ab0df5228e45486fa8ed7228c37d40178ed6005a3b3c767002d1d963b280168ec31d8400b4fc181ca018c85d4f4786ba068c15683849c97018c0cc80e7029a08ec01e90ba9c1f019c8d14df781f201948654d71833245e23f6c48323491f9e03791348fc31cfc8a547918146420a3c7c0a320fd113e052844e816b027c05a422d80de08b2228c0a508a111560528454846b01bc11a423180de08c2117c06f045d08ce037823284cf028c133425f8146097a130c0a304c1098e05182628efb028c8144265814609921ffc07107fd04f6036813c828701b40a1414580da0512049c06b012502c604f80b0816f027c05b414180da050209fc06d027d10d6050902282eb02840ba4173814205ca0bcc0a102f1) (ReplayFast.packedGroup 6 0x39a6036846b013e06bc06d82bb21720624905800301ea020c203818508d639a423991e11cc942e60d791391e9a38261cc81d482b30d747449139051e474c9058e7d000607240e58083071a127c17886e71d89023607f87b905560794028808d2172068c90f8e091c0200ec04087790ef6432489190af1c1e093c18d81591f7604547294e098346487c155922d2136452c7294e058556026c03387e32202446488e915b0102022487e846b008200ec20383e30bee38148c18e08a17301443dc80ff011a484c7e392132172049c161914b1ca6286c8e882ab03ca45348be82710ef243248918e0f21fa093c38c835f0656472e8468390a1730e3485c91cb242638048f98f22a3970e3415592131e4645449178e52a1730e341cc8fc703ca472c18d8fbb2445023604692131d6d0f9e9068f52811b0aac91090b906463f1c07c83e71ea64834700808d24630c3c72943e7855642e419181e50136019c01f917d0ef2434486488690ec204cc87e846b074613a41f385f718023fba917d22b245b09a4147914d1ea548ae02a80b4a2a711fc2388ef90dbe3bd28a1c66d127542fe07a9142a0df1b14350418b83161d4a2b8c57122b540c600c80b29977434485f4cb98036412a5f0c687167f1aac335457185d24404134824a81ff1ee415580ff04ef34cc8d98ddf227e2f8213ac3991dcd03fe3dc82ab03ca026c033857120de487c59f8cb91976362469f835d20ae428c818824f01fe09d413b81cb0fca44042af90cf22b6230c8a98160967f0aac89f8b3f055644fc0f2834522d248ac44991211c6d48ae8908e88a0df0aac0f2906f1b120d740d1834522d2093c6898d270fca3eec406922986360e2a913c2bb05d141be155913f20de2cfa90ac2bb0dba0baa837c1e5068a448408c8e36a0a7414c08c8e52a0a70aac0f2835d049e1f8c3f290dd101a1e8c837905307324844727506f823238722b8c7b90556079404d806700a2485490f92271b1233ec69f835d22d2027c818824f1a4e072c3f2910100da165c867915b02c211ac29785711b4206dc83780db1b2e0aec23e8da2a42b1ee415581e500a2489c6c48cfb06ba415c8b4824f01ea349c3f28d13035e20340c29214a44f1ee40f291b31c02415c8b480f51ba2224c6df52259f8e0794911d05701ea393a8ddc06d237548860d181a11d6d4766149836d23b1487e0d181991e4548763f190dd0f45486602680b2a41f017c2f883af07b1481e37384b6a2df1b943a9504385221d4a7bfc2af21f11ee69038d59208637c406e803b1ec23b6c0288f7b055a0d740d1920f20621e143bc80ad010609a4203916f1c823dfc7c492191e121ee40e5838d0b2e0ba490dc0d9096948669038d591ec23dec15690431be2037401d8edb241e1de40418785015a09a48b78e411efe3e2420381a300c60264028921701b211ac1748795101a484290bc4b5096e1b9481b4f7f881e138c7bf521583aa48461c683991e8e0c6c7dd91c4a0873d8476d8f7b24223b6c7b090431e123dec15692071ab203941ae81992062072c90787791ee2014404c916f010639048ed84070b2e018c0f1824f2202456c235849f1f12482637384baa087481c6ac8f611db6410c0c28e41007a3dec8b7c0f5241e45ba8ecc66b14a1410e9038d5900a23dc47b08edb073216dc7c480e91ef644e479c81e301320ab41ae81a3049e1f8c880911923b116de373904305e216dc1498752a3b344e479c803f00c6456c04192091f1211c48ec5213a41e1de404092118006001482b520f86ba0ab48e1912324160044127520d80ae4802905c35d03460572904c40707321b9c177904301b216dc8f052079db604647208f6122423ce4902c1e3068a3dea901c2e905de1a3c14e5201851e02d28ffc5cf0cd91ee60cc87b8a3fb0e941f651fb8d160a728fcc5f707fd47de09f803307f947d63c387bea3e700ec7e051f1891e144c20151ef8b9219b288dd11b039544fe139913ea3db17a4384510b80760374885408d81ea00ec06e808c90c3214c430859ca3d721a43bc808523d3103c8f3c4e31f35479624183fca3c7106c1fe51e1a39e12da8eec4830969473e3708752a37f0a543a9418b831602ca8dbc407096d46d602a80b0a36300d41ec51a590d21e643bc882f234946be82c8212a34b021400383eca093013482451a389e204da8ccc869217d46562828142a3270ebc6004deb9bd60c3c6fe514181ce0a8c04d826f007645028c5c4e90bee30028a1c15d2286093a8c4c03d22a9460e1d783fea30335f46a6c30f1a993b9677287e2a2f30e941f751778e4a1d5a8bac81d0e9d45ce02180aca21f0a8c887824aa2e320043a948a9820e0c4a428c851115145be3cd8114a2af1e7c089515390a615c429d5151833200f47e0514d83c600fc12591950101452e07a803d011944fe02281e3221702b489e824a8fbf026c13581e30fbd43b60ea90bb83b615a40c94fa78e9e20741c94e4b8f4a42bc0894bd1876a0ecc384480180ae0a5405a47a78e760d42126c7250b061d5a046d15501010146046831b049a01445e84119809e412a028c7a7049a04644008f9700a23e42045c8c910ce1672028cdf31e1a0e3c77087971e7e01446b38e4b221501466f98f0d071e3b840708099054a01ac028808a8f2f0a9411b849d81c2011413d90ba823309344008119046e)))) (q (q (ReplayFast.packedGroup 6 0x23404391b31be6038c8818fa2810f023405d87b900a202fc07280e901ba021c7668ef51bbe02bc71283e780aa3cbc0c540af893e3bb40578e711dce02e60d78399221902be19180f31c1e1ea40984087811a02fc06e80e5017a1ee40438de3015e38040f2835d049e1f8c86e911d0f4637447dd831b1c1e08e46f540af9b7e03d405c8e00810f023405f80e901ca1ee4028808707ce08e4057909b030a0a3c7a68f5b073216da1f3c087011a02fc07480e50f7202f402883e71e460d7482943e783ca426c0c282690526092c3f190dd223a383c18d8fbb07ce3c048e28fc69e030e64727d03703b90f9e7f987a31d8902be9068f00810f023405f80e50f72079405d80bd010e3c8c1f38e2e810f02fc3dc8051010e08e405743e786ba42fa057c0af01ea0f9c05cc1e520ad02be9068e36810f023405f80e9017202f43dc805122a202bc72780f5007a3f1c0f2806706ba093c3f19119223a1d9c04390fd0746101c1ef85f722d23f5a886c1db206e0a4c37282f09dcb07941ae910d049e0c6c77240af81d245441cc91830dce16dc05782f0a3073cbc2db916b83121d4a8b4c48307fd45460f2910b9fe60d1473240bf811a02fc882cd332366377c0718ef5220710ec0494f2f852602d278ecf1d01be03b47064f1d9bc6038c79743dd8086045205fc08d1e3a0f7405f811919f6037c69f40bf87ba3c743dc808d017e02f402891b31a7e03b46cf81e51b120d7412787e5101a1f8c87a905700264414080905322063d1c1c686e722fe0bc415d91d8a2070c6c10e814109d20fcc2848d96a0a70db450c43dd9e3a01443dc808d017a414c1ee90bb823235f21eec0bd02320e646c48cfb220a0d7407181af1b3e076c1b6903707ba2942829c111014e061482991031af93c763dc81e5011a452c78e91b3217603d482b8e0101be3c8a85dce2f01be36fa78ec7b9244a1ee40f28051011a452c1cc910b23663c740d790baa29736241a28d12a21702f488291b30126442c071914b08763fca8a5c1e522d239a2885ce0122d2374278ec0930732079405e8f1d220607540ee834501c603547f984b305dd440e0f28e09220a46cc70091031ba144160f28d891a4e440e1ae87a3220a093a858cee5049d3c768298d129d131ad43ab4e058946072a046c08d1f2202347cb87b91c0a014474482391e7e0c3c79f920d1be63b840d182b100ce391407a91030f463a747708f3f241a37cc722809921da3c340c6910b04d23c7407a803b2161442e01d88c5015a101c3c2878b10d21f0c235849903963e8c2cb9208a1db0e640d790eca20700ec7254e899f2e0ac477081a31d12452c7228a1b06da28641bc91331de307848be90b5043d3a261c683991e1a3f048a8803f22663912708c2f7062138160468d67147710f404943dd8d161a1c1784383891e30020acc41b07fd03fe88586e70dba38342398e10811b03fc3dc82ab03ca01440468eed02b20f740cb819d0356069c7668ef71ce238143bc9123049e092c1bd838304d23b9c1cc82e914760aec19b87589c0b377c01d917d01063b5477383991c0a126e2d881da87bb03fc04680510f72056477683dd0935381677a8407081a103c779920f1de1126e7668ddf00760aac0f2809b00ce381404187790efe448c43487c3049609a40e481cb09360e348b58ef49c0b381477382391daa0c3c7668ddf0556079404d8067031a442c1348e891e3b07241c682f10dba1b8c3358a0e9d13101c3de886908d612649038ef487bb3bb47028ee704723b546ef803b0556079404d806707320c3c1ee80830ef2448c434824b04d20bc437386dd1dea11cc77c43dd9dce0e646ef803b1c4a0f7473881af23050f7620382ab03ca026c033832301e604c43d287ab20ce1d94854879507460f74113846b23f23bca702cddf00760aac0f28e050102093c3bc90c91c1e0de47738e891f823b32744c399143505667768159093e06747668e890ef245f40408ed5007a44e40c28e249d130aac0f290c92246383c1c1824e82b33bb40ac8ecd093e3b9c15581e51d121de43bf90c922461f0c7079187049d3a268be80811daa00f41878e2482b33b9c0ac849f8472483476a415987323bb4155919b1ce206bc70481db030a389401e80810ef24324707831b02861c942c1875a811b014404681970346069490f8fc71fea0e64881408d81fe1ee4046823905560794033805102b2127c7a98fc71c023c747919231007603d4744838d21653c761cc92311d1300ec04d80f5221609a417882e90d8a1b7437380d91fee3fcc239907121f2217488c87670d42020c1d183df0bee101c1ff8fee893f01443dc80ff011a08e415581e50136019c1ae824f0fc61f948809119219e1f0c8ad846b1d1247cc90580030106101c24f830f1e3a072c2518597096a3f7a8f9d20b000603d40418e2f080e072c2518597096a3992744c7b9055607941ae824f0fc643743d187e5101a014407f808d047205648f98e89242748a47dd4e8984723a241878eaea3e739a40d792230732460e85d8e09835e382285cc3451c6d39a61a28e1c82b30f9c15581e50136019c1ae824f0fc61f94880911921ba433c3e1915b0f460564734920b000603d404190b900aa480424fc40708d63c040e58597093e48247ad514d836e04f285cce2f1c6e07240e5828f071a127c17886e71cc9) (ReplayFast.packedGroup 6 0x175c8cb416186be121490f82ab03ca019c2b8835d015e093c3f290cf101a17fc0a585ad070e0e340b0852f0b2a1404760847d1d920aec72f435f82024592176c27505560794033809b243e0bb406a8891024e04040db8d591fe63c8c6758ced1fea11c42cc907110d21e548549167108e216c127824b06be09a46be8e0f21fa0c6c38c832b02821fec27485090aee3fbc29b85fd114935f603f82eb0d8a12aa6acc1e500ce02bc3f9831b028214245c5cb8b08e211ec8024b8ba01a11bc803489184ea0bb490f82ab03ca019c2b8835d015e093c3f2880d0bfe052c6d0880901aa4582404c38d070d0bb690f82ab03ca019c04d82c305da040409e813f063613a439691650fe63fcc7918ceb19da3fd423885991f8e41c44348795066213fc28490a922ce211c42d87091fde089c12785770b7a1034466860306be14dc44884ab113615d633e86ca89f30d7440742eda43e0aac0f28067013615c41ae80af05da3dec07c814b06462e2c2ba8f3085db07942b8921f00ce02bc23584f9071a17fc0a58ec51b4211bc15d8ec10a021d5403880db005e027c6008dd10ffe0bb22ffc1e505560d7412787e5101a37c473e45719e46052c75b44f9855607942fd4275855607942ff8571055607940338e6709f20d1490f84f9015e11ac1ae8275101235f4284841f23ed20262d691650a0a1654078852f171515c603381e50556487c27c80af068a09d42b890f322c917fe1c6921f09f217ee1ae91df049d15c66ac8e6489f3394c0a68f2284eb09d473e814d1c3909d60a4814b1c5d03fe13b808d0556021c02880ff09f238942ff8ef504ea17ec06a80d7035e06c47768e711dee15c48a9847b0b7212ec20f8ef28bff13e47128eed04ea0aac2ff85fb8bf63b9a2ffc0d503623bdc2388571035e39c22b8c2ab03ca019c04d81a70ae117ee0ea8185061e3b5227cc1491dce39c41cc81af03b6165c2dc85af1dea3bdc776847119a2333c15581e500ce026c0d590710f2a459c42e885b049e092c1ac8269093e489c77c449f83561a9c30085fb0bfe15e42bd84c110a213e207fc051010e023413b849f101239a407f42eda14609a41764e69a222399e06a917e9cbf1b7c17740ff80a2021c046827701fe127a720c6d905d903fe40480ff1c82065c0d781b11cbe3f1a720cfc703ca019c0d180af20ae03c407c8fdf1c823abc238813f0a263f8207fc2ab03ca019c04d80ff01aa065c0d781b11cbe3fcc76d8ff49cbf0aac0f2806706ba02bc12787e5101a3dec6f8c323071503fe15581d5030a03fc1878df081ff0aac0f2806706ba068c0579057049e03e43f2880d1cbe0aec17482ef04d203fa72fc2ab2426368676284731d91202615581e5073220247e3449fa44a127c1cc8da1222138de04f81929b4307940cb81af0362368407a814920ae3ada6d0c2ab03ca019c04d8e531c3a3e147334d7d9ca6399c72f81a308f602ba24fc49f244935662388e66893f079424f8d591ca605248768eb69ab31f548768e68893f0e6424f801d0072015c02c8d591fe6394c7a98fe9029208e42078eb7010a06bc09e8779063643247074d59855607941ae81a31b42093c06a87e30fca075488e90cf1afa05748e980f51dca08e471b449f8732356489d8da11ca6052475b849f1c11368615581e500ce0d740d180af049e11ac3f187e5223a433c6be8da1035e06c47bdcec508e23b1a6d0c09f03aa036c03691d29afb05241918e370472383a6acc0d5093e07523eac0f90292415c7294277811a079402882771ab234cc69f914b0faa35f26a6c6df05d51f566998d891ef60aac0cc81e500ce0d7405787d5049e349c3f2880d1b4235326d1c56b0ea5368615581011f1201b4235809f01b606dc6d0847f1b461b7c87583869f130354914813c9ef7367c7bd8d889a9b33ec89f8d4c9ef706640f28067015e11c42378da11b2e1f546938101036e144c09f4d59811a04646ac4e419f8e3f7c7eb846f015d09de04682ab03ca014413b81191a6639047bd82ab03ca019c04d8197035e06c46c48d271b423e161ae8f0981f20c8c2ba8b8a9ab30aac8908f0922420aac0f28d589ef707540c28cfb227e4602720cd8910130d74404921084ef0aac72082769e1346cc76aced5227e377a720c2ab03ca39048a54edb88e215c2720d1211ab346cc6ac8df19c0244fc7a94d59a0ae42e407a913f1b7d16de0f2910b1de902360438edb011a356403185b71e1203940a6814b1ee23904749810122ca3dec7c58df108d611c423d8f891f0a142420f814107fa414e19883371eb70eec79cc3b90e1137c67848199015e004405c45b7811a356404380510b6e03a406e8f891be23ce4720818ba1360154149818a9e7305247b88e93073237ae0d791108b6f16dc7b847b9905e0fb22dbc08d1ab201440438edb00c616dc72087b91be23dec8ed82ad227d1ee61cc909b030a0a4c14785ab03aa07747bd90371e723e2c0cb8f8903c611c405745b780c63b6c07a81491ee23a4c1cc81af03b616e42d78f891f1606942388f7b0173026c1569158811b046404640af81360ab41ae9124811b448479c8e41240a3b6a043c0510f72023405e8087015e359c07280e901ba3c347d18df31dc202e479f913900ae127e797916a817f42d411040b9847207847cb80bf1d3a02e47c840bf86461e8c3d4821e815f)) (q (ReplayFast.packedGroup 6 0x2742b685810b0627644e684c10a81201e4f887490e9a1f844f08099013615744ec89350b02131c2a8816d1322201c1b2c36505ea1d6c393897c900f027404d8805100e22d444286550cae1a5437789bb0ead119e29f846713b1378e6f187569be31a243a949f58e1e26ee38e873113e9119e3f089e113e637c4387871d13ea1cc4459883f0cfa027404b8467094a14944dd4df18fc227846f5c5810eb5378e32c87528a7f1f844f08099013a14fc260851b1399377e173839e9b43095c33447e18fc235f43a94d8985f20da26bec56b1269210e17386e88fc31f84338855f108627cc676868d0d0e1a3c43f89e913e21c3439e88c312da0dd44c8893505f2048c3ac8369062e349e15f884583da0982421c55f0ce21f844218845013a025c69348458ce2027404d884513d21a244f886551ab31a543ac4845908a1fbc33880970136221c4f8868b12da35646b3c68b12da0dd44c882f90eb2196c1b44887813a026c67548438abe19c404e8097110e210c6934d59850208044ac47e18abe1f826a6c7311a7f22d444147e18fc219c438e89f50e1e027404b8731116620fc4408ced13e6349e25384668fc31c944e6871d13ea1c3c04c8d3313b21f8469388569a67158c3a94d27916a1cc2676c09d01361a3434389e913e233ae2e0865699a3019c41690f52152333e87c800d0441228e04e847910d1224604f80da901f0ebc8f148098c0e21f445147f380b202ca3eac35d07151f361f791a70109187603284f1119641a409b45ff8b9e199a1c2c2a7071e41c48e683848bf715a40ca45b78082102c1f785a9a34e020a2b8c2bb0dbe121c3614537814216142c080db004a05d227cc1b3020a05ca24fc54b08690f9e2a285a90b2a0d16392875885db02b48fa81ca831705140c584ff0a9d09de0d9813c84eb069c1918130838317c40dcc43107b1062e282814481ff040c0d6817d02e5023610982fb0625021e34491ee80a30144043808d1ec228ec6b380ff1e1a05340a58f911c8a3a740e0810122ca3e947cb82b101ca3b840cc809900ce062c6f9803b03723e8c1768f9f08f621a43c28779015a021413484070dce0bac06c84b6837304048b28fa508e247aa0c5c10122ca3e947cb82b101ca3b840cc809900ce062c7d182ed1f3e11ec43487790372021401f920d1e7d06e620591e68317015408091651f4a039423888690ef247a4042803f24023cfa07fcf911476359c1cc818b037203fc0e0c239226506e607480dd1f4609dc6f940ff831628ec6b38ee1038237cc01d81b91d3a3eec7cb831b05620c3c79f81e1043e03fc854846b0f0202142038499242e3e8a0dcca3b1ace3b840c581c11be600ec04c81a101f2439c7cb82b10371070604c909b030a0a3c7048f971e7e3a7491082b103c200fc07c81b986463ed20c5ca3b1ace39140a48e9d031608e479f920d21d9062e7708399035e076c2d78fa5034a16e47d18e090ad243bc722803d032603a4770809900ce3e5c3a982b1052621a43bc8085081e3e6c0b0c059016903fe04c80670562068c855408d810e014404680ff02c201e407280e901ba062c6f181e507ce3b3471783451e45062e0dc81c11dce070413a818b1bf909de84d81850526393a13ad22503830e640e08ddf04ea38940a48deb1ce107061cc82ab03ca070413a82771ba23eec700831b06ba42c213bc0f920ae380213ad09b030a0a4c78041c183ca37ac3ea8e1d068a3ada0dcce0d1fbe0e640dc8ec50292399484d81850526457a0dccef505563b947f9416181fe05840dc8d331d9a01ac06f90a71bbd06e60b080ff011a021c0dc827501760aac0f281191a7e07042fd8d8884eb079413b41b982c203fc78e81b9236603b46cf416184ea058485d427582c23b9c0b092250119058607f80bb011a0aac0f2910502c209d47dd8119063613e46c4427580a20e6404681e502c206bc70481db0ad2452c8d9819282c3058407f80bb011a079413a8277a206452a0b0c16101fe023405d8275823209d4693416181fe05840464275855607946c4835d0646203a0dccd3f23663c720b0c1e50b6e038c8a591b31b7e0d1470040ff811a0aac0f280670136021c028827701fe0584766814d02963b9c7128e71020245947768ef7033a09d477a81b901aa0bb4779847b20e242a48b3824b04d215c415588cd1a9a3be2176c509083e050482991e4837304048b28ef70556019c04d813f0a123bcc23d9071215206e213ac14d1c4a052c7388eed033a04048b28ef719a2333c15581e500ce026c238859920e221a43ca90a922ce2174423885b049e092c1ac8269093e3be415d8d7d1c1e0c6c0a084e90af506e6080813d0636383c11c918482c30144043808d04ee03fc176827505560794033809b243e058429b80d501ae06e408085ff1f8e3fd430e907122ce092c134916c8c3b11fc23d8ff71fde142420f81410806479419b83310c3a3ce22ffc2ed04ea14dc0dc8101243e1fcc2b8c31b0282142c3ad4537a43e0aac0f28067013614dc080813d027e0c6c2b880af20e23f1c8548e0f047247422b8c7f30f9a3fd229bd21f03ca019c2b880af08d614dc0a58ec708fe11ec7648ec10dbe44ba29bc35d05560794033809b1cfa3c24798416181fe487c0288087011a09dc176827502c206dc2b881e5055603548bf835d049e1f94406880886bf) (q (ReplayFast.packedGroup 6 0x2a43a8834f1f2e09a405280a3048e110c22292150cd5154e6e38dd706463772221c0a9200e110c1cf44458ab20dd43a0870b12fe1c54342873288870324055c56703ad02a67da900704d2029400d80a3005a02a41cc904b0156110c1238dd48887032c016822d014602847368ed71dba3b7c6968323088902ae00d904b0732401c065802d045a028c05584430aa624442cd8d51047a3d722cdc239046e357a2a9c0cb005a08b40518f331e763cf46a2844584762522221c753003600b413485ef042502ae1cc8269014a027c00d80a3005a091c1ae80ab1d9637a2055c27304d637d2054cfb5069e3e5c803837504d21c2c052801b014600b42a98ecf015207f41098087123224ec80f867911661fac13e82c3073d02a676782691c463d0c054897106ea1d040518919122224bc4a08715059a1cc48558f0b1172166c4ac40a99e8637647118ecf019600b411680a5013e025405187530d1a24ec4998ee11e763cfc6f28f331df63a0c152891911aa24442218445015202ac0cd80f9042e43027a1cecf019600b4116826901460bac3a9868d12663b84771cf3d12313b8610089109c4709a40658e229d9f09a406590791c4726ec175839e9bb71c5448c4dd984d2029400d80a3005a37641238e231bab376c6ea8ecb8426021c49d4e2384d2032c17587530d0e24ea6ecc0cb04d2029404f80a3014237647368ee11c463b3c13d8edd05d645bc22d8ee29c47028c0508ecb061e388c0a388ea9bb7027c050827304d6376a6f4cde904de3d0a2a9c34f1f2e401c3a990a70aa542b638a90ab8e161cca853c6711232428e38a90a28aa7401c49580a5014216042a950a386ea1d04385855d0e6542260438932a0f3091c49d50578ad2074c0c84f3d9e7a3a0c1918f32a0a7111c29d4ff7814a02842b18ff6a01b1c6c8444f97a00e251274ec247088e3a747cb50078ad6401a74ece9d06463d82803c09f0142048c0c94ed18b82091c22386569bab027c05180a11baa3b3c1378ed09fef131c2aa4ff5813e028418781929fe7027c05180a1052e0a741cc87510321182e30587089fdf22b43b886c89fd31a2c3a94b3f8d1e0a6a49bc8850ca5247e107829c8a8315643a8809f0146246438a8379123e1c943ac86950a82245414d829d167e0b0c4a0873111721dc4365867b041e24ca2a0c6950e2a1c2c3a083750a82250433f87328a830dd43a087ff13ee24dc49d85c50cf2091c2a08652967f1d4404f80a305ce0a6a1b0c74106ea0d824fbc0a501462cfa4b8c97113ee19fc4b749718ce619e44b849ed8b82177a4f5c9eb0cf619d44fb49eb93d619cc4f64fd78e2a3f5a7f0c8030ff53f5e19587311f8f1dd445e476183ca1d827dac02b019204f27d2c0cb05d53e8e3b888ac9f3f21b444586f10bbd3e6e15e81f3045d3e2e85b81309f133e140f582b9042618ac1754f8585723d4a377c6ef0dee13d21b0c679048e230c889836083f707e40fd87089ef7026c15190709ea707ac1174159875e056279cc479075218041f94f318c020fc2791c0f91c493c7604e847710d13c3615881ab21f1081611c81e104093c2602a82849c0311642318e00850b0a1405a4f018c96098277cc1b101b53bde24884029deb1b9c24184b69de70adc1418eed83da097a773c3991f65383680c8e0c9dcb19ec4f94edb8b82409a76ac5e51d9b40943984ec988b611646dd4ec786ee0b3c40b4eb78d963abe3b888b88b5316a41f64e7d889e19ba3cec1130f3a020a733c26f1ccd39c640987e89cd31e140564e67815a44f48a44e5f834203e40ae4e53a29e02b2464c8671191393e32686a29c8b1b143524e2f81e603e46d54e2580ca436a70ec05f006d38362e88e098e561c226f9c2a303c609ac1254de3836604140a24d7d8a02359e2478402932312244c84ced8336437c09a49f585fe0da24f9c5bf0bbd27c62df90ac93d3159c3a949e1899a15424ecc10302e527361a5834093771a1c3a94991876e0ffa4bec86f110525b645689598ee21b4a49ac7050be9221e33a888691cb131c2734889841e0c5a42bc2f9062d201617b83148fc3095c1b747b58b92199a36bc56502da154235ad0790e6119562e685cb006d150643f88c28a7f131c2a742818ac21d4a13fcd7d0ea609fc3a5828110b2221442b88b50a7e27a444389f113ea359a29fc27f0e9615041408859110a215c45a809d01361a244f886570dde26ec3ac427f9afa14fc4f9828110b2221432a89f10ce6221c4f487530d2209fc4b645418fc227842b3828110b2221429f89f30d2a15044f886550ea6359c32d868b0e020da44b683751321195629f89f30cfa1d4c13f868b12d909fe14088590f6a025c04d827f059a25622a0c09d013619cc32a453f9afa0a04402885885031f844f08541238e0a02233c6b70d6a036a140c28112690d9689b839285030d943f089e10a82119c14087570d6a1adc2b388e5012a14fc2dd86d70ea514fe0e880da88cf0d943f089e10a82159c3a687530a7e1a3c4ec896d0aa20dd44c8816d12690a0638083650fc227842b38935012e026c3a986710d1e119c4b688890fde0a040fe880782460c5a402c8850ea6119e3388cec86cb1f844f085410ace026404d84670e9a15744ec8935098e15440b6899106ca119c3f089e10ace1504403855d13b2131c2a78805116a27d46f145418132) (ReplayFast.packedGroup 6 0x3f327e5c4631bdd3ea634887529f2f1c841a58edc8b6f0e942db4f3780e201bc0358d571e6e08f47b34f9592f2277c10e89549397272c4bb821d12a538a670b8e291a1601b40358f63828e3482714c06d1c2e01ac69c4e179c52052c0a68e169c5338a40a48e789ec3089c3d481369ebb05247584f5189c21d4a7a6c149029638ca7a5c06d00d634ac6a181471a2d3d0e1a781da9e7f052c0a68e1e928f1cec4a34f3d81a612d279dc28305d13cce2b287529e1701bc0368ed785fe0d1a4a3c0d301a2033c037806d00d63b5c31e8523086210dc7e88fe31d623dcc6bf8ed10b2a251c11d82391f623d3c175828f052237fc3a9854308ba3f7a77dc0cf005200640eb856b02461d4c18c83130bde1c1c1ec84e69daf147c0698efb0c6218dc25a80cf00e23f6478581db1dae240e48188f507ca23e2785c06b1afe01bc7b9806d1d6200640138ed1128e08ec11c8fb11e9e0b9c1094efb81a60344067806f00da01ac25d8fe31d623dcc6bf85951da2158c4a3823b04723ec47a7904305d5251e4768953025e251a775c06f00d6354c7b2823d1e693b8e11d82391e813b8611d88ec9dbf1a44107893506213b76037806d05ee0d0a76bc06d00d63ac46bf814b1e3d3b4e038806b1af608e47a5496b81a625aa768c06f00da0cf2767c77f105610341f6800701053b2e15290829d3b1d8c1104e838342068c8474e75a11a0e4a736c2671ccf0bfc1b54e238aca0652709c1e11c030acc1104df5809a41026f6d05f07fd37a624883fe9bcf173c3374de58c363d4a6eec0d703b5376e15e81f3050e1e3c34382ea9bb30ec42274dd78e4e1d62022c045055e078c13987670fc6092a6e9c54b212d1e2e1ae826f0f16057400180111ba51e2e3dd90cf22ce1e2c12480050159375629c8162871706ac15a838a9ba70a8c7334dcd834203e409b4dc780ca06a48384d8b899e35861df87089abf153481c4d518556089a1b0d1d51b150b460d38136859701a4300809d0c9a07941659083044222543eb82d110261a82165c2cb04961fa4880881322b60b5c35042cb859a0b2c1b086a09a8b123432f83bf08a134b645688850ca1216644288589a3b04fc1a34cb980de08bc01680da967f1ac44fbc7230ead273e26289c98e5a1c224bfc68112fd013e0279040938b17042ee49978ad216ea4c9c7270eb5263e266854f132214624bfc3c70bb925ce3a881912456063a4b8c2fd023e0c5a4b0c6970b8a19421e6c3cd07aa00da4acc0a5014647fa497c1110631249e7ea8d8308163f72488cd531eda102c7b748c180a2230446a891b11bb14a432148c180a2235448d8640812b21bc44d405180a202544cb80a912e625847da80cb005a23044a540bf817e0212460c2cd045a0bac222cea11eca0c8c7d44095815201444b089731f6a032c04f801b005a08b44a58911043608744c988c10c56263c10982011a8e379c06e8e8501423b4c0528f4d13261b1446e809503421ac42228f5092232584052809f0036028c0168f5f1bde3dc413782731eca3cd437382130be23dcc399c4591ed90146028852700a2166c399894480a31ccc0288f968fff1c8c3ff40518152014406680c9014602847fb851f0b2a3bac7ca835d1f9501467fb892f00a2147c49340518ad60142298c6771da10146497871d0ada244405280a30ea619c4028897112b2021c3ab86b90a62259e29186428a6b1294364453185ea1d044b389c5139e27241ba85350a621c642df870d205525c636a875692b31d4c06680cb12e21b0c3ab40518ea6256406680cb014a028c05080510c961c743ab86d50d8625c6316869292df25bc6e984591b9925be22d845d1d7924be80384e9019a03247fb8595122202a47da896f125e15bc495496f91d604bc759496b8db612ea4acc0cb129300b4116408b894e022a4a0c2eb074124663838312922b23242cf4733a00e246439990071fee24ac48a90a292771a543ae49338d0e27da48fc68d0ea5245605280a30cf21a0c844893a9223401c48c47eb911622cc39b429b8b9e1ae433740a99f6a0d3c7cb80a90fd60a6c399d0071229154e05280a30d0219dc4b5808712dd0a6e14d873312310a6e14d8911019600b411682c312361ccc48f86710d161c543a080a5013e0284499893b0e62170445988b910da1dc42ee86d308be118c70090ab06ae154a48fc715014a027c051829d03fa1cc4459886d126619ec2ef89ed0b7a450a48dc09f01461a4448f491191aa0e6448d809f01460c3c488829c9237027c050818d1281244646a8399013e02843a8819112810a6e04f80a305360a5c33887510d161a440fe8ff51bb61cc4459886d127627b449948d5813e028c1738b3e8fd702a44b0891b0e673fcc187809f014602840c6819307321d4414d40a98152401c48d459b813e028482b4541888e36fa222c47908871a941b0c85d20e102a61a78f971f6a401c05484430e66244405280a3010e032c016822d0192166c1878cb906c2075c2b08445014a028c48c8e9d12550d860518919127623ac1b08541124e04bc7098d1d029a39d21b0c2f50ab21c2c1b0459b8b36032c016822d04d2029404f80a319721fac6a88f611bda08f47ae82eb0dce116c7b147eb814608e468e8d6106462462399c4431f6a401c4888269005a006c109859b040224ca2cdc0cb005a08b40518ee28887))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c6c889d3094a27924e9c06b0c5627744aa830f1a9208044b486d18d1e1d4a281c12b080e03ec29680710e521274190832713ce034c037806b0812140c25d89e51ab61cdc45c877113a6171c4aa86290d2a43bc11b86d08a0718ac4f743218642140a2f0c72d1dad140e07d8503093a01c40358d8d0bc227be1e389dc93a7101c32445e180e201ac20380d30bc212ec4f284a51b311786270891e8a07138c07d41e986463fc207dc1e901f601c40358d110643127419341e981f601c40358d1103d23984731806d1c3616bc716814b00e201ac68889cb00de38fc203802900320f642f890891c6907a603880fb1cc616b424e80fb00d601c4688806f1c7e101c06984bb0dce140c72440fb81f6127420381e91e7a0c82281c23b12a90c86203840b081a0c8472d432791fa01fc4aa43218052006419084051c710c860378e43047225520f4c40701f6102c206849d00da146c0f485ad1ca21cec2d78e3101ca3cfc6638cc900de390c728806d1c3e018447c88d312160f9427684f307c21cc445880fd03ce0ac472a41e98a3601b47358e211cba16e47a680d30052006425b83d90c56240a07dc0fb03d2148409541e9893a01ac68b80fb09d213ec281851b00d632dc0378d0700da33fc65a8d0b080e018447189e721da34544e5846f064e17841908d1903d217dc3018d0900d601bc68389550c8a08dc2f88d048c071b7432341e991c607a44ef45e1819e01ac07680ef1a0634241cc81da864f01b40358cff034e34320f4c06b0bc232dc0378d0700da33fc65a806106420c9c68c82f30c1503ee0358d17093a101c851806b00de341c0368cff1a16034c03085af1a06066c2d68d15139611bc20480ed0e7603ec1f284ed09e607a42f081e7013a02646898d010bfb15346ec45e180d601bc68382b11a19079e0cd879520e21f0c85481e683d301ac685873b196e01bc6838cb503c207a407e8d0510d622c42f885e10e6227ba0f3c19b044e0c6c0978351071a073207ec1e903ce1daa07dc06b196e01bc683806d19fe32d403088e113a6442c158832321f2445487a801301f603f41f986030bfa4412885c06b1a190c9e87c90f507e6004c1d683ab222a0c9c88243218c020acc87c90f507e6004c1d683ab222a0c9c19091058e621ebe3b588b0893b01ac2cb84a3093a1ebc8768d14a1e720ac87a906721f2002c09950ed880e3cf23d7c597093a128c3d7806b00e2366427080d30b2e101c86047af8f5e127425190ed21df101c069806b21e601ac27091cf21dd43ce25d90ef861e353a876c4a3093a101c069806b21d735fc873d0eb0975437e42e86a491af170433a85de8f5f1274251812b11ae168c43288b50f5e055486dc7371215235e24e88d6a16b01bc03584e31aa9235e2038f3d00d6128c6d284070256138c6c883a50096138446b80c11ae632fe4af8752997b192432385c70be9257e06886e30c921a4417540c180da01ac694819b00de356c0f08cbd197e08dc07580c106c1235e0358097013233f469a818111ad0d86152806122b641c476587652152180c2fe80fb01fa087c3b5812911621cc448540c180de01ac6ad82a500da34a40cd80cf00c2009406083e308ea08846cf87cf0fa61d9440680f91a6a153484b835306c11276251840700de01b485a895f09c6138486d90e7081612743cb8f8121be3af23cbc0d32181127627084e3093a473c067806f1e4e3e0485c81d7073206141c68fb90f2e381a24ec0d301a2033c03784bb1e4e3e0481f90b903ae061411c8fb9071a127470350e789c2034c06880cf00e201bc87390ed09763e1c7968239207e42e40eb81851f7a0e34705849d854a1272876c12b09c214b403890eb2012140c3a986d50eb143ae27091cea1cf43ac8e7807100de01b487350eb81a601c4037806d0976439e7c38ec321bf08e40a588eca1b7257c20390b50946436c205830f09c2034c03890c11eb1436e4af840709c2138c25190db12be0c3c85a50db81a63d5c860d1cf097542fe41b87cea0f70ac48cd495f8946101c09580d300e241ec73084bb00de01c471f8e610dce392411d895f0e6e22ec433859d217715648e7507b8946101c014801908163cf472d907b07b142e606781daa0f701bc721812b0be238e411c895f0e6e157c83d50b58946101c06990b5096a394285ac4a3080e01c42718f3d21633f64853c40b1fa13bae7718eeaa14704ac2964fe782963c92777cfe7119e3bba847c5ed0ea54236038806d1cf605247165089847223b283cc323056233b282bc06f00e201ac6ab82b11b0d40ae2fb8646a03f00a400c868d07b13fd606980291fe93c8e0d08f229feb1a1c2284ff389be1d4a7eec4091f2f138c6bc4efb9faa35ea726c12f043a3a3a4a3c015000a1f32095c12b128e14a447e84a311e938a62078eb89a1f128c47e412b9f2e04aa4e8c06b1af1272e03889cb081a103c72b49cb80e201ac4d8cd110812343a4c0c06d00d638a2095c73b128e04ac4c0840d081e01c40368ead1f9a05242718e4c930304ac294873b1242048c0368efb1c2d04ae39d806f00d6354c294851f025625d44e889b08257147c39d894700e201ac09584a9139627444c0863112f60f946bd49d1825e3f724e5c9d10c62272a7eec73b00da01ac690412b92f2271c036806b025e3482094c12b025243027eac40d081e) (ReplayFast.packedGroup 6 0x355c6aa8409008a356a0c3c40700e201bc3cb89ef081e061c71f8f8709c20d820c3c1e7030e2e2c65bc5b30ea52e2e0698187080e12d20c3c1e713de103c3cb80711fb239841878f590472061a453c323114d12760a5911b0101061e03680711d8623b40a58f2d0ea616d40c341e793de103c3cb840700e2079c65b8b8b03c20c9c24e4cb780e20c9c73041e793de103c4e9840701a601c40f390b0971727bc2078797002e15b420380d300e201b4014873b12be0c9c7618fbd0352039c11d8cb71982236432485f71d961a2423b8451171523ee47d852c998f16e479e4cb781a201c400c80270dc21a1c34786d51fea32da660c0d301a201c40148019004e18fc3448691096e11443618cb784c202d4802900b1f42331c70549ef8f2e274c00b840700e201b47e68e571d7206a44f78ffb01d211c439d8cb719823c942da875319e201c40378f7d12be3edc11d82a519de3324815822099e301c40378f7d03c20c3c7aa4cef80e201bc7be82a500c2447485490f91ef6025c7cc8e03051a426a664c07100de3df40688019004e1b8c343868f0daa3fd47db8261016a3ffc7fc8f991c060794663c64d228133060388e570ada06ec27085ba996f01c47fd873b08e203a40368eb9080e14b42748cb707be16640a588fc996f01c40378f7d00da3ae406781d702fa3bba4f7c07113a61e5c72b840713de274c3cb807100da3ae42dc8f250296125c7e684110e7620c6418890b196b22e439b49ef81a6439a42fc51b11f115de2bb885f0f591e5e206840b13a6005c20380d300da27bc65a84e10f2e23e42788cb68f2f101c00b89d30816103465a84e101a601b43cb8cb7a3c23af23cbc07f13de1e5c00b4cb580da38642788cb493df103420589d3002e101c27489ef196b11ec069806f00da018472d8e191c7a3cf425b81a90b7216cc37380fb1c56391c6dd814b012e23ba4f7c0170ada01c403688fb89b623ea4e9c4071313006401485ed87b217b47f949778af61e624a9c17f01652406123901491f71c9428c457b90be15ea0c3c0cf030e075a477c0e704760a944348e250ef2000c040479789e2254a377c1e521051b3615590fc8c0708e477840fd858608ec79b40fb80321b4405a40c1846e3b2a00bc0c1080e005c022c5b306c1005e07e80fb00d6005c0228da50812138c6c9453781a20bba022c0fb018203f400b84070b5e169c022840900d642d47cb806d00d61d4c2718d231a76066c39d82cb88de01ac3018d63055614dc36686490daa3fd43718d951b1e0b2c6b646cd81a601ac01480190d2202d42288cf70c0b116c6c7460381a2009c28182610a6f1a1c34486488a071a443478648808b03042d38753002e03f403580fb1afe138c6c883a500da34a40698061005200642818123061e02cc6a78cfd012e11746cf854d08a234d432586590cba03e46d380451ad1130e2618d9e8a0703f403580fb09c636440698029089e367c091806b003202cc261c45d19f9005e07e807100d63664301850301fa01ac0388d7b0e7603046cd85af1a7a03ec27180171b19012e3938f0a802f01ac0388d9b019e415c076806d1a4a066c0378d571af603440308123061e14dc6a58d310096078404c80f912861c4c39888b9116221f442684f5098613043b3801711f643e4854812f08e6089c37786048c07140c07e806b00e203046cd806f1aae01b469286030646361a301c06b00e2361c03580710b5e34f4076806f1aae01b469280d1019e0094013858312ee375c3938f0b1312425c69888cf06ba11b46b28d970cc6099a281c0fd00d601c406085811b3503f6060840700e201b407e840f0816146c293856706c2402476185af1e5a052c48588f90e261cc4458884d09ea13042c088fa893b0c3c7ac43618ea60c9e06981e78dc212da07ec0c1093a03ec1b085ad00e203f42718fd51fa103f607d80c1093a0d842d685af0a06169c193851b0a4e138c47c875312161c2c38988d301ca01c4037806d00c219c43018ffb1d7a3e0467783e507c213b439888b911621dc407e81e705660a9480186cd0daa2422301c6710e26103439888b3116221b442686ef0bba24042f780d10032009c34686910d12242405a88ef04c212947038f9d04e63d5a281c07109c60f7e792840d1e4d0d861b083df081a138c20ad0010b723ca21efc07107bd0d86038836107bf138c7fe436181ca0c9c037806d00c2146c29384e311f2234c4858ebf19e233cc7e98f8307ca0f8438984ed0e6222c407e81e705623fb2193c4e300e201b4193840d1ffa3ae42d78fe6864f0c9c8008ebd0b5e052c79343278b5a16e475f814b1e510c867e885ad1fa5030624e8327093a04ac4f3850313be1c4439888bb0ee60c8438588e301f6101c069806f00d61e5c27188fd09c205440aa8415081203048608d5a818310241f183df0256101c035860121de012c1b0896b018236921b0c1e10336034c0358da7198212ec3738d7501d608dc1b040c1880e01ac4b58603018235ca20ac19b0256279c4ef87110e6222e441883e311c6101c0358061216a105430080ed1b2a180c6b682a50f2a2034152819b1b0a0c8c1c783888f2f127428189df064203ec203806f00d6354c3008d8312d63f746bf450381f6138c24e80fb06420c9c20380d300d6140c6bc840921d5140e24e80fb064e101c03584e10a06)) (q (ReplayFast.packedGroup 6 0x5c0368fd11d5603cc07b85b906423c6427888ae81ef01ec205806f1eda10347e887810fee1de441a90c9080e034c068807100d6009c25d896b0d8a1b9c4938fab08fa1804154823b05b643f435082691e023e3a03dc07b03ce005c03680711d5a0524079840701ee331c7ec80e901f616bc7ed81a908e201b40388ead00de3dbc030833d1f8a0ac419188db21ad03ee03d8071080e03dc0368ead198e3f640378f6f094603ec191833d12f103ee0388fc480f7101c08a801703ce03dc0f4807100da127407e8187029201ec7518e871d6a05746e7903101f605fc07a8e6e82bb01b4038806f02923a4401e827b09321e243e4820481f701b4038806f1d220a942038cc71d86018400c903102fe03ec73787bb219e02640d187f70f2a128488f82da81f701b4038806f1d220a9406980d100c2009c0bf8e6f0132068c905815f02ba3a6c29783531bb2097c7608269051a11b4850838d01f5126613d80ac830f079c00b80f703d2101c0388115093a03f401e806d030e03a4040877921a212647708ea301e609d47d94499880e01c424e81e9007a01bc24c8f66893b00a400c8404893301b4038806f1d2203a4469806101fa02043bc8f79054e069c24c8868830f079c07b840700e2331c0f4806f1f0e3b847de411581ee005c0888407019e1cec08a81d70a5a15ac0c3411583ce005c07b849d0bc2052408a81d311cd045607b81e7002e12742da873b0bc2052448580f3007a044439b88b1109a0454273851b0f3612fc47c90d10e2613d40d4813106361e9a470c2cf06ee0e5a2f0c07100da38a4761449d880e331a209c5b9096907a60f480d1199107a61cc80fb97f642e207bc1e7002e01c403780f71e363c1c07d8f1303d2104c149828f1dfe08e400c80b300e2101c06987530ad212d44aa84a31e59104e00c80b487171d4c37182ea83d301c4088908d007a378406e81e90f1202b4134807100da39ec0378f0701a20ba41a488f106463c820f4c07100da39ec0798111211a00f48ab40fb802e03dc0f3807100da39ec0798111211a01bc7958f0681ef005c0f3803d00e201bc036814d01f607a41c580c3033606747568e911d461f4411d87790ef61cec86490af022a004407b821f1fae242a1c5c1e7002e0534038806f00da0e2c7c38ec31f7a104c3e8438b83ce005c0a680e5007a01c4037806d0946072c3e091190f3e12743e8838b1d211276038806d1d460e2e079811483d3079c0728017007a01c4088806f00da17840f484a311c23dbc756838b033612742b485fb22e23b4a470c5e1080e1cec2b58cbe83d3178407d81e7002e01c4037806d1f0e3b0c07988e1071a07a48a248e181a20ba417788318d1e368a2f0c1e7002e0534473441381e605348c4438b81f6079c00b814d00e2343c7ec40fb880e034c07d84b481fb03f40388f3704723d1207dc38b080e16cc07d438b83ce005c0a681110bf6239a0f3c07100d6005c203806d1af6349407981e7071634f40a3819b026643743e084130bc236642d988e101be20c2470c59700d601c40368d250336051c0e5483181f633e22f0c59700d601c40368d25033603cc0a3813321ba1f0407681ca882701ac038806d1a4a005c6bd81e7071634f40cd80f3028e04cc86e87c1080e3cf46cc80ed1c090e2e038806b00da3494079838b21720e34035807100da34946c381a700de355c1cc8d6f054a0c8c09b87ab239a0e221c5c06b00e201b469280f3071603442cb85690b7216bc6cc8d9b0a3623842f084131add1786035807100da34940d4847100de355c03082a501de25da209ccc90ea50e2e037807100d6355c0368d25019e00943e381d503ae366c1cc85b9035235bc6c38d99054a03bc1918471119e445469888db11c217840b941e780d601c42098d9903ce005c0368d251af6101c418812f028e04b469e85b50b5e366c29387530a0611c4037807100d6355c0688b8b07160a9415882b31ade3b9c7208d9c87173304037807100d6355c0688061004e1e5487c880d223a23ec6b2825f04c20d4c32d8d9d0716361a660c0d100e201ac013809b013a35946cb865d04c12e2e038806b0032038c05a8cf891f707941558407044e17dc323868d0c8920c60f3856700d601c42098d99080e1d4c2528909203e3fd46c684591b2d104e035807103ce16e469e801700d601c40368d25028e125c6bd873b1062104a3cbc8b90e61079e0358071002e35ec274806b00e201b46928407019e14b40958f3d1b32079c7a18d3c83cf051c2cc88fc802f079c8768016830f13142734017830e274c038806b002e35ec6bc84091afd005e4e981870f2e079c00b856d080e01c4036873b11f515ee038806b064f34ec6a084091a790b2e67e840919ed079e0c389d3002e01c403581e7064e2e2c1658d8d1a7a34442dc8d990f66118c67c42cb8ace101c036806b0af6348c69d81a90b721d4c6c88527059515ee2bd85b90ace101c1b0457b881211ec2b3859701a201ac030879713de35040d484f10ea61ecc67e8cc91ae615ec6604cc98dc640fa660c097054a03843cc4b8b864e061c4e9807100d635ec6bc8d39081216e46bf43618ada0d842dd40fb81a603ec25b4327802e15b40dd85670ea6101c19349ef80da01ac69189cb881234a23cbc06b13963452193c751064e16ea0f3c18713a6101c038806f00d6) (q (ReplayFast.packedGroup 6 0x21862b7886120252f2e33b8bca9b9f129c2518c809b3f367c33c8673179d369e33b86851799369633c8673171d347617f8d1c9b3f32cc33f8bcc89e71c8c2794bcb8cfa1a145e54cf1909e4202656ccf113112f06656867f0cf62f02656ccad0d062f2a28cc13d0a312c3e2ad8b0e9b3b174c3844d9b963a156c5894d97894616726cac55b1519364e2af8b169b1f1ca43844d8d8abe2c726c3c55f162936162af8ae29b07158c263805f00b6139a421c68f1085360617f83709af719d476689c49aeb1a0c4454d4f9a9e114a6b9c201204d35be6de84f11b8535b62788da89ad305bc2bd4d658b7e1c448134d63838a12826b0c81d228d355e38e87568163015c0584d55877a35826a7c0d91a9d354634086851781353e1748d4a9a9b015c0594d4b890212343744d4989aa05c42a84d438e020daa69ec3b7091211424c4c9890eb534ee00b89b49a6b1cf42e086751a63416c2ef4d2d8e7a170433a8d2c9a5f1c943844d198e3e18a268bc56f12291ad635a859e9383005c4e0499b802e266a4dec0171379344e33d87ea99d719d46754d118e46171c3144d0f8e4618a2686c7111a9a2582683c1b3020a05d2682c4a90941340e01b83071a0313443844cffa26e1cc261fcc3f1dca30ea67ec6290c6a0ff21b2c365204133e60d680da99db0194676497d92fa177a658c6731961248600b892099e707cc15e826699e31d743ad872311d933be38e875a999f32cc33d8cae8f170a9c3c541c180be0702176c0df05d902e60d180b8815f068c0574cc981d23b3a663c0671e190f9e0da83e68c3b06a430e47d5855a1f523b6c0e90ed90f7607a83dc998306946ea4cbf88fa3cc2124c2ad049132ee076902897f703ac81148d188ea2342466c2af1199232e03488ca918f053446348c580762312493c1f5124d1e3e02f878e97170aec8b149ef835e04fa4b0c67312c109de08282768f6b1a243da47d1836a1f4208ac60f0229154e3428552893f06d424f47918cc21e423bec2bd0ef9197632e828d016a007c010826101b211424e9c60111b527462478501101d270e253859c93131c041b4497783a6265a4b5c1eb0459257e17f833e925f080434189f2925b0ae411948299052000400785a8924f0cbc118490983d608c2483c6d31d5e1cda481d0b7010523ee17c836a91df09ac82748ed891a0afc33186c291b7251c74e48d383ca3542464c58913c1217e33e86770d0232b21b0c03b06c11f460868dd28f930784158821e8f1f0a0c2f885ed83da084a2d1c5610af7131c2a844f38e122f4420ac5d3006d10161d791e487c3184c6f443df83e61e3a1b0c0dd1ca60202190c2e90d1e0bba165c1d503b60ba417781e98ad21b420f3c03d01ce020208ac6fd0e06425407bc2b9045d01ee34085dc808b1a0481340298c02380200bc01700f6011420380d30052006425a85ed01ed01162038045080e01ec00b80f70ace07a207bc06d13de102c2068ebc802f01ec03889d30596102c2068361022a005c1ef85af080a105200bc11501ee01ec165840b081a274c1b0873b080e01bc7c080170292018419084051f7240044af85a70ea5045607b807b059610344e983610e76005c0a4803d0222101c08a90db098a22ec273886703ce168a1b0c407198e101c06984b5002e0b2c0a488d300f6102c4e980f7080e01bc2cb85ad06c2039420283e11f05101600b82cb029201ec278885e86c301bc0308f291e0a06a423d84f1080a23bc78842cb80f6005c279814713a603dc3e481110a3601ac2b384e7098e0d842bd85af0fa210246c984f113861024069806b005200642278d8f08b614e416589531a5d1f462d780d3019e01ac01480251b4a364427889c3089e367c29c845d1a6a0b2c0bf817486c3101c03585b90b5a0d846a147c98e76101c2968111080e034c06784c509ce15ac0eb84b50af513ce4e9807b002e101c27981150222131427385358ad6239a08ac1150a5913ce07b84f30e76242a279c9d300f6005c088840700e201bc28d88f9120613cc2b384e70e621bfc38188b90c521dc434a86b10d72242448386730a69168e07988fd0b46392c07d4115822a04aa2f0c03d022d03060f080c089eb1cec32441e9805207a2250c8c90b4912762d6852f0b2912668a491671ef51016069873b0dce257c0c343e1833603cc65d80fb04ea3fb2190c19b01ca03cc3e8823b054a1de488c90d1219222bc1f283e1199d079e26f85590ad603dc03d840b081a1cec0378f8101ca018400c80b31c0e025c49689430e6e22ec433859d08f613c483c8fea81ef005c08880f7130201ac03d840700da079c690840d198e3d720f3c01701ee05240f3806b002e044407b898100f6101c4e88409198e35fa102c5270c9107a600c908f07b1079e00b892f0032101c014840481ef01ac07b840703ce35fc03d8409131235e20f3c40701a612d428d806b00da03dc690807b11f213c42d68d8082bb1b8c3a940f781ee01f447640f780f6103400b807100de006401380f702ba42c47b9917d0fa23d3c7d885f109be410c109415d802e03dc03d840b080e034c068806f02ba3db48be87d11e923eac8b686e70522061e65b84ba82bb005c01e80f70102101c014801902ba1014775415d81a6481a07bc9d301ed045627888f881fb32dc25a40fb835213c409940f78ef2434403d840d0816) (ReplayFast.packedGroup 6 0x17740ff8203046e1be42e18129065915d646b86b913c514f6068862f1a75034606889e706af04ac2b68cee81a327944ef831f0d2a1c4439888b90ee203444d082d50ae9034618f80d301a21b0c4ef871113ca1cc445c887d0d2a22cc86d8f950c0e16fc4ee868911621fe44bc86f906520cb437b86f110aa22d438588fd12f204bc4e387530e4a15643ad856d0b12275429e815711f626341ab867d11550c7e76689e501a6033c385872f1d5a277c3888731116622e4458887d0ff2375c4bc8f9521ce1a5c4f1831f06520bcc17a898d06d63ad43ae854d0f6a190218fc9e50d2e278c6eb897901a6033c3ac83451d6a1d7437e89c7063e1a2c3a985430ccd0c7e4f280d100e201bc03682eb12d20b347b38e8d19ba17e4276831f1149439e6eb8f9513be034c06786070c8217144f187b50d123ad43ae85430ea536863458da09d9b279c766812aa1b70d2476850d98cf61cdc16a8eb6a1af18947e24cc988de33221f3c48507cd1f560d187d4a11b051c84646a98d0e1aa27acc6751eb13de62b28f788ca719d432949c58cea271277ac4211de9430606f917282d715940b550b9820227ba706c0351c1904a60328128a16f0ad486c50b5860a0da2858c06521ad3a0e0cc8e82870b06741c250a380ca43ca84dc6011e7243c4112508d83363fea457c40f0082020a3e9c7d30efe020400282208b53052c664840d20ce22bc00980030b513c8e04c8f229aeb1c346ba4f9f8e1a3e7a844c55d115516ee2b085ba8d831c8c36087588ae315c43ae507985fa0c4a82bc1fd0bc9413e1cd903185763be22ddc5810b7532ce33b867d1965014e0299040a017402c175502b8dfe1c04087478b81c21e2a68fc14d028e347a814c7050dfa0d02812d0c70ef5188e31187089ffb074c2fd4fbd87ae3ef27ccc1ad212d3d8e01b816906d93a1e3968e8685c70a7414f82e304cd06461088f98823b06540c8811d1ff9385e357900b0dd109f6123827c9a17385c69c8f631a1521862ad8860a0470f3c26484e68d531aa43344ffd814200da75ec0a51ff905ae0b58ebc84c70adc131501f81b20ba2805c2b7057619a2804c2b704bd40160d9813ea0070354174500183da09927ffc2f906253ff61d8803690230e1c351881310213fee07981329ff30b9c14f4ecb8c9a092a1dec3bd089d34064e48d011d9538fe1bb8e3e9feb123c1ff49c985ee27227c1c56509aa05ac7c18e490aa93e0e2b28f830aa211440b5905e9fe3059c2a84fed9a96114a7ccd02d1fa63e627f5c72b06021c227ccc11d06253b8e01e80829ac7157c6b14d479f32351c7718f3486870d0c7f3c1090e1134063968d009fbb19b4357825e9fb7047401b4fd385f60bf401b4fbd879e3ef2180c3011fa53f5e19887089f6713347c14f999f663e627e9c303006d3f3624284b4929f005c4a74fc5858208ba7dec1231f6d3e1e7c38e049f730c6418b82f706a13ede4b8831705f600da7d9c23d046e354a7d0c37906e60d927cec12306313e667b28ee31ad520a603488289f2f1c847c7c303067d3e1e0d8818e9f0715942a74f8183ca02ba672cce512d93af626a85509d730aec1774d239d7a348c2068eb8989b31345ef812f14ad3df62e0897e92cb005c4b24f7982da15521b0c27b06c13d761d784009eb317043284d359a6a084a7abc35106213d563868d128b07160c59f46d78b021b5a7a7c5690ea53d361a7839c82cb05941b54f498d6e1d627a2c5850eb93b3e17c8ece9e871ca438484158ba2105279fc7151e553cc62b6875c9e5307f47944f2d80be0f6401a82129e57170433a8d729e5309e42ef4e478ada391a767c123062e0dac0b2816d1d9d3c9e33a8eda97df1c4c38a8bee9d9f3b3c69ac1ed06d132d602f91ae899f133c2e88d8e93db07f4792427990e232d2138c6830e1a09c444588c31a6a226443f86cb04d6194a138c279113221b444089ed04e2194a792cf250e6d126615184989e4b40944f64f2186a24182773c34b1dcd3c4e6778eff0b293c4641988729e1b1d2c10089ed012a09e2785c86f10c93c1e2df88a492fb129c25042798b821b2c136827912fa194a5e0cbc10ce619e433a8bc28ca717043294937915a170449b4f058b8a1c6434b8f01843a181a77fc7b1092633ba778c48b0b29216642c86509ddf05b41b54eeb85f21cec773c1230625354633b8d509dc33d6c6004ed78e1a34d23f5c70b0fd5206e3b8881a9da7035c25a4ecf9b123b041304ecd8ada355a765c4cf20593b0606c82bf1d693afe16a89069d6b0d142ca875c9d5b1c8c3ac4ea38d2a1ec274ec4cf1a5d35861bb81c51ac21d3a74dc48b08a53a4616686ca848307f41204e87899e1c2273dc4a71cdf0b344834e6b86964242731c86711413986720805903253976260856f2101358e2518d629caf1a546ab4e55859e1b2a44bc877112d394e16782cd16b9392624584509c8f1a543ab4e0383da380a721c7250eb5390605a81929c13171c7044e3f85920e4247ac01711e938f609f833c9c73114c245848d1aad38de2e286970ca538d615b82ea86db0dac1b680a3060d38c605080a306d938a62628d2e860f0c1418380369c3f028471b4e0781b20baa6a1cd430eb538160ed818e9c070adc1304bf18e261c545f84e018b2a124c3ac4de186d21e44384408b8abe022a6eac3b108a1374e18285cd0e11)))) (q (q (ReplayFast.packedGroup 6 0x425288bc0e5222d477e28b87089fe315947f851db8e7e1d0461a4e5b9d92396a732d1d91cca11746e051d988c611646df51d5854e278a8e9c14b0269474624890d70c4a00d460051c58c52191278bc09b1e2d46e623f8868a3630c6c46651a39f363e1414e4e4f855e393a8cdc16f11f5465e00983ec8a8b06d42a28176a31b27e454781c5150d421e1b98acaa02b0ddc55045438a8637626c7c4c51b1d25f62af897c93d71d0439e899489431cf425045a5894e1692495d021210e405208ec68d13d1008e011809f005e006c01685591fee04742ae892a92b319c44ac89ea93171cfc3a0898a93af15742af89d690b30d241a0453b888e19dc42c853a9e2f0ab48584d2d8e1a34b26f3c0a50146379a763c67f1d8d3aa678b814b1d51462606680c91fee149c28f8594a30f20bc8894d9d8e4636728c2c73b1cf1460e567855b15a146062af8ad0a2fb028c0528086a2e7095c8b7c0b305392c3e5878b18a2d7085430348d591aa01428b1c0f3035204ca8afc54d2099088e0f0823904453b5633d8ed4a2a7210c7675145a34e26d2827c82107913c0600a82209dff1de40404e8981d222ba2c8c5911d1137863fc88c284bb095c12e821294df1c6478048ff869e23fa534c1b1035a350a47fceff19de23fc3d8436786ce127c6f048ffa09e0e72419c3790e820dcc40b431f863e368c50445e583fa418213ec37504f910460fd8260863f10443ff914511fe012c26584c90e0e1c0c391831f1d5a1ae43498209041a00da208d153228a29bc39188ff0096457c2088a770bca0f2c1e98fd30e1213cc2de8f2912e117963ff91450c9210468af841100ba017c2764411a28a457c29491610ffe12f439183d900662f443ff8a750a52297c25283c309c6147c53482f7028210440fe84ed8e760c62208c2f914961d0417b8a3f0e360bcc8a28a6f22a61c342f2886b10e620cc208873b0632084c3458a730b821dac2768eb0a2c3007c8d8515f8ea2139c0918a08a2af14040634279840209e446b5153a28a1a0453751518fce22748a5c2fb06214516391862d14ee18ac53a862f0e6e22e43b88a5f0cfa12946ac86c8a063124c81845938e4a164c3ad5143836a0daa16bc21d05ad450629283d89a83039c07580ef1a8144fe03180e705461e5289ec7130ade41f289dc04301be1a140565137928a250c3868b23205a0c5a899c5610ad205d2892c04d0169414e26090528d53173c354511f8dba23b288dc56b09cd274e23e89d2a22706740768798a21b0afc133510b8e32087437c51058906100a3bbd01506f21dda4a4c94901b5436e01f90daa1fb00fc04150f384761f4a878c233045e0cd484a50ef81f204ca876c1fb04bd17f624585fc9bb3122c6ec50eb8c2a08ba3fac7f505b1439e307870889eb17c427a4ddb9bb61d4a86dc23d0101101620b8404a1b30ea423a83eea17700ec04150a181ae12da6eac4811ba9347e019801d0d120f621b1c2f506c534260db814292ab255468f8d089c1711cc23e8e0a8fbf36d46d787df1b65401604d82a304d642827d9cb17141a07145734f95957a2a3c10e8b169ecf07cc15e822c9e9704148024f3789120edc6004ee7a3723b8617b834900b60c4a76ec00f002a420a502cadf038a2812766c47f08e6167247ec68911f93a3623f86a69cff0194033832c9c6704040a04e21858208ca464c5631191385609190909ae71c0c2a88555077e392204ac48b089d01ee25283c70d92025403d4d4b85ee3b9a356cd4b0d5a199a69dc6ad0cd122161a490908bbf0d2470845758b8221c444285750bbd337602f8ebc93e716247d949378e1a24da4f3c5391db127960d6817293c7018c8c649dfa12a08c24eec61b02b1275601e80f501ca057c8128082938f249c6008ee1006a0cd411849c381460af406d49b588ea0ea41f649a181ea06640af498d8352468a4bcc43912d316b47e64955829a052c70a48fd8b9219a2471c6ab0cd115ee2b1857a916b039c04246f780da3d2c37b8e330296388237bc149029a39fa2eec7011ddd14f62af888a87cf157c4e142d785ea0ca2068cf6f09e23dd2025c95501a2012c4f380170c7a26d2025c2d713be1c4439780d10bba268439888b911621f6c3fc804b05861b746eb89791f2a404437c81fd1e422632025c3e70096034429e85dd13421bdc347898d0e820dcc3748017136a034431c89dd05ae277c3888731116a1c2c34090bb11550f9e37b80d10a7a0b5c4ef87110bba1cc445887f913421a3c4bc8f950df226343ac875d0dd21c048e783e706d51be617a837906511bde00b89b501a218e44ee853d05ae277c388873111661a5434785f90d56278a2fcc67510da22044f985758aea194a2eec017136a034431c89dd0d0214f434782d713be16fc3888019204e07f43a98ff90ad602ca2bac1fd04860a6229ec2d713be005c4da80d10c7227742df871112d21a0c6b9431f8e12136c18b42d781a2005c31989b481a314f44ee80d1063e1a544f28611002e26d431a89e705ae25e476e834921b2268216bc9e501a2005c4da863513ce14f44ee867b063e1a5438a8731116622e443687710d9623f416b85750b870b0c0fe82371e6d0b5e4f2831f0d2a19ec38a873111721dc436486cb1166220406888e308de0b5c35c89e308b23d6216bc2c705ae1c5439888b10ff222cc436867b1daa) (ReplayFast.packedGroup 6 0x35467a807d1ea608bc7cd82331b5e24ec6d9831b047a48946e2809b055e36d46d4924522fe14446e08dad247603a40d68e2f216101f667a8063032e03542fb86150c3618646e28dbd08fa01f46d481b3035e36e46d58dad056a026407285b722b641c46dd910110ba1a943628139045a3d9c0ef8db3049209a416682eb1b6904e606780c90456489419c81391c3a36ba03ec6151b8a186c6de847d19ea480c03e8dc3036244d2901ccf501aa08b47b381eb1b5e08f46da9203248b33d46db823d1b6a0e6489ac5111b5901f66de84f11b8a17dc0cb831b026a1eb4417924f07e601f4007801321623c0615a8db891df035487545a391de168a49dcdaf047a168e8fd8db48af315e449d8dac8af303540a58da91b6e15e46d8833304664914116861909fe42522bcc0d724a2052c6d48db70e7649546de80e5032e018c6dc82b5036636ac04c879510b641c442e90f9223a43d40db8dc3226a3a3432585a309d215e4203888d886222341f745a3997e0fcc03f8f008af3370c6d5819701ae14b42cb85a30af214e42298dbea4ab1094284880f07fa14b41dc92538ace139a89ac5f70c0244d46de493b835e24ec6d4525188fa11fc23984791b7a370c6e08dbf083e455a85bd0b71b6924ee0a58dad036224ea927c4f107e11f563ea8db2a49b10dc8bd51f98636428e06a91f90459144667a80e501aa144418d822d046607dc0fa85f70c36186430a87091b7a371423e85b7138f13646dd451199ea03946dc80d701aa37946d7823d1b6a36dc8fd8dc5056a428c6de861b045e3e6c4e38db309d2144404d8dc308fe33b28fdc0d701aa1b7430a92150d863e6c8fd50a3832e0ad423e90a309e2370c0da8dab1c5e026485850a3a14633b404d924b801e36cc1f985f71f35379667a80e51b7203540f5896b1bca3d4c6de872b0c2a371415a847d0f2636ac0da875ea4930a0c175479381f202640cb80d50f25491e18d822ca16b412c67a454b89223002221c48b1b850cee08a846f057203a4206833b248e00fc221433b80d21de488c882507de17dc7cd822f046636cc01881f506761c246dc922b032e06ac0d18dc31b56152c85a9096a48f1034074846f00d2211c7a58dab013246dc2fb861507de371487a8db9056a068c87c5245845a00c40a051b785723e1411992251b5d110e6d78db7066622721fdc00b026103be2fb80ef1b820af46d982b91b6a0b046e28065054203647bd922b10ba43d435286c50c3636f48db83f081df0af46d9809b057236d41608dc500ca0a8407784730d8e110a1fccdc50d8e11cc07785f70542036427483f907f636a403281a721c636c415e8db321be3dea871c1a700ca0c8c7b090f9222a447400882269ec3002c0068f6087f70fec8715243811e33d2920c2a1057236c46dc81e50646373611387a91b9948fe6e280d908e611f423f84791b8236f46e18dbf07f60fe491f85cf0d5239f42bf84baa47f16248394b33852e09ac11e8b32a47b0e3c43487bd0666445c6d44fe7820e3f9a91dc46d08de11c46df8dbd1b86144479b5239829648de09e8da8a46b13a427891fea07b11c481e52338c96099a21dc01b014a36fc820843b240a3702918c06b01b548be20685ad1b8148b60ce82a710d148ae04d82ad21f148a615282ab1b6a46846d9522788424792912c239244736dc1998db09c3b2f4470e522180de436c0408daf007207ac020803717a236ea90fc1a7242f36dc909c3331b5148460829164a41f06dc09f5209891a36fc902c0911d91475642080691b6a03bc11e803f010a1de441290c923aa36c415281e11ed2087c6e2831b092612346e18dbf1e3a26d40d481a509d236a46f18daaa3ab21046da80ef047a00fc042878310961e043fb8779104a11ac90285f7240e3714249848d1b8636fc04e89b509d213c46d48f4b1b5636e40d191d4a40f36d411e80ef05521b1c7cd82db04d636ca902c46b01de46446df848d1b8a1b1c136c26d095548060fa81f306d147fe0a28da8a3f307ac0fa8316a3ef40fc6db51f5873236da446c3a51b75211e0748084908310342048cf5012236ea2a3c2bf091a198c476845108a600d42a386d104c120d68f48db103d603bc41a8847111a43d442e847d00d21034255826d0bee3e6c6d98f7b1b72069c6d482310ae70ccc6db426d881a11f444f919107e209b46df85731082370a3f4c64d1be61fa44098e4e9ce30abc1258e710d4147ce15b82e90e0e0a0c18b441d883a014a377c09b0ddd47be0ce8db8a3d708dc11d8daf19ea43a68f490e91b8147a67b49187a24233d27b4c0ef056608ec705c40d13a522b60d581a31b8615346d540bf8002003405f484188de22b444690f507de0e944208dba915b0aa4363846f0d4921066ec854d107b36ac0d18db884db003c15486c701de11bc03487991096204c255826d0d4511a67cd8db284db157c1d483a5075a005400780ef08de01a46618cc50cee11a441e884110fe22b432b826d21aa0dcc24c4bfd832e382c6d68bfd020a050c6d581a50a0a370a705c19904ee36aa1f4c093080e02446dd8429087636f47058601074a3da40488dbb01360acc0338601119a11f41d2831b07d236b46dc8093080e10ec1f791871b81479e30083a508fa0fca308c28f02c1182e308860aa3c7106c1f051db8e7a476a8f0c50709fa1c22288c50d0a22)) (q (ReplayFast.packedGroup 6 0xacc6dc8099222524ee8fb8dac92070aec894480b9016203e0d58db890171034476847d00d20abc04d879510d21e648338779105e202c40786011b623e144968daf063600fc04291b71b5213c48cb898c901f026c157847d101601a4476907121521e64417840d00fa1da492783f11b5213a48db8db12362050a405c06911da41c48548799105e103403e85f7113e493c1f880151b5213a40a1831b044e488a2bcc2b905d611bc24580af1b7e4644416885d0af236cc157864d0d4d15e62458dbf232220bc3c1840d11da0a0c7b38daf007e02146dc9225056a36a40d3876c887736cc0ef8187855e3b2a057c5f7015e36c415c892d05de0bac8d186910c820d346db40af830e33d42fb846f11da01a403e86011b8a124c15d86c30c9636e41fd91a101b636cc05081e5015e36aa1fdc2b100da36a40d383231b6e2e2c29b8dad071a052c1c4880b101a43741fd8794830f01f421d92051b7e122c8ce92311b620aec3008dc4826b42a4469407d8b4615e420381351b8223b40c38dbd00fa36c406b840f1b76056440789d10bee184c27485091b8637146d481390566180e8718db88af304d46e088ed030e36f403e8db10af211cc238846d1b8a370c6df81b7036a06c41db8da91b7236ac6d683230c0633d40a58f8d20ce1dfc8f188af1b75180e09a8dc10af211b46df84711b86061c6de842722ad15e62d1893b1b5a04d46e088ed00fa36c42bc80990002002c6d581b31b5236e40a5890304e915e609a81871b7a01f46d880d70af2371430981591b76180c15582a51b6636d488f8e648c07061c6de85791b8a184c09a8dc111da180c03e8db1032e467c11d8db51b6e1b7421291088af304d46e088ed030e36f403e8db100ce065c06b8579056643e488c88af010636ec00183af08360ff42748e2517f714246d4493b826a3704476860300fa36c40cb8a3b035e06b467a8da91b5638bc6dc809905620c8c8cf90b1047636dc2bc8db517163712476c0e90b45180e2fb81871b7a04d46e080d70c060ffc4c883af111b3b246df47d582b236ea301c18709eb10946de4187826a370403e8db100ce065c23781871b5206cc0db81af1b7236ac6e18dad0562026407690f90f2a43d44068a3b19ea103481e86c509ea180c6e2888d0bee10c46dd80411cca278c476821d0fa91f4e2188dba8c0704d46e08a3b19ea103403e8db100ce061c6d481af1b5a03b423781b31b5602640cb8db9056243e488c90f50af21804041800707dd13d603e8db1030e36a46dc82b1032e06cc6d58099026a37040d78dad01da06dc6e18067147633d4206903d0d8a11bc87c90f50c06236c1f78239074a36bc6db84f51b75180e09a8dc1030e36a40d78dad01da06cc6d58099032e01f46d880671b720ac40db8dc3147633d4206903d0d8a17dc67786468b5301046dd43e1881247f20c3c1351b8211bc03e8db1032e061c6d680ed07c213c46e181b51b7236ac71782b106460264858814b0b450f8609a8dc1030e36b423780ed0b52168a0c3c1351b8211bc03e8db1147606b40d88cf51b56370c6dc80e909e2233a09cc47b027236f209ac135220633d209ac1351b7104e623f84771b8a0f846df413580fa36c40cb80d701aa0ac409a8da9036606dc0d78dab1b8636b404c80e50272061c6da86e70c0624ec3de81cd0b2e1f4a49dc07d1b62019c0cb8f1d10d236fc23f847b1b8a36f421083e1876e0f82301c38d22fd061e09c81351b5206bc6d680e5036636ac04c81b71b8601f46d8819701ae08ec1c78187039a165c30187d3886e12ea301c07d1b620ac403381970d8a1b6c5fd8dc523721fc20c3c139026a36a40d78dad01ca06cc6d58099036e370c03e8db10562019c0cb87bd0f8621a43e9847b0bee24ec6de41398af2371436d8437214104d606b81350af2052c6e28437239236b209ac07d1b620c8c158819701ae035483d87a3027204d46d58dad036a03944538dc30c0636d42788daf22da1b9c6de8291083e061a83dc07d1b620c8c158819701aa1eac8e690a920f608ec6da917f216f0e341c4507b80fa36c4191819701aa41ec3e48e0f01ce36bc6d98db521470a0c8b64de586e61dda598c1fb04cd24ee23b8dbf11df107c4c8479381ce168e51d8cf48673039c86d4139835e06b46d48df71b5501f603e8573214501f651d807d1b8a36a467a857902720ce203ec8ef003e412c03e81391b5101f60f581f31b6607d403e8dad035a36ac1b88db906ba47ec288cdb31b5e36d414b826b16610ce66d68db90362370c0d68dab01aa0ce4117822d11de17dc18d8dc51bee11fc15a87ab0f26473442e80e7216d0ce66d68db9035a36ac03e81f503e636cc1b8835d143104e667a807d01ca052c09c8dc511de07ac0f98daf1b6600fc04087810fee168c6dc413999ea052c9288139007e37946d74139829601f48fc80e5032e04e4040800b1f1504e62bc806300fa065c0728f01213901f606a851100fa0ce409c822c86730ce490b4511867236a406a851119ea412c00f85730459144619c8da901aa15e46e28db712760ccc4b5433981aa0ce418d8a3b19ea01f42bc814b00fe37146d6893b035a06c40f58f531c5e370c86b85f71b7a2634278847b0f5a20bc1f8433981aa08b400f81eb0672412c67a85791276371219cc0d5045a007c825807c8273007c825407d832e) (q (ReplayFast.packedGroup 6 0x1dac6df8cc108ee4312110c25d018237141608db108520afc6d9801d057636d42b98e0f063601f41108142849f076c6d6422184ba03046e282c11b620afc6d981e51f82007415d8db50ae6019c0828dab1b720d743c9810706e215f404c810901e200c4288822102c61eec86791670f2a092423d82691b86084c28a91ec8443007412e80c11b8a0b046d882bb1b6a15cc15f8db3085207947e08221209633d403387930afa04146d580990a5e093c3bd915b08ea11bc1f18dbf1b8222d481985a8849f14bc12e80c11b8a041415f8dab1b7236cc1ae82c11b6207947e080d900664404127864b08ae15022b9c23b216910a612e80c11b8a0b046d88067020a36ac6dc82bf1b660d740f282bb1b6a1e4c2be80d901323f0407880330f9e447488090c721f2093c0b184750c9610a21f4c0c11b8a0424083860a818315f412e81051b56026408481071f8203046da82b7057236cc6d885730c4e0fa467a8db70d4e418c6de46a79b62019c03e847d22b623b40728dc11b5a0e6488846278ae61f3c12e80c11b6a0ae46d88067020a36ac6dc82b71b660d740f2810706e215f404c8fc120e6456c3138dbd0c0200a41f48cf500f2293a313c25d020a041c34a80d90066300483a91768ae704146d5825d018236d46dc82b71b660d7415c8db103ca15f406c8fc101e200cc88090c7049e058c325864d085314bc22b8dbe818303046d88031020e04246db83330462186487340c1803a030411d91eb19ea22fc6de40c18f2615f412e80d9020a36ac04c80330ae6370c23f862719ea1a9c6de80c10bee10a41ff40c18d4e36f43c980c11b5e10a404746a78f26180406090e91b5d189e2be8067020a36ac04c8fc121f243d483890a900fa189c6de8601005241fc00a831b07e613a40a146278afa04146d580991f82097406c8109020e00cc313840720c9189e8cf89e30bee01043ea45738066189c239847d1b8215cc6de46278f26168c2be81051b5602647e0825d01b200cc03e86271b7a180483f831b2329189e2898c0107fa17dc203919e8afb041441e45738a26489a2a5c64b0d4d145e2be8794875b00ac012807d01b5097612e8db88707122c6df432588d603c40188491092612346de8dc31b7e14e466083a921ad09762b98db100ce04146d58099020e3f0407880310346097418e83ad219e0e0c2358491092612343cc8dbd1b8636fc41d853919820ea41ae832508910e0e12e8109020e182c019825d0a2e0c740828dab0ae636c4033810702120e0c07880310a96189c05c8db28a97019c32587550e12198441c451784ba0c740828dab01323f040d185731b62019c019810702120e0c3cc883b075a433c07880311b86223c6df853919820d746d986270cc2192c3848449075236f428b854a911f36ac22880670c96198c41ccf811b650e0e1c18dc308f611dc6de8dbf0ed7152c76591de8707197c6de838308ea36fa1c1c3830d56392232fc5130a950eb612e81051b56068c04c8fc10ae636c4033831d0f2a0eae015802500fa11ac06d43838d860cde32f87550e110c76012802b00fa23b406d84871b8109760828dab034615cc6d881071f8203c4012802b006201f46e2825d11da036c6e08483090a12046de8dc31b7e180429c831d111e20e474688d1064b192c3138db2863b23b46e084851b8612046df8539219e057a12ecdc5020a36ac0d185731b62019c04c8fc11986331482a907320e243e485490f504ba13a42848dbd0c02479c65f83f31b76101c00a83ad0756420c1138325063a014c6db876b19ea22c403f87310e7629ea12ec1051b5602647e081a30ae636c4033907320e22174854803304ba370c19b86011b9a36f219bc5731b62041c0828fc1006201f4746864b0c4e36cc469831b028509768398033070636f46db8d090ae636c43008067020a36ac04c8fc1034641c48548109020e0074018831b066e234c113907f0e1236cc0f091eb1cda36bc6da85c904ba3bca839c107020a11fc23e84791b8636f46df90751e6d41563918dc5020a36ac0d185731b62019c04c8109020e3f04078803300621c242e786271b6607941ae9073049e19346df907b0f2a433c0b1852f20aa1d7a83dc03308d61142839c0991f8203c43f29101219e456c0b1847d08f214bc6de90731b7d189e1b582668ae715cc83d46218c42189c38450d788920d4c91950a3806208ba83dc03104593f067e08f011b893f067e082a1006243aa311c61f0c453f066d88f8d856236e242dc2b31b8a01f424392288afb216c2be4ecb891a197c22841f59d9607d40fb91e09d9700d46e6c425080122be15984f10c023732234c47308fa11e46e08dbd1b7e029445b400b8576036c24989928007052c0cd80031f8100060d3806511da052c00088af0ef2446441290d123a604c4274800b00263b246e291d11b7a11bc44f922b0bee11a2457c8ed115e36ec5e88083080e10346de81150c3647842004001834e01944768001000e000c01f81311b5e1eb486e8f85105e17dc44f8dbd0c4a3714764c473056a43e2198cdb903560cc46e1457f80ce36cc04d8db90ef244644348cc71b8636dc198cdb9034e36a40d18dab020a06746d6807d17fa0e64198813f03b60da42bf909697170adc85148b5847622d219dc3a508de01a447685b707de052c4178da90a0a0cec7a58db11b56) (ReplayFast.packedGroup 6 0x3bc6d880c11b5201947e0801d21f2447411a8dc5057e36cc2b98e0e846b088c6de8fc10c0247ac112422181de36c41118dbd018236a40328fc105760adc6e28db30c02026c85288d281df003c6e180c11b5201947e0807d04ba036415e82b9058236cc6dc8db51b8a026c0d387930f3220ec18e82351b5a03bc27485af0b2903be11080c11b52097415c8db50f2636e40d380ee846b0974110800f1b860af46d982c11b8a026c7e082b91b6a1e4c0608da900ca36e40d3879910760c7443487bd20e2473406c807d071e0c940774221801e370c12e82bd1b660b046e2809b1f820ae46da8793018236a40328db9034e1e6441d831d10d21ef483891cd01b203c4018807d046a36b41c78221064b069c27485950b2e07340978388863b03dc6d582231b7a14bc2a688d11b7d08d612e82bd1b66026c7e082b91b6a1e4c0608da900ca36e40d3879910760b046e280d9001e370c07b8dab044636f418e84e90b5e08d48268dbf0a5e234218ec25d057236d43c980c11b5236e40d382bd1b66026c7e080f10062088212ec0f71b560434019801d004a00ac018822d045e183c7f542358916457a0b1c025005601f447680db090a3702007c1631b6200c46dc825d001e1e4c6da82b90a2a17dc117400f9b720c741118dbd01e203046d4825d131a1eb441790dd02c636c40d484f101ee36ac08580651f8200c488a922b001e36cc1f982bd0bee08d43938340863b088c6de80f1018236a412e898d0f5a20bc86e81631b6206a427880651f820c7488a922b24950c7607b8dab021a1e4c6da82b921e217dc28a425d82c636c41b88db50f260c6c0608da90352088c6de84f1006208c4077822c82c703046d4825d064a36d41118dbd02c63714300831d018236a40d484f11f8203c428a8f6122290c761118dbd018236a407882b71b6636e419183e31319058e1928db5018236a40d482231b7a13c47e080f105760c740b183ab81ee36ac0198031013602746d983ab1b7d0c9600e832521690eb6331910c821318048f58108864b1e4c0608da90352088c6de84f101ee36ac7e08033006208ec08486011b8a0c9404d809d1b6636fc15f83ab891a198c133817108ad0c960608da91f8206a41118dbd09e203c40b1c25d222904266688edd07e503de07b849d1b8a0094015807d05760c7406d849d1b8a03046d481a10132088c6de80651f8211ac2468493090e1e646df8dc31b8220bc1d484f110820fb207bc0c11b5203dc6d8825d1b6a36e40848793093a371407b8db1018236a40d08099044636f40328fc1006201f41d5915b20e2233c1d683f7218e20dc8e684e909e236cc1a98dc3064a099c32586631b7e0ea4224852f0b2a16bc1c4838f1b5904263c9849d1b8a03dc6d880c11b5206841118dbd1f8203c401980d9057e36e46d9835d02120eb40b184750a5e36fc35e8456893b03dc6d880c11b5212746da87930c39127631080d9044636f407b8db10c0203046d481a101e201f415b8db31b720794920835d064622bc27488cd0afa370c3e788ed218e370424e81628c43088c6de80f71b6218040608da90c42097428a4621818236a407b8db10c3b09742be45a9a32236fa2bec2231b7a11f40608da903423f0404c80650f3220bc83890a901ee36c430080f12162150683f8227002a07841f78daf080e01fc9214515844636f40608da901e20094015807d11da036c6e084850902370c30e8dbe81ef00c428a85410f2603dc6da45418a8215f415e8db3075a36e22bec5152145152e2d685948a83088c6de8025005601f4235847d1b8a0b0406d45158182055c81580310a2a23b43c98dc11b6a1f9c15c910322fe0c0c1a08cf5073203946d64515818236a42fb8db90c2a371403282231b7a11f40d08fc1013241c442e83ad1b660fdc1a9854b19e50fde0608da9013206840788fc100ca430a1d6c0c11b5202640d080f11f8201948ac4223844603046d483ad0c360fda214c0c11b5200ac03e8db9233a0c8c6d843f780660fdc21283fe87ef088c18d80c11b5200c406c8235075b36c412ec3231b71088e0608da91f8203c4019825d08d6123c24484831b8636fc6e081a9013a23b488a84e91b9a09742478dc3018236a423581a90906370447680f11f8212246df809d222a13a4858806520e242a400e85f707ee410467a814b1b6e36b430d873b1b6214b44698225044616d42658db3047636bc273878f1b69097600e842504ba410467a425d84ba36d41d68dc1006610941fe84d109d20ffc0608da901e214046e181a9026e419c214814b0a23104c6d644298f2617dc0608da91f8243cc6d886210c4a042c6e28dab08fe3c8a12ec3ad1b8200cc21283ff07fa0094015807d04ba22dc48191a1247d0eb6019842507fa0eb41f4c5011b850eb64768033084a0ffc2fb83fd09a213a40608da91f8203c40d48471222a02647b08dab1b62042c31042d1810a001410f425d818236a40328fc101e200cc1d682b9056e36c46dc8db3034e026c12e90f911da370421083fd07fe13a42fb82d107c71ea44694371857200c4923425da1ba447409b918b11a5088688a831b046104263dd91cd22ce1edc88e81e50646092410f82c91e8d03067e080f10066041408381091b56026412e857d0182371415d82bf058236d46dc8db31b621e4c1ae806707d208846de865f1b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33d409a8dc1005248542468dbf232220bc3c18207015d00a62358dbd147633d400581351b8223b42068763128e37140148db102ba36fc2458dc31016376c6d9415d88d636f40058a3b19ea04d46e0840d11da251c3b18dc5005236c421f849502ba15e209ac00b08d6036406980cd00fa058c37391ad090237141758dc3026a36fa103c03f208636ba09ac269026a36c41038daf171636cc3268894826b0ea416583f3104e20ac880880d026a1f9c7b3843a826b203c78081348597003c03e83f6840f09a470981e10f9e44040c38753050e36ca057c40d108d002e0058db1015e03bc6e286011b7a081c77a8dc0840f02bc0778dc5001636c43008dbd0bee10944c88dbf08f2027403882b3147633d4031800f00fa23b410382b723420c84174848f0506370c6d787530472078401f82e121f2427488e821f05960c6c91c8dac85c3067c6d685b51bb9081e47680af01de37140058db10c0236f42fb8425132236fc23c809d056636cc0f291d91b760ebc0ac84011fea407c6e18269030e459c6e38bfa81df1b7475c40af801636c42fb80af0d8a1b7437382e505ce37146e082b30c0236f421288ed00fa11a41c68a3b19ea018c0778991091e36fc6e1809d1b7206ac3ca8799101a204c1c386a31c9e0d4c32582631b6502be0058db10bee02bc90a8dc50c0236f421287b10c8d02be22184f50886002c6d882e1085237042fb80af1b86081c6778640840f3704237840711da09a451d8cf5001e01f42ed82071b5e17c414185e91b7636cc1d2809b1b72331c87a8db707da08d46b64443801636c417084291b8217dc32384431b7a02bc67742078472078401f8847040e1f2c3c044438bee191c03e80ef091e395c2488dc481df01c407780da885317dc03e81631b8a18046de8483116e1084077c02f07fd002e2fb82b91f0a3e6c0058dc10dce0bac14e8691086e190a005c5f71f3636cc03e800b1b8a0ae465c80ef1b7a28ec67a880b1b8602bc37184292346407a214cf850bbe24b2005c2b919720334496806f00150fde6db84f1242648d2077c2b901dd0fae90b923487c709ac16d43ab855243e21acc4431b7d0cde2848dbc85a3003c03e813e83e705cc6d541df88de10248bc410d9b7a36c40868daf03be37147b485a2821b0a9403488ed08d6003c03e91e91b8a12342498dbf1b8602741d48841021a41c443490f921521de487a83ed246a0c6c1689186821b003c03e81a91b5228ec0868cf5136a20b441790a90f060cdc16841df858648248ea8cf4827337142468dbf0926370c42083a9013a077c03488ed08d6330c662821503d607cc6d78db3054609ac407907121f212648b390f51be60fb41f7864f09de13ac40483591b7100b647682bd058236e46d98dc5034e026c76440039b6e000c6da82b9055a026c1c491ef01ca0c6c037807d066600046d48dc1005a33b478b8e2f014246f445b8d6e805b0ae403e846b08d246740168dc480070ab4121809b071247bc072806f00c6003c1618003047a36dc6d78333247a07ac6d4846b07560fac04181391b76017c1f143eb88d601bc0078039008236ec1f1cebd13ba36fc23a8dbc87570e3c1d54139880e102c09c8dbd1b86186c6be43ab8efe1f0c88b4003871247bc18d8db50f26003c6dc838f075636dc1998335065e36a491080031f150eae6dc8db3014236ac6c0835d12950e260a5921686e336dc000c31b06660cd41978da9000236e219bc31b02790c9611d82a50f26018c2fb80bf10d211cc3098dc4863b17242fa425d807e0aa43c989d3010a36c43bc806f224601f41548df313a636cc4e18db0846b04fc09e84ff0a163f5a113c13f1b51088e16086151971088636d8487249907d61d791e282c71b6c2438137886e12da09ac31b0dce0bbc85b8db8821b003c03e810b89d204fa07bc61b01df07d411740c1833e3c72016c00f005a006c01780a51b7e11d46de8613084237b2012c32f1b6d00561608db1114e36e2007c033044636f407b8dab02160434007846b08fa11ec23a8dc51b8636fc2a6833708ad003e012802b00fa003c6e18135002a41446e24015826a003c6e18015018236a40778db102c63f0411182211b7904d600a80ef1b62088c6de80c11b523f0409a82270442371209ac0d9002a03bc6d882231b7a03046d480f101761e4c6da842905760adc09b8dc51b661eac3008134844f00540778db1018236a47e080f1057e36e46d981a7064646a2110c6010c0500560778db1001e370c1118dbd00fa13a400a88ed0f26058c6e08db501b216b421482bb056e16546e28db30c02234c85f831c802b03046d480150433069c6dc40159b72088c6de80c11b5203bc6d880651f8203c41918221002a37141d590f922b642c488c911d044e0f941f582190f920b448c38dae843303bc6d880c11b520194078801d04321d9403a90b4844f03046d48fc101e242c403290f9223a43d40778db1044615046de4015844203bc6d8800f1b8603dc6d582231b7a03046d480651f820094300823521f243d488e8227002a07848de83ef1b5e37042069186846b088c6de80ef1b62180434a800f1b8603dc6d580330136027413f8db31b7e122c2a684570cca343a110c0ef1b62003c6e180f71b56088c6de803301b2088404d809d1b6636fc15f854d08ae371433286011a1e09fa110c2211b6a) (ReplayFast.packedGroup 6 0xe9420581870f990aae09a86a91ba9088e6e28db301360b0c51d8cf5087e19341d4866f030e2da42058dbb044636bc14b826d84d62cd2111c00f01ee36da0c3c5f708fa1e4c51d8cf500c6003c03e823d1b5e36dc07b8dbb08160fbc87a823521f2069c6d440f786123872014c06f00021e4c51d8cf500c601f40148dc121c236fc04e81871b7a03dc23a83a9047a058c6d78db71b8a3d4c4b58333065e0cd415485f70c1e36e46d48709034e43e487a83ef0816271a0c3c0291b8201bc03e848301b600bc30d842122d103de0148dc100de000451d8cf500fa10fc07b8dc3090a270c06d8db302c6371432681870446101c12e8daf1ea6379c4ae4223890a28ec67a84bb245e25420c3c1630dc219ac4ae40f78052370400080f7080e058c6e2880f05520ea423a809d0f2628ec67a8063001e01f487c90f5030e232c1f583f2830f0aa43c98a3b19ea018c45187f10ef2003c03e85f71ea636bc86d815d1b5a0e2491c415d855216e4888838d05be1b1425e40f788ea02740148dc100021e4c51d8cf502c63714154880f0ed2278c2fb803f1ea636ba014c001147633d407b8dbd08de00a42fb86151b8a0aa43638139007208f46d788350d4900e63c98a3b19ea02bc01c8007008200fc44f8dbb1b5e20b42f881eb0fee084c13482da82731b1c2378a3b19ea10343c987790f062094425826c805303dc6de8001058628ec67a807d1ea636bc01f823d015e1e043fb9207045e04e465c400b85460f8a000cdb50002002c6d882b901ed002e0148dc11b6a0004038807d02ba002c239846d1b8a36fc15d80a501b5056e71880a8801736d4005815b1b660aac0148dc111da28ec67a8063030e026c87c911d11a60c6c007807d03e736e40f0c323246d061e0ad8db7066236d20aec15b1b6607941558a3b19ea00a46e088ed1b6a0004005806301b211ac24784890922370c6df8dc5101e193404d879920e2204c8b386a1030e1b1413482ea82b728ec67a815b1b6e08e46d780291b8223b46da800100e2018c03e91a1019a00943c7848f0912124436283991b76370c6df8dc51b5a36e4207809d0566067481e415b805237044768db5000201c4005807d02ba46840ad846b091e12242488daf1b8636fc6e281e1013a0acc407908282bb36dc0148dc111da36d40008071001628ec67a806300fa36cc04d82ab0d9a447485481f302ba036c235848f20e2203c6e1415d9b6602944ad815d1b7d07ce6d9809b11da28ec67a8063057637146dc83311d91057630686130cde3714326895c82b700a46e08db5000201c403e91a10f1e122444640299b6a3bd4000c001005204de3738136826b10b425b40ef880e45ea014c0011b7a002c03e8dc1005236fc0778db3014646848ce8db100da36a451d8cf504323e343b640ef9b7a002c51d8cf51b8200a46df9191105a42a40778db10556234c0ae876d022b0c6c5fe8da881df090c6de800b147633d46e080291b7e46444138837000201f4037811505722524111919d0cde27d46e280a1055e19344688dab0eda056c4ca40299b7a37042378a3b19ea103447680010016018c007807d014a46746d88029026a07cc6d980ef1b6e37146dc8331245643d488e83f1119a13a4127c31b064647fa0f9c07d0a6e468209ac00100fa02948ce8db11b7a11bc4768a3b19ea018c09a8dc50576036c1fd8db882bb11bc51d8cf511da018c1218db71b720cc4191922b223a234a09ac46f147633d420688ed0016018c007807d05660b2c11c8daf1b6e0e646d68db9033a03346d9857f245643d488e83ef119a001c18d92390105033615b92488053000403e80a5233a36c46e08dbd001628ec67a86dd1b8a0acc16582391b5e36dc01482e7210a009c00c806d1b72084c6d483230c560d244bd40298dba37146e086e30ea628ec67a82b3059608e46d780251b66202c6e1840d001601f42a18dbb0b4e0cec1274025856e3cea000cdbd001628ec67a80d900521d4400080cd01de45fc1778dc51b821b1409a8db1022a468c103861902ba36fc2458dc3101636cc8f980250e11057622c84df1b7504d6134846b147633d415982cb047236bc1418db31016079409a40cd800211ac0058a3b19ea05746d891f51b5a03940668dc105c23714249848d03e6370c6df90f5013a331c6dc42e1947633d415982cb047236bc6db82831b660cc4405876d06b1033651d8cf523ea36b4072846b01b2034c0668063001e01f40b191ad0902216c6e28dc31b7e067c04e90f921ea3ce446584e9044d0b2e51d8cf511da382a0f9ca3b19ea058c24685a91b81057600082e70ea2002c23580d9234618546e2815d1b82081c0f9893a840f3d9c44e829c83e728ec67a80e5071216dc6dd842d0ace12f20aec0d9147633d42bc8dc3101636cc7b391f706e236b2000c00b01b248541758dc5147633d43738dc1081a23b4362901f08d6018c007807d03e636c40ae8daf1b6e0e646d68db9000206747b392391b6643f488c922a83e728ec67a840d08d60acc6db83991b5a36e40ce876d1b7e122c6e18cbb21be21220aecf85113a18ac773402981b200a41c5846b01b228ec67a8063001e01f413487530dc60a1c1488db31b5e026c0f182391b6236dc81f8dad032a36e4072819d00060ab483887e722ce480412481f2826b39c46e1864d070500a60058dbd1476)) (q (ReplayFast.packedGroup 6 0x3bc207bcfc50cd103be173839a818b173c2e4863e817f1a3c25b4085879e0f5c2728fb680fb19cc71b40398d2e1b22016c6910be9003e1e19056801b04946c18856801708340928316800f11c40d58868800b03ac1d540038572227444282e88003000400182191b51000e1688001000a36f40018da903520fa2001c005066d00060058dc1000e00040018db1054a28ec67a823b0f26003c03e802d1b760104207801513c61de400690c9043e0c6c0f9402d810a36cc051800b1b82001c0028dbd00e200040018db1054a28ec67a823b0f26018c03e83af005a43e404e8dbf0912036c6dc82bf007217dc1fc80bf080e031a01cc0051b7a02746df848902b100b60428db30146002c6e080051b7a01c4000807d005a00e41ff80db07fa36e415f83f8807300b40028dbd091236fc04e80c5080217dc01c40c58002000c6d882a50f2628ec67a8063000e00146de84891b7e02743cc88130476002c6e084911b8a1b1c84f826901b202146d986a30c9613f42838410810b002c6e08007000a36f400080031b620a9451d8cf504761e4c031809b0dde3dec87c85f710ba446400a8dbb075e00b44c88de91b7e371432686c70d4500b651d8cf50002000c6d8823b0016370488c87d3002b010420788468017058c0028dbd002a00b40058dbf013a021401cc0391b71021600080031b620a943c9800b1b7e027451d8cf500c6001c6e288a30fe200146de823b002a01f42fb842f220a36ec0208509213a36a40a5815d1b5900e60038001000636c41528a3b19ea08ec3c9800f00fa41fc18d81e0805b36e40d381ab033a36a46e18dad23e21ffc8234015800a0212005c0051b7a23bc2fb8437000600146de80011b720edc24180071b620a943c980c720d613a48718da90a261d7a003c0071b5211ac0028dbd00e2000451d8cf500fa49446e2800b1b8611c423b8dc11b7e107c8708991002a1acc8bd8dac801749446e280051b7a27442808dbb0016370420f80298c263bda005ca3b19ea010406280051b7a00040018db1047611b420788471b7e1de41928f36800f00146de800f00fa04fc2898dc308e211fc0168dc0800b003c03e8007018a0012003c039000e002c6dc4007807200a46e08a3b19ea00043c980031b620a9411d80ef02c6371446d840b1b7608943eb8813000e03dc84d8dbf0902375409a864b20dd03de007807d09d204b41134007800636c40148dc101de28ec67a800104760a9411290c90ef21f5c409882f00721e4c0b18dc511b6101c007807d0102001c8f783f31b5a13a409f8da90352370c72290468073003c03e8005800a042c01c40ef8c0200b201cc0ef08f600e46e140ef8052370400080031b620a943c98109005900e60148dc1090a28ec67a8039080e48bc25a40398052370400080031b620a9451d8cf504761e4c4e9802c800b00a46e08005005b058c6e24005800a28ec67a8001000636c46d480291b820a9411d879313a611f4084840709e2370c2d687ff208900166d48001000636c41528a3b19ea08ec3c98063005a3714300847d021209fc841907f10d200140978efe805b00a40b18dc080530f6c00080031b620a9451d8cf504761e4c03e8f69021a10342378dc5005236cc05182bf01b601b46d4821911b2018c43490f913c646943bc911d000a0224097821e805336e40018db103ca026c2378a3b19ea103400082a504761e4c031800f00fa00a487c91a5223a13a4127821e805311bc51d8cf5081a00040018db1054a08ec007807d034e36a4005821f0fae43243bc88b5000e04fc27487b88017069c08a400380021e4c51d8cf500520a8416082bd1b8a36cc6dc80031b8211cc36380391b7a10340058daf106a00b42fb86a4805b000401482c100060b0c0168db70e761914323868d0dd100e601680031b8200a406c89dd0c3636ec4c891d8805b00a41608dc50002000c6e082bd1b66026c6dc82a10f2628ec67a8407001636bc01684f5080e11cc3c98a3b19ea00e42fb8909044628ec67a80410fa500e63638139007100b651d8cf500021e4c01482a10582371415e8db31b72101c0058daf03d6032c037800f1b6e10946de802d0452186407b402d9b7628ec67a80011b6e1e4c01482a10582371415e8db31b72101c0058daf000637041d2802d12120cd43ac402d947633d4031800f00fa17dc307889f046a43d40168da8800710dc0014085884236f2005c09b00c600fc11e826b03c602143bc878122461fdc6f9914900160b641bd869910d1000e01482bd1b660b046e28001000636f430d87ed22d226441dd8dbf0cde193407789091d0e249c6db40ef9b660b0c51d8cf51b5e0a5c11e826c800700a415e8db3013636e41608dc5054200043c98a3b19ea018c23e800301de36fc6ea83b12066192c47e83d9115a017c8388daf22ce37ca077c029057a36cc1608dc50c9a000c0c3847d1b72036406580010f260b0c51d8cf504520aac6d787df0fd209741c786c501de36b2155c5f1121239ac322422980de28ec67a800f047a36bc6db81eb12120cd407b4003947633d46dd840b030e00a415e8db300020b0c0018909166636ba001ca3b19ea00a415e8db31b72036400185108447487c4f1418780520b046e2847d057a36cc04d8db905420364065806f00021e4c51d8cf50bee18643078229044636fc1558dbb0082) (q (ReplayFast.packedGroup 6 0x2643b387b724163f22070c04305fa01b4134820d1fa60e8c3b387892182045a03bcfc906260bf418c909102363ffc00184f91dd201dc0bd8dff0aee3e4c77680d5027901de18982fd0632424408d8fff000613e47748e51041a01dc09e81af20963c7c4638d7e8007046c0018d4d0631000e18c8e511bfe010c75880f3000609a40858fb101c2044a085c17902363ffc001831305fa2794774909104d23ac41488283040e042c7c98f73053a3f22001ce511bfe010c75880f303063ec40018f7302163f247258274830705e408d8fff0586060c77680d5073607520c1cdff1f2609bc0708e5100863ac40798113815a1e243cf811302174484085417b823602c20bcce511d623c7c08d8fff21220c640bc8d4d1bfd05e60cd814701e6339c674804301be044c85983c50f3e0e343c487c1015a44ec0e5826902f2157c0d3881682370a3c08d416783ce063208dc31305fa0c640f7822d1e3e42447ff8e511afe00f40a680e51f92067415183c51d62046c7da817b0aca065402b8fd3013e060c0bd914d1fc6378c2848fd908f613a478f8d7f01ca39440a68167031633742258fd101b6102c1508828878b0674079811321661e6c1c790d11f6209d444e8f72854739446bf803d00da005c151422d851e08b2151cd7f045a0a8c0728f1e810300f4072814d010108b66bf822d212209dc08d422d9ca235fc01e90911d62042c07983c5022608b477443c59ca200f407981130f421dfc3cf87890f36018c189831921223ffc0bf8dff012e03742b980ad04d2069c30d8fb11fa23bcc44e83c51f261d847b9428fa2420c62116c79b21a2470c7e487a324163dcc7b38f9282370c4c17e90911ca2046c8488fff1f6a01b47288ee901ea026401e806306260bf418c81ef02261e6c11680dd01ce37fc7d88057051e000c77980371ee63e4c1d18760845b394401e8ee901ea044c3d0877f2122049c1898319010601dc30d8fd108163f64284822c8c3707bc02f85f104250a8e6bf8e511d62042c079879c83cf388c0bd41a781e6038402181130f361e7c8688789015a09bc7c9877d1ee609d47e4407786260c64106909105fa082403b411b829a045a03bc4071ca241046bf8077029a042c08bc13d035e3c7a03bc407208235fc01e811b04d2101c8208d7f007a1e7c3d087890efe01dc6ff80dd015901de1348407208235fc144828f1f263ec40f3801700ee01fc11d8f7305d208c47e48fe50c363f64205847d1fa23af47ef864d022e068c0d581a71dd23f8c75885051bc5045e0738063054615fc1ed87a10022045a350c09b054643e2170c99306920b82348c5bf12fd197e1bc91cb2215193e3408abe8c7f1c14381813b021d189e2af8b1a8c4b0bbc14b436386f20d8a310c1c515a11876603867518190ac62c48e42855b0ac41568f5e8c3311a458c460d94062b740e28af28c0b35142a74603931e141427c89e08c031ae473e417382e615522d4c4a710c112460cc84908b4b19fc72a433183320cc22d1c47b249d1676393885884fb19e413e45918aba414a2c5ce3111fd15fe04d913e893706c424d457d8d0e1ab2289c0310a2515e606a8ec08aef068c3c5449d883e12721f0c46f07c115ce06e90ba8a871a1c47145418d1e3fe229fc5630a7d06b621c804e82fb05f40d643438e4a16420bdc1b302f500be0178e0c86070c0c1a145378d0e3f72171c68f05c509c639e82708a2b1c7c67e438581d60e12289c01d1f05144633f8e6e8a0f19fc73d44fd8d0e385a27ac58f1ad112762418412893315dc7fd41098a9a042224ac05b1029124606f81ca88f30684877446d9df63f62235c3af219911a650781c515d1115e2af85a488873c44807443b86f20ffa217c88b0952218c7f78e470b3910a60978158884344c439a44118e763c7a0f9c67d03e50ffe17a900c87f73adc39843f98b7e29ba1fbc70d0b7e1a0482d897e87e7131c6c191ae87e33aa46bb43eb8b163fc21f4c727067d099e2e785d304cd0f8e1078fb887b7026c89343bb843a0ede097832c87573c0c747814b1aa50d767af835d1ed50e2e1a58e10863b1a2438384c9099640b418e84dd062d0e260918aa0870f0bdc680438385c21d6a1bdc68906390dc63a082f511490d6644d887b14dd054e032806302a50cee2af8d96866f10dc25e43358336072a199c6d90ea50cc60a689d4865f141468443258b7e1c5c37d43218b26119a174c6151c410b9639185850d7e1d5a170c39d073640c43ac42df82f22a7c1b98a9c82f30ddc1ba8ac882e705cc0bc81b50a9d0b663028d9085a325bc75d42cb9eb60ff2160c46308ba3efa15cc6ab1bad0ace391875a855f307c0e28c108557120422742a580b6015c0c9429d83ca487412441d981920762136c24700f909ae3478d3284bb1954127c20f005908d60818174835b040c0d68174845b0c4c75882fd028108a610780858ea2021449a8316844f1aac1a242259ad63ec42078faa84471a3c4b9421f8062007410942198d16095c14e41f3894e1b220f5d1330ea5078e33a893683c335742cc8d5a826b048409a41878d561d620b1c5cf0042007c314822d1ece036473e415d9dc2177a0acc737029e1dcc45d413985ee177c1a4888507360cfc02d8f88826b083442b412d86e62b3a08acbcf094e2efa086c0a509163be2085ceb11ca205246bf4109836a) (ReplayFast.packedGroup 6 0x1a5435c8c2321263abc0f941279cc607ca067c741024e033c6778c28837f04bc66541278e821cfc60e85891836160460f856d037e1d1437981271bae2f4c22585a110ca33c452241278e821cfc60e85891836160460f856d00e2304439e8c25019e30a43a286f30dda1bc434a86b9184629142cf8865109e21ec84084f717a6049c1a6916b067906fe3a0873d184a033c61480d38e3a061a067c7410e7a309406980cf23ad034e0df80d320761bb43a08731117221f439e8c25019e264c5e986f10eae1a5435c8c2314de2d320dfc7410e7e158c60e40d38e821cf46f88c24819f1cfc3a08c1d0e8a1bb42b685810d6a307a038c7410e7a309439f8c1d0dda01c461480cf0aca034c3a989bb0d16309c5ca8cff11c1034e3a08b4d03761cfc3a08c1d019e15940388c29071a1cf46128743148a0abc4dd85bb184e125c75f40cf8e822b2a038c741071a1cfc60e8a4500e20abc06781dd19aa0d2c5e982b1183604bc665832f1bc615ea067c73f0e8230742638563148a01c460f873d184a048c88d8d4b0a3e34cc4dd8bd319de306c68f844b097a04bc8b28ccc80e31d0439f8c1d00df1604677406d8d0e1ba2035c6c9184d018635c89f680973e640ca4045802e04847ed40279fce04fa00cc2d919ed005e1ab80190a4a00642188019002e147448781230ec2446a00cc94f002f009c4e08027002e01bc3a9856b1241005e0678017004e1acc4ba83990096237c06985030a6a00644df84bb204222ec43388b90ee2005c038806d00d601841f381f30cfa129c22b856d08fe241c0df81e1000a08ec10e90f51a52168c6cc4019808a00646d180b3041e150229ac399008a009c29a8f3d0c8a1ac44214503804e140a1ccc0270ace1d4c03786d11f521922037c671002e009c35989750e2a01c40378965073226fc81082cd11720fec43e86950a6a1a244de8f051a2226e229ac0270c910e6600b868d0d0e26dc79f89bc819f23d4013c0270a6a033c3b1852500961acc01383990ad6158c49443998e6a22c4426856f098242042b58916819f1d8c27486b3004e1494025804501a6033c037806d00d6242c4c1812f0ac6276c2ca856f1a563acc74b823b09c23a9c1cc86f68ec7009c2b5851d12491bee45d886711721dc41cec3e71c8e07ca013c525019e009c218853b03ae0e740224027804e1d8c1e885250ed21bec0258fa90ecd1ab635683168ec71bec28e852508621d8a3b4c123100e1c1c88d4767928624f428389128ec7190439180d3019e1d8c3b2c5950eb51d8e39184c709ce0c2c30587588df7009c31c87530da226ec36a804506921d6438088070df5009e3b18639004d1d8e218851d0a4a0c3c27386ef0c82033c06984c70b2a0aca3b0c0cf01a6131c2ca91c6804f006401386d104251d7e4dd8ece83c301bc035875f029607823afc06f00da3a5c2cc8e9484370bd410d838106511bee4a189131262245c79f89388d9b158c4724045808a1cec36646ef8bde1d4a366c3510d670bdc037806d0d651afe34b85a48d671c9c1a346ad8e0e139a353c7110ce61a5c1fd46a38e7e4222326c4370dd1152634a8eac88cb334c8ba404588ca1494232851d019e076c2a483571216011447c873511663b4440188f10c9a15ac091818f1ffe055c479865186e60d8a326c54911cd186e34090aa8b87067c0e543f186460fc22bbc37907e1152623280cf0a9214940ed454988ca01144c0851d0a4a048c036804b038a39e42a48ed1122d1526097892488cb11941e189210a77048c48c911a88cb3b4400b897506ae2704022806d00d61194271853b0376342c47a453b802e3ffc7d0898688cb005c4ba806f1eda01b475583231f850d5e293835682573d447ff4045933604ac4d58633134e011431e89ac808b15244ce8735116621b409589ab1336253431c89a50b7e24bc4b1812b13561a3c4d28549133a1c4c397804503fa1d4c2708fb8807319cc01c412b8a7604ac4d68549133a1c4c39888bb10ce11941f3804a8a9314744cd412b88ca266c295812a88cb15b42328cef135911962b68465134e15dc4d485490d2a27da2bbc07100de173c35c8d0e8a9311944d3899b0c5e26944a685c10a9214744ce45498cf601bc036806b0e26409c1fd823d046e170c2788d1a88cb266c2328525009511962a486950e221cc4459883f0ada45dc4ce856f133e158c263853f087e11941e184e7024624722a4c7110e6222e43b881f3009614ee292899a89f313e40828de30366347226ac3751561134e02f808c88c30dd455042bf8cce19b415f90ec8897128c2538c26878b0cbc67743bd843a354a190c8970d9501de34b80770d910b5e190834485a30de416b8fc721250a8e0508cf884fb1fbc13e429d8a92122c1de42759fbe3f4422e8dfe845b0b2416a8bce840f0b541678a8083df406427341e7874a01a423e90f6834f21a4827418d8e263b6a0c5c70903071354269803682f7303c6388379189505e64b782d11ba2118c7624145871e435208dd107104d045e2ae85c50d2e14ea085c55f151d03864d09025010101de23084590ca1019e8498d3f00f9000e728811b1ffe000c27c8ee901ea0264036909106320c4c7da81ef05fa01dc7d891391de622746ff8f931ee6010c0f2806701c2042c1d1803700be3f441d28fd9022614240a24113835e0e74801410b81ea)))) (q (q (ReplayFast.packedGroup 6 0x64261845908c633ea045c08b0c921e6e2b58e1f0f331c741a783828f271b0c3ae41938b0e1d6a025c04b0325022e0458eeb0c911e2639d8ffe87ff048c7ff42af975a2e1c5d4878f1461022e324856b0246352c28f87530ce2149c3c4870d19de15b47c387d109ce0f0c157806b07fe31640458c5087ff055c03583630abe022c48a81c514cd0d8e60f8a5f17ce31cc1bc83631fc20ffa157c2d90d160abc1b98c5918a2315c1f38f0b13890abe6138a45184a307c15789c51e16115a3c4cc2118a632143c48be918ea29843c7c379038a39d41ff478b8ab644f23c4cc2106e6314a3bdc2471bc90b6616c8c1106ee2e523b6c027068d1dae06b86c282eb05d411a821f10ad15f671882d71c620e7c2be81cf0bba119c3ac457d9c620e7c0e784670ece3ad43ae86fd090a15f48a947679c021d6a038c58100e11d8e34a8a6e83df2bdc4978aa0802f005c0f742a3802e0a8a0c5c0170315060e00b8182892b005c24a431d802e0c721c1c017070508a600b822884bb005c12e410d802e043220ac01708291d8600b8f42810b005c04242d7802e0b5a3aac01721c11d1600b8e1c8e87005c66e4655802e195237bc0171a051bd600b90308de7005c7b146f1802e3af20c8c01703210e1e00b83868ddb005c7e946d7802e3ef235ac0171f6d0c0600b830086db005c1b644f3802e13ca1e6c01707991ace00b91a0805f005c017465b802e2242233c01708cd181e00b90848c07005c81645e3802e40ba06dc01701b512b600b84ac806f005c01b45a3802e406215cc6ab04ae0ae22d0c6ab1b42095c38286fd17c20dbc08487568b1721e453742b985721d5a2c2c4a70cf60b5436988a110ce115a2a7c2f90e3a27322a3cfff10ae0a2c4fa83508a7f0be48a18cee8a6b175474e450f86a23ffa281c56f084113d680a8adc88ff031c31444698aca26ea225c37315b90e66392860286bf07b42a143578e02061a194d10d0eb109f613e88d682731c9c09c432180d61faa183c92f04020b2413ec27d10e90ae65f082b90a850b8600b872705c10b661ba8373174106fe391816f8d721d62062c67d0d02323a037c65b0eb901ae062832105b201bc39e80c502de01ac18385dd15f101be39e8c8d0e7a299406284c70ac605bc27383c300de01ac37687430de20be442b81fd0bc621c445c87311926149c28f8e6b09ea3bbc1948c7717d6050c0ee81be85b303142b18df100d60314263856302de139c1ec83b10a7e16042c4852d0e3a0b62190c00d00d50c1e0358017098e158c2738ff720460f5c6e98307006e1c240b88d7282df0314035800d018a05bc29381230a3e01ac2b184f50e3a3fdc26382f90e12047c03781dd0e7a04fc1a68a6518ee0ca4665812f17d60d2c814416f818a131c035832102de1b5c1ab873d15f10d5e06285630ea6160432c875c82df05bc296432182de0314190853e869b005c1af432988d2321a190c5810a590b6617c8bd082df0314035800d002e23240b785630b12352429f87251fee131c17c8f431b16263c01b8f1503f627d212dc6891a6508562c08756818b1cfc39e8c7f018a32043438da315e107860c3822723ae1c0437e836b0212199a062c1e10f621b140f0873f04b631ec0378c4f0e7a31fc03586ed19061cc445c8771018a36845d58dcf202d078639f821503c2320a10ac73f0e7a0ca463f41e18e7e1cf463f86ab19021ae463e869500de313c035821503c20b640b28af0842b1cfc39e8c7f00d619846c441e184b63c4c0f087550e7e1cf463f86ab19021ae463e869500de313c03586ed0de20d3412b8bab0b4a226c43d8607042a0b64697850f068e0c8216cc73f05b201aa1a6c73f0e7a31fc3558c810d7231f434a806f189e01ac1b482d985fe0c820f0c73f0e7a31fc3558c810d2a33bc0f08c8284b71cfc39e8c7f05b21c74641825b06531a5435581e11901096e16c87010e7e1cf463f806b0652096c1b44329802e1cfc4d98f450eba161c06d42d98e7e0b642938c8286432f945b287430de20b541908a6e85b31cfc39e8c7f05b2061c64042d99ab2078215cc5d501290786376873f00de313c3a183fb05aa2d92037c01700d61cf439f8e3100de07842c085870b0a31fc15c87590d7a036a15cc01700de07842c0873f0e7a31fc2c2858700d638c4380836904b6036a0f0c73f03c20ae4641873d18fe31ec037856d00d61d1437682d90e021bf4392875506d60424333907d0d0e373a16cc73f03c20ae4641873d18fe31ec037856d0e8a1bb43a18759030e1a5464083fb0e620b0c45d839f10ce06ec2cf42b9802e162c03541e1802e01ac2c5806f0b1214b2067c0170b1501be0378e4319de14b2038c75b0dfe0acc3ae89891a8615842a3854e80df01ac159875d1312350c39e873f0ace1d4c32d8c7f0a8e14fa035c7410e7e30740388c1f0b021d7437687410e7e30740388c1f019e06ec0378c290e6222e43b885bb092e1cf4612874300d501be3a0873f183a01c40378c1e80d71a54355806a80e31d0439e8c2500e2078416c8c29030e1c8c61182b917a61b1406787450dea1bb43788731117222c445d887d0ff2219c5a6821d14de0ca415a8ecd033a204216cc7410e7a309406981e18e82309c39e8c2508960d3461481e10eba15b416c434d99de1ec42b68695024e0f9a16cc7410e8a1bb483e8c2883c3) (ReplayFast.packedGroup 6 0x282c0e28b148f9f2af40e289fc8e9738cc83c81408a7b2ab41ba8ad681170b7c17c8e310e96363c2de85d10b8e174c15c808b0a791f261bb83731459161e1b98ab30e2a1f22214ca0106e627fa096c37315a22acc56689ff1cba1884096858708511b5e80386d68f9b2ba41bb8aac8f931cc4459886d1ef911fe1b98ad688a30d8c22880d713b211fa279d1db0fd50c1e391830689bb0f4c1e5897107d61ad426e84f2882b1374384400f801e14ea183c415060d1eee26083708567450c15945eb8bd62a123dccad306ea2aa23d5cad906ea2aba341c1230ed2446c10886828f472b145948aaf15d6240456c46d9893e1c222c3c1110d9915c62b8839e895b0acc2c386c10959088e389871517ed073e0e78223036a0e7c36c875c8b1b16343ae479b8e821cf45aa4799a1561bee38886fa8a7b14f4572451995560dd456a44cd824614ec18983eb87a60f2c376416b87d613340b5851882430c4418c81210dd9011602286ed06251dde17c9061108a0da23afc55f15791cd62af8b188df71c4c38a8bf28d6f15742af8ca08afb0b9c2be42158ac21bf410a46838416168a329c55d162118361e782fb057118162ae8b0a89a3134430145ff8e821cf462345eb86ea2a022f2c24712551686080920e8b0b005c2b3852c8a9f17ac2a7457b8e821cf45cd42158e061604302821485631c9c4fa8f9b056115d602b805b0329155e35b8dd68aab2e0459b40f79f3603da2a7c4d90e11151e3068add1542451c544453f8c06172c1c341938e4e064a29ec377155112fe340853c895f00d40108212855f1d04157447f8af6122c1b143eb899a0faa225c03504bd0e262ef815d04250d8e2638563065b05cc0818554860f168c38442ff89b61c22170c4af01b500be010802e85b33d2c47d42b9824a0ae2067c741019d0ae608f803685630bfc1b58f4b068d0abe39e8c4081a719d42ba40cf86ea35d2062c47f0bfd01c619680d3018a0cb406980cf00e2034c46a87990659055e091879a81a70cb4069815703df264c2a7921111f5055e03880d3065a055c29382d90ac61b4438e82f907e60b8418b87a307122bd43868add151201ac5798d611405055e0ab80d3065a01c417c853f0a8e0b640ba836a82af0cb428f832d01a614fc196871d00e2034c7a4863104660ae471c88310286112c57840d3865a01c40ab85a1097e352c31880d315ba2b2c5448aa115f20c1c57b41578b4212fc196871d00e21794263858505620fcc0a1863113be055c62a8b5917be31345d0821d04023a020abc071065a1c742a385e50b0a12fc2d082b107e61a0c0f785570d021a0c2b1806b02461da470283c302ae0d8c32982af0abe080482e46838286304460f8bd3169a2e545228c1b0402071409781db1ce5179619685470b4212fc03881ef0bca1a0c28f832c8d07155c2b5812319de3e1c0da8f128ca72cf450e878f16c51796386806b1822307c5e98b4d172a307434182010592156c3a787dd20221ffc61145a1897e01c40f7832d18a630845d78b670b422fa46a58af48b430b241bc83910eee206412182470ffa323488586a91915151e293832c897f01c41968547097d16162c78cee8aaf2b743d58ab68a8f20c436885591596151c2708e6a8a8f07bc318870d00d62b7457b8a89156e442c3408de0897f01c44188af483c31aac34381e088c3377c355822723ae155c421444b95ee2adc57c8aef14062a241aac447025e0874749432d80e20c863ff864485b320c416c42e18d0201c43388d3313d21a1433b8baf191a168439282b885b315ac3af41ef85b220c4225408b9e52215a03bc5890eb501c60f7807100ee0d5418d851f078a149c0458a0315de04bc579834f097a129c75840c5932646241704071818a022c3d180c506420d5428d808b14062bbc39a88b9116221f43fc855d15e201c42c08acb05660cb21aac0770116248c1708ab68643022c57e40c5818a07be0458afa818b03140458afd0642022c3dd892315fa01dc1708ab70e2a1cc4459886d11020d546c4824303de1c8c3ac86950d72194c57c41ef84862bdc03e8af904ae07bc544435581161eec57e892300ee0b8455b871514061cc445887f9117221f4565835515e60cb439186fa865b0bd40458afd0e2a1eec57b85bf15120874537832d0d2a04bc1a28aee86ab248c1708ab715960bd423087150e6222c43fc88b311021c3403585670a361d4c577868b201a2be479383550b8233ac0fe88a5087e111c4b884bf02e62bc227ac4c50ec1117e2b682b280ef022c56e80770a4e022c3dd8afb15e618342c28a8880ef022c57e87bb0e6e22ec4338afb0f9201dc579860d08ad01de57e873711721dc457d870d00d6146c577871300ee344c27a83510a8e2a84830901703fa117c76a45478ace2bec33d87530d162be42f28f2489eb1ee44c9407795fa146c57787130ace1cdc45c87711166220433d892309ea1d4c17c800b0d16151c57c84db023e17046bd807715ee1f2e39184150e111f26324808b0f761c34293844b00d62bec579860d0cf625f23ddc08b15e91ee62c0855d15e11eae5798a030f1e2bba3d4c24719d51e8e2af8af28f3f139c35684cb099208341048036873316241cc444ba10e112c60846158c2a0cfa261cdcb1d0a09cc74c408b8246022a13ac2750986116c22c8dfa89873f3c2318dfc8033)) (q (ReplayFast.packedGroup 6 0x207445887f91166215440183ff14a20dcc17a83790ca23e8437c892b04360cac1c88e83042e092c07c82d30fc61f941ed90dd219e1f0c099815f0396110480940158e2a1cc445e881d00ea01e400a87cd025604a41bc8ad7002a1cbc1a8815302aa41847ff877711f6047c06a85ef03d505560aa8079002a04ac03a87150e6222f440e8619228e2ab20aac07900ea2a520a9c72f06a22042096c05b0bd904a61c88a9505922ab200ac0790e2a1cc445e881d00ea04ac00a8a95025211fc56b837907220b54594412980ea01e409580150d1e27a430c8fa115ad0056397835100ea01e40958fff02224184107880b011604a438a8731117a207445d87730e5e18640ee801502b20554781823b06460e52095c07900ea2ba2045c68f1ea101e6397835100f20642007c00f1f3901d603a812b037a022c0e18da502a604b20e1c08b0e6e22f440e8075025606f40e18a8303be451c08e87ce83bf01d409581bd1535070e5418a9b04f22afa045c08b037b04ac39781a786a206460a884d2825b1cdc45c8771168e2cbc2d286bf0d2a3ab45a2412b8e5e0d441f1812d00f201d4095861d02a62a0a095c68f025a1cdc45e881d00f201d4397835113d207743e7812b0fde0e5c33b8a83157e27b411b41538e6e22e43b88ac505aa1a9c3658549158104b603c808b80ea2ad203cc72f06a20544397835110621cbc1de40758116064403a81c31402284433987150e6222e43b882070d4e1b2c2a48a0c80eb064403a808b02a6069c0e182f10ce61c5439888bd103a22e43b8887d0e5e0d440ef8567025a0b5478286cb037a1a5434d8ead00f104b609686ef20c1077e397835105e219cc38a8731117a207445c877110fa22cc40181dd03be0b5478286cb037a3c3c34d8079038a171c3178aa7105624046c782f90c41077e38a8731117a20748c688e11501069e0a9819100ea070c0d38525150e2a7c56e84a50a21069e38a8731117a207445c887d150e3c140d38547153e2b8c2548510834f18bc573415382a6077c0c8808b03861c5439888b90fb622cc401872f06a2149454b8afb155e1e8c03f82c9048241820a9c1df0386064403a808b0e2a1cc445e881d0fd23e840f3893f20360d941be837f072e22ec3b981530e5e0d440ee81a70a5a191c17c81ff8b8e363a0f3ca97228e2e720d3c5db080e0f4421b843d084a3c6478f8d411a723c6c020846f074a069a0efc19101162baa0e1c0750e5e0d4439783e280f3191c13f8407087a10942188d6b1f5a3eac03c81e6837b0dfc0de8394832301d4397835102a314ec80383cf032104b654285e5150101d603a808b02531cbc292864880eb1c5439888b310da1cbc1a8829900ea280409488d7141504a60fe9061085220344ff40758e5e0d440458299002a0774094812d0fa21924320843d086e109421884070bee34e478f8f1b1e3201d40ef83a5104e208c1e4412d8e5e0d4438a8731116621b446b81fd20c227141e18015117a2074458884d02a20b54096880d0c420e5a096c12d0b0e14740384151a03a203456c412981160a6438a87311176219c0948c6918c21f4422b41298e5e0d440458299002a1c543988675116621b446b8aeb040607fc4408887138a17040fe87150e6222ec433877311721dc4459873d0e5e1c2c5718fb90622044417988a5074e07cc25384570d361a6436981c3025208f40a8401583ba46343248641087a10dc21884250bee34e478f8f191e3600548d381de877b133432442998e5e022c409864881171cbc1a887f1102e20dc04583bd0e7a19e438a87310e5e0f8c41488b910fa2a843158aab053217143b1824c90531cf433c8a80877b205c0ee808b106e1cbc1a887f107c61c5439888bd103a1cf42a383bd106a20a433c89fa905301fc0e287150e6222f440e8fa1228e34e454e912120c10ef63978351231a3e844158a850e4a3d243bb408b8e5e0d443f88817106e0f8c08e8a87105620a45008add00fe1cbc1a882df011641844058ae7011e0ef241bc6390fe120d639e8aa70cf30ddc33c90ad0ab2247a1f1c91b041e0f8c416cedf0c1b18341884609879e1bb214ccaab1546171410e83e50c1108de77e82c3046e0a647b38f0290571cbc29648299b0a1cf433b87ea902f1fc440ac56b123d204e397880f86a21332404c2f507751fc639783510fe22024407881115ca2b4c2f28aa8902341847ff805b0bda3622407c68f13d21fc44048ae50e5e0d443e88fa115a604ae347812a90173d9c6c448098e5e0d4441884d39f3a048c269853a8fe31fc42929021116621b47be80708fe31cf433a880b0fe2202439783510e2a3c9c0fe906105be42b48c0880da04222f440e88b10ff21c541bc8fa10df20e4411b918c901720243f887150e6222cc43688d7153e080454348098fe21c5439783510e6222cc43688d703fa3ee4188906105f6457417147f18e2a1cbc1a88731116621b446b81fd1f391fbe1b98ab28fdb1a5479847cf8f9e2ad23f4caeb038a2c6a3efc97104ba00b4382800a8f1f0dcc3c742d18e220b4236bc6d70d051f763808dea8d07401c34144cda00e13322cec2f70b39144e01985128faf1c2c89b41e38e7a078a192c70d06491f56075922c8fa71a2c8b9407b8d0201ea18ed17d063908a648d822884bb246c12e41918322048230ec61d0cf619cc60247d195ca) (q (ReplayFast.packedGroup 6 0x9d2227c37b0d121bc415f44458e1a34c21e7c6870a6e199a1d3c44d06c50cae37d834f0e620cac45987470e7e1d047cf8c32869f0d3c10d43a18e7e1d0461c437d8e7e1d04619434f8e7e1d0461b432b8e6242ac459886d0f723b9428c429f8cfa1a043428bc2852f1e643d5853d1a1a1462090c297053e1a2c598404582420824106804485af135456d40ef864242aa054c0ef0a3e02a210dc6270f5642aa054c2d70c8e0cac16b80a90c9203bc394821b1f4a0e0a16bc32b05ce04e419580ef05ce176c16b432b81520e6a191c68b1b45056e8b2875a8153056c07780a906120c8c19540a9865602a40ad808486570d3c32287ff0c910c9e09284f4864717a46978e9d09a1051e1d38323064e051c1be432382920c8c195437d936234521a4ce651cb63962195ce2b081638b2191c14d029638642058e1a82a7173c6c74085810a054a0cac6d10c9102a61a7812512e203bc262830b02b61d843238645123e139405440ef803e055c00f80ef0a5a074c2b490ff024614ec0ca83491e5e3d3a077c01f024614b42b5815b01de1a0c0a985f31e9d03be077864884eb32542538c8881df007c1918275069e0544191801f04ea15ac1a780ef1f3909d600f852d0ad6048c7fe891f00b20f641d7856b123e09d40f48f2c84eb15ac48f81231ffa01641ec83b5110a074c8b084c3100e1c0413a89e88647007c191832b003e14b480381230ed2074c3cf8ffd0aea02d2195c34f0a750c8e2b5801e81df1b44796401f81de056c1a7801f061e0c8c10585f104221612191c0ef069e19143ff832a864314f479387b8815311141d0401f803e03bc195834f0a5a0df4190401f86560c8c01a80ef003e02a41a782fb088a0f3c322428f94560a3c5a444458d1a17342fa432381de0d3c29680ef069e056c19583a10c8a25c419143a18d1a17d438285cb07410cae0778445069e0cac1058648888b03bc1a7832b003e191c01a80a905f60f3e26d8d9c877b299c2538a5e865703bc195815b069e19241eb85f1079e0ae405443238ace0c8c35643a185720c5a195c5d112e203bc0ad834f0c92191c65e875102a60c8e092830b060d03be13f80ee8453128c2528a7481df03bc1918319045208de27089ba84530c8c0778319046e19248be822906f508de18c812506220bec38290610bbe08dc29384e309c20dec7f487530c86176c14c832b018e184c337825f07b63d32195c7050e0e0f0432c8d1886470c8c077868713d214b407783230d0e27a41d08637065612bc3438d3313761ce426b84e11ffe0c4c38284fd057e43b469d844e86571aac4214323864603bc19585f10c92190c1de83e389be3fa2195c0ef06561924344854687133d9c17488fc865703bc1918389077a190c34487530ace0d6420184bd07c61d2c270800304960cac2538af2877b0f8c2e7862d0a4e12bc1ac86b90a290e2619180ef0d16083c32486430b9e1c7c1f186b901890c8e077832305ee1924323831d1c110c8e17b88850e42138426d870920b23fa42e4838884eb1b548e2411d88a609d2077c0ef023a177c18887010bb60e0a11bd151073505762888d52823b03bc2e883230ace047448f8236823b174419180ef0ace1524186811f02ba176c1de811d00e10ef61de84db0a4e159c48f84450c8a185c12543a79a460e9c23f415d910a138c2e883230ace247c19185d101de22142c3815d095e17b44fa845108aa09d41dec46d0779176e718805080cf091c03345d18646159c37782048b0f44e4895447f939634921d0c6e10dce3b4c23f83a0846f017c271808c81df03bc1918527046d0c8e191852c85331bb414c45499232139a2a3c9e90a5909ce7408e8b04e63722269c5ed09a514467b7840d1ee513ce06386130f69134e334866b014a0d32261c7e7073d12563158ef688ff40dc0eb446d8dca32da222c05b20b21c2424a85cb0425110679a8def04e63d7a208c53d09e50f8e44e839a87b703540eb43bd8b720e82000c03d007600021d3c40f08163b0a1a4c05d00be0c620adc34902b50e562b386ee86ff0b941fe437d8ace423a1b2ca7f193e2f3c607812f0985092e236824b214e35fa054c3490d6a215c054435981b241b44a0432b9922299c5f68c791c9a2daa17fc2f905a73ffc16982fe86473d343e38cee84e32f5c5c2918304e10c1638283c085a71c142e885d305330ae4189428f825e2dca13fc04f051d092e7ea84091af1081e11e820684830aec361423d8a522caa114c5f10c19081e1038229165508de10d864884532ca457c85271632149c1a784a9152a283c03f8a3b066e35fa10dcedf09c603e2103c20718dd085e1ac81f2840f14a42938c6d097a315c63284a90c32077420842038aba2a920f5c55d159d079e164827c83bf1fbc55a41c3894e19f40f9845707ce1b4c76682a9033e42f20decdf51aa505664c48d270eb9055628981831ef217740c583bf006d054e81186ad07ae1ad2099cff713ad04ae39187dd0e1104a610486b481f308a448d820f0fbe222481183d70dd901e6182825506d101d610783d10fbd005603a8015158601d400a8737116621b4397835102a23014340800e802b01d439783510e2a1cc445e881d002a296c5138079146a0b2471f837914a2202c3bb8d8911f60adc13b844480f301d400a8a5b144e1cbc1a88a0f04d2241438a8731117a) (ReplayFast.packedGroup 6 0x2bb45968a9905aa3384589855d0aa100e634489e8806b021c01c865106a208cc19582370bfe0abc6a891b5061e38cc1968451087e00d41328a99077a2ac41008b2b0b8209cc1238657110621bc46b4273988a2f7452a8273185d0ef66558c9b181229e4252821d025e3a2a157c351046e17fc37d8d51065a34cc21f8731116622c445d88810ff2219c1de82af0c3215ec33386530e9a14f47ac86950b3e1b8c1cf459f83763cc42cf466794662eec5d88b8d10122e6230cc731116621b4100892f11ae2c92157cd510f72361c15787ea877b1cc445988811aa217ac3cd8a81077a1864329c55f215518665be87a916a517fe3438d32846f17fc11b832195622c8c54c82010641115e6a884568bff1bec2708753137619c419087311162213422b85030402171655389fb154a2a6c298ce5d15451466836904d0eb9140e8ed87b90779115e39888b31102476c2f58a81077a115c6ca90aa88af2df45a9853116e90ef66c387ea846724b422b8232865700e43204127853e0cac093437d853e1ee46c3837c842f042c30c4039810e0c3c1a880a90ca218e41e8837b179600e411e81eb1531019e0338b911792140c5df406780ce311464e8c0b194e091c09784a71d3d07ae5968b270b8a1a5c0338b91042e2efa033c2cd0d2e1b2c44c889b110221ec1368f0517b900e637d80670f56146429e85eb0e621a5c45c83bd10fa1dc47828039094e2e32033c1eb00ce0cb421f87371166220428387eb0c4e1cd44b08d928a0f1d0439e857b0bfe141c61e4273825e08741394067a3b6019a0f5c6fb0e161e6c033832d087e1cdc45988811116086c39a89611525019e3f58653040607ac39a80670d6d19461a8861d8a4a02a22cac2d519c516463468d3289a7134c208c01515da2ac454c82c90821134e34386ab030e1bf42a1866723ae122c04a8595006a035412f441195b62b1c3bd8b2a86272c4c5958591160d021e043831287f7087c26943bd859a0fea043c3bd0822021a2bcceed1de6115a2a2ca7f145629ec5208a770a071a5c2e2821688af0f6c1cf441186a202a421886cc877b006c0648fb51182075482583511a1623aa1afc4af03fa0d7c190434f96523c94590410f8d0a19f45e7408786260d44054831703fa1494043810f0c720c866a8832b06422ac45098b23163a2a64595834f10d6235a1a7c7f9069e2ffc6518c39192e0bd438c83ba869f21fc426853117ba397461743219aa2476c37d83210f31043e043831306a22f2c0548525062e07f4087832b024e0cac8ed80a905ae08f41a4cb230b821112087c31306a2021c1a78bcb0152149418b83cf0ab20ef41a48ab1165a19e408782cd15310d3e6848650821f082c10885a3021e0d3a1dec1770a8a18721a7c3d1041608442d186030caa10f421283c108a6381c83683bc8693476c37d821b0df6476c3cc84110a321a5c3364087862e0c4c1a880a90a4a15e4043866b030d021e0438640865736341a48d86824f0a7c1954087862e0c4c1a880a90a4a15e418e83cf0b92021c47e85590e1210fc34a870f069e0b5c1d08ab1165a1a14093839f05862c74365889910aa222c3758b0720262ddc5ff82171945049e59681bb163a049c22b434f8e6222cc42a850303760e7c161867507f60d3a33ac67d0d0a2ecc5dc90131779140e281834f0cdb1cc445c877107f61b2430c82cd094e2a9a30cc5eb0f321cfc3a08b508a0719f43428bb31772140c5de45798af23bb21e7c20b0422005c1e8852c86bf061c1e786fd06bd17ce3028aec89bb3fdc36684dd0a59174639f87411491161666786751961158617c88fb046a035c8a18792864b1dd419244d589aa2e9a2a8c2df0be6230c2c287f90c3105ee16f8a1302f617443f440ff8b02158407f85510dfe37aa252c4a5195d16ee39f874118250dd633686670d7a3bb21b1c4511aaa0d8a0b5cd3d02d505ee1ba8fa70b7605ea33cca7f14f629ac5368a7714fa13042b781168cef3fcc366466f89862c1c58e8d17162513565c884d5177d19ae37e85428cb32b1c5838adb0f1e2c72328c1430c3b1d7406a876a8c332b1c583843b15b5185e48d865489431d0439e8c48822b369c5e6811509422efa0bcc4c302f118363668609886214b2268c4d118d518161b98ada8ba317442f9cec7156117966258a7f18e2303c64f878f195117462e885ba8bb71e443ac45d1898616122e6d097036a1d722ddc74f1f4e20744708b9f06f22e42268c4d11949161652a83791481086617c88570fc2060410c45758fa6015410c43bd92aa389c69b81491ced08a611483bc815f080c3f5403f807e02ba2a4c3d71c510afe3838701057e1f746ec875a8a6f361c793873489fb1fac302873509fa1ada1e7c6870d560f3c0c386e90dfa40242a143cf830e0aac1e74515812a1d721d3c3a7057114460e28aa686fb0df43f544fd8e223c9a196c4c70ac6048c19643998ac614741cc40ff93b203fc85085ba89eb1cfc3a08ace89cb0bd42df87ae80df01bc1b444d5973e28e43c78bb489a329e46048c430f1e326a261c1c5163911b61b5823508cb035413083688693359435b417991c20b3c2324019869200640a4817886eb0dd423643d787ae1822252cc43048e2f1223fc0b500950dd61ba8377183111b65cf8373174d115637f86fd07810c163838304879f1bf41e74275894a))))) (q (q (q (ReplayFast.packedGroup 6 0x34c07c8d59023a03bc0e180cf0e262fc41118bef17122fd4786855b048e078a067c7311166033c54d8f2b161d033e0678a9a83872f6c1388bd881df1c5408e8731116622c442680ef0e2a070c0e3855b161e3cac55241c7819e27ec2988aa48387220438a870b03862c3c2e08f2b1eb20dc42998bb68387033c55340efa3061c548ed8bc101de08045668a2d154e39745cb411d9782140a07cc6931a65034e541801700ea021400a80a90c5e2f042f5879b021642b2042c1bf002d01d60df80358c3a005200bc035002e007c04280750d1e034c173810f16461a5454c8ac71656070c59340d3802e01d43688563010a007c10b8b22810f08c4484914a810b005c00f8035002a1bec30e823300ea1a3c13582e71fda021c087869501f2047404281c71586034c3cb41c78e6222e443e80d307f22c920e1c5c10bf2162a042c6fb157e0bd439888b10ff2021208eca910e6222e40698a9481f32b4c5428ab301f2408445c88b101a6213461a8c2d1cba2942087c68f1bbe16ac3ae40f9986230f45258c3b06aa30aa043c143035e377a03ac0170c82007e48d80f900ea083c00f83511059021658f8b030776282a01ac017006a02143458d3308c2190201ac03505f6005c34580871fee0e9c33b4087806a0bcc00b8085010e0e8456d8b2303862b1a043c017010a1a2c4f4864b04d2021c08781c7023a07ac0ef411d8df6047454141c783be07ac542410f821e071c55e410f8df6043c5a04035802e1a2c6998034824f002c1888209053100d600b80850d1627a409383a1006a2c8c56d8b1d158e1c3458982f5160e2c9c50984c10b7e214472e421795b62b1c1d082f503872c4c54c8aed160e2c9c26083252215049e00b80850d1627a40438127071a1d4c23081c303cb2af455d8ac51572129c3c541c38ab21bec4f4821704361cc445c88b111761dc43fc884d10ce079417a8e7f047a070c72e8b0503e61fb41f341c3942223a40e1423d85ea281c58683bb15fd07960f28ace84371cc4458884d151a27e472e8a8a842f1bec39888b3116221b43fc821705ea28247ca83b71601085e61f81fd09c20c5a093c68b13d209a40938abd03bf077c55d873f0ab6193c3cc41278df6192c09381eb8df6071c39888b30e1607ac3a082f5042e156c10d8adf15ce1304783421b8e820dcc30d421795c20b4458641eb838e2b3c37d8731116221340f2cacd1cba27fa0e3c6fb0e161cc445988b10ff22b440e381e518c6316c2df87ba83cb442c58b41c798be442c6504127821e2a1408eca8d0ab61d0439888b1117a1fe440e8a8706e60de44958fa10df20e447aa81e5038e443a087c70b16ea2d4c5b68b7b21261cfc26084e4810f005c042868b13d22afc39b88b1109a2c545858b031cba282a042c075041e007c1a88087062100d601a8bf90e2e302a01ac7190e36327200bc035010a005c0f5810e810b049c08e8085002e0c82093c035002e043c09381eb80a202a438083f30ac60fac356817b86160e0a093c127002e354437d811d08ae1cc4458884d0a0618642e24127823a00d41ab8017053e085c093837d04021cdc458884d0b89047630e810f802e021400a8b2315da2a6455882af0592080413e8ada810b00d400b83570c81019e29280708073017c8a04017807200d418480170e0201441c14039807200d417e801701520bec02883cd0e0a17d4338811d04ca18e438380851c660c2c8da82b9084a0cdc1e0843f021e2a64054823d06ca019c2a2410f8df6043c28382970c4e1cd46868d92821f09cc3cd821b0e6a343454940398c3a005e01a803902f6005c00a810f0d1a0bf43808d330c7225146a7860307ae0c1424a8d670ead005e01a83570e0a1a240bd82fd05f60dd43a1864722fa180c226803904220c3418482df002e07740a0843d0ab2342c50985d105e21bec3f582590d0a098a0bdc039006a047400a870502f6043e00a8a99021e0aba08ec2fd05f61c14380870706ae0dec22783d50c8d00e601a82fd023a0c3401c8015128a180c2b39022823b00d4382811d002a03fc0bdc9450d1a0f5c2fa411d8e0a1a2415f837a81ff14943234087a2fa0f5c1bd4035806a05ec18880a9010e016c08e8639095e03fc2bc821303e2150c228835e821f043c0f542738bd61e6c855411d8c8205ec07f803506b212e40438311023e161c02d8051015219541e88273023a17bc69942738d12402c1cd42598cfa1a1459b417b81fe05ec139423783ba46341478e7882f7021c01a80ff046e05ec2c88ff7024a047c16f80150df61aac34391d7074e0d342a1852d07f615b42c7825905c21ba4161832b065a3614855874119b22d2c60b820117250cb637d82df0e6222cc45e886d103a0e5c8c687d11f6624bc28889fa86571d24195868118c21f442108c5c86570b7c39888bd103a0e5c34087d082f71904178832b002a12846cf85e509aa2bb46c6817b059e3382195cff7074e082c1bd83d10c8d0abe00a8b2a846f08dc07f84d284e72bb432c8a12846f190404384e1006a37c411b40ff81fe149432240ff8c3a03fa131c73111621fe4131867d215616542dd4263974a2e745e3910b171d03fe01a8087007203fc3468281002a2bb454c8ab11a9e2cac16482af04c609cc1238ada84e709cc7c842af9f5e09ce2238b1281ff08dc29280fe846f0bc400a84a11b4e) (ReplayFast.packedGroup 6 0xda400f81651dde01e409a825104aa036c37983f5019a1d9c2be82f906d602a402883cb08a903367a78287225901e600b82f9001a007c777816506d2033c3b386ff01520be4718812301f2201c88d83d30bd901460848cac803f005c718800d00a2007c17c836905160a0c1cf807914d2119c087407985f20da4128825714d227a4699906d0a321d9c39186c2803f014400b800d10ae007c6ef87b30a81007e00b805110ae0be41b48255003e01e2037c2f906d2094412b836b046a0acc2b0405180de005c17c836900a2380c06781e10199033e30e800c80df00341cf801700a201bc53481d680df0be42da85af0ea601bc0ac4051802e003406788571c6204748cd856300a2181c199858c823b0be41b5823502fa450c1cf875d09c20cca067c01705f20da471a8051802e0be4006836b015214941cf906d07b60a8a00ac4a71451003600b82f91c6201440068f5702da15942ee836f20ee0a940c581831ef219940aa400d801a01442b186d10252082400a801706a23ffc03cc12d0c81003600b8051002a04a417c800d1a69005600b82f91c620144094807906d605c43018de3002a033c0a7868d0239053e6998050823b083c178856320460c3c5098aed03ba08dc11684c31e1d033e09480510bde0a0203cc25b00a30144091811c80a3005c08e80cf00a201e4096c2f91c62002c08f8306823b143c00b40cf80a2005c17c811d06d2033c09681299e42005a067c0170c56033c790411d80a2005c42b87ff002e033c6c481ed0bda04740948648823b0be408e836a82531c8c35c842502c5033e00b872305f2171c1058709025218bc067412986d6119421a411d88ca05d2028c01706a23ffc028808b002e0be41a890611ffe0da402d85ed0d1a18e42a34051802e0d448308051041e1902077c31d0e11014600b835120c20be47ff836903da016c2f6846d0d123d42016c6bd0d76036a00bc01701de1594028811d0a2600b40549007025104ae36886408253048c3cf83d3079604a401b411d802e03bc3458f328223083c36b405181de005c08880510b120184095405182220144077801703221944391812307e61372088c01701de0474234812b0222048c306411d8c82014600b811d00a2044407c412b8e4a27cc2c4816a822303bc00b8581023a0444054411d834e005a088c59b03a625dc25684b30ae244b43ae86bd05d503be01680a9022218cc00b802d01de04440548123200e15ac6d181bf0d2610c43cf411181de00b400b81230ad6368c320868f039e044402590971c82398402b87688223087c4b840ef802e03bc39180d281df00b400b88c101de03e605481230dae15ac28e83ce81df187401640d38dae054434183090a9d00b600b8351005a01d64188190805b005c1a884cd02a2192200dc19107c614ea00bc02d002e146c00d80750b122cfc1cc401b80363ed449988d503b2412c00a8351135e26644c28577121901d601687ff002e00d400b8351005a089c00a85f3082201d4591870d0d022b6c5898a99164e2b1c576910b0ffa1a8a062c1fb065101d676f85e70a9100b60168017006b1474054402d805a01d40df8015165900b60628aed002e01d4062802d0a3606fc01a870d164500d62f984a10cfa2a6416a8d8d11162264369851d04e900b601a80c5005a26bc06980750b8e005c2a4824f16c203bc1668ba6805b03e406280d300ea171c00b80350222083c016891b0a91044616a80ef85e2363465984a10be618bc07740f9818a2a62069c1bf00e9031603a81bf002901d600b80678a3a191a01ac51b002f005c3ff80d300ce00d403a8017003e03142b1811d0c0a17cc07c875303fa0a441038b23160e2b1c509812f022206ec1cf411d806a01d400f8017018a161425080d300ce04741c680f903fa36341a482068223235c4398773029e0444306411d806a019c6c680170e4601d401a806701a6031408e8563098e2cac76b81fd12e205cc21f8d591a59047600f84d081a7019c01a8075002e031406986050239034e01a801700ea031403380d2823b081c5968b13088e2c742d48b0681a7007c591870d0b0a0e846cd88c310a62c4c58e8b070ade0c4a033c01700ce131c10a812a80cf00d4033861d0be5019e01a807501a6005c0df801f1966019c59140d38aba2c4a033c01700ea06fc00f84a10e1a22ac4378b2b0b8225fc03340cf8d72033c1c48d10806b01d400b801f006a031400a80d301f207f408e875f0e2a14da08ec0c501a607f47fb8563098e217c01a834f03fa0314391811d02f62b0c0c68ab882f707f438a90271daa16f41e18709061a1e7a08ecb15157e129c38a845f20f903e67fb872309ba05ec1b140d3806a034c1118731116221340f28b1b14222c4472e8b0481a71c8c0f2902101a622e445d877110ce0e7458040d38e261cc445c87710e46034c6ac81f281a71c4c39888b1109a0c7c584812f0982117c27b40c58e46173c34586b90cd23d9c06980c4806b27a4345803481a7109431440cf89e61922042c2df09ea1faa03ac0750ffe005a03ac075010a128416b80171b3e034c067838d015218bc07c8b231b362a6455882070b82080422240ef897a09d467240d38c3a033e00b8ead0d2a01d454c8ac7165a2b6c5768ab106f2169440d8e3e80eb005c0428015015218cc00b8075010a0054054862f0e46)) (q (ReplayFast.packedGroup 6 0x47e16682c914b904760978c02821f0a44178410385d21ec206cc0d905dd03fe0ed80d581aa0bba07ccddd097503de71087b0819f02a43d340cd967604bc5ad40cb9ace3bdc3ab401f8e4e007c4c940518dfe0142064cf6f08f63dd2011d09100b6082c0118386818b28a450a82cf143502be17b87212122047c0338e1081473f143d840238b961cb41808023006d022e33f8fa31d210216390803101ee0c0a03cc5550cfe19cc59a40778e560cfa037c70d097d019e19f8f530682035409f40619f2e38f2028c707067d012e1e384430d2100e638689f0806b07bc00540278e561852011c13b0681007e7c7920f067900662af896c802f1cbc005400d83521262005c00d05ee002c00f8023002e38c473389f502d2006409a8255060d00660df8ece802f002c8038019002e0834107800d00161c9c17b81230ad61e7c5e881b880330034005872705ee006440380d307e5006600682f70e4e002c091856b100e034c10f80188047002c00f82e5001a1b040c9900701b5007e006800b05ee007c73389f502d23e6c07c401f803e048c005401f8016005c013801f004620c410f4023801615ac00f800d0016005c01387270da2008a013c01f0c81008e1f98018803f002c006872701a50066025805708fd005e005800d05ee201a005c00b001a38c4733801705ee0064081832713ea399c39382f71f36007c1a34019801a002c718801710ae27d417b87271cce008c1a38f9b00de07b415e8261041a133c00c86f68047399c00fcd070b12264a00cc61f1bad002e005800d05ee005c00c87270eb21d6c27d8622801700643ff80170016007c1078022803f002c00b800d05ee0064267872702720b7c01385570b062cfc3588eed0b12007c35491db0e06171c8d7821f00b6017c38184e71aa215643eb87eb15622a645098b1d1ac22bb2013c019002e003417b81ff00471474324401f80a22722005c00d0bbe006400b82f7139e054c2e98023001625c4183809f05c6007a011c00d0bbe005c28d81dd00320bdc4e785d302a6009c26780350572008c4f582df1aa2033a013c019002e003417b81fe8033006400b800d0e4e0bdc4e784c503ee01e43ac4019802e003417b801900c2009c4e7808b03e2016c2f48212804f019c0308019002e003439384c5024a0314013868f22dd009e00b8027001a177c16f80170a360774033839923b60064092811f05ee273c32a85530071019e006801700c2006417b853512660bdc4e785d7057101860338016804f14743224019802e0e6400682f7139e164c0bb863f001a0bdc07c4017801a1c9c17b8017003238c41588e67005e3d2c1a3822b0571006600c87ff004d00e64a280230fd5009e00b800d0e4e00642ab8027045e136c84a4027801a005c17b811f0e4e03344c9401f8146027c06586248033007c00b8019024a047c006872705ee136c38487cb013e0324065813f0b3a0bbc090830f0c1e0fa200fc01700321904092811f001a1c9c17b8617082a097200cc00d0272005c092811f0e4e0bdc26d87090032007c2e78d9d1c120c1c7fb8076803f1904006813900320bdc393801709b61c24092811f0caa3fdc0424019801a0bdc00b84db0a4a03fc7048648802f003400b89f500721c0c00688850e4e0bdc01a801f015e14b426484c709ae1364265863300c2222410682090f3e417c04f80a50192262c4ac84b92096009c099810f0fd60064486410f803210a2030c01f015e14b43198039015e131c00b801f00c2043c006888500ef0b7c03b406180c20a7414d410f807202bc26b84c7006a0034442811c810b154c0998085128902be00680af05ee222401c84d70a4a0652057c035001a064c05784af0e4e00e43818027003e0b940fe8017110a0bdc26384d90a4a180404782cb00e2192459f85af0a96051c4fc89ff13f6283c50581e7140102be1ca8034803f00e400682f709ae007c444812a803f00e408784d7098e00d40068885023a007c16f80ae803f00344428039006a043c26384d7003e047616f83cf1316154c09980ce821f043c01a4115a2fa00b2087c525072a191203bcbc105e207740878d8d1646284c5768b2d0e1a05e403b410f9782021408587351b0e09e410140af9aa202bc5918a130e1a36348ed866f15d902be8ed8d51015e476c6a884fd0fd6042c1008d86819f1fac4a240cda41e0d1a03bcba70986045201cc00d0e4e0bdc01c9095019900e600682f700721b3403b860b1bad01de006872700ee0bdc38480170c82033c2ec80f98e4e056c1a340cf8baa1aac28a8be08073182403b800d0e4e0bdc9298bd1007200d2066cdd700f3188c7e24077801a0bdc39387090bd20c5a00bc00d002e399c3938077093e1d6a03bc00d05ee005c39382d9068e439c1584017801a0bdc18b81ed0e4e0ca400682f7002e0c5c0f6820d0146168c00b800d05ee0c5c393870904a6099c330828b05062224320864d0c89005e006872705ee005c1588e671e960d1c1ef806f8b9e1b6403040178efa003439382f7002e1c0c01a8eed01aa1db201ac00d110a3ee200fc00d0e4e061c32040178e4e176c384400d801a048c01a400d801a1c9403b8035003e022c00b803500de007a01ac0171ffe003401a835080a31434687401f802e0be41b4800d0e4a005c17c836b1c860d9c1a2400d802e0be4718800d0152) (q (ReplayFast.packedGroup 6 0x44781801f1ee616e401f84bd007e00ac6f780771aa600ec06e8063012e007c7b980111e061b1411086e71eee3d941548025015a1e143c687f705ba0e34888849b032e46e47ba402584d209bc13d8f5f004a3cd2015c03100223c0c0158189003e3dcc01f8051a39e12f201fc01f086e3dca018c0111e06007c2dc8f728057007c7b980111e0600ac2dc81d6805746cc6a980111e0606bc0288e8e803f00ac00f80111e060174055402b803e00ac05b801f00223c0c02e81d500c202ec061838d005648640188f6f04d21d4c8df82931eca351c3fa803e80bb00ac8d9801100ba3c0a030c01f005602dc015801f2432354c074838d00623dbc2378069237e1d4c79a828d0526041a02ec1af1d1e00ac6a980518292017200fc0311ede11bc034802b092e0044781818502fe062471d8ed901ea01846a9815d01d2052474781af011a076c09e81131eda0e9400f8f751ed605041f684e90286014427341418132209c87a90c721f23b240af82a11eee14e432d848d1ee1007e282801f065d04f60d18f6a82270e346a980e90ea601644008f3502c23cbc14681079eca351c8028f5e811b00ac0088f0300c2354c074817f1db206240188f6f08de01a42d78f750ea606940468f6d00b2200479780b5007e3d9414691190d423d7a046c18300223c0c01581890ea601846a980e9030a38ec0bf8ed901ea00c47b7846f00d219747af80b91ed501868d9802a806300ac8d9802b00223c0c018805d8f6638ea01bc0a903b900c66a980311eda004478181491d1e06bc284810713de00cc212814300a2103c2008e0900e100c601580111e061ecc71d81491d1e06bc28481070832050c02890631eb900ae7e58f6d005606e4747402b80223c0c01581af02860184005402b8a1237bc0088f03035e0174046813d0056044c0718f6f00d2061c0088f03035e3c5471d804304ee3b6409e80f1006600740188f6b034602e47af82b706da00da099c2bb091a46ea02ecdef1f963db4046805d1c76010c07180970122354c031850909fe14147ba80c908b63dc405283b102663dac0b481ab055a017c43484411cd104ce6f78e3b00861cb415b81fb1ed6257c0d5803680bb3f2c7b68def02660174052818682670ecc1da89c880bb01740b4408d9f963db4048849700223c0c0a08e8f035e0234203815d075e041c284840102860144831408d9bde3f2c7b680911aa600ec7b2808d1e6a351c8e0914f108d02360a681331f963db40c58f71014a0ec402f85f1008a02320a6c1411d1e37bc7e58f6d00223c0c85c81011f76017428584ff1c224164378818682833f2c0dc8f6c82673f2c7b680911aa605cc21880111e0606bc05481d4825327bc747411388e611c47bb86f51ee9004600880d79aa601de0488f6d012610e47b98463007346cc6f74011837601cc0a683ab1c76040400880390a1204cc09f807701ae464c79b84031eda3dc420f805b88b23dca01cc01100e606ec0bb8f75029a38ec1d58f6f0192016c094812309c63db448880411ed63b6404c819f0202039403188fb062207f401c913902263bcc6f78269055a463a01cc3a5008202640cf80e500c6337c7b282a70faa43e441090f507920fb41f7868109d213ac277814100720c6c1ad8384825301cc0dd814d1c760eac080813f0237147c005405b80e606ec0bb80c90022053471d83ab01ca046c02d8dee823706048ae405b9e9613fc13b810100e600ec274872d01423dbc188905900b614fc3a291af1eda2444134811b23f9004617b8010806f025c12f83ad04d23ddc05682b521f500460088def00e606ec0bb814d1c760eac08081711c6604cc27480c91ede01cc1868f3509c63db448883a507da209c3c391c108c63d940948f72802301cc0dd81771eea067c0a68e3b07560404072806300aa07640d98ed905ee38cc09980b301923dbc27480991ed6015404f801103f200dc1d1815507da43d487c82a71e123d920aac40702ba24440aa816080233dbc04c8f5f055a02e491590710026004487a916704920fb413481611221076617b817083a7118c7b64107820e14244f741d1825e2ad20e7c433009d06760ce8f6a838f005c51541c386623b620b9c1731d1d06e60488d5302e705240b941a78122354a0cac4631ee50636248845b1db217f47b841779e0605dc6a9403f9aa6351c01f8f348317116c6f7418788b63dc20c1c4591ee105f67b9815d1ede10240298f6c82f717b47af417989c63db20bbc3ab029a14142d08e3a82eb11747b8417389c638ea0b8cf031aa60eac0a68f151c7505be38e816e82db18d4054416b8fd228420b4c30121c9045608a86c282cb1d6c3ac856d0d2a422c1c786ce82c714a4054415b8a4602a20acc0e5233102562a6809482ab035c25a81e92141026e04d8f7e82a719fc7484147828e002a0a7cd4b019e0ffa0a3cafb0e3a034c038413b8696033a09cc62d00e100062068000826f326416a8b6c80030004041408981ca022209ac069013a11d487c41338a120502096c529019d01b6276800a80af0d2c4024025801620542f6805700b602a40f680250f12097c80086af00d9015e2f6805b0152015c09685fb03a24442096c05b03da1e2490d825e8257432c14a90348253035c09b4121a1a22094278847b232e03ea08fc11f024228ba092c1b119dd048616a82c9146d) (ReplayFast.packedGroup 6 0x1146f780070192120421580528027009471d81af0366070c781400da28a020a004cd5300123cd400886c50dce1b6c7b28d471eee039c15483390f021fdc86982db1bde09a40b04009885a002425886e101f900262f8842d040900060048f650176354c044804300be009471d800101ea3b640798e8f002217c400688c504d209bc0bd400d815a3d2a004c0bb004a38ec00080f31d1e0224006805d04d20024203815d015a0ebc70383fc801302ec6a980890086017c0128e3b000203d476c80a101e63a3c00480f11ee6038c008857308b644647b883b10de202540f68f751ebe11c40098f0302663ddc7b581ab0135010e05d800d008601766a980251c7600040798e8f01ea3b640d980f10112029c00888c5080e057405683af0802378c4f7872b1a3a059c27c404384d2029c02e8e35088100067b981870176354c0448f7301c6009471d8043014e004400380c91ede455400040bb812202260e98f72801b3dcc0e980910d8a3dcc07180111aa6118c7b6800d0ae61de43c1845b10963dc400380c91ede11bc255859701123dd40848dd91db214bc05d408981c611bc2558011197604847818e8f13de041404440c98832031a006cf7302ba00340c34097804a38ec00884e90a12458c747405d9aa63cd40088f651a8e0d82022c7f3014a0ec40228160800f10c427480251c760044003800d22ae14247ba8e8f03523fec833877f0ae6069a003c0071ee61204029c00508263c0a003c00700a6354a003cf6f004a38ec274801119921e8400383dd1db1004e2cc805c800f13a41d88f6f0192038c00880251c76010c041846f0ef220941f6801301a23a3c0d985051eea01a404b80a501d6123406d82a1000e3daa075cf6f0022009471d804301c6020c3bc8069012e3ddc7b582b5000d03460088cc920ce11e407d8ed9012a3dd2064c49701220572006c0c91eea101c24480c7207214bc0068f730a3612d2006c4e9004a38ec00884710a123a3c251800c8193101c8ab40bb804a38ec07a8779238604f40af40b79eda118c7b980ab890210dc209408988c63db407180251c763b6407a80430022128c048879d1aa501868ee8fcd01a101560128e3b01e6010c0088e4b211900167b78481000a01546a9843912f212dc25a8f7500c237bc02680b503d2486202ac0e500aa1dfc3e18481011210dc25a40898022165c2d681cb033e3dd202ac0e5004a38ec01e8073090200440408083080e244425b83b103821b9c6a340059ede06ec0128e3b00223b6407a819900aa354c01e80e5000a1f043df9119218e020c0af80ab122100160dd8f6f00aa354c07280251c7600f476c81990902125c21f80110396165c25a84070856020c1988f6d0ef24464430882521a2001423c91fd1d1e06dc06440559db21204012843912f212d47ba85b300aa37bc026818f0165001624080251c761edc6b880051eca1acc1ae4005804a38ec07a81990f6e057c297875501123ddc00290391edd00160cc809900d211f4002408980220aec7b280891ed502ae2979032811303ac8d540618b2e01842dc8f0280c3025c23d8069004a38ec008819f01be46640e582a10f821d5486e81b31d1e13c47fd4055804a38ec021809708f601a42cb801101ea06942dc8f0301be124417691990f7e09a415090c702be35c42978353048a0aac2258f5e806f00dc1d7841b06fe3d72020c011036e06c474783351e0500de7b68f7308b23dc4018c425018d00960bc80251bde00c40ba4029806e1b6c30980290a42191a01bc5ad049a27dc8824031806200dc02a80aa804b00948ae403780823dcc01b8178808305e401885b91e0616b47ba81191aa603940648f6f0022102c02080830ef2209409091fd1d1e13a40808e33032604fa02ac0310a56002a012c0310b2e00440128def00aa06140c08f031db206640448f6d00c23dcc07681cb0f824464744904b1aa501860448f6d004a37bc0c28f0303023b640cc80310ad2165c00881ad1aa6010407281cb0f8244640308082811300946f781851e06060476c819900aa00c404480bb016e030e84c8d52816f165c00880e503961f043e19119016e3cd419c8f651e5e32da05bc1610c220a240958f651ebe03242bf4089804a37bc0c28f0303023b640cc80990062165c0088f7301da072c3e087c52232212c05b8f6f00d211bc8cc81cf1aa6057404490fd09560b1c79a920d1ec902de05b841d1aa502de0128def030a3c0c0c08ed9033200c42cb80111ee603b40e587c1223215a405b90fd22e23cd205bc073004a37bc0c280b70061017606e80110ae601743bf8f750f86170a012c02502f102ee2b48417090611ac48f84b6816f265c4e8815c815b14240ae40ab8a36031a046c1a1002243448e188691bee397c1c08f6a808f3ddc1548f64804b009406e81191aa50096018808d1d1e00940d68194804b011c1e185970022354c2318f730b723c0c0cd833505da1f0488c8573080e2444241912f1dea00947b2408d878600c42b48597002204048b28f751126354c2318f730b723c0c0cf81cb0f8244642b980619222120c8e7912e80bb00442b9877f0f86063201fc2a71ed500ee2188f6c8063138c7b680311ee600de2318def02464572018c437097a12d47e68487068600ae6ab852c803f14a40054011803e3dcc21b80111e06007c7b985b9006e)))) (q (q (ReplayFast.packedGroup 6 0x440068f7300263db422e8def209224440228f75086e0082009ce8f001a3dcc7b78013003a37ba010c5b11f9900760d380dd004a38ec07980051ee211d40038f03013a004421585b9097a3f340308f75035200cc71240139d1e00347b980071e061fcc0c4842b0b720142006c0051ee2001c781845b08b237bc7b6805912a63b6400680e9034d003624b80251c7600147b88f6f08ea01a404e80110122354c0ae803d010602343bc40078022001c0cf800d1ee603b42cc81cb0f82008400680011bde004c7b687f300b202d400e83af02220f62010c01d001a00046f780211bea0572010d119001a3dcc07680251c76004403b8ee31aa5007601d8013800a3dc402d800d800e067c0028f71004a38ec00880311eda01240068013080e10e420f8d531ede039404191190269004e0188f6d000a3dc400e803100263dbc01690491221004e00680051ee2001c23b819f013a008428480971d1e419c03280130f2900b600680251c7600c47b68049000e067c0028f71002200b409a91190106035a010d1e50042120c01c91dd1e9e02ca01cc0bf0169004e07281bc801b035c21b8073006200344888483006644ba006c031001a13a40128f6d000e004c7b7848323ca0ee492984b4802700440128e3b009202f40418779054200147b884770b6e04842fb8e8f007e3d940098039090e1b7c08a807080733ddc34e8033028d004e0028f710366279c009400d817a009471d80311eda01240028f71002200e47478a3b1aa601040218f6f12220032021c4830a12100c7b58613056a3dda020c0251c7600c47b68049000a3dc400384770022101c0418779104a47f420f8f6e807300c47b680251c76001c84680391aa601546f78df5004a38ec07980051ee211dc0088407084601147b74039a0ce1dfc86e87c1017a0a840128e3b00623db40248007033e00440398083010224442038483006612ec2cb8039039900ce37386db008d00c600380251c7600440188e8f01e600cc84687a5215e42642f08d52806713a42788032806300c420380051ee2001c23b819f013a004484c8d5300c6010476c81b3008614bc683804d02b2165c25e80538ad6473a021c0312132354c0208ed901ca018c20380051ee2001c23b819f013a00440218f6f00ba0f94029815920e2165c42e84bd0d8a1b6c3528f7680bb42640208ed900a600147b890991aa60394031800708ee067c04e851680a706cc026c0a10542036c2438f77056a3daa021c509080901066a980e5004a38ec03180051ee2001c23b819f013a004429c80e11342433c8e187950f7a0a840e48039871a0b148bf8f64806710147b7403180663b6405080310366030c0028f71000e11dc0cf80251c760044031803d01ca020c3bc877f104a207c06087c30542072c06d848709063ddc7b783a9136a43642b7869f089100c600380251c76004474790991aa600f407280830ef2434409080308067001c0028f71004a38ec29c8331018500c68468f6f09d2101200ec45d1bdd001e7ba8007005200740be8f75005225a200ecf75005225a400880251c763dd40188d53007a039404187792386434488c801d000a3dc40038f6f08ea01a404e80011bde016401c8e8f01e6066c0988869006606d476c8f6b070235c201ccf75003a00046f78059000e3dbc00880251c7600c46a9803d01ca020c3bc9119036e0674019c09f000a3dc423a8069013a21a4150803f01b63d942498f7701360a147af403181220072016c0df01ca06f46f7401d803a1214014802d096900a62188028805b3db40028f710b5a016a014c437003b3db4002805b1ee1001e21280070a0200dc280848f07fa00846be80071ee627447b680290c5a0072014c5010a5900768208d53081e01c2003c48f0b5a107c25a4005800e37bc0028000800f00747818011000a3dcc0768007091600c2003c0051ee6007478180071eda009471d8039005213a428085051ede3a3c237840923fa41a48464029807200147b9801d1e06009471d8029005a3dbc81c80c71abe14bc2138ed90662354a016c039003a00940168d532432449401985a7031e3fa42a68e9a806700b46a9912504d2486402680051ee611bc0348039003a3c0c07680251c76042476c818f013203d40cc856508a63dac05c8f5f0cc60a147bb8f65056a1b1c0a2402d800a3dcc0148039003a3c0c0128e3b005a165c08488c71db100b600880051ee6001c7b68e890efe1f0c23780690072007478180ed014a010406d82a100863b642a6809508a600cc01083bf005a17346d080b4808702640cc81588073007478180051ee603b400880319eea067c2cc81cb0022001c7b687c122323a2406b4029800e3db42038409018e3dba002c01d1e06001420f802923b900760558f7300ba00740188f6e803b00440038f6d0072354c744911901d2018c02e80531bde017c74789ef008606bc00e8ed9013204f423780a521f20a8406d848d1eee026c1548f5f050a3d9202fc46f00ba017c00880071eda00e46a98e890ef2434488c80e900c603ec7ba85af0212043476c82a10132068487c405f804a38ec07880f3025101760038f6d002201743bc8e890072354a02ec4e9000e3db441290d107c23dbc28080971ee900e601c8053800e02da022c0fb09e21eb441791fc800f01146f780070001010e08289ee800f) (ReplayFast.packedGroup 6 0x1fc013806d009e351c69080ff07e1009e007800b02da2d7418f80090c6a01c403f8be3003e4484690812f0a3e316a010c1030015007601c800a80232d745f18c63043a1cec0004009801618b400e800b0e76003c005863b01522d745f1800918c5003e00c800b071a004400782f101b2083c7d4862d0f62090426f837a801f0044005800f003b0d2c00ace1100160d2c31682f70e3a082c051833e801f00ac005802701ee0f14008800f003228ec39d8d4703fa083c00a801d00423a840a58f0e8057002c1c680110e3a034c0ee4027801618b4008c00b007e009c7ce800f00520c7c005863500e201fc1c6806d009e138c0088d79078e1f42013c00f00520c7c005863500e201fc1c680192242147c01383c51a4200946b582d5023a04da012c0190016036406a810f1a660092013c027001500a6005801911b9007616a82c91779004e71882f90a52033c169400f80522d040098b7b0032005c4ab800b0e3a147c2948b6d019e18b45bc867b001e0bfc00e400f800a0e341b9837908761fec3fe886d1032003c8c683928053004c5bd800b0696009e17b8023804e1ec2009c9570032002c2fb801316820d2c01b896700463842009c31b0bee0e3400c800b0e3a2a3c00980d30c85009638e87648033002c29480190276002a00cc00b0c7a09fc03a8018803f0f14005401b8036089200cc00b0c62046c01d80f70a4e002c38e86370032011400f84df09b2138c1e281dd0da2342c0028cb51a8d006600c8497001600cc125800b0c6218f438e851f0195007e36e87b08037000411d8d788033006400586db0f61006600586310c7a00cc00c801b1afa000c027824a803733bc005401989c6000a008c0a90246013c0ee8d38801b0034008801c801b27fc005800d0c6e293431e8007004a293c025802a801b00a40058a53003e006c516800d02b6290a006c67f0f920b3c00c800d0ba1006e00d832314a1007e523801f000e0094527801b14a2012c52686891b450096005801b02de294200dc0250036293a014c00b0e3a1c34014402b8a3e291a012c00b004a18b452640258ffe294c2e0800b0a52001c03d897f0d2a21cc6ab88670ada0cea00dc00b0236291c00d8a4d009614a4003401b804a292408d8a470ade130400d811714a500960058025001a291a012c00b0e3a0094014c0d314990096025801f000d005651f86370c7618b453a8a71000a1c6410e80a914b20b5411f87d90ff221dc37c8f05003a29cc38e82f90b9203ba003c00b000e00a40a34007801602a400a8a31000e28f40158070800f0094532802d148a01c41078006805b295c00282d5004a29941b9865f037e298a00aca57000a0b541bb802d148a00d451e865f002900d6362802514ca23dc390834b05ee04e432185c90d121c2404282f706961c841c585e300cd00b60168035147900b6362826905e2295c751831b06ee001416a802514ca01ac038862d0d12298c1c48753043a156466d808a802b00540384025804a00f40384025801601c400a802d14620014012814702a62264440826d00fa29141218d88805b02a4016403d804a051c0058697002900b60388025028e001452b82d50ce6002c3168a630d2e1b2c44d887b1e0a28f4015c20f07150096038801b8c6e002a00ac62d14c500160058041001600fc01e802d1446010c00b867b0e1a00540028a270e7a157c455886f001e27e200ac00b02ae27e2002c00b00920014023852b027500160218049004a002c38e8017143600b4511867b13f21c34510855f002a006c1a58a171066286417c80050e7e3bbc50f40058abe005c50d802d144619ec01e870d00de00ac0024049864627e200dc01b13f1011e0c889f88087002c2938a21008e157c02186311449011e4fc873f0e7a287c2348a26808b18f40544043805a288c01e83f70a5200c2020c527144100fe00f813a807b007c0548a1b06e627e450c814f001500b60e38529005a27e201dc631006f0d2c0574017952e00f401d8b5f006e2d1c00b8b8300222dfc28f814f16e22d5c3c78a28807b005c2948b828077005c0b18b82807318ec0544037952e005c6a58b82806718f4014403180e22a24005802d82760542015c89902c900a631b80708033129c00c4025823e0312004c0870011007600585290039008639d8d6a803b002c010801d16a500860548c1516a6307c1a58e1514960774310807f1a72023c0278056803b002c0968a4b17aa147c2948c2b183e04bc03f83c501263482009c529101d0046293800a801b16246774009843a0002003c857043215d2002ca1514363b1c5144001805200147b98001000e12747814005800a3dc439980771aa6018c00080051ee202740fa8f7700123dcc074800d13a214247ba8e8f012e06a486e8ec91ed50036006800103ea0ebc1fe848f005500360048001006e07d4126400980ee000424191dd001212da000c0071e06007400085b900a60cda000c00d003a001c78180011bde06240bf840702ba1dbc820400d800237bc7b9800d002203a40104011800a3dc40098f6f136a20bc3c180011bde00340128e3b00223b8c010cea51aa50076010801d1ee500860038f030b72001c781800d035e075a00ec0051ee211647b6845b0fe637ba009c4e9000e3c0c0068025115227ba006c0251c763a3c07980051ee23dbc23a80071e06)) (q (ReplayFast.packedGroup 4 0xa00ac005001e002c00380110c5a18d4038816d003e002403f8d210a3e005469c81252222128c6bf401583760714685812303a22812002c0090016001c316863500e2006400b84a9000a003c0b6801f0e3a147c0098015038a0074011812f16de006c5a7402380161c740078007002618b45a1801b1671007675880f92309006e00c80170cf61c3400480050016003c003816d0c5a18d400f8071095200543a083731ac5005628f80cd066e3ac2008c00b0c6a024a003c02900161c74069801d0032002c00780f70c76004413f8009003e0054011820f03ba0c34685811f000e0bc42f88337016208a4125801b1bf2264416040239a8e0bc476f84e30631005613f82f903ba005c0028031231a12a4685830d09c63b7c1bd82df00f21e6c19b810b19ae3412008c00b0c76007400780f700321c7400882f10236032c00a8315009e138c19b8d47049600c200ac00b0e3a082c10885e90e12168c8c48cee8023083c188400f80160d2c00a800b05ee0d2c00c8023004d002600c800b001e002400881630696319c4d18c6114b22d74013863500e201fc01582f11746394c1008d6b22423d02015c2f7005e049a013c967006d004600581630016009c07b800f0021009e005803f001e002418f8021001605b45ae8be30032007c000863500e2) (q (ReplayFast.packedGroup 1 0x1c40b6800900321c7428f8013001a1d0400181dd085200040b587d10cf61c342af842e800300840008d39047208ec77e80251e1d000e09183370452) (ReplayFast.packedGroup 0 0x2c293800b007e0054002800f0016001c008862d0c6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35969 : (runProg 6 (evenMask 217) (s35969,get4 s35969 0) p35969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h72 h76 h84 h90 h94 h95 h106 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35969 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7809,(R u1 Z4 1)⟩,⟨Z877,(R (R Z4738 u14 14) u76 76),Z877,Z877⟩,⟨Z1815,Z5490,Z1815,Z1815⟩,⟨Z2632,(R Z7003 u95 95),Z2632,Z2632⟩⟩,⟨⟨Z162,Z3803,Z162,Z162⟩,⟨Z1101,(R (R Z4904 u14 14) u84 84),Z1101,Z1101⟩,⟨(R u71 Z2007 71),Z5684,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7202,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4026 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5022 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2220 108),Z6732,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z2957 121),Z7405,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z683,Z4358,Z683,Z683⟩,⟨Z1564,(R Z5187 u84 84),Z1564,Z1564⟩,⟨(R u127 Z2430 127),(R Z6845 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3357,Z7607,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R Z4761 u76 76) u84 84),Z940,Z940⟩,⟨(R u116 Z1850 116),Z5526,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2655,Z7050,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3831,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z4925 u14 14),Z1129,Z1129⟩,⟨Z2036,Z5818,Z2036,Z2036⟩,⟨Z2848,(R Z7238 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u90 Z483 90),(R Z4074 u14 14),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1355,(R Z5044 u14 14),Z1355,Z1355⟩,⟨(R u108 Z2274 108),(R Z6754 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3048 121),(R Z7454 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4442,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5235,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2478 u64 64),Z6871,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3417,Z7668,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4811 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1873 38),Z5573,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7101,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3868,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R Z4961 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6027,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z2869 127),Z7272,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4112 u14 14),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1390 u95 95),(R Z5095 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2321,Z6788,Z2321,Z2321⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z775,Z4506,Z775,Z775⟩,⟨Z1706,Z5299,Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z6896,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3471,Z7720,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨Z1072,(R Z4843 u76 76),Z1072,Z1072⟩,⟨(R u38 Z1936 38),Z5632,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2758,Z7153,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),Z3939,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z4983 u14 14),Z1210,Z1210⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6493 u28 28),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u116 Z2916 116),Z7337,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z623 u14 14),Z4200,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1469,(R Z5125 u84 84),Z1469,Z1469⟩,⟨(R u126 Z2377 126),(R Z6820 u95 95),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,Z7572,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4655,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,Z5435,Z1770,Z1770⟩,⟨(R Z2584 u52 52),Z6939,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3519,(R Z7756 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3608,Z7824,(R u1 Z9 1)⟩,⟨(R u90 Z895 90),(R (R Z4744 u14 14) u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1819,Z5497,Z1819,Z1819⟩,⟨(R Z2637 u52 52),Z7016,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z166,Z3809,Z166,Z166⟩,⟨Z1108,(R (R Z4909 u14 14) u84 84),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z5691,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2803 126),Z7209,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4038 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1316 90),(R Z5029 u14 14),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2224 108),Z6737,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7417,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z693,Z4386,Z693,Z693⟩,⟨(R Z1578 u63 63),Z5213,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2439 127),(R Z6850 u95 95),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3375,Z7618,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R (R Z4765 u76 76) u84 84),Z956,Z956⟩,⟨(R u116 Z1854 116),Z5530,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2665,(R Z7072 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u38 Z263 38),Z3839,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u7 Z1139 7),(R Z4931 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,Z5850,Z2047,Z2047⟩,⟨Z2852,(R (R Z7248 u28 28) u95 95),Z2852,Z2852⟩⟩,⟨⟨Z496,(R Z4090 u14 14),Z496,Z496⟩,⟨(R Z1363 u28 28),(R Z5051 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6759,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u121 Z3058 121),Z7465,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4454,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5249,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z6884,Z2482,Z2482⟩,⟨Z3427,(R (R Z7688 u28 28) u95 95),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z4818 u76 76),Z1044,Z1044⟩,⟨Z1897,Z5582,Z1897,Z1897⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7121,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3876,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R Z4966 u14 14),Z1193,Z1193⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6151,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7282,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z548,(R Z4132 u84 84),Z548,Z548⟩,⟨(R u90 Z1421 90),(R Z5100 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2332,Z6798,Z2332,Z2332⟩,⟨(R u62 Z3191 62),(R Z7523 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z779 u14 14),Z4600,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1736 u42 42),Z5305,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2538 121),Z6904,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3491,(R (R Z7736 u28 28) u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z4869 u76 76),Z1076,Z1076⟩,⟨(R u38 Z1949 38),Z5640,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2767 u125 125),Z7162,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3975 u14 14) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z4987 u14 14),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2189,(R Z6551 u28 28),Z2189,Z2189⟩,⟨(R Z2928 u128 128),(R Z7357 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z631,Z4226,Z631,Z631⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5134 u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u126 Z2390 126),Z6824,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3322,Z7582,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z827 1),Z4675,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1777,Z5448,Z1777,Z1777⟩,⟨(R u116 Z2590 116),(R Z6950 u95 95),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3525,(R Z7770 u95 95),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3612,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z910 90),(R (R Z4748 u14 14) u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5509,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2644 116),Z7026,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3823,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1115,(R (R Z4915 u14 14) u84 84),Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z5699,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2816 126),Z7220,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,(R (R Z4052 u14 14) u84 84),Z440,Z440⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5033 u14 14),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2232,Z6741,Z2232,Z2232⟩,⟨(R u57 Z3020 57),Z7436,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4403,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5220,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u127 Z2444 127),Z6858,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3384,(R Z7646 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z4772 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5559,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2697 116),Z7077,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z294 u72 72),Z3858,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u7 Z1146 7),(R Z4935 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,Z5860,Z2064,Z2064⟩,⟨(R u127 Z2856 127),(R Z7252 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z514,(R Z4098 u14 14),Z514,Z514⟩,⟨Z1370,(R Z5059 u84 84),Z1370,Z1370⟩,⟨Z2297,Z6772,Z2297,Z2297⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7476,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4478,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5278,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z6888,Z2489,Z2489⟩,⟨Z3437,(R Z7692 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,(R Z4822 u76 76),Z1051,Z1051⟩,⟨(R Z1920 u102 102),Z5591,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2740,(R Z7132 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1198,(R Z4972 u14 14),Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z6271,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7309,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4144 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5107 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2344 u125 125),Z6806,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3207 126),(R Z7530 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z788,Z4610,Z788,Z788⟩,⟨(R u106 Z1752 106),Z5418,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2547 121),Z6911,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,(R Z7743 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1081,(R Z4884 u76 76),Z1081,Z1081⟩,⟨(R u7 Z1986 7),Z5650,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2772,Z7182,Z2772,Z2772⟩⟩,⟨⟨Z387,(R Z3990 u76 76),Z387,Z387⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z4994 u14 14),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2207,Z6617,Z2207,Z2207⟩,⟨(R u57 Z2942 57),Z7371,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z644,Z4244,Z644,Z644⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5162 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2403,Z6833,Z2403,Z2403⟩,⟨Z3335,(R Z7591 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z847 65),Z4695,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,Z5474,Z1790,Z1790⟩,⟨(R u116 Z2602 116),Z6965,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3545,(R Z7777 u95 95),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R (R Z4754 u76 76) u84 84),Z921,Z921⟩,⟨(R u108 Z1846 108),Z5519,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2648 116),Z7045,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z4919 u14 14) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u38 Z2031 38),Z5799,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2828,(R Z7228 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4064 u14 14),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5038 u14 14),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2241,Z6747,Z2241,Z2241⟩,⟨(R u57 Z3033 57),(R Z7445 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4416,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z5228,Z1649,Z1649⟩,⟨Z2463,Z6864,Z2463,Z2463⟩,⟨Z3390,Z7660,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z35,Z35⟩,⟨Z973,(R Z4782 u76 76),Z973,Z973⟩,⟨(R u108 Z1862 108),Z5564,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2704 116),Z7090,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3862,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R Z4957 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6005,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z2862 127),Z7265,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z531,(R Z4106 u14 14),Z531,Z531⟩,⟨Z1381,(R Z5088 u84 84),Z1381,Z1381⟩,⟨Z2310,(R Z6783 u28 28),Z2310,Z2310⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7495,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R Z754 u95 95),Z4494,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1700 65),Z5289,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2498 108),(R Z6892 u95 95),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3446,Z7707,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1062,(R Z4831 u76 76),Z1062,Z1062⟩,⟨(R u38 Z1925 38),Z5595,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2748,Z7146,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z332 71),(R Z3903 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1203,(R Z4976 u14 14),Z1203,Z1203⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6363 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2908,(R Z7322 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z611,(R Z4171 u84 84),Z611,Z611⟩,⟨Z1458,(R Z5115 u84 84),Z1458,Z1458⟩,⟨Z2348,Z6812,Z2348,Z2348⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7547,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z808 u72 72),Z4631,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R Z1761 u102 102),Z5427,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2556,Z6920,Z2556,Z2556⟩,⟨Z3508,(R Z7749 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z158,Z3786,Z158,Z158⟩,⟨Z1087,(R Z4892 u76 76),Z1087,Z1087⟩,⟨(R u7 Z1993 7),Z5677,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2781 62),(R Z7192 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4014 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4998 u14 14),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2213 u44 44),Z6724,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z2946 57),Z7387,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z650,Z4342,Z650,Z650⟩,⟨Z1554,(R Z5172 u84 84),Z1554,Z1554⟩,⟨(R Z2425 u63 63),(R Z6840 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3351,(R Z7598 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,Z5479,Z1799,Z1799⟩,⟨Z2625,Z6987,Z2625,Z2625⟩,⟨Z3572,Z7797,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7811,(R u1 Z5 1)⟩,⟨Z880,(R (R Z4739 u14 14) u76 76),Z880,Z880⟩,⟨Z1816,Z5491,Z1816,Z1816⟩,⟨Z2633,Z7009,Z2633,Z2633⟩⟩,⟨⟨Z163,Z3805,Z163,Z163⟩,⟨Z1103,(R (R Z4906 u14 14) u84 84),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z5685,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2790 62),Z7203,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4030 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5023 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2221 108),Z6733,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z687,Z4362,Z687,Z687⟩,⟨Z1565,(R Z5190 u84 84),Z1565,Z1565⟩,⟨(R u127 Z2433 127),(R Z6847 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3359,Z7609,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z4762 u76 76) u84 84),Z941,Z941⟩,⟨Z1851,Z5527,Z1851,Z1851⟩,⟨Z2657,Z7056,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4928 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z2041 38),Z5830,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2849 u63 63),Z7241,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z4076 u14 14),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨Z1358,(R Z5045 u14 14),Z1358,Z1358⟩,⟨(R u108 Z2276 108),Z6756,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7455 u95 95),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4444,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5240,Z1659,Z1659⟩,⟨(R (R Z2479 u44 44) u64 64),Z6873,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3422,Z7673,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z4813 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1874 38),Z5575,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z7102,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3873,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z4962 u14 14),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6029,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2874,Z7273,Z2874,Z2874⟩⟩,⟨⟨(R Z544 u76 76),(R Z4114 u14 14),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1391,(R Z5096 u84 84),Z1391,Z1391⟩,⟨Z2323,Z6790,Z2323,Z2323⟩,⟨(R u62 Z3181 62),(R Z7513 u95 95),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z776,Z4590,Z776,Z776⟩,⟨Z1712,Z5300,Z1712,Z1712⟩,⟨(R u57 Z2515 57),Z6898,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3472,(R (R Z7733 u28 28) u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,(R Z4844 u76 76),Z1073,Z1073⟩,⟨(R u38 Z1937 38),Z5633,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2761,Z7155,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),Z3947,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,(R Z4984 u14 14),Z1212,Z1212⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6495 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u116 Z2917 116),Z7338,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z625,Z4202,Z625,Z625⟩,⟨Z1470,(R Z5129 u84 84),Z1470,Z1470⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6821,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3318,Z7573,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),Z4658,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,Z5436,Z1771,Z1771⟩,⟨Z2585,Z6940,Z2585,Z2585⟩,⟨Z3521,(R Z7760 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3609,Z7826,(R u1 Z12 1)⟩,⟨(R u90 Z899 90),(R (R Z4745 u14 14) u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u116 Z2640 116),Z7017,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3818,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1109,(R (R Z4912 u14 14) u84 84),Z1109,Z1109⟩,⟨(R u71 Z2018 71),Z5693,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2807 126),Z7215,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4042 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1317 90),(R Z5030 u14 14),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2225 108),(R Z6738 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7423,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z696,Z4392,Z696,Z696⟩,⟨(R Z1579 u63 63),Z5214,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2440,(R Z6851 u95 95),Z2440,Z2440⟩,⟨Z3376,Z7620,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z4766 u76 76) u84 84),Z958,Z958⟩,⟨(R u108 Z1855 108),Z5552,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2693 116),Z7074,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u38 Z266 38),Z3840,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u7 Z1141 7),(R Z4932 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,Z5855,Z2055,Z2055⟩,⟨(R u127 Z2853 127),(R Z7249 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z499,(R Z4092 u14 14),Z499,Z499⟩,⟨(R Z1364 u28 28),(R Z5052 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2285 108),Z6761,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u121 Z3059 121),Z7468,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4458,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),Z5250,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2484,Z6885,Z2484,Z2484⟩,⟨Z3428,(R Z7689 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z4819 u76 76),Z1046,Z1046⟩,⟨Z1908,Z5584,Z1908,Z1908⟩,⟨Z2719,Z7122,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),Z3877,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1194,(R Z4967 u14 14),Z1194,Z1194⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6175,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7295,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z551,(R Z4136 u84 84),Z551,Z551⟩,⟨(R u90 Z1424 90),(R Z5102 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2334,Z6799,Z2334,Z2334⟩,⟨(R u62 Z3192 62),(R Z7524 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z780 u14 14),Z4602,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u106 Z1740 106),Z5307,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2541 121),(R Z6907 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3495,(R (R Z7738 u28 28) u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z4874 u76 76),Z1077,Z1077⟩,⟨Z1977,Z5641,Z1977,Z1977⟩,⟨(R Z2769 u125 125),Z7164,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3976 u14 14) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z4988 u14 14),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2200,(R Z6577 u95 95),Z2200,Z2200⟩,⟨(R u57 Z2935 57),(R Z7359 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z632,Z4232,Z632,Z632⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5135 u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z6829 u28 28),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3325,(R (R Z7588 u28 28) u95 95),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),Z4680,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z5450,Z1779,Z1779⟩,⟨Z2596,Z6953,Z2596,Z2596⟩,⟨Z3528,(R Z7771 u95 95),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R Z4749 u14 14) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5513,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2645 116),Z7041,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3824,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1118,(R (R Z4916 u14 14) u84 84),Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z5703,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2821 u102 102),Z7221,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4054 u14 14),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5034 u14 14),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2233,Z6742,Z2233,Z2233⟩,⟨(R u57 Z3021 57),Z7437,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4404,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5222,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u127 Z2446 127),Z6860,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3385,(R Z7647 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R Z4777 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1859 108),Z5560,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2698 116),Z7079,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3859,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u7 Z1148 7),(R Z4952 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2073,Z5869,Z2073,Z2073⟩,⟨Z2858,(R Z7254 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z515,(R Z4100 u14 14),Z515,Z515⟩,⟨Z1375,(R Z5061 u84 84),Z1375,Z1375⟩,⟨Z2300,Z6773,Z2300,Z2300⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7489,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4484,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5282,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2491 108),Z6889,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3441,(R Z7698 u95 95),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R Z4823 u76 76),Z1053,Z1053⟩,⟨(R Z1921 u102 102),Z5592,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2741,(R Z7139 u95 95),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z329 71),(R Z3895 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1199,(R Z4973 u14 14),Z1199,Z1199⟩,⟨(R u121 Z2126 121),Z6307,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7310 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4154 u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1447,(R Z5108 u84 84),Z1447,Z1447⟩,⟨(R Z2345 u125 125),(R Z6808 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7533 u95 95),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z800,Z4614,Z800,Z800⟩,⟨(R u106 Z1753 106),Z5419,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2548 121),Z6912,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,(R Z7745 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,⟨Z1082,(R Z4885 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5673,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2774 62),Z7188,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3994 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z4995 u14 14),Z1235,Z1235⟩,⟨Z2209,Z6619,Z2209,Z2209⟩,⟨(R u57 Z2943 57),Z7377,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z646,Z4316,Z646,Z646⟩,⟨(R u62 Z1504 62),(R Z5163 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2408,Z6834,Z2408,Z2408⟩,⟨Z3337,(R Z7592 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4699,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z5476,Z1791,Z1791⟩,⟨Z2605,Z6976,Z2605,Z2605⟩,⟨Z3546,(R Z7782 u95 95),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R Z4755 u76 76) u84 84),Z922,Z922⟩,⟨(R u116 Z1847 116),Z5523,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2649 116),Z7046,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4922 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u38 Z2032 38),Z5805,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2829,Z7231,Z2829,Z2829⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4068 u14 14),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1341,(R Z5039 u14 14),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6751,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u57 Z3034 57),(R Z7446 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4422,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5231,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2469,Z6866,Z2469,Z2469⟩,⟨Z3412,Z7661,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R Z4800 u76 76),Z976,Z976⟩,⟨(R u116 Z1863 116),Z5567,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2706 116),(R Z7097 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3863,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z4958 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u72 72),Z6007,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z2865 127),Z7266,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z535,(R Z4108 u14 14),Z535,Z535⟩,⟨Z1387,(R Z5089 u84 84),Z1387,Z1387⟩,⟨Z2316,Z6785,Z2316,Z2316⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7501,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z758,Z4495,Z758,Z758⟩,⟨(R u65 Z1701 65),Z5293,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u128 128),Z6893,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3447,Z7712,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,(R Z4834 u76 76),Z1064,Z1064⟩,⟨(R u38 Z1928 38),Z5618,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2749,Z7147,Z2749,Z2749⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z3915,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1205,(R Z4977 u14 14),Z1205,Z1205⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6405,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u116 Z2910 116),Z7326,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z615,(R Z4172 u84 84),Z615,Z615⟩,⟨Z1459,(R Z5118 u84 84),Z1459,Z1459⟩,⟨(R u62 Z2351 62),Z6813,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7552,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),Z4642,(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1765,Z5428,Z1765,Z1765⟩,⟨Z2560,Z6921,Z2560,Z2560⟩,⟨Z3512,(R Z7751 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z159,Z3787,Z159,Z159⟩,⟨Z1088,(R Z4896 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5680,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2783 62),Z7195,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4018 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4999 u14 14),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2216 108),Z6725,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z2948 57),Z7399,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z651,Z4350,Z651,Z651⟩,⟨Z1556,(R Z5173 u84 84),Z1556,Z1556⟩,⟨(R Z2426 u63 63),(R Z6841 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3352,(R Z7599 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4734 u14 14) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z5484,Z1805,Z1805⟩,⟨Z2626,(R Z6993 u28 28),Z2626,Z2626⟩,⟨Z3574,Z7798,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7818,(R u1 Z6 1)⟩,⟨(R Z885 u26 26),(R (R Z4742 u14 14) u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1817,Z5495,Z1817,Z1817⟩,⟨(R Z2634 u52 52),Z7010,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z164,Z3806,Z164,Z164⟩,⟨Z1105,(R (R Z4907 u14 14) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z5687,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7205 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4033 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5026 u14 14),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2222 108),Z6734,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z2962 121),Z7415,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z689,Z4364,Z689,Z689⟩,⟨Z1574,Z5208,Z1574,Z1574⟩,⟨(R u127 Z2435 127),(R Z6848 u95 95),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3372,Z7612,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R (R Z4763 u76 76) u84 84),Z942,Z942⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5528,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2658,Z7062,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4929 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z2042 38),Z5841,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2850 u63 63),Z7242,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4086 u14 14),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1359,(R Z5047 u14 14),Z1359,Z1359⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6757,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7461,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4446,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z5244,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6875,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3424,Z7675,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3679,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R Z4814 u76 76),Z1025,Z1025⟩,⟨(R u38 Z1877 38),Z5579,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7112,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3874,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1187,(R Z4963 u14 14),Z1187,Z1187⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6031,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2878,Z7278,Z2878,Z2878⟩⟩,⟨⟨Z545,(R Z4116 u14 14),Z545,Z545⟩,⟨(R Z1392 u95 95),(R Z5097 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2325,Z6794,Z2325,Z2325⟩,⟨(R u62 Z3182 62),Z7515,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z777,Z4592,Z777,Z777⟩,⟨(R u38 Z1713 38),Z5301,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u57 Z2518 57),Z6900,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3475,(R (R Z7734 u28 28) u95 95),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,(R Z4845 u76 76),Z1074,Z1074⟩,⟨(R u38 Z1945 38),Z5634,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2764,Z7158,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z339 7),Z3955,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,(R Z4985 u14 14),Z1217,Z1217⟩,⟨(R u106 Z2180 106),Z6513,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2920,Z7347,Z2920,Z2920⟩⟩,⟨⟨Z628,Z4206,Z628,Z628⟩,⟨Z1472,(R Z5130 u84 84),Z1472,Z1472⟩,⟨(R u126 Z2384 126),Z6822,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3319,(R Z7578 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),Z4662,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z5446,Z1773,Z1773⟩,⟨(R Z2586 u52 52),Z6947,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3522,(R Z7762 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,Z7834,(R u1 Z13 1)⟩,⟨(R u90 Z907 90),(R (R Z4746 u14 14) u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1825,Z5503,Z1825,Z1825⟩,⟨(R u116 Z2642 116),Z7022,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3821,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1112,(R (R Z4913 u14 14) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z5694,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2809 126),Z7216,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4044 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1322 90),(R Z5031 u14 14),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2226,(R Z6739 u95 95),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7428,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),Z4394,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨(R u127 Z2441 127),Z6856,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3378,Z7637,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R Z4770 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1856 116),Z5555,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2694 116),Z7075,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3841,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1143 7),(R Z4933 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,Z5857,Z2061,Z2061⟩,⟨Z2854,(R Z7250 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z500,(R Z4094 u14 14),Z500,Z500⟩,⟨(R Z1365 u28 28),(R Z5054 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6767,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u121 Z3060 121),Z7469,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4462,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),Z5251,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2485 108),Z6886,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3430,(R Z7690 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1047,(R Z4820 u76 76),Z1047,Z1047⟩,⟨Z1914,Z5589,Z1914,Z1914⟩,⟨Z2735,(R Z7130 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z3878,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,(R Z4970 u14 14),Z1195,Z1195⟩,⟨(R u121 Z2121 121),Z6215,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2901 u52 52),Z7301,(R Z2901 u52 52),(R Z2901 u52 52)⟩⟩,⟨⟨Z557,(R Z4138 u84 84),Z557,Z557⟩,⟨Z1427,(R Z5103 u84 84),Z1427,Z1427⟩,⟨Z2336,Z6800,Z2336,Z2336⟩,⟨(R u62 Z3193 62),(R Z7525 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z783,Z4603,Z783,Z783⟩,⟨Z1741,Z5308,Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6909,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,(R Z7741 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1078,(R Z4881 u76 76),Z1078,Z1078⟩,⟨(R u7 Z1981 7),Z5647,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2770 u125 125),Z7176,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z3978 u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1232 u72 72),(R Z4989 u14 14),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2204,(R Z6579 u95 95),Z2204,Z2204⟩,⟨(R u57 Z2938 57),(R Z7364 u95 95),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z635,Z4235,Z635,Z635⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5158 u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2401,Z6831,Z2401,Z2401⟩,⟨Z3326,(R Z7589 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z843 65),Z4684,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5451,Z1787,Z1787⟩,⟨(R u116 Z2598 116),Z6959,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3531,(R Z7773 u95 95),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3614,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z4751 u76 76) u84 84),Z917,Z917⟩,⟨(R (R Z1844 u44 44) u52 52),Z5514,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2646 116),Z7042,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z194,Z3825,Z194,Z194⟩,⟨Z1121,(R (R Z4917 u14 14) u84 84),Z1121,Z1121⟩,⟨Z2024,Z5705,Z2024,Z2024⟩,⟨Z2825,Z7222,Z2825,Z2825⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4056 u14 14),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5036 u14 14),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2234,Z6743,Z2234,Z2234⟩,⟨(R u57 Z3022 57),Z7438,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4408,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5223,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2449,Z6862,Z2449,Z2449⟩,⟨Z3386,(R Z7649 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R Z4780 u76 76),Z969,Z969⟩,⟨(R u116 Z1860 116),Z5562,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2700 116),Z7088,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3860,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u7 Z1149 7),(R Z4953 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5957,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z2859 127),(R Z7258 u95 95),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z518,(R Z4103 u14 14),Z518,Z518⟩,⟨Z1376,(R Z5069 u84 84),Z1376,Z1376⟩,⟨Z2306,Z6774,Z2306,Z2306⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7491 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4486,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5283,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2493 108),Z6890,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3443,(R Z7699 u95 95),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R Z4824 u76 76),Z1054,Z1054⟩,⟨(R Z1922 u102 102),Z5593,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2743,(R Z7140 u95 95),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z330 71),(R Z3898 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1200,(R Z4974 u14 14),Z1200,Z1200⟩,⟨(R u121 Z2128 121),(R Z6311 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z2905 116),Z7314,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4162 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1449,(R Z5111 u84 84),Z1449,Z1449⟩,⟨(R Z2346 u125 125),Z6810,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u127 Z3254 127),Z7539,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4622,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1754,Z5424,Z1754,Z1754⟩,⟨(R u121 Z2550 121),Z6918,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,(R Z7747 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z155,Z3783,Z155,Z155⟩,⟨Z1084,(R Z4886 u76 76),Z1084,Z1084⟩,⟨(R u7 Z1990 7),Z5674,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2777 62),Z7190,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4002 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z4996 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),Z6713,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z2944 57),Z7383,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z647,Z4322,Z647,Z647⟩,⟨(R u62 Z1509 62),(R Z5165 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2412,Z6838,Z2412,Z2412⟩,⟨Z3339,(R Z7594 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),Z4703,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,Z5477,Z1792,Z1792⟩,⟨(R Z2611 u122 122),(R Z6983 u95 95),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3547,(R Z7784 u95 95),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z4756 u76 76) u84 84),Z926,Z926⟩,⟨Z1848,Z5524,Z1848,Z1848⟩,⟨Z2651,Z7047,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),(R Z4923 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z2033 38),Z5809,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2832,Z7232,Z2832,Z2832⟩⟩,⟨⟨(R u90 Z472 90),(R Z4070 u14 14),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1352,(R Z5040 u14 14),Z1352,Z1352⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6752,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7447 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4434,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5232,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6868,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3413,Z7662,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R Z4801 u76 76),Z982,Z982⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5568,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2709 116),Z7099,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3864,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z4959 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6009,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z2866 127),Z7267,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4110 u14 14),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1388 u95 95),(R Z5090 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2318,Z6786,Z2318,Z2318⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7503 u95 95),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z764,Z4498,Z764,Z764⟩,⟨(R u65 Z1703 65),Z5295,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,⟨Z3469,Z7713,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1067,(R Z4835 u76 76),Z1067,Z1067⟩,⟨(R u38 Z1931 38),Z5619,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2755,Z7149,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z335 7),Z3918,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1206,(R Z4979 u14 14),Z1206,Z1206⟩,⟨(R u106 Z2171 106),Z6407,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u116 Z2911 116),Z7332,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4176 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1461,(R Z5120 u84 84),Z1461,Z1461⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6815,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z7567,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4650,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1766,Z5429,Z1766,Z1766⟩,⟨(R Z2581 u52 52),(R Z6923 u95 95),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3515,(R Z7753 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z160,Z3789,Z160,Z160⟩,⟨Z1098,(R Z4899 u76 76),Z1098,Z1098⟩,⟨(R u7 Z1996 7),Z5682,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7196,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4022 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5000 u14 14),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2217 108),Z6726,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z2955 121),(R Z7401 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z679,Z4351,Z679,Z679⟩,⟨Z1558,(R Z5174 u84 84),Z1558,Z1558⟩,⟨(R Z2427 u63 63),(R Z6842 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3353,Z7605,Z3353,Z3353⟩⟩,⟨⟨Z864,(R (R Z4736 u14 14) u76 76),Z864,Z864⟩,⟨Z1813,Z5485,Z1813,Z1813⟩,⟨Z2629,(R Z6995 u28 28),Z2629,Z2629⟩,⟨Z3575,Z7800,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7820,(R u1 Z7 1)⟩,⟨Z887,(R (R Z4743 u14 14) u76 76),Z887,Z887⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨(R Z2635 u52 52),Z7011,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z165,Z3808,Z165,Z165⟩,⟨Z1106,(R (R Z4908 u14 14) u84 84),Z1106,Z1106⟩,⟨(R u71 Z2013 71),Z5689,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2800 126),Z7208,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4034 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5027 u14 14),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2223 108),Z6735,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z2963 121),Z7416,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z691,Z4374,Z691,Z691⟩,⟨(R Z1577 u63 63),Z5210,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2437 127),(R Z6849 u95 95),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3373,Z7613,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z4764 u76 76) u84 84),Z943,Z943⟩,⟨(R u108 Z1853 108),Z5529,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2659,Z7071,Z2659,Z2659⟩⟩,⟨⟨Z247,Z3837,Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z4930 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u38 Z2044 38),Z5845,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2851 u63 63),Z7245,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z493,(R Z4088 u14 14),Z493,Z493⟩,⟨Z1361,(R Z5049 u14 14),Z1361,Z1361⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6758,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7463,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4450,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),Z5245,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u108 Z2481 108),Z6877,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3425,Z7677,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R Z4817 u76 76),Z1032,Z1032⟩,⟨(R u38 Z1879 38),Z5581,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z7120,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3875,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1189,(R Z4964 u14 14),Z1189,Z1189⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6149,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2888,Z7280,Z2888,Z2888⟩⟩,⟨⟨Z547,(R Z4130 u84 84),Z547,Z547⟩,⟨(R Z1393 u95 95),(R Z5099 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2330,(R Z6796 u28 28),Z2330,Z2330⟩,⟨(R u62 Z3183 62),Z7516,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z778,Z4594,Z778,Z778⟩,⟨(R u38 Z1724 38),Z5304,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2535 121),Z6901,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3488,(R (R Z7735 u28 28) u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,(R Z4846 u76 76),Z1075,Z1075⟩,⟨(R u38 Z1948 38),Z5635,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2766 u125 125),Z7160,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3974 u14 14) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R Z4986 u14 14),Z1223,Z1223⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6549 u28 28),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u116 Z2923 116),(R Z7356 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z629,Z4220,Z629,Z629⟩,⟨Z1490,(R Z5132 u84 84),Z1490,Z1490⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6823,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3321,Z7581,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z825 1),Z4666,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1776,Z5447,Z1776,Z1776⟩,⟨(R u116 Z2589 116),(R Z6949 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3524,(R Z7769 u95 95),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z908 90),(R (R Z4747 u14 14) u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1831,Z5506,Z1831,Z1831⟩,⟨(R u116 Z2643 116),Z7024,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3822,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1114,(R (R Z4914 u14 14) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z5695,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2813 126),(R Z7217 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z436,(R (R Z4050 u14 14) u84 84),Z436,Z436⟩,⟨(R u90 Z1328 90),(R Z5032 u14 14),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2228,Z6740,Z2228,Z2228⟩,⟨Z3018,(R Z7434 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z701 u94 94),Z4400,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1614,Z5219,Z1614,Z1614⟩,⟨(R u127 Z2443 127),Z6857,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3382,(R Z7644 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z4771 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1857,Z5557,Z1857,Z1857⟩,⟨(R u116 Z2695 116),Z7076,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨(R u7 Z1145 7),(R Z4934 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2062,Z5858,Z2062,Z2062⟩,⟨Z2855,(R Z7251 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z503,(R Z4096 u14 14),Z503,Z503⟩,⟨Z1369,(R Z5058 u84 84),Z1369,Z1369⟩,⟨Z2295,Z6771,Z2295,Z2295⟩,⟨Z3071,Z7474,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z736 71),Z4464,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5252,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2487 108),Z6887,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3434,(R Z7691 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z4821 u76 76),Z1049,Z1049⟩,⟨(R Z1919 u102 102),Z5590,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2738,(R Z7131 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z327 71),Z3879,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,(R Z4971 u14 14),Z1197,Z1197⟩,⟨(R u121 Z2123 121),Z6269,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2902 u64 64),Z7308,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4142 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u90 Z1433 90),(R Z5106 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2342 u125 125),Z6801,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7526 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z787,Z4604,Z787,Z787⟩,⟨(R u106 Z1746 106),Z5310,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2544 121),Z6910,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,(R Z7742 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z4883 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5648,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2771 u125 125),Z7181,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3982 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z4993 u14 14),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2206,Z6611,Z2206,Z2206⟩,⟨(R u57 Z2939 57),Z7370,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z641,Z4240,Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5159 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2402,Z6832,Z2402,Z2402⟩,⟨Z3328,(R Z7590 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z845 65),Z4686,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5473,Z1788,Z1788⟩,⟨(R u116 Z2599 116),(R Z6961 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3534,(R Z7776 u95 95),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z919,(R (R Z4753 u76 76) u84 84),Z919,Z919⟩,⟨Z1845,Z5515,Z1845,Z1845⟩,⟨(R u116 Z2647 116),(R Z7043 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z4918 u14 14) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨Z2826,Z7224,Z2826,Z2826⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4062 u14 14),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5037 u14 14),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2235,Z6745,Z2235,Z2235⟩,⟨(R u57 Z3032 57),(R (R Z7444 u28 28) u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,Z4412,Z705,Z705⟩,⟨(R (R Z1632 u28 28) u64 64),Z5227,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2454,Z6863,Z2454,Z2454⟩,⟨Z3388,(R Z7654 u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R Z4781 u76 76),Z971,Z971⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5563,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2703 116),Z7089,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3861,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u71 Z1158 71),(R Z4954 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5959,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z2860 127),(R Z7259 u95 95),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z519,(R Z4104 u14 14),Z519,Z519⟩,⟨Z1377,(R Z5070 u84 84),Z1377,Z1377⟩,⟨Z2308,Z6782,Z2308,Z2308⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7494,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4490,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5285,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,(R Z6891 u28 28),Z2495,Z2495⟩,⟨Z3445,Z7705,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R Z4826 u76 76),Z1058,Z1058⟩,⟨Z1923,Z5594,Z1923,Z1923⟩,⟨Z2744,Z7145,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z331 71),(R Z3899 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1201,(R Z4975 u14 14),Z1201,Z1201⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6329,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2907,Z7320,Z2907,Z2907⟩⟩,⟨⟨Z599,(R Z4164 u84 84),Z599,Z599⟩,⟨Z1450,(R Z5112 u84 84),Z1450,Z1450⟩,⟨(R Z2347 u125 125),Z6811,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7541,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z4624,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R u106 Z1758 106),Z5425,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2551 121),Z6919,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3506,(R Z7748 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z157,Z3784,Z157,Z157⟩,⟨Z1086,(R Z4887 u76 76),Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z5676,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7191,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4004 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4997 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2212 u44 44),Z6723,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z2945 57),Z7385,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z649,Z4334,Z649,Z649⟩,⟨(R u62 Z1515 62),(R Z5170 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2423,(R (R Z6839 u28 28) u95 95),Z2423,Z2423⟩,⟨Z3341,(R Z7596 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z853 65),Z4712,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,Z5478,Z1797,Z1797⟩,⟨Z2613,Z6986,Z2613,Z2613⟩,⟨Z3550,(R Z7786 u95 95),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R (R Z4760 u76 76) u84 84),Z938,Z938⟩,⟨(R u108 Z1849 108),Z5525,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2652,Z7048,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),(R Z4924 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2035,Z5814,Z2035,Z2035⟩,⟨Z2838,Z7233,Z2838,Z2838⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4072 u14 14),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1353,(R Z5042 u14 14),Z1353,Z1353⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6753,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u121 Z3046 121),(R Z7448 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4438,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5233,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6869,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3415,Z7667,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4806 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1871,Z5569,Z1871,Z1871⟩,⟨(R u116 Z2713 116),Z7100,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z4960 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6011,Z2083,Z2083⟩,⟨(R u127 Z2868 127),Z7269,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4111 u14 14),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1389 u95 95),(R Z5094 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2320,Z6787,Z2320,Z2320⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7506,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z765,Z4502,Z765,Z765⟩,⟨(R u65 Z1704 65),Z5296,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,Z7718,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R Z4842 u76 76),Z1070,Z1070⟩,⟨(R u38 Z1935 38),Z5625,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2757,Z7152,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),Z3927,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1207,(R Z4982 u14 14),Z1207,Z1207⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6411 u28 28),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2914,(R Z7334 u95 95),Z2914,Z2914⟩⟩,⟨⟨(R Z621 u14 14),(R Z4182 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1464,(R Z5124 u84 84),Z1464,Z1464⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6818,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z7568 u28 28),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z811,Z4654,Z811,Z811⟩,⟨Z1768,Z5431,Z1768,Z1768⟩,⟨(R Z2582 u52 52),Z6926,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3517,(R Z7754 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3801,Z161,Z161⟩,⟨Z1100,(R Z4901 u76 76),Z1100,Z1100⟩,⟨(R u7 Z1997 7),Z5683,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2787 62),Z7199,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4024 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),(R Z5021 u14 14),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2219 108),Z6731,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z2956 121),Z7404,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z680,Z4356,Z680,Z680⟩,⟨Z1559,(R Z5175 u84 84),Z1559,Z1559⟩,⟨Z2428,(R Z6843 u28 28),Z2428,Z2428⟩,⟨Z3355,Z7606,Z3355,Z3355⟩⟩,⟨⟨Z868,(R (R Z4737 u14 14) u76 76),Z868,Z868⟩,⟨Z1814,Z5486,Z1814,Z1814⟩,⟨Z2631,(R Z6996 u28 28),Z2631,Z2631⟩,⟨Z3579,Z7802,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35969 ok35969)
