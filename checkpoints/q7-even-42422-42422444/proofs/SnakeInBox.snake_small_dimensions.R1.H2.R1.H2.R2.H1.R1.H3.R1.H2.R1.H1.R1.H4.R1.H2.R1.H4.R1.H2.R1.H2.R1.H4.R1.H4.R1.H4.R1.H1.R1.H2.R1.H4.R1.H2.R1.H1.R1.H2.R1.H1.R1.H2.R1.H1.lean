import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s40068 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 15503909063) (lf 8486466160781729382484) (lf 15503909063) (lf 15503909063)) (node (lf 13134604255219359170596) (lf 7674755336560062316552) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 112161730035853) (lf 3449251) (lf 112161730035853) (lf 112161730035853)) (node (lf 1053944578930204834) (lf 8486466138791496826924) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465223) (lf 136354475212896) (lf 5436465223) (lf 5436465223)) (node (lf 16040935654) (lf 1071938082557460500) (lf 16040935654) (lf 16040935654))) (node (node (lf 1237015) (lf 8412417942723020161048) (lf 1237015) (lf 1237015)) (node (lf 4094074901) (lf 117659824472116) (lf 4094074901) (lf 4094074901)) (node (lf 122610110881991) (lf 1130491477466808342) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 8781650071668893925418) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 8634040080386325397528) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432179320012849198) (lf 123157516910646) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101305051) (lf 1130517867088445482) (lf 15101305051) (lf 15101305051)) (lf 3440925))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 9150638988642703196188) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760544960648) (lf 9150611997831264501844) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 8634103141776224976940) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097868) (lf 1130485978969063432) (lf 15034097868) (lf 15034097868)) (node (lf 2056439) (lf 7674728322658879438870) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768341) (lf 9150359763266782461976) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 8634112153373526245428) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1130494776270176282) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 1071964470836527172) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88521223348365) (lf 126454038577176) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644342851) (lf 116560715481146) (lf 6644342851) (lf 6644342851)) (node (lf 6376087631) (lf 138001460822078) (lf 6376087631) (lf 6376087631)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 7896026213243641315372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 9150593984532266614870) (lf 129207314768067) (lf 129207314768067)) (node (lf 1621361843598311524) (lf 7453250294686092181516) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1220629) (lf 963869282075574283) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 8486322028001467220020) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1103463281961631756) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 7969876233336327274528) (lf 2040053) (lf 2040053))) (node (node (lf 84628054144109948558278664) (lf 7896026202248525037592) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 171531867439156) (lf 7822338321638029361206) (lf 171531867439156) (lf 171531867439156)) (node (lf 119311441764505) (lf 1130507970812559392) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326211) (lf 8781650096957661364312) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 6715425576528734748700) (lf 1564823) (lf 1564823)) (node (lf 55530505150531) (lf 125356808634426) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025113761) (lf 1071978764957499486) (lf 123710025113761) (lf 123710025113761)) (lf 3391797))) (node (node (node (lf 1253513) (lf 3457387) (lf 1253513) (lf 1253513)) (node (lf 32438747504683) (lf 7822338316140471222316) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 125358956118106) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444022773874507946) (lf 7969714097152671875092) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 86321931657349) (lf 15301640199) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959840787) (lf 8633995059783214399540) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406084) (lf 1130488178797658132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 8191210143922015158310) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404224881745549475850) (lf 8412634115505134338072) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015911211163) (lf 8043744286519220420662) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187843240088) (lf 1130534359360454692) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3260687)) (node (node (lf 10805813401) (lf 8633895967397272535068) (lf 10805813401) (lf 10805813401)) (node (lf 15369674949) (lf 8634058123372137234508) (lf 15369674949) (lf 15369674949)) (node (lf 15504023779) (lf 675614717875765256) (lf 15504023779) (lf 15504023779)) (lf 3211583)))) (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 117658213859356) (lf 15235113123) (lf 15235113123)) (node (lf 14564253893) (lf 8265123246295321624660) (lf 14564253893) (lf 14564253893)) (node (lf 130307497681061) (lf 8781650052977196253192) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 385035) (lf 3219847) (lf 385035) (lf 385035)) (node (lf 33538393350187) (lf 8265123224305089069100) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 9150639028225121796196) (lf 6375989323) (lf 6375989323)) (node (lf 974965) (lf 7969714098252183502870) (lf 974965) (lf 974965))) (node (node (lf 10256777044238889312262) (lf 6641602569237720039448) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 99517816152213) (lf 8486484157588052852788) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1130500273559961622) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056429) (lf 8781623053369664536624) (lf 2056429) (lf 2056429))) (node (node (lf 33537051025421) (lf 8412697165899917639704) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819243169) (lf 125356540198966) (lf 12819243169) (lf 12819243169)) (node (lf 15101305045) (lf 1130507971886301232) (lf 15101305045) (lf 15101305045)) (lf 3211553))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 7527082324569524437036) (lf 12148056197) (lf 12148056197)) (node (lf 50033081294923) (lf 9150639019429028773972) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143526567) (lf 666609717644263436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3422724115) (lf 954846689523597323) (lf 3422724115) (lf 3422724115)) (node (lf 792728653582860428) (lf 126455380754476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 1130494775062216712) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 8781623039076013375510) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 7822230218754297856024) (lf 2214797335) (lf 2214797335)) (node (lf 135801968320663) (lf 9150639001836842729524) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 1130511268944838682) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105593) (lf 972886378143219782) (lf 2105593) (lf 2105593))) (node (node (lf 720662262378037388) (lf 136349643374616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 8486466146488078221370) (lf 13356277955) (lf 13356277955)) (node (lf 15101321431) (lf 1130514570432561222) (lf 15101321431) (lf 15101321431)) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 3539301) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126456052375714) (lf 8486322023603420708908) (lf 126456052375714) (lf 126456052375714)) (node (lf 1053962173263995074) (lf 8634112172065223917654) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076604459) (lf 7969903243938975268876) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 29139004497941) (lf 12214255623) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369121227842879504) (lf 7822257255745224917044) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 46734814781461) (lf 1130491476795719692) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 972865487422292000) (lf 2023543) (lf 2023543))) (node (node (lf 119307817394325) (lf 8486322012608304431128) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638710399003) (lf 8486421108292781178934) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885015) (lf 1130517866417356832) (lf 16711885015) (lf 16711885015)) (lf 3227913)) (node (node (lf 1318945) (lf 8043591149838238384156) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 9150620990736868098106) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746397716005191840) (lf 7231754255613330292744) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178809))) (node (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 112161729380396) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 9150621008329054142554) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 7453250299084138692628) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235077) (lf 15435874315) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170915) (lf 8043735278220454035508) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 1130496974890811412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1117028512710705334) (lf 8781559997477323096102) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12550643867) (lf 7896161310237346398232) (lf 12550643867) (lf 12550643867)) (node (lf 1126002723126591642) (lf 8634040096878999814198) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224275530) (lf 1130511269750145062) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195157)) (node (node (lf 2617548835) (lf 7822257242551085383708) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 8486511192379956658252) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 8191075019440519381000) (lf 15772475619) (lf 15772475619)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 8412724189696705167388) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564253833) (lf 119860995244116) (lf 14564253833) (lf 14564253833)) (node (lf 1099004218327990436) (lf 5903624713299868942348) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2214731789) (lf 3441021) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 136355146301546) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7969741119849947774998) (lf 811059) (lf 811059))) (node (node (lf 12282175639) (lf 7822194189957278826520) (lf 12282175639) (lf 12282175639)) (node (lf 134152566636692) (lf 8412724202890844700724) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804653068487) (lf 1130514567211335702) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105565) (lf 972881980096708670) (lf 2105565) (lf 2105565))) (node (node (lf 10478020867438799962132) (lf 8412724187497681911832) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12752126112) (lf 9150620988537844842550) (lf 12752126112) (lf 12752126112)) (node (lf 14832803997) (lf 138000521297968) (lf 14832803997) (lf 14832803997)) (lf 3522851))) (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 8264952087519248678956) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 8486484176279750525014) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108016365720846534) (lf 7674521151578461880332) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10403094675) (lf 1026904284635267079) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 136350985551916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586579) (lf 1130512367248523272) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 7453250302382673575962) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 8412526029114077249560) (lf 5972893719) (lf 5972893719)) (node (lf 1107986125593821334) (lf 7896044233139708969014) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287332377) (lf 1103503964831989786) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 8191327257303536304202) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489035404) (lf 7822194192156302082076) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 8486484160886587736122) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 1130534361642156102) (lf 53332690018385) (lf 53332690018385)) (lf 3178801))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 7822257251347178405932) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921869) (lf 9150639020528540401750) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630361895557480490) (lf 972854492306014220) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46732801187861) (lf 14227767303) (lf 46732801187861) (lf 46732801187861)) (node (lf 167129056116752) (lf 8412553066105004310580) (lf 167129056116752) (lf 167129056116752)) (node (lf 12544308434414017740820) (lf 1130507969470382092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147447) (lf 7453250307880231714852) (lf 8121147447) (lf 8121147447))) (node (node (lf 972861642219094152) (lf 7822257240352062128152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576115739) (lf 7896161326730020814902) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930389) (lf 1130534359092019232) (lf 136904298930389) (lf 136904298930389)) (lf 3178765)) (node (node (lf 10625756950164750401552) (lf 98966515908636) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14295802051) (lf 7896161338824648720460) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 5534689829625983565832) (lf 6913040483) (lf 6913040483)) (lf 3309881))) (node (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 8265096202707324796972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 8486529217773582450784) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 792714905257377812) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 6346382606463792283672) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 8634031088580233429044) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1130512368053829652) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032793) (lf 999890383721447462) (lf 8121032793) (lf 8121032793))) (node (node (lf 120409073885339) (lf 8486457120597125791768) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074925) (lf 8412697182392592056374) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287405265141786) (lf 1130525563401519142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293463)) (node (node (lf 6644097059) (lf 102265050841116) (lf 6644097059) (lf 6644097059)) (node (lf 56630687883331) (lf 126457528238156) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442787) (lf 7453232278088559411208) (lf 15772442787) (lf 15772442787)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 9150611967044938924060) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564335753) (lf 123159530176596) (lf 14564335753) (lf 14564335753)) (node (lf 61029942616163) (lf 6493920523659648335884) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 3288473609) (lf 3359103) (lf 3288473609) (lf 3288473609)) (node (lf 11068316684945203691532) (lf 8634085127377715462188) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12396644407632502292496) (lf 138000521404464) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056437) (lf 7969849206241004863510) (lf 2056437) (lf 2056437))) (node (node (lf 118209782145171) (lf 8412490000317058220056) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309031) (lf 9150593965840568942644) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571222) (lf 137998776467478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986864223) (lf 1071961172301643838) (lf 7986864223) (lf 7986864223))) (node (node (lf 88521223397525) (lf 8486529178191163850776) (lf 88521223397525) (lf 88521223397525)) (node (lf 17181311136) (lf 8043699252721969889338) (lf 17181311136) (lf 17181311136)) (node (lf 53332690034775) (lf 1130514569895690302) (lf 53332690034775) (lf 53332690034775)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 9150395803058917769260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 8412724221582542372950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720617126) (lf 8191075021639542636556) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013723795) (lf 981879282806915079) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 7896026217641687826484) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1103503963624030216) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 999883786651680794) (lf 991349) (lf 991349))) (node (node (lf 2214797321) (lf 9150395792063801491480) (lf 2214797321) (lf 2214797321)) (node (lf 8120623157) (lf 8486340043499488362550) (lf 8120623157) (lf 8120623157)) (node (lf 12691900407449987498008) (lf 1130493677161185312) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3260675) (lf 8191327260602071187536) (lf 3260675) (lf 3260675))) (node (node (lf 1826977) (lf 8412490002516081475612) (lf 1826977) (lf 1826977)) (node (lf 15235375299) (lf 8486511182484352008250) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 1130525566220091472) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873))) (node (node (node (lf 1188959098322862084) (lf 3342697) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11141415048) (lf 8412553061706957799468) (lf 11141415048) (lf 11141415048)) (node (lf 1495237412451287052) (lf 8634085152666482901082) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224444023324234498250) (lf 1071933684510949388) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 117108257235091) (lf 14630469639) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 7822338320538517733428) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 1103503963892465676) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 999889284209819684) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437539397651) (lf 9150422813661565763608) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834534455804051482) (lf 8486457137089800208438) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762026649) (lf 1130507971080994852) (lf 136903762026649) (lf 136903762026649)) (lf 3293453)) (node (node (lf 15100813469) (lf 8043600157037493141532) (lf 15100813469) (lf 15100813469)) (node (lf 125908377182403) (lf 8265105227498765598796) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 6124994647185017716744) (lf 7181492323) (lf 7181492323)) (lf 3506491))) (node (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 9150539918246993887276) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898132620) (lf 126458870415456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 8191291198819703324692) (lf 7449927759) (lf 7449927759))) (node (node (lf 7822230220957885309074) (lf 7822122132363240767512) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187621) (lf 8265105214304626065460) (lf 3557187621) (lf 3557187621)) (node (lf 103367511405016791359471638) (lf 1130525562193559572) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058410315284696) (lf 8191327239711350259754) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 120409073868947) (lf 8043744270026546003992) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 9150566945342316298294) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 1130507971483648042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195163)) (node (node (lf 11208532131) (lf 8043735265026314502172) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 136353133035596) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731139264549) (lf 7453367386077380771848) (lf 57731139264549) (lf 57731139264549)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 8265105201110486532124) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 8634040113371674230868) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678058756990325784612) (lf 8191327221019652587528) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 918828892453707908) (lf 3473785) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128655344099490) (lf 8634040091381441675308) (lf 128655344099490) (lf 128655344099490)) (node (lf 6376005711) (lf 126459138850916) (lf 6376005711) (lf 6376005711)) (node (lf 1958122) (lf 6272586621870053474326) (lf 1958122) (lf 1958122))) (node (node (lf 47832447000599) (lf 8633778871607937433624) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557072917) (lf 9150548929844295155764) (lf 3557072917) (lf 3557072917)) (node (lf 135804653084887) (lf 1130493676490096662) (lf 135804653084887) (lf 135804653084887)) (node (lf 958525) (lf 1071950177185366058) (lf 958525) (lf 958525))) (node (node (lf 33537319477275) (lf 117657945423896) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325111) (lf 9150593966940080570422) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 1130525563669954602) (lf 14832853205) (lf 14832853205)) (lf 3490077))) (node (node (node (lf 106663500726404) (lf 3490135) (lf 106663500726404) (lf 106663500726404)) (node (lf 12148121765) (lf 136349911810076) (lf 12148121765) (lf 12148121765)) (node (lf 118761216065672) (lf 126458065109076) (lf 118761216065672) (lf 118761216065672)) (node (lf 61029808136231) (lf 7674512144379207122956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 130303739125925) (lf 125355869110316) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7674755344256643710998) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 6715425574329711493144) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 126455917625396) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1130496975293464602) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640521278) (lf 909835983359918150) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506840682645) (lf 9150620972045170425880) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033746499) (lf 9150539925943575281722) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756520526) (lf 1130534361105285182) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 8043600165833586163756) (lf 12282290339) (lf 12282290339)) (node (lf 119860459299010) (lf 8634103164865969160278) (lf 119860459299010) (lf 119860459299010)) (node (lf 197920146923622) (lf 765688909446594572) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 29139004465171) (lf 12080021511) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 8633895980591412068404) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1130484879725854732) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 8191237162221244547104) (lf 2007269) (lf 2007269))) (node (node (lf 88520954929301) (lf 8043600154838469885976) (lf 88520954929301) (lf 88520954929301)) (node (lf 171531867439128) (lf 7896125297933001785398) (lf 171531867439128) (lf 171531867439128)) (node (lf 15101272279) (lf 1130511269347491872) (lf 15101272279) (lf 15101272279)) (node (lf 3514795) (lf 1071975465952804952) (lf 3514795) (lf 3514795))) (node (node (lf 1826967) (lf 6862999529118679597084) (lf 1826967) (lf 1826967)) (node (lf 55531042086981) (lf 9150611983537613340730) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961617) (lf 1130534363252768862) (lf 123709890961617) (lf 123709890961617)) (lf 3424565))) (node (node (node (lf 106507) (lf 3506539) (lf 106507) (lf 106507)) (node (lf 58827026571307) (lf 7896125292435443646508) (lf 58827026571307) (lf 58827026571307)) (node (lf 121509793849541) (lf 9150612001129799385178) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726117) (lf 8191075026037589147668) (lf 15906726117) (lf 15906726117))) (node (node (lf 99516339658901) (lf 15301640203) (lf 99516339658901) (lf 99516339658901)) (node (lf 92484965266054652776169490) (lf 112162266251316) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002018649834406036) (lf 1130491477332590612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 7453376409769309945894) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404368996933625331722) (lf 8486421091800106762264) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1126004372998078634) (lf 8265105215404137693238) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1794139) (lf 1130496976098770982) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 15100813469) (lf 100066027552796) (lf 15100813469) (lf 15100813469)) (node (lf 14295801989) (lf 119860458373196) (lf 14295801989) (lf 14295801989)) (node (lf 15772459235) (lf 6272586614173472079880) (lf 15772459235) (lf 15772459235)) (lf 3244351)))) (node (node (node (node (lf 286731) (lf 3211601) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 9150548916650155622428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277897) (lf 8412697198885266473044) (lf 13356277897) (lf 13356277897)) (node (lf 130307497435301) (lf 1071931485487693832) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647215) (lf 3375485) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 8412697176895033917484) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 136354743648356) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 8191075027137100775446) (lf 974947) (lf 974947))) (node (node (lf 10256777044238822162438) (lf 6715389545532692463640) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566751396) (lf 8634058110177997701172) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804250415255) (lf 1130507970141470742) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056413) (lf 999895881279586352) (lf 2056413) (lf 2056413))) (node (node (lf 18143888187405) (lf 8634058094784834912280) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248542897) (lf 9150611981338590085174) (lf 17248542897) (lf 17248542897)) (node (lf 15101305037) (lf 1130512369932877872) (lf 15101305037) (lf 15101305037)) (lf 3244321))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 7822230229749414133804) (lf 15369412773) (lf 15369412773)) (node (lf 50032947060803) (lf 136353669906516) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941383) (lf 8781316788803793485836) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812127763) (lf 963853888912556043) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693907620) (lf 9150620983040286703660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 1130496974085505032) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 999881587628425238) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233367) (lf 7896017195049270280216) (lf 48930482233367) (lf 48930482233367)) (node (lf 855784546461073558) (lf 136351522422836) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348761) (lf 1130512368456482842) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105569) (lf 999907975907491910) (lf 2105569) (lf 2105569))) (node (node (lf 990879889489084564) (lf 6641602571436743295004) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 117660227125306) (lf 13624713411) (lf 13624713411)) (node (lf 14967070935) (lf 1130517868967493702) (lf 14967070935) (lf 14967070935)) (lf 3309867))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 8633895976193365557292) (lf 11879637157) (lf 11879637157)) (node (lf 128657491845314) (lf 126458199326806) (lf 128657491845314) (lf 128657491845314)) (node (lf 1630363545429098570) (lf 909804097522712588) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46731190542357) (lf 12214255627) (lf 46731190542357) (lf 46731190542357)) (node (lf 167129056133164) (lf 7896044232040197341236) (lf 167129056133164) (lf 167129056133164)) (node (lf 48933972254741) (lf 1130493675819008012) (lf 48933972254741) (lf 48933972254741)) (node (lf 991351) (lf 999887085186564128) (lf 991351) (lf 991351))) (node (node (lf 720660063086346376) (lf 8633895965198249279512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064487979) (lf 8633995060882726027318) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384921) (lf 1130522264463933472) (lf 14564384921) (lf 14564384921)) (lf 3260681)) (node (node (lf 53328528777241) (lf 8264952078723155656732) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940561512599404548) (lf 128655343566906) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9445746397716005126304) (lf 7453115184498247565320) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211577))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 9150503889449974857772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 128657491050586) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 7969759133148945661972) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 15704342539) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1130500273425743892) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 8191327237512327004198) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 8043735262827291246616) (lf 14698127515) (lf 14698127515)) (node (lf 4094124085) (lf 117659958689846) (lf 4094124085) (lf 4094124085)) (node (lf 1558297154224275482) (lf 1130512369261789222) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162391)) (node (node (lf 2885984291) (lf 8264979100320919928860) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 123158993305676) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 720650714149552136) (lf 15504007363) (lf 15504007363)) (lf 3547567)))) (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 8634085118581622439964) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335813) (lf 9150566961834990714964) (lf 14564335813) (lf 14564335813)) (node (lf 9003074083391570215076) (lf 6051198665889813790732) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473613) (lf 3473789) (lf 3288473613) (lf 3288473613)) (node (lf 33538124849165) (lf 9150566939844758159404) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 137998776573974) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 8191102048734865047574) (lf 679987) (lf 679987))) (node (node (lf 14429659287) (lf 7895981166252251250712) (lf 14429659287) (lf 14429659287)) (node (lf 1499191) (lf 8486511179185817124916) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1130517865746268182) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007261) (lf 8781623061066245931070) (lf 2007261) (lf 2007261))) (node (node (lf 10478020867438799962124) (lf 8486511163792654336024) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17181425840) (lf 128655075131446) (lf 17181425840) (lf 17181425840)) (node (lf 14832738461) (lf 1130534360165761072) (lf 14832738461) (lf 14832738461)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 8412526040109193527340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 8634058128869695373398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 6272586616372495335436) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12013707411) (lf 1026904284635267083) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 6863008549512073887796) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 1130514566271811592) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 882790196339834906) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 8486313005409049673752) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974220062870) (lf 8043618185729653817398) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426865689) (lf 1130525562596212762) (lf 66526426865689) (lf 66526426865689)) (node (lf 3219847) (lf 8781623067663315697738) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 7895981168451274506268) (lf 1319067) (lf 1319067)) (node (lf 14161600707) (lf 8634058113476532584506) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 1130525565817438282) (lf 53332690018337) (lf 53332690018337)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 7896044227642150830124) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 136353804124246) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245323) (lf 8781623033578455236620) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 83417800140907063963435012) (lf 14227767307) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450157) (lf 8486340042399976734772) (lf 1450157) (lf 1450157)) (node (lf 12544308436063486509076) (lf 1130511268005314572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974951) (lf 765702103586127908) (lf 974951) (lf 974951))) (node (node (lf 972865490711134344) (lf 8412553050711841521688) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576050203) (lf 8043735279319965663286) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 1130494776941264932) (lf 123709622493337) (lf 123709622493337)) (lf 3195149)) (node (node (lf 1297089471455625232) (lf 9150395794262824747036) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15369543875) (lf 8634031101774372962380) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 5903624711100845686792) (lf 7181475939) (lf 7181475939)) (lf 3359035))) (node (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 8412670155297269645356) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 8634103170363527299168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960551) (lf 7674755343157132083220) (lf 7449960551) (lf 7449960551))) (node (node (lf 117110136283269) (lf 6641530511643681980440) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 116560312827956) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1130514567077117972) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 8781650069469870669862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 8634031073187070640152) (lf 12550627475) (lf 12550627475)) (node (lf 4094074909) (lf 8486484158687564480566) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 137999850209318) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)) (node (node (lf 3422904355) (lf 9150422815860589019164) (lf 3422904355) (lf 3422904355)) (node (lf 12027664488512300269574) (lf 9150621000632472748108) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8634112179769926238370) (lf 8191102041038283653128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 126454307012636) (lf 11611185315) (lf 11611185315)) (node (lf 118761216065732) (lf 9150593983432754987092) (lf 118761216065732) (lf 118761216065732)) (node (lf 57731273482311) (lf 7010429357724455305228) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (node (lf 11068316686594672459788) (lf 123156845821996) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1513254010252525584) (lf 138001460928574) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007267) (lf 8191210135125922136086) (lf 2007267) (lf 2007267))) (node (node (lf 14429905047) (lf 8486276976612030644248) (lf 14429905047) (lf 14429905047)) (node (lf 4228309015) (lf 8634103146174271488052) (lf 4228309015) (lf 4228309015)) (node (lf 9076770979996205891734) (lf 1130534358420930582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986864191) (lf 8191291225207982391364) (lf 7986864191) (lf 7986864191))) (node (node (lf 88521223397517) (lf 125354526933016) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 8486421110491804434490) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 1130517868430622782) (lf 6510338139) (lf 6510338139)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 6863008545114027376684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 8486511197877514797142) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870067985174806694) (lf 7969732107153134878732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161207443) (lf 11543085067) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 8043600170231632674868) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 1130525561388253192) (lf 14698602707) (lf 14698602707)) (node (lf 958565) (lf 8781650062872800903194) (lf 958565) (lf 958565))) (node (node (lf 48930482233353) (lf 6863008534118911098904) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120623129) (lf 8633913996089433210934) (lf 8120623129) (lf 8120623129)) (node (lf 123709622509781) (lf 1130494776672829472) (lf 123709622509781) (lf 123709622509781)) (node (lf 3285391) (lf 999913473465630800) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 8633850931400998748188) (lf 1269911) (lf 1269911)) (node (lf 8338874188302428700867) (lf 123157785346106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315872) (lf 1130534362313244752) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326257))) (node (node (node (lf 1188963496369373188) (lf 3359083) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11812520072) (lf 8633913990591875072044) (lf 11812520072) (lf 11812520072)) (node (lf 1495239061920055308) (lf 123159932829786) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224444023324234498218) (lf 5903633724897170210836) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 99516339626131) (lf 14630469643) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 7896125296833490157620) (lf 3557187603) (lf 3557187603)) (node (lf 121510599237781) (lf 1130525561656688652) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 8781650068370359042084) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 7822338305145354944536) (lf 50029725442067) (lf 50029725442067)) (node (lf 11584834534455803985946) (lf 8634031089679745056822) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711950553) (lf 1130512369127571492) (lf 16711950553) (lf 16711950553)) (lf 3162383)) (node (node (lf 1319065) (lf 8264961085922410414108) (lf 1319065) (lf 1319065)) (node (lf 14295867589) (lf 8486466156383682871372) (lf 14295867589) (lf 14295867589)) (node (lf 6913024035) (lf 6272568599774962565128) (lf 6913024035) (lf 6913024035)) (lf 3522875))) (node (node (node (lf 94568470126724) (lf 3375481) (lf 94568470126724) (lf 94568470126724)) (node (lf 102266125508770) (lf 8043744281021662281772) (lf 102266125508770) (lf 102266125508770)) (node (lf 8707854107422429315212) (lf 9150621011627589025888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 8191327227616722354196) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230218758660702340) (lf 7895909108658213191704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187605) (lf 8412679166894570913844) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215052822) (lf 134700107366420) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754200461528) (lf 972870984980430890) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 981886983818403986) (lf 8265105198911463276568) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228341815) (lf 8412724203990356328502) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 1130511270018580522) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244315)) (node (node (lf 11476967587) (lf 8412670146501176623132) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 8043744303011894837332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 55531981545509) (lf 7674728314962298044424) (lf 55531981545509) (lf 55531981545509)) (lf 3293511))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 8486466129995403804700) (lf 15235080355) (lf 15235080355)) (node (lf 126458200121538) (lf 117661971955796) (lf 126458200121538) (lf 126458200121538)) (node (lf 13134604253569890156580) (lf 972852293282758664) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 9150621013826612281444) (lf 7449747535) (lf 7449747535)) (node (lf 1958118) (lf 6125039690877872898070) (lf 1958118) (lf 1958118))) (node (node (lf 10256632912558071889926) (lf 85772107743256) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33538661720085) (lf 8265123228703135580212) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 1130494776001740822) (lf 122610110881943) (lf 122610110881943)) (node (lf 25502318652) (lf 8191327243009885143088) (lf 25502318652) (lf 25502318652))) (node (node (lf 15944730714125) (lf 9150548914451132366872) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 8486529194683838267446) (lf 1564859) (lf 1564859)) (node (lf 14832853197) (lf 138000118644778) (lf 14832853197) (lf 14832853197)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 6715425585324827770924) (lf 11611185285) (lf 11611185285)) (node (lf 118761216049288) (lf 9150621005030519259220) (lf 118761216049288) (lf 118761216049288)) (node (lf 108203214782563847118798886) (lf 7969660049559096819724) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1543675923) (lf 702645106632753163) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 9150611975841031946284) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1130491476527284232) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 8191327228716233981974) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 6862999526919656341528) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 9150620987438333214772) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 1130500273828397082) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014103650366) (lf 8781560015069509140550) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506840682637) (lf 128653061865496) (lf 121506840682637) (lf 121506840682637)) (node (lf 5570650179) (lf 8043744288718243676218) (lf 5570650179) (lf 5570650179)) (node (lf 123710025195735) (lf 1130525565414785092) (lf 123710025195735) (lf 123710025195735)) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 8264961094718503436332) (lf 15503515811) (lf 15503515811)) (node (lf 128656552321218) (lf 125358687682646) (lf 128656552321218) (lf 128656552321218)) (node (lf 1925227) (lf 792710507210866700) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509587) (lf 12080021515) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449600047) (lf 100067638165556) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1130485979237498892) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 882793494874718240) (lf 2007253) (lf 2007253))) (node (node (lf 84122774184073) (lf 8264961083723387158552) (lf 84122774184073) (lf 84122774184073)) (node (lf 171531867422744) (lf 8043699250522946633782) (lf 171531867422744) (lf 171531867422744)) (node (lf 136904298930391) (lf 1130512368859136032) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178761) (lf 1071978764487688286) (lf 3178761) (lf 3178761))) (node (node (lf 1827007) (lf 7822230220953321111580) (lf 1827007) (lf 1827007)) (node (lf 46734412128261) (lf 8634112156672061128762) (lf 46734412128261) (lf 46734412128261)) (node (lf 123709622460577) (lf 138004682096744) (lf 123709622460577) (lf 123709622460577)) (lf 3473717))) (node (node (node (lf 221195) (lf 3539307) (lf 221195) (lf 221195)) (node (lf 58826892337187) (lf 8043699245025388494892) (lf 58826892337187) (lf 58826892337187)) (node (lf 130305886871749) (lf 8634112174264247173210) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 738671709728833556) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525703317) (lf 1117018059967332359) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 9150503893848021368884) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 1130493676355878932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 8191246172719034187814) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404369013426366930954) (lf 112160387203096) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1126004372998078618) (lf 8412679167994082541622) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909840411) (lf 1130500274633703462) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 15100813465) (lf 9150404801462079504412) (lf 15100813465) (lf 15100813465)) (node (lf 15369543813) (lf 9150566957436944203852) (lf 15369543813) (lf 15369543813)) (node (lf 15369789635) (lf 8191047997842755108872) (lf 15369789635) (lf 15369789635)) (lf 3277119)))) (node (node (node (node (lf 548875) (lf 3244369) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 8486484144393913319452) (lf 1351717) (lf 1351717)) (node (lf 14564335815) (lf 8486484175180238897236) (lf 14564335815) (lf 14564335815)) (node (lf 1099008066820260036) (lf 5534689831825006821388) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9961593105863934033926) (lf 3391869) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 33538124898341) (lf 8486484153190006341676) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 128658296356966) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 720658410730946582) (lf 974931) (lf 974931))) (node (node (lf 100615582834835) (lf 6862963498122637312024) (lf 100615582834835) (lf 100615582834835)) (node (lf 134152566751380) (lf 119858847760436) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976631495) (lf 1130511268676403222) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105589) (lf 8781650074967428808752) (lf 2105589) (lf 2105589))) (node (node (lf 33537319477269) (lf 119856968712216) (lf 33537319477269) (lf 33537319477269)) (node (lf 17248542881) (lf 8634112154473037873206) (lf 17248542881) (lf 17248542881)) (node (lf 15101304989) (lf 1130514568956166192) (lf 15101304989) (lf 15101304989)) (lf 3277089))) (node (node (node (lf 4630585349) (lf 3473755) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 7896017206044386557996) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 8265123247394833252438) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941351) (lf 7231799293808627335180) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5570224147) (lf 981868287690473483) (lf 5570224147) (lf 5570224147)) (node (lf 1062946280693907596) (lf 128654404042796) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839151171) (lf 1130500272620437512) (lf 5839151171) (lf 5839151171)) (node (lf 2056371) (lf 8781650060673777647638) (lf 2056371) (lf 2056371))) (node (node (lf 1677910025) (lf 8043591147639215128600) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220161190) (lf 7527109351664846848054) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882073) (lf 1130514567479771162) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 8781650087062056714310) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084556) (lf 6715389547731715719196) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 9150548933142830039098) (lf 14161584323) (lf 14161584323)) (node (lf 123160269373654) (lf 1130525565549002822) (lf 123160269373654) (lf 123160269373654)) (lf 3457325))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 100067101294636) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 9150621006130030886998) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 936825695286984716) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801155093) (lf 12482723851) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369121227842879504) (lf 8043618184630142189620) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544308436063486623812) (lf 1130494775330652172) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 1071944679627227168) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33539064422427) (lf 112162400469046) (lf 33539064422427) (lf 33539064422427)) (node (lf 136903762043033) (lf 1103503965234642976) (lf 136903762043033) (lf 136903762043033)) (lf 3293449)) (node (node (lf 53328528777233) (lf 8412526031313100505116) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953940565911115702276) (lf 9150639005135377612858) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9445746396616225063072) (lf 7674476113383164837896) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227961))) (node (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 7896161321232462676012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 9150639022727563657306) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 765693307493105684) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626117) (lf 16643981319) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 8412670159695316156468) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 1130507970007253012) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147497) (lf 972868785957175334) (lf 8121147497) (lf 8121147497))) (node (node (lf 102814874558611) (lf 8265096191712208519192) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124077) (lf 9150548930943806783542) (lf 4094124077) (lf 4094124077)) (node (lf 1558297154224209946) (lf 1130514568285077542) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227927)) (node (node (lf 2886000675) (lf 8412553052910864777244) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 9150593979034708475980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 6272640657369000624136) (lf 15504007331) (lf 15504007331)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599370608674) (lf 123155772080156) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14027366537) (lf 8412724220483030745172) (lf 14027366537) (lf 14027366537)) (node (lf 1099008066820014244) (lf 6124985642184786214924) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 5435957261) (lf 3506557) (lf 5435957261) (lf 5435957261)) (node (lf 11068316686594672508964) (lf 8412724198492798189612) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 53331750412365) (lf 137999045009434) (lf 53331750412365) (lf 53331750412365)) (node (lf 13651122103079349665842) (lf 747680008495218710) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 118209782161559) (lf 8043555118842196099096) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309043) (lf 8634085131775761973300) (lf 4228309043) (lf 4228309043)) (node (lf 9076798002144061571270) (lf 1130522263792844822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1941725) (lf 999903577860980798) (lf 1941725) (lf 1941725))) (node (node (lf 10478020865789331144716) (lf 123155503644696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17181425824) (lf 9150639002936354357302) (lf 17181425824) (lf 17181425824)) (node (lf 8265136760400524181660) (lf 1130511271360757822) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 8486313016404165951532) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 119861129461846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071983720075411622) (lf 7453178237092054122508) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161191059) (lf 10200743947) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 7527091336166825705524) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1130517864806744072) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 972862188887408666) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677893641) (lf 8633886957998994522136) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 8264979114614571089974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 137999044902938) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 999910174930747466) (lf 3227907) (lf 3227907))) (node (node (lf 1319063) (lf 8043555121041219354652) (lf 1319063) (lf 1319063)) (node (lf 15235342531) (lf 119859250413626) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 138002266128458) (lf 53332689952801) (lf 53332689952801)) (lf 3244337))) (node (node (node (lf 9739988966106397196292) (lf 3228009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11812520100) (lf 8043618180232095678508) (lf 11812520100) (lf 11812520100)) (node (lf 44535388872717) (lf 8412724223781565628506) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 999876090070286348) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 86321931657363) (lf 1008923970718318603) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1130512367516958732) (lf 119311307530437) (lf 119311307530437)) (node (lf 974935) (lf 792723701350400036) (lf 974935) (lf 974935))) (node (node (lf 972865490711117960) (lf 8633913979596758794264) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 32439015923739) (lf 8265096208204882935862) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 1130496975964553252) (lf 16711885013) (lf 16711885013)) (lf 3244301)) (node (node (lf 10805813401) (lf 6863008536317934354460) (lf 10805813401) (lf 10805813401)) (node (lf 117111747289283) (lf 116561923440716) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 7969660047360073564168) (lf 6778806339) (lf 6778806339)) (lf 3391803))) (node (node (node (lf 112710479093893) (lf 3424627) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204227498147) (lf 8634031084182186917932) (lf 129204227498147) (lf 129204227498147)) (node (lf 8117504253868195217548) (lf 125359358771296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960527) (lf 8191264177221939052564) (lf 7449960527) (lf 7449960527))) (node (node (lf 6641530511650192507012) (lf 6715317487938654404632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 9150539922645040398388) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1103500665894404116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284696) (lf 1071947978162110502) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698111123) (lf 116558433779736) (lf 14698111123) (lf 14698111123)) (node (lf 4094009373) (lf 8634058111277509328950) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 1130534359494672422) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 6644129827) (lf 112160655638556) (lf 6644129827) (lf 6644129827)) (node (lf 12027736546106338197510) (lf 128656551526476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 747672311913824264) (lf 1876069) (lf 1876069)) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 9150620974244193681436) (lf 12148056227) (lf 12148056227)) (node (lf 972891882010476680) (lf 8634103163766457532500) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61029942616135) (lf 7231790286609372577804) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288604689) (lf 3408255) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513262256791076880) (lf 138003608412254) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007251) (lf 8781505945485701529622) (lf 2007251) (lf 2007251))) (node (node (lf 963870386017198226) (lf 8633850929201975492632) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3691307031) (lf 125356405981236) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061472918) (lf 1130491477735243802) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7449862207) (lf 8191327254005001420868) (lf 7449862207) (lf 7449862207))) (node (node (lf 86322065875085) (lf 9150611964845915668504) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 8633995063081749282874) (lf 4765294659) (lf 4765294659)) (node (lf 6510338135) (lf 1130522266477199422) (lf 6510338135) (lf 6510338135)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 7527091331768779194412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206375243971) (lf 8634085150467459645526) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755045) (lf 738667311682322444) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 819754091852234763) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 8264961099116549947444) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 137997836943368) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 1071941381092343834) (lf 958549) (lf 958549))) (node (node (lf 5972959257) (lf 7527091320773662916632) (lf 5972959257) (lf 5972959257)) (node (lf 8120606745) (lf 102266795671606) (lf 8120606745) (lf 8120606745)) (node (lf 14564384981) (lf 1130496975696117792) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 1071971067906293840) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 94568469331996) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 1130525566756962392) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277107))) (node (node (node (lf 1188963496839159814) (lf 3391851) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11812503688) (lf 102266124582956) (lf 11812503688) (lf 11812503688)) (node (lf 114912724082885) (lf 9150593986731289870426) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 7969669061156398088212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670547) (lf 15033171979) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 8265060178308352278580) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 1130534357749841932) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 1071946878650482724) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 7896125281440327368728) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584825526706189451290) (lf 116560447045686) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101272217) (lf 1130514568150859812) (lf 15101272217) (lf 15101272217)) (lf 3211535)) (node (node (lf 15100813465) (lf 8412535038512355262492) (lf 15100813465) (lf 15100813465)) (node (lf 15369609413) (lf 117661435084876) (lf 15369609413) (lf 15369609413)) (node (lf 7181459523) (lf 7969669054559328321544) (lf 7181459523) (lf 7181459523)) (lf 3277117))) (node (node (node (lf 112160656171140) (lf 3408249) (lf 112160656171140) (lf 112160656171140)) (node (lf 128654404575394) (lf 8265105209906579554348) (lf 128654404575394) (lf 128654404575394)) (node (lf 8707854109071898083468) (lf 128657893703776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 972858890352525332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7822230220957683957892) (lf 8043483061248158040088) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661834789) (lf 8486466143189543338036) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 1130534358286712852) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 8781623050071129653290) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 8412679151501408124952) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 8486511180285328752694) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 1130512369530224682) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277083)) (node (node (lf 12013838499) (lf 8486457122796149047324) (lf 12013838499) (lf 12013838499)) (node (lf 14430036163) (lf 8265105231896812109908) (lf 14430036163) (lf 14430036163)) (node (lf 57731139018789) (lf 882780300735184904) (lf 57731139018789) (lf 57731139018789)) (lf 3342663))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 8634040082585348653084) (lf 12013887651) (lf 12013887651)) (node (lf 14027382981) (lf 9150548947436481200212) (lf 14027382981) (lf 14027382981)) (node (lf 13134604255219358924836) (lf 999873891047030792) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 9150548925446248644652) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 128658162139236) (lf 5302214727) (lf 5302214727)) (node (lf 16040935654) (lf 7305631311597431685142) (lf 16040935654) (lf 16040935654))) (node (node (lf 10256777027746147745798) (lf 9150287705672744402968) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025196665124454420) (lf 8412697181293080428596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 1130496975025029142) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105595) (lf 972874283515314224) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025429) (lf 8265123213309972791320) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564855) (lf 8634103147273783115830) (lf 1564855) (lf 1564855)) (node (lf 14832853149) (lf 1130534359763107882) (lf 14832853149) (lf 14832853149)) (lf 3178785))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 6862999537914772619308) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 128657088397396) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 954846689523597319) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 8634112148975479734316) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1130493675550572552) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 972859989864153110) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 7527082313574408159256) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 128654940913716) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 1130507970409906202) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018081) (lf 8191327255104513048646) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572181645) (lf 9150638986443679940632) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644392003) (lf 8412679170193105797178) (lf 6644392003) (lf 6644392003)) (node (lf 15101321435) (lf 1130534361507938372) (lf 15101321435) (lf 15101321435)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 8412535047308448284716) (lf 15503646887) (lf 15503646887)) (node (lf 128657491853515) (lf 9150611998930776129622) (lf 128657491853515) (lf 128657491853515)) (node (lf 61030076801099) (lf 882782499758440460) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 46732801122323) (lf 1008906378532012043) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 9150404814656219037748) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 1130488178260787212) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007221) (lf 8191327234213792120864) (lf 2007221) (lf 2007221))) (node (node (lf 119307280507029) (lf 8412535036313332006936) (lf 119307280507029) (lf 119307280507029)) (node (lf 1531963) (lf 8265060179407863906358) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 1130514567882424352) (lf 123709622509721) (lf 123709622509721)) (lf 3211529)) (node (node (lf 999903581619568790) (lf 7896017197248293535772) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55531042021381) (lf 126456320278586) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005191888) (lf 5460866824533992112136) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522869))) (node (node (node (lf 352267) (lf 3162479) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 8633995055385167888428) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 126458467762266) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 7969741118750436147220) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190661) (lf 1117018059967332363) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550840499) (lf 7896161325630509187124) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 1130494775867523092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 909818391173873702) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404369013426299748362) (lf 9150503878454858579992) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1126004372998013082) (lf 8486466144289054965814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 50033349713947) (lf 1130507971215212582) (lf 50033349713947) (lf 50033349713947)) (lf 3178773)) (node (node (lf 1335331) (lf 7527109337371195686940) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 8412724216084984234060) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 7969714090555602108424) (lf 15369789603) (lf 15369789603)) (lf 3309887)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 119857237147676) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027382921) (lf 8634058127770183745620) (lf 14027382921) (lf 14027382921)) (node (lf 1099008066820260004) (lf 5682263784414951669772) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 8634058105779951190060) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 136354877866086) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 8191093041535610290198) (lf 811091) (lf 811091))) (node (node (lf 118207768879251) (lf 7527046284777389129752) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098977826827436180) (lf 9150566944242804670516) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 1130512368188047382) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105581) (lf 1071953475720249392) (lf 2105581) (lf 2105581))) (node (node (lf 33537319477261) (lf 9150566928849641881624) (lf 33537319477261) (lf 33537319477261)) (node (lf 17248428193) (lf 126456051843126) (lf 17248428193) (lf 17248428193)) (node (lf 14832804045) (lf 1130525564072607792) (lf 14832804045) (lf 14832804045)) (lf 3326241))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 8043591158634331406380) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 8412697199984778100822) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143297191) (lf 7453160222693544607756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 1008889885857349643) (lf 10134659219) (lf 10134659219)) (node (lf 1062944631225090188) (lf 9150638997438796218412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151123) (lf 1130507969201946632) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 720660609754202138) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346057) (lf 8264952076524132401176) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161174) (lf 7822257256844736544822) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769429) (lf 1130517866014703642) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 1071965570348154950) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 6862963500321660567580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 8265123232001670463546) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 138001997692998) (lf 1843297) (lf 1843297)) (lf 3522861))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 9150404810258172526636) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 128657222615126) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545428901930) (lf 8191327223218675843084) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46731190509573) (lf 13690830859) (lf 46731190509573) (lf 46731190509573)) (node (lf 167129056133136) (lf 8264979113515059462196) (lf 167129056133136) (lf 167129056133136)) (node (lf 12544308436063486623764) (lf 1130496974353940492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147479) (lf 8191102056431446442020) (lf 8121147479) (lf 8121147479))) (node (node (lf 972865490711134356) (lf 9150404799263056248856) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576115755) (lf 9150503894947532996662) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 1130525562998865952) (lf 15101272277) (lf 15101272277)) (lf 3326217)) (node (node (lf 1297054836503805968) (lf 8486313007608072929308) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13758931139) (lf 136351925076026) (lf 13758931139) (lf 13758931139)) (node (lf 1859683) (lf 7969624018563054534664) (lf 1859683) (lf 1859683)) (lf 3277113))) (node (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 8043735273822407524396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 136354072559706) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 7969786154746709934100) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 16643981323) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 8486457135990288580660) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1130511268542185492) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147481) (lf 8781623047872106397734) (lf 8121147481) (lf 8121147481))) (node (node (lf 120407060603027) (lf 8412670144302153367576) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124061) (lf 8265123229802647207990) (lf 4094124061) (lf 4094124061)) (node (lf 1558295504352788506) (lf 1130517866820010022) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277079)) (node (node (lf 3422871587) (lf 8633913981795782049820) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 125358016593996) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 7305658325498614562824) (lf 15772442819) (lf 15772442819)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 125354795368476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564237449) (lf 8486511196778003169364) (lf 14564237449) (lf 14564237449)) (node (lf 1892455) (lf 6272559594774731063308) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 3539325) (lf 2214731785) (lf 2214731785)) (node (lf 11068316686594672508940) (lf 8486511174787770613804) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 53331750395921) (lf 138000118751274) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 8781397859094644441110) (lf 2023669) (lf 2023669))) (node (node (lf 12282159251) (lf 8264916047727113371672) (lf 12282159251) (lf 12282159251)) (node (lf 3691405335) (lf 123157382692916) (lf 3691405335) (lf 3691405335)) (node (lf 8191327264458147414166) (lf 1130525562327777302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058959936815324) (lf 8781650082664010203198) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10478020867438799912972) (lf 9150593950447406153752) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 140750240481440) (lf 136351656640566) (lf 140750240481440) (lf 140750240481440)) (node (lf 1826911) (lf 1130512370872401982) (lf 1826911) (lf 1826911)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 98967589650476) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 9150566962934502342742) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108012517094375590) (lf 8191048000041778364428) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403111059) (lf 10469212171) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 7822239241346715402292) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1130522262853320712) (lf 14295916739) (lf 14295916739)) (node (lf 2007157) (lf 8781623041275036631066) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 98966247473176) (lf 5972893717) (lf 5972893717)) (node (lf 3691421721) (lf 8412553067204515938358) (lf 3691421721) (lf 3691421721)) (node (lf 12691792317210438565912) (lf 1130534358689366042) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3252619) (lf 1071967769371410506) (lf 3252619) (lf 3252619))) (node (node (lf 1564833) (lf 8264916049926136627228) (lf 1564833) (lf 1564833)) (node (lf 14161633475) (lf 9150566947541339553850) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 1130534361910591562) (lf 53332287299617) (lf 53332287299617)) (lf 3260721))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 8264979109117012951084) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104460) (lf 8486511200076538052698) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207851638955) (lf 8781650055176219508748) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 99516071190675) (lf 1008926169741606923) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 9150422829054728552500) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1130514566540247052) (lf 119311307530389) (lf 119311307530389)) (node (lf 974903) (lf 972867686445547556) (lf 974903) (lf 974903))) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (node (lf 11584834534455804051498) (lf 8412670160794827784246) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14564368537) (lf 1130500274499485732) (lf 14564368537) (lf 14564368537)) (lf 3260685)) (node (node (lf 1319069) (lf 7822239228152575868956) (lf 1319069) (lf 1319069)) (node (lf 125907840311491) (lf 9150539935839179931724) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 5903633718300100444168) (lf 6778806307) (lf 6778806307)) (lf 3473723))) (node (node (node (lf 112711552835717) (lf 3506547) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 116559775957036) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707800064226900869260) (lf 9150612004428334268512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960495) (lf 7969930269934786052116) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822122132367603810436) (lf 6862891440528599253016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 8043744285419708792884) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1130522263658627092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477940) (lf 792726999885283370) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698373275) (lf 9150539907251877609496) (lf 14698373275) (lf 14698373275)) (node (lf 11658617006051033448476) (lf 119858981978166) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 9224371956933029675210) (lf 1130500274902138922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162395)) (node (node (lf 87650737709102135901454371) (lf 9150503880653881835548) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12027736550504384708614) (lf 9150639015030982262860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731139264581) (lf 8781397851398063046664) (lf 57731139264581) (lf 57731139264581)) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 128653330300956) (lf 15369281699) (lf 15369281699)) (node (lf 114362498449544) (lf 125358553464916) (lf 114362498449544) (lf 114362498449544)) (node (lf 61029942616103) (lf 7305577262904345001996) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436088337) (lf 3441023) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 8486529189186280128556) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 1130480481410842632) (lf 15101206733) (lf 15101206733)) (node (lf 2007219) (lf 7453367393773962166294) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 9150611980239078457396) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1130493676758532122) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640652382) (lf 8781650085962545086532) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506572230805) (lf 8634112137980363456536) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730115) (lf 9150503897146556252218) (lf 5033730115) (lf 5033730115)) (node (lf 6376087639) (lf 1130525565012131902) (lf 6376087639) (lf 6376087639)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 7822239236948668891180) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314784459) (lf 123159664394326) (lf 129207314784459) (lf 129207314784459)) (node (lf 197919140266084) (lf 747674510937079820) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7748434236364146507923) (lf 963869282075574279) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 8412535051706494795828) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1130534357481406472) (lf 14430134419) (lf 14430134419)) (node (lf 958517) (lf 7674728328156437577760) (lf 958517) (lf 958517))) (node (node (lf 5972893705) (lf 7822239225953552613400) (lf 5972893705) (lf 5972893705)) (node (lf 171527438237720) (lf 9150422830154240180278) (lf 171527438237720) (lf 171527438237720)) (node (lf 136903762043093) (lf 1130500274231050272) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 999917871512141912) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 9150359765465805717532) (lf 1826971) (lf 1826971)) (node (lf 46734412128323) (lf 8634103149472806371386) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179297) (lf 1130534362850115672) (lf 123710025179297) (lf 123710025179297)) (lf 3375413))) (node (node (node (lf 1122437) (lf 3441003) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 8634103167064992415834) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224435015574619766954) (lf 7674566191972782178324) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 117110136283283) (lf 1117015860944044043) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405347) (lf 8412634130898297126964) (lf 3691405347) (lf 3691405347)) (node (lf 121510330671253) (lf 1130485979774369812) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 7969849215037097885734) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738707987) (lf 8043699234030272217112) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 9150539923744552026166) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 1130525563267301412) (lf 16711884953) (lf 16711884953)) (lf 3244303)) (node (node (lf 1843361) (lf 8486322014807327686684) (lf 1843361) (lf 1843361)) (node (lf 13758931077) (lf 9150548943038434689100) (lf 13758931077) (lf 13758931077)) (node (lf 7181459491) (lf 8191029983444245594120) (lf 7181459491) (lf 7181459491)) (lf 3162431))) (node (node (node (lf 112161729912964) (lf 3424633) (lf 112161729912964) (lf 112161729912964)) (node (lf 128655344107691) (lf 8412679162496524402732) (lf 128655344107691) (lf 128655344107691)) (node (lf 5436465227) (lf 9150639026026098540640) (lf 5436465227) (lf 5436465227)) (node (lf 16040935654) (lf 8781623037976501747732) (lf 16040935654) (lf 16040935654))) (node (node (lf 7822230220957885309060) (lf 8264843990133075312664) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074917) (lf 8634040095779488186420) (lf 4094074917) (lf 4094074917)) (node (lf 119311441748119) (lf 1130488178931875862) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056411) (lf 999892582744703018) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 8486466127796380549144) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228309039) (lf 8634085132875273601078) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 1130514568553513002) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293467)) (node (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 8412679184486756958292) (lf 15503777987) (lf 15503777987)) (node (lf 13134604255219359170628) (lf 8781541966586139164680) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p40068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e43ce509b8f16426643c8748a12f01940de8d20a12b049c0e750939ada3e5c6b55091809a0234822810aa11f0ae4167508d91361f4a845c4f31891422618e8b8c9b571bfc37e8f97088e33542308daa8f6709b43d387b30599421e2778c32a10b1bf45c94da99ada188c6d44daf8c46187c6d750838dfe1bf46908d2d0c463e5c69550819ad618746b94f678d2a1c147b38870a0ff41ec391507d8d723f7c83dc7051ece2262808c695202220fa83cc03f00f541de10d8254a087410c3ce507583c60e6282ec04f20b941ce0c0808d00e241c63ad88870ea141be020807ea0db00dc03d506b8916123c6d450698ebe0232833c08d07ea1d7c832c8790fed418e3d088330ff5418602780511ad5417e0f38282a0bb07b411d500f8dfe1bf4807505b874613cc1fd50598c460fd282bc6ff0dfa122c2478d8d1f2e362a82ac6490746159421c50538ce62aa2828cf971b59413e05581bd1a4541360559040a097015400181048ea701bc16487530f6722243d950498e021bf459e8a4d04ce2e4a820d0410119411e43c876ca08b1db4821c8790ebd41063b08f89020940fe2798c328e7f1cfc3dc503d8c92344281dc06500ce348a81cc1a11ff140de19f81050f9240d6443876aa06705f40bf807b007a339280ec04d203940c6026802b012e40b6093873b80aa023439d8744a04706dc812477d90d21df2397c1b70731098e38487010dfa098c3979023205a0aac817c201050540b61698262a05707ac033846f08c2369c6db8035073e0052814c61707f5408e131902305a6364a811cd7504c60a140de8d3700ca40a4811809d036e3542814cff7038a370a811c2b5009e3ff2397d02304c60a846c38067054a364c15981c51b863fdc0e08d1b009a06dc6a8809d011a1d6c39787b1050a0b22804d0090f3140067fe8ff72001409e4438798a04b1c1c1cc502384c60b4c38487010dfa0ab4158880383f60a0a131c1b704c51cde397880909351cce44387f288671204028808d0eb61d7c397873710121fdc24c859907e509a6444875c84c709a48018d8700ce35440e281c1037a370c68d8d371fee04a47fd80ab04c6024404b809f19ba32fc6dd803700fe1134230846f1b6e369c2b2839f02c610cc3be88691005098e055804d00ce1c0437f86fd0e660234130826302c22ecc3bb859b0e5e1e1c0e84733815601343995021839e023480fc73b0f0d4076055808d0e671d6c3ae875f0e5e1ccc39b87870ef21db40e881630b32041a80dc7370e92017280cc76f202f21a43cf5015820a0154809c76b2013221c3a248b991121da2134d0090dfe22e48018d870dfa1aac35081c5038206f40db8dc31a3634dc05582691b6e3e5c6d8851f09e629ea808c89b10e1403e2308446a01b1dc40f6823920171cfc3d050098e161c1c37f86fd0d561a840e281c1037a06dc6e18d371aa2167c2cd85651ff636dc7cb84470a3e26cc53e81ad08c2172a803c89d10bb223c42e50058f42023439f8762a0071c0437e827ea00306e46e14fff83da08e27fec2c914ab02343d8873b910e1d6a134cd371aa23fec7fb80650e161c0437f86fd0aca2a3c52a8269136a058c0d681ab0ef21df401e807f0e661cec226875d100610cc046839f013e369c2378dba9ff705f40bf818119fa33747fcc03d00f53fde37f86fd091a12247facdb11f2e36da7f9c6cb0e423d567aa86f29fdb1c2c35586991fd93fc624984729fdf08ac7ca4fed87c213827f5c89d0e413fa636283db0b1e138237cc6c50a7e1be2102c203040a1ad27f3c6c10aaa1bd23a1c74311093f960e585ba9fc704541984fe182ba06427efc6cb0e451f0644787c09fbb038c7edc6c705ca0c327ecc6e11f8d3f5e0ff80229fab16ec35e84a5107220542674fd38dae1c8a7e8c0e30d820b9c1864fcf9026223c41b4fcd81ca06aa7c0c6c5096615042c880e509c51f0e3828f810f853f2e36282e701d60c327e4c6df0a923f1e3948fbe90eb21d434a4fc58f02205644088148eeb1d0c3ba4fc38d821b7437b47d9905e20f43ec4fc19022209e44d88269f7f1b0437a4fbd83c617327ddc6951056220443a4fb99022207644d881c9f6f1c041b2836705e609f27dac8810f853ece00e801f0be53ec636d852b1f5f040c27b469b8d521a6c7b74fad8b1e19a41f384729f570f2400a87ed110e1cb27d4c6f31f4f16e47d2c87f110220e27d1c6c30c1a1c5427041fd83fa07ec1b44fa186d23e7e0fd827c9f3b1c447cdc1b707253e661d884429f2f0ec42254f958d8e0c2a7c9c143015e03d27c8cbef1f1f2fe431e8bf08df71c9c37d4f8d8f32221c3d843698e020da23efc8870fbd3e2e3fc8f8990d21dba7c3c2e706153e1635d86071f071c144218f81910222420ffc1fd03fe1ad27bfc6df0b593df635186af0a313dee39486fa9ef302bc07b4f778b1611f27bac55b0df5147644388088a2f147435285169ee7101c28b4f71875611742214f6f8b261c5a7b6c42d1ed715a47b4c705104e3d9e44d888a9ecb080413d4f6390fa210644788409ec30a547afc7050f5a21bc4494f5d8d561a743368f5b8b161c5a2b8c5a10ae2122c38f4f59885a15ba7abc62f1e953d5643d8f53913622627a8cf511832149461f4f518a5214bc6024f4f896e12e40114f4d8aae24da7a5c20104913d262cc8f47895615a2379c6b90de5) (ReplayFast.packedGroup 6 0x1a0c6ba4ce78ed634ec0dc8d71036e1c746b3476b99c2025c0938d65038a1dac69090971ae2409487d8d7505a6424c37e870104fe358c15f901d02fa05fc0c08ce71ff2333287dc6fd0d0540960e49024a18b0a147fc476b863a049c04b8ce1220e1dac8828d251a3e352c8858d228ed7441c09380970096019405590d1218a1dac3b78181110e21a43a287610f3e444c87d90fea227012c88450fb824e025c87d8ccb1a96333c885c2bb20293596093809719c2012c8858d65220e444c6938d8901564344862876b02fa06044438cd10e8a015c83c802b1ab1444e8858d65024e025c16090149acb442c0e4810119c2071c0938097009634846b380ab21a2444c862876d199a05f40bf887919ce1f8c7fc8d651ac6445e15e911586a60e02885c31d22153596142804b21a60a846b28d53056e00ac164805521321ed2889cce11a420194093809700961bf43808181039e44443c6835310d2358c3ab827f050a009c0375111815601943c481608ed31bf438081e703da1da2887c46f00f91e2637f877b0ef221e4444876d0f12041c886c1d109d616bc2d6510b8636359a884c02b00a944060139100a20b049c04b8ce100961bf40f4901520960b0c4198d370f424412883c127012e0ad480a5105847a440e30b8686a203060403750ff8dfa200c0f682bb011a090482b861721fb1a1c6c950fb824e025c02586fd202a015415a82bb058600140158803047a434c30b86871b0d43e60258056a1ef0af41598d88a1eb1bf4243848b1b5a370c879c62f0d0d43c66e190ef8c9236ca876c789039d43ae02590e9805a015a849c6ff0dfa424a873c2c51b0d439602586ff0dfa35747cb844b1ab60e6c871c4f307e540a637f86fd1b323e5c2258d9700420e6c27990290491438618d8d78a1bf0c6c6d1505f8dfa1c047ff823920be34f280ac04b209620cc3d08239001e001480a504b80961d343b8904aa1bb12447fb5043a08608fa86dcd471f2e351280fc08d203e074a86cd0d31989355e37f86fd091212346888f971a1d1eae41987aa90071bf43808d57100635da86bd0d71a6d352e0fd8d4aa1af0d4c6c350d58896363284dc06521351fc643c87f08ffb1fa43fe50d38dfa1c0414f827ea1370e040b087e710661dfa838d07101191476046849d0a3a1d6a6a5c6fd0e020a741404d15a136073a675cd4b1a2933961a981608053009c0148ce5198641e467550d181560412867c35304d5433625585990ad5432e033826aa1930a0c15750c78dfa1c0481747d5911e1f52862c04b012e073c08290c3a08e1e2a860c8790fee0fd285fc7ab10661d6283cc2a520f142f60f081aaa17707241ca50b98f560054419873ca16f345c38e8d1aa16b1c1443e888f1119352e6a58d01027632826a5c12f0256329268acd151a96049c65b50b38802147a3a1c743103142c644e8829911e20a243fc88110fd42be3b1808ca15b208c41e88a29027223c40950498e0e0e5281bc44b1b311da61418d78806300c45908031037a428c692403180620b4c3b447d3848e0cb23b4c6fd155900c637e870100622f2a3b3c8790f3a3ffa018c767037a00c43e9889b11160db43b44c958daa16743914769992a1c123b3c7690ece349c0dd8d0b009a0a148018d7904c240dc6b38fff0f4220cc3b886ff0dfa1ab4350833516ea06fc0d98d9f1a82167c0948108a06f06ec35686a10e0e0cbc1c986990d5a1aa438486fd04963564185860f1586084c5c3476999c21da269acd990916368a670c1bd06b51da63b382851a4e400c691903b0382098467f831d1a4e06dc68e81c51a66070467f87070dfa34841cc824b049e1a0c68f8ca304c61244818403180621d9e1bc876706b60a1437e870104fe348a3b3c3790ece0dec3b44799805a01623b4c769050a1e62590c70707251e6638383930d5a1a84125832d20911da614286990d5a1aa435087070e121bf468f828f198e0c2c3cc832d048e1bdc69a860f0ed22c6c590863d16511da614287070ed11e6638386fd15861da61ca8303207233823b3c37906b71c1c170c1b3072900c61b6835906b60b8416e82d904c200c2090d039073100c61428769006206f465187670242331c147828b1a3e09446924767838233fc0269036824304840e08cfe82430494670903902523472018c2851a4e32bc0dd8d0b0f32334483690af033633b46a081210376342c8578ced009a04143b5876f110e21a43b3879f21663ffc0188d67049a35623ccc28f051635641288d888ed342b46938769036635023b4c1bb1a16025c09390b100960a1402a87450e8e221c44487990ed23ffc6b390b319a20a3c1458d5904963622859c6ff0e0242bc67680d302fa05ec00b807aa15f1bfc38090aea1631bfc38080270052334467690af816206740bd50ad837a012c85683891a3a025c09c833f0fa21f3c41988690e9a1e7c02a8fff005634841258d1ea15b0a14692828b050e331c68f803f0d321ab438386fd073240e403d8ce1061a078409a8934a1570b741bd83589133226c44c8fdea153348c3248d2ca14f1aa435086fd0c6e1a1a852c00500b1428e1639022a127123424490928317428c0c58cc302fe331a0c5c18b03023382851cce31a3a06146644269811a09a43d347a5910e1e92850c6ff0dfa35fc7cb8d7ca13f1bfc37e84471b5611340138070a13b)) (q (ReplayFast.packedGroup 6 0x6d468c8d0b011a02ac3ae8433111219242b2877910021c640b347e5874e431c811876b204a1c1c7c68d190fca0e5a68cc48b1a311f960dc81b5204a0e9c81190c70ed63e34670903b009602343b088690fca1c748498d831a2e0d4c18d83809f1b33841d390c72076012c6a890d7036a06e468d8dc31fee02343b088690fca437c1c04d198dfe1bf47c68491091e06e468c4d699f2e36ca219c433011a1d7c43c87f70dfe1bf46cc90291f2e0c4c6cb84f3212135961d390c71af2338481d804b0dfe1bf401581eb002a09b41cd8649206d355e8358db1090e36da68ecd9f0386342a684c75b0119339e8078d988f3b012c02e476ba1ee0adc6bc44338dfe1bf4244848d1b323e5c6cb43a78dfa1a0c1d381c108661d663ac82c3058a359a3accd750582368a219c76b074e06d40e0875919c2012c37e87010f3a35d469b8d511b46370c7fb8065011a1d6c44387450866361c14181fb1ac204e4889443399c234dc032804b1fee02343ae88890f4e1de437f86fd06a607b413582851ff605840b28011000615946db8f97088e36c4226907319ba403c2198dba8f3b1dac1d381c10eb2338437f86fd0f3a35c46cf8d3319ce360c1a98d090916123c68cd0511b6534266738d8303da3384699806500961bfc37e808d0eba1d7c44488790f4e1fdc13886491b663e5c2258dad07364162673cce11a66019402586ff0dfa1c04141802103f6112c6af8db30056122c675479d874e06d40e08707072e12443b58ce100961bfc37e8ce70062342481d8d23215202343248f9708961d7c841879d1a553426670804b21a6331c031802719d702343ad88870e8a0162673c3a7036a0704673871d1a81339e248876b009601940468ce70eb6221c3a883a703821c7403286fd0e0235e413f90d3050a44046684ce789221dac0258065011a1d7c43c87f70eba2224400875b110e1d441d381b503821bfc37e8ce71f2e111c225844d073633ac1d58493201e342468e8d1919aa060484f4d1d80ca35a4666802d030201c268cc04b20b134260258d0899d71bfc37e83a7038206d4248804b00ca02343ae88891002339c225839b1f2e1d7c43c87f719d6342669d90591a8933ae1d386fd0dfe0704248804b00ca02343ae88891002339c223844d0eb6221c404871d1b3616d424c4ce780ca124437f86fd0e021c7464d8d990aca19245d9871988720d341aa83a58e320e923b1c6ff0dfa1c043b18d40900719245d9476b874e06d40e0875919c21bfc37e8701012e0264047809b1a3a35046a78d511a7e33246a490d3201e34f43b1cd4706a619242b28bb2874f1d643b58ce1009633fc6828d1700ca1d8c6ab83a71a0e43ec68d82c310061e8404c808f21b23422401c61f1a311e86802823a874f1dac37e8ce70ed6341415d87591a2e355c6708cff00ca324c02586ff0dfa1c043d08d110aca19245d987190e3a0d341aa8d0b036e340404b808d0eba22244008439074b0e941d38f668f431d8c02586ff0dfa3e5c2258d0f0736188c1fa87fb10661e8411d479d873643023acc76b038634143b18ce119fe01940e28d0b058206e4680809700961bfc37e87590476185c3ce86871a12346c3118d0f1f2e3444245808d0eb61d7444388890ea21e9c4018d0706a61924138479d8e0e0b1c1cb47638dfa1c040f381ed0506341a3acc1c503721c1c1cb81c30ed606e4680809719c233fc0328d05038a342c160804b0f4220cc3b1808d0f3a21e43d487590dfa200c68381ed06a609c433a8ce78d06346a401cce1038633fc03281b91a02025c37e870104fe434c142910119891dae02586ad0d4204043b58ce7202e0de4160831f066a442c6759001011e200c0dc90ff20be33243ce90d310f234f43f1911490070c7c16083790202338402581c71006363c66d812d21a643448068d82900702ac18f82c100961bf43808d6506a6436c11c81e703d20a0c4018d55199e44660eb9078a1b71bfc3d088330ee2042c2ce859f03be2dba800c31f058204b480a4f8d8dfe1bf4245848f21b533ae3b58ce7202e0c7c08086ad0d420de419a910b0582012c16380991f1a33ac87f90011b8543fe1bc870703720e5a800c06505821bfc37e87012002360c1a98b3321fe2cea800c6ff0dfa1c04141827f00420a142258ffd091636ca675c04b05820c7c04c8f8d221601946708ceb1aca1c7437e87012002435c142827e9f1b1bf434386171f1a08fa885cce121261c7487d8d369acb1bfc3808d651665405e670910b1a4e1dac6a08ce702021ab43508335220e405c8824f8d9f1a0b3a885c76b220e441467386fd036e442c16186831aa1442e6708d1d063a33aa883c1b9038a350280bc31d202d21ce44788730d29405e3b480ab00ca012c37f86fd202e08e43d088330ec61dc4868810b025e13cc6ce8d971f2e36642448565011a026c2ce8d9b0b8a2dba80bc6fd05861a0c6d14ceb809602ac80b8d4709120194080805320be1e8441987630ee20234868810b013633ac2798d49081a351280bc6ff0dfa1c047cb844b1a8a00842798283021634f43b782bb202e3ffa882cd9f036e353a87fc6ff0dfa43fc11f87a110661d8c046842f0cea36cc6e18f97214d43fe37e86170ce61a1c6e15097850a09aa849cd33037234726b2c59702021a8438086ab0b36167c59a8b310a861462673c6fd19ce) (q (ReplayFast.packedGroup 6 0x3fde0bf8ff719bd40b601287070e160c2c2e581c30b5e0e9c8638ce1207643ec3cc8d89009602343ae88890f4e057438c83c91b1a05f43ad8887101236448028ff71a92332403e844d09313fde67083a7218e40ec6c4804b21f61e64816430b874e431c670903b21f61e646c4804b011a1d7444487a702ba1c643af8879079236340ad817d0eda1bfc18581c30b5a13ac7fb90331a02338c0918106a06705fc6d28cde9fef33841d390c7207640146d28cc91a7a3fdc69c50059a0e33146818ff79ff2369e0f590969b4b012c09381069b1b060469e8d3903d60a3c135430b8e3243ec6c48ce1074e431c81d804b0f320234012815d0792056c0be875d11121e9c39883790e161a6437f87090dfa1aac0e38d8d02fe06046d380af1b2236946c9830b09c20f54225802308f2079c7fc8015050a0e8c1358d7e861702bc34c86ad061603f26d3ccfd0e3a33e26d2c6990d5a02bc0a38d91061603d26c9c6ff0dfa111c03e8cd70aca336a6c8c3a7218e43ec3cc8d8919c240ec022803d0146334a6c6c3a7218e43ec3cc83791b12338481d86ff0dfa354469e8d4f01461d8c6a18c938756112a1e4c24b074d009667083a7218e40ec6c4804b21f61e64046875b110e1e1c0128d871a6634f46c68d8b0eb6221c3a28719074e431c025817d20f235540158058804b43ec1e4902919c20e9c863903b1b12012c3cc808d0eba22243d38353192609ac1428024992743ec67083a7218e40ec6c4804b0f3202343ad88870e8a4292012c02521f60f2481483530ed733841d390c72076362402590fb0f3202343ae88890ef21d6c44387450e32092c02c8003004e00ac0b08d392066332a051c04b0ed5009687d83c920520d4c67083a7218e40ec6c4804b0f3202343af88790fee1d7444488010f4e1de40da81b9004a028c6d28d171b8636cc1cf80ab0c920584137843502fa0a14226806d0102336a051c04b0e3a369c6db8d1b073e438a012c1b9036a43ec1e4902906a633841d390c7207636240258799011a1d7444487790e62028c0128045008e01043f2871d1b6e346c6b083a3015607ac00a47e59a2e33e466d80ab030a0582051c1b921f60f24814835319c20e9c863903b1b12012c3cc808d0eba222440087a70ef2028c0f3827121e240141d18d92814706e487d83c920520d4c3f28ce1074e431c81d8d8900961e64046875d11121de401180a302ce3fdc87d83c920520d4c67083a7218e40ec6c4804b0f3202343ae88890ef21f9401180a302c205f4887875f10f21db440087a7206e36cc66d83a320a11f9687d83c9205233841d390c7207636240258799011a1d7c43c876d0eba222440087a70ef20fbc35486ab00360e6c1dd8d9106a6401481b87e5036a06e468b8c9d1b6602ac324816102ce09c413783750ace1c6c0fac1f503e63d9a3f2c35319c20e9c863903b009602343ae88890f4e1de437f86fd0e021f940e18c9d1b66415c6a747e586a633841d390c72076012c046875d11121e9c3bc86ff0dfa1c043f28d111a02324c82bc649176609c438d8567001e07d40f9816103063d9a3f2c35319c20e9c863903b009602343af88790eda1d7444488010f4e1de4055816102fa443c3f28cc91a8e4146324826f00da10d23f2c04b0fc940de0258dc30372070c6a887e51a3540161a983ef0dfe1a8438086ab0b2e40140da851f0e3a346c6db84f30aca2e92814c3a7218e3384812c031215234da802c379200a05f4887902503021d8c6a8502599ae33742b290178c9210e2802c35302ca3fde2b28d938e3a36da6c8c6a907de0f2435583bb003633841d390c72076362402590fb0f3202343ad88870f0e361c6998d3d1b1a11bc03e817d1b1535ee1d390c71af536361d390c71a7a33846918ccf0302362e38e8d831af7070c84a8d069a6706e467fc71d1b051e6615e90e68793362487d8ce1074e431c81d804b0dfe1bf4223844b08ba403c22683c91b0e35ec162876b8ea202321e4c39b0036007c6c490fb19c20e9c863903b00960af404683c90ea21c746d347518eb6221c3a2804b0f310f2667083a7218e40ec6c4804b057a02343ad88870e8a0f240dc87991b490f2667083a7218e40ec6c4804b057a02343ad88870fda1d143a8870b035a1dac6a18cc9005a0f240388057098a062c08f80f68ed70af46c48ce1074e431c81d804b0ed6070c6998da51b16336a3b5c2bd1b1233841d390c72076012c3b58d0d198a33fc6c5c02d20e51dae67083a7218e40ec6c4804b057a02343af88790eda1d6c4438745024e1dac8748d289b1343ec1f783a7218e3384025848f091a12046ab8d371b0e098c6e18dbb201e368c0dc81c319ba0d4c6a88d1b030235de09391108a3b16d428e4d25825a041a64cd10722091c6638c8c992046362264cc7190dfa326482b86831b2532661d390c70e3235dc15e8ce11a4a0d4c64c903b00961bfc37e8701011a1d7444487790f4e36446c58f971b1a3e346c98649176609c4137871b0ace003c0fa81f302c20dd47b34f8d8dfa43ca218c2bd06a600440098167086209c26c8cce1074e431c81d87191aee0af4025808d0ebe21e43fb86ff0dfa36447c683f507360e8c86a4f8d8dfa185c30e90fc8fcb049c3b5c0ab0636041238cc6fd0d06409467083a7218e40ec02590230ed61f948838d411a4e326c6d18d791b3e) (ReplayFast.packedGroup 6 0x341c09390e121a11dbe0be80250e3233841d390c720763e346a28d0f1afa365c0c082bd0867335483c90311ab505660128ce1074e431c81d804b00521f940ac81c721f6098c15f808d0eb6221c3c384330ede345c84a8d4e8edf10cc1d390c7004a00a46708159038e43ec13182bf0fca40ec37f86fd0aca1fdc7cb8d470ede34423fbc02519c20e9c863903b1a8a343c3b7c127203910ce67083a7218e40ec01287e5009600a40ac81c721f6098c15f808d0eba22243d386ff0dfa05f40ae84330ede36b2219c15d02fa33841d390c720761c6401287e5009600a40ac81c721f6098c15f808d0ebe21e43b687f70eba22243d386ff0dfa15942198f971a8e34440bf818119e6335c83c8ff9050a332a219c15b1a8a343c2cf8da482b30e9c01287e5218e00a4670903b00961bfc37e81c101460d4c15e808d08661d7444487790f4e43ec0b0800f04e205646d68dc31f2e43ba0acc02502b11f9637f86fd21f643746d690f51ad110ce0be83a7218e009401481c101460af41a98ce12076012c37f86fd011a1d7444487a721f610cc6d68dc30edf353c7cb817f030236cc67c8cdb0c923fe4142826e8867028c0acc5650e3a048e37f86fd1fe9028e37f86fd1b2e367c7cb85651b3100a685085651b05009667083a7218e40ec02590fb1b12009469b8d2302460afc0464025804a43ec1d390c70dfe1bf438087e502b200a45d980a3038a35e46d184330ea319246cc40a38dfe1f940ac86fd0e0200a45d98cd321f60fbc67086a90d42071c13186730c622ec2014c7e502b2334c012804b0052028c0e291071aee342a051c7e519a6362487d8ce1074e431c81d804b038e098c051808d057e1dbc185c0ab1a0d028e01487e5014602ac3a840298fca334c6c490fb02b600a40e2876f06151f96669802521f60fbc1d390c70dfe1a8437e86ab039206dc0dc8c991af2368c2198d0b0a3e13cc6cc86490aca30ca0acc15919a600946c490fb19c20e9c863903b009633f467f808d19de0fbc37f86a10dfa1aac28f81c70fca098a67fccd319c20e9c863903b00961d6c3ae888711121d143bc8163000602ac680813900ad33f60ac8cd3004a362487d8ce1074e431c81d804b02be028c046876f19df0714674cd79057e368a3b7c3a7218e338402586ff0dfa071c13182bf1a7a341c6c184f30aca36946bf876f089621a41cd87f907e5028e01286ff0eb61d7c44388790f0e1db40518597038a441c671cd1d024e44346d240a38ebe21e43b6875b110e1e1c6698025014642543a8ccd30dfe1bf468b85651a22112c3a883ab1a19334e0128d8921f633841d390c72076012c08081c11a3a35e46d182bf011a1d744448801086641546cc443399c20e9c863903b1b12012c01290fb1b4635e415f808d0dfe1bf42258751075636520acc02521f60fbc67083a7218e40ec02586ff0d421bf4355815d02b2334c0e481b5036e06e464c8d0b0a3e35e46d184f3057e30cc324843299a700a40e290fb0052098c0e083ef074e431c37f86a10dfa1aac28f830b0fcb0afc6838d8309e619dc619430b8052070438c83a702fa00946c48ce1218e40ec025808d0eb61d7c44388790e8a1db40518181014e36942798cdb20f240c46af40a78096331409c90792212340a051c04b193234042798d24805305f40128d8921f61c6467083a7218e40ec0258d791b46350415f817f030202346768cd10eba41e47fc88891ab20a1439887a71ac900966c490fb0e3233841d390c72076012c3cc808d0eba22243bc87a7024600a40da81b90146009418581610316003c05380ab04d6337c142824b2072340c1478cc486170e9c8638ce121ae0d4c69940a3a076028c0b380ab216d028e86b835319fd00960be8ce1074e431c81d8d89009643ec3cc808d024600a40dc81b5004a1d7c43c87f70eba22243d387790e3205740c580a30616092c3f28cd3050a09ac66581eb1a05334e38586ff0e121bf403d808100360104649c44b08e51f963f2871d19b90c2e03581850fca1c7467e40a3874e3384863903b0e32362487d8799009602340918029036a06e40c580a3004a1d7c43c87f70eba22243d3870b0dfe1c2437e824b061636448028d9319960a147fc8cd3192611e2665cce1074e431c81d826b04de07ac6b08d5f0c924392185c02719c20e9c863903b1b12012c87d879919d5062e67f8d86824743ec67086ff0dfa40a42258751075634a2014cce1074e431c81d8d89009643ec3cc808d0eb6221c3c380290246361c6c58d3c824700a467083a7218e40ec6c4804b21f61e64046875d11121e9c3bc835306160582014cce1074e431c81d8d89009643ec3cc808d0eba22243d3877902fa00a4091818b07920d4c0518167001e029c1358cef050a1dae020807a879334f40bf8ce8824700a467083a7218e40ec6c4804b21f61e64046875d11121e9c3bc812306a6059c185c00f04d60a143b5412382fa009467083a7218e40ec6c4804b21f61e64046875b110e20243a287191b0234f40c08ccf20f200f403e8d55089a00ac24c81cb00ad00a60be8ce1074e431c81d8d89009643ec3cc808d0eba22243d38719058e05741e48d8d0246001401580291aaa332c862826a8247009467083a7218e40ec6c4804b21f61e64046875b110e1d1438587070616172c0e1902d1fee3404671812300ad)))) (q (q (ReplayFast.packedGroup 6 0x26c047809902c605940538565004a363a0b2c1650e3a336c8078db882cb33748078dba814f09bc6db4025874e431c003808f0136015c0dc80a7036e058c1a981b502b202ac87d808519c240ec1d185651b86336c32480252232357a0b1cd9f1b3633442b28ce682b3057c662900f1a25029e6c18ccf1b0215948078d7e80af001c04d808f012e0e9c86380530dfe1bf469e8cc91a92403c6a390fb1aa219240538d4500ae0de40e08c991a021594096898b081a054a02bc007012e023c664809b1a92403c6a383a7218e34f487d8d510c921bfc37e87011a82015c1a9839f1766350c215846f1739029e0038097011e332404d8d49201e351c1d390c71a7a43ec6a886490dfe1a8437e86ab07de0e8c02b83790382071464c8d010a3e159481f4057800e025c0478cc9013635248078d47074e431c69e90fb1aa2192404c8d3f010a338481d8d410ec60d4c6a781c31a0202ac012824b1a710096025802b03d642e41384007874e338437f86fd004a001c6958f971f1a40a2003c02519c20e9c863903b0096056400381b5036e06e43af87e5011a1d7444487790f4e20040538f8d00ae058c0b2830a80af1bf437f80a71f2e07d402b84310156059c1b7835306aa326c6cf8d99074a405a02bcd1b00ae368a053cd0f1afa365c02bc0ab06a6059a003c159004a33841d390c72076012c37f86fd0e02015c0e281c30ebe029c00387491f2e09ac0b2877911121d740468ce31a6a0d4c5d987890cea35420b2c16302ca02ac1a98d0a84d70e9c01281c50ebe3384863903b009633543b7808c800f029c02b81c3038a05640128ce1074e431c81d804b0dfe1bf438083c9000e09ac7cb8ce31a6a02ac1a98bb302ce19d43bd8d5110f2049c3b690df21a109ae6d88d451aae12140c08daa800f0f2405383a7004a015c0e2875f0386056438c8ce1218e40ec02586ff0dfa02343ad875d110e22243a287790f4e200413584291f2e10c4055816706a635046cc8127000e405a218cd0b1a2210c480b44299b2e0d4c66543c9814e0e9c0128057038a1d7c0e190c719aa1fda053c3a7004a015c0e2875f0386431c7c68d7d0e92365c1a98cd280af05640128ce1074e431c81d90fb00ae1d7c0e08263057e34f4683904f024e029c0b18779111243b2053c3a7218e015c87d80250ebe098c15f8d3d0382341c093871921421f940ac8ce12076012c0be83c90302333c83c803d1aaa01f4015844d00aa1d1444387ff0cee10da02bd0fb074e1c6401287e502b23384863903b00961bfc37e808d0eba22243bc880108520704131805702c600440558d0f1a0e3e5c80b8d1080af1bf437f84331f2e1c643b28ce1074e431c81d804b011a1d7444488010eb6221c3a28159014e34046a3812d00ae405a053c6fd0dfe3e5c0be8ce1074e431c81d804b011a1d7444488010eb6221c3a281590e320604053812700ae405c66b90792062357202bc04b000f001c02b443382fa009438c8ce1074e431c81d8d451a1e0604219476582fa33841d390c7207634f46838181199e41e48188d5488531d7444488010f4e1de481d86ff0dfa10a40b28163002207d41a98d971b463e5c80b8d9888531bfc37e817d03ea09ac2148d971a823e5c0bf81811b3233b46688649007a10dc226807c88531bfc37e870106a6332c5d98f970e3a43ba135cd511b463fec1a9828502ce003c13541f5831635e20adc765011905660128ce1074e431c81d804b0dfe1bf40ac81b5036e06e4051875f00521f941a9808d0eba22243bc87a721f6056c7cb812302be07d4055816083eb07d4137c71d1b6507d61a986490aca159c1378271193a1c6c1ba81f482bf345c2b28d108247370c2b2812282b736c438e8dac82b300941d386ff0dfa05640e281c302b61d7c0af87990e923e5c7c68d3506a6338c3c4842899c7346c2458d108f13012c6bb4749838607140128ce1074e431c81d804b1a8a343c3a480ab024e1e223ccd0c71afa3e3466a475f8ebe0af415f8d971f1a368a3afd0c71af235f47c6879882bf056c0ac81c3038a009467083a7218e40ec02586ff0dfa02343ae88890ef21e9c3a48f971f1a1dbc0af8161001e02ac138903d1a35057e0ac815b0ede1d7c43c876d0eb6221c3c381c50b2e1bfc0af835319c635023b7c75b110e1e1c1d390c71af634f23a4cd0f1afa365c0558ce482b705640e1815d0ede022c669815b085334646a8415b874e431c0128cd5011605740be871919c240ec025817f0302056c242848b1b5634446798cd7024e41e47fc8d5d050a00ac0f5826b0f5221e43a4805682b70604045815b02ba1bf438081231ff6337423f842f08520a141528dbb173a09bc6b0902b0f52337e43c873499ab42842458d8699a7009438c8ce1074e431c81d804b1f1a35146878d7d024e332c80d87a88edf05640e181c5074e431c3b78cd30f3233a2669c159038a070c3b7815d02fa009438c8ce1074e431c81d804b0dfe1bf4046875b0eba1d7c443888910f21e1c3bc87a710021db43fb8ccb1f2e334c6a891071a8e10c4324843504de1134036828501023322669c15b02ba05f40e1871919c20e9c863903b0dfe05fc0c08cd3024e369427585ad0b5e074a669ccdf198a41e48024ccb82fa35140bf818119e2335483c8ff91b4e356a3fbcce1074e431c81d804b011a1d7c43c876d1a7a) (q (ReplayFast.packedGroup 6 0xbc053807301221c7484940a7800e328c22984511a52105469740a3800e01940b18123195e359c027876921f61d640538d35014617146d0840f0c3e05946cd40a3824643ec0538d671b32058c35686a90d421bf432480a3066a342c3198da10c3e4222051c1b50386028a0b2c0950f41048e35686a90d4243ec0918d6d1b6e1e6419a8d11063e18cc6da861f171d048e87d875902c61c2c35686a10f320cd409181b902ca352c86981ad0316103c03280070dfe1bf46548ca1197e32946538c9f009e0c7c245802f030202444f09073085a27620c5c7010dfa059413f82850e16048c0dc90d3035a352c12f86ad0d421e6419a90fb02c6019434c86a90e0e1c2435584790c66183c20886f503161fdc1bd81f5063e35bc2158718831736ec66e8dc508a23e420b2c1230d5a1a843cc833521f61d640b18429081e10a437e870103160d4c3f987090e1635d468d831f02c9062e6c38d6304de187c6c241238d5a1a843cc833521f6058c1f7812304be434c0c5840f000e32fc1a4c71d1975062e1f786a90d4218cc1d3412383160d4c3b786ff0dfa1c0459d8b330c92048a137c1b900ca360469e8d631a0e11fc04f804f063e1d8a135c55d0b9907d63808d011a2607d466241658e3605920fac18108a2279a0b2c6ff0dfa1c0459d8b33085a2cb20b1c06520c2429c6ab875902c636646b380a71b2e1da41d1862302ca342c05581f50c9235e42e28d4b1ab200bc00a873111121d743fa808d20b6024464c41f582ca342c35686a1066a359c85380a71b2e188c354863b0dfa42220b2cd67214e029c6cb86230d421aa431d870b0dfe04040da8d1d1a8215943bd86491af217148698181035a28320b1c6a1214e1aa431d86ad04de429c3ac86a10d5218ec6ab906100ca1c2c35686fd0e021e6419a8165037207d40b1825f1a96434c13f8283035a0a140f3826b069235ac6828d3b0e32354c1d180ab030200bc04880150fca01ba1a4c31f1a1e3404662862301221e82135c26b210236bc135c6ff0e022ce45b9815d13bd058e35086a90c761bf4380834902c635ac6b18d7306a6192413541f58d421aa431d870b0dfe1c046ba8d1b1b620c7c6e2862116722dcc86b815d21a606b44ef4165a14e1bf438081650eca07d2137cd6d1b6e36a413783351a220c7c5c7426f838609ba0b1c31f02c60d4c68343498dfa1c041a48353079110a60038cab06a610a23ccc7070f1306d41ca43a78e121c2c23c8799074e1fdc3c487788fef1fdc3399084874f35d418f86ff1b760e9c091845116891aae0038cbf091632a402786aa8fef1bfc37e8b73171a10b45a447e599be1d523ccc7090e1611e437f870102be344c662845117320dec5a246ab800e32a465a8ca7193e0b040178451012a01ce83880728147001c65783ef01461aaa3b7c7890ede1c743f247898aca057c18f8d7082c71bf4380831f1a1e346c3cc81628853001c37e8701195232842148cbe8e37102c23943499b0e325c37f86a90d421bf43808d7d0c761e2459c8b73171a0d441a485670e360562355c40f1b3e350438586ff0e0e1bf42e58d9b0b6a31620b2c3530d56192438e81648d571a84354863b1b62370c2b286aa8fe719245e547e5863235d2355c6ff0e020d4c38e86ab17611d9e3b387e28f73012c39d47999a36192468347899b0e188c6b147338e661d123bdcd67014e1bfc35486a10dfa18ec6cb862318c91de637f86fd18d619cc633476f8dfe1bf43808dad1b06370c7cb8353100636ca3b6d0c303a51d96169827e8ec7410c046475f85763ffa3adc7f50ea322244004749809602343ad88870e8a016400287a08e6f010403e47199ac6434c66646ab9aea18846e245c599a2434c6bc449d811a411408344378a861732219c6ff0dfa112a218c7f3110e202424e442b8e161c24035845108f21bf43808b9d0ce62e6a214c31f0793192459d43a79b0e434c66e430b80ca0c2a1d2c03f01050d5618f9014861702ac18f909084d718745e241659ae2370c35486a10dfa1c046d6863b02c7188c5e241598c8e3d9a053c2631b45015e04687370eb500a6825802590661ee416740078dfa3384003808f013600946638d2f201e1a0c8144025800e026c04786ff0dfa1c0402b81b7037200946d5802921f605640538d9f1b66370c1a98802814f05640148007011e026c0128dab00ae06dc37f86fd0e02058c5d980a70e3a1d42053c0290e021bfc0b18007013643ec02b81b51a3636ec0538ba509de16746df85c5175d029e02b81b5000e026c01290fb1b7636c40dc80a682c70564003809b004a43ec014808f1b56015c0dc81b7036a1bfc35086fd0d560d4c6858da31b3219240b18519210e36720b1c057036e001c04d802502b20d4c6cd840d1b2d05661d390fb00ae06e40db90c703e9029e35086ab081a1462014c007011e026c0128dab00ae06e40db80a321f6048c137802500ae06e41d38007011e026c87d8123218e00a40db80a306a606d40ac86fd0e0215943248dad014e36f409781db12a9029e003809b037210346dc402580ae06e40db81b5000e026c04783a7218e1bfc35086fd0e021aac1f7851f21f600940fa816306a62ecc5d2826b0c920594053426b9b8613cc68d41638d561a841f7851f0dfe1bf46cf8d0b1b46366c66884f3201e1d446194025a1f6015c0dc81b7000e) (ReplayFast.packedGroup 6 0x166c2b64ce58a96338e030842499c301940348ca719bf129c66ec82b19b720542674cd78f0a1c1266ac2230ec5334e1118b9899a303bc2734ccf8bce17940114ccd8fde1de2665c4b50aed33260688194998f1ebc14c4cc58a9e171a65fc2770cb532f63bc82d9211a0d7265dd0b50de532de13b8362996b0b9c1b14cb385b20d72658c06900ce32aa657c2d3072532b62cc90cd105220dc85d85ba9957174c3284ca98e561c5a653c4a70add329602787fb20ca402c834800b0475328e034848b104532862c2857c993f1ccc02c4c9d8bd2196264dd0af04c60e0264cc58d0361325e01b807c978b187433e4bb3863604125d8c31f02092ebe25d85810b4a15da355c4ef021518ae2f886aa8c4f007c05980b5080a189c31586b4857b0ed41d986b483eb019c15e835303e92e96804823a86b70c7c1ad901904712e76015805a973720cc415856897330b947ca4b738f860c1a5a2c38f0e2d2ce6332865e9667178c3064b218ba21812506c08f004e43e2433c56302cd1e56433806e84db0e2c38b421783d609b43ca821693cf0b4c03f49df81ee03fc0598f9493b31a1434185e90cbd226e29e84b31fd1225e1ce83f283031d143ce4055804e060402a4327911a0d5a190c32706421ad244ac5e90c6d21c6438875e91271e9c3cf4891863a1da2447c2d906ad2236846877883a316cc27781d12186041a445c4f3021522263878398910f036c10e802291030ea4202487983fe08ca43bc621073a0fd243ac667055521c63cf87a7067d21be332871690db3e0c30240b9803a02e418682328d370f74334869b0c1921ae403869490d340d43b448678eae1ece3c681ce8f17073c3c590990f391d4e14582b300ce1d4c00287b290c3199c156485ba02643e21d7c3af075a1ad242cd0f920261da242bc38d0e2d1e563ca87a890ab1e4440c85b890a3049c3b443338dce0cb2195c32b0d4e0cca427c23f1097418c1fa48458de20d0a02ec04b00b91ece15987b28ea7018c3a9407380c601ca3d0c04f0f41210e03390ce907b0adc167430b85820c2a41dc6c11ee90166025805880b7012c02d46038d76180a302c6bb0c09058603281608473013c11c426d80ce09b20b3c06502cd0fde02883f687eb01441fa406f80c601ba21ac06908690fce02883f287f701441fd43f980a20fe211ec04f0479090602782408477013c11d423f809e08fa085c04d0215041e026810682130134084407180c601c2183c6bf060d134e35e84d289a31af426844cf8d7a133a138c06704e110e60348438899b1af426646078d76181a2ffc6bb0bfd180635d86008b8b1b042e24833910221d2418c881109d20864408820905f2204421477b911e1dea39ac8790e69209643c88548f9b21e43e6479590f21e52411c8871a111cb6443872c8fd7221c43341f78fd607da3edc7eb0fb51f1e3f587c68f5f1fac3d747858fd61e1240cc83d1075203e41e882e900f20f44114805907a2062401c83d100d1e0e41e8782900321bc43047ff90de21423fbc86f10091fce43788448e83226c3a047ef9136216a3f4c89b10951f9e3f4886c8fcb1fa442c47e18fd220923eec7e9101d1f46419886a8f9f20cc42b47bd90661f421bbc86906ed0b8e43482e28f5b21a441847a790d21f3a3c6c8690f191cc644487308f3322243f7479391121e4a382c8970e091e4644a87048ef72234382477991161c123bbc8930e091dbe44887048d2b21dc34a474190e21a521bbc7dd06ed0b8e3de82e283ef1e440fb40158e82005239ec73d00291ce639c80148e6b1cd400a47318e620052396c72d0029015604b804b00a91d7e027875e8ed302ac082c04d02091d9e36e8fe68df31b7c37c46fb8d821bea3b2c6c11ef5183e361860e861f1b1c187465b8dfa196a1b2c70106c9138e36284e28af31bfc2bc465f8dfa197a2bdc6ff0af515f637f857c8aef1bfc2bb460d8d86183230ac6c30c29184636186108c271b0c30944e98d8a13a2272c6c509c9138636284e089cf1b14273465d8dfa1972330c6fd0cc1196637e8658861b1b1c18643118d8e0c4237bc6c10ded0d9e380836686c71c041b1457f8dfe15fa018c42700611d8e3638f86800f001c65f4761800e32da3aec00719651d660038cb08e37001c6564719800e32a237ac0071979015668a80548d5717bc011469990de1eb22e2c5490dbe1bd22b3c2b70857027416441638632058a214c72b0725029e0328353058207b418f80a6879319b4239435b809e0c7c868405d81320172053c2710f4e2224053426390661f9a0b1c2c1009e1d9c88a41238e220e4a018c0a3037a0d6c37f86fd024600c4635415f800e328418e8ca88063048c01880a30382058c0e2837902be15948828d711b0604a415d831d201a4342091c0a3038a098c09190fb2049098e05186a90d421bf43418262874f167453d41238aca43ec09142638c661de4131435b85a6400a1a4c8870eed048e0918d82866b007c1f640a386b6028a0b1c04d009e3412051c16301462c84003824f195d058e59080a321f641241278007197e06e40b1426f8226146a134c4010a3507d6134827083171b5c7b341658ace3d9a0b1c0070691048e3248dc2811b1d8404640a381462c82053c7e12229028e37e87010146349c6968d2100d2013c16090fb204a34dc6a590d304fe122c68f8cc7050a))) (q (ReplayFast.packedGroup 6 0x9f289ac139012e43e2899c0350bfa0f2a898c6650bde10f432c512f83f2092272ec277055537566ea812d1cb944b6293852b0a5a306a3bfc6230efd44ae2c981b0a253163c2735127833601f2892c4a7099936ae6d585bc8f2b02443ca512389e6041a890c60d20bb1abc2734e0183d208e26e6c2bb20b9210e70084531b9907c60b8884283df07c40f78740a23f1d0443d511d8bc2183a88dc6af0d46146a88cc5d10bfd18e616083548c6b18e43518634804f009c39d51158d961c7a889c43f0cb144461098606a21f07240a5510d805a43e41e587990e8d442e25284cc9baf04c46eb4f2d825237426e9cdd7024a374a72dc139026a04b472d410b848240640854ee59e5a3bc4772861d1de53cb68858f2b0c3e3cb2885c6210c463d126c5cd8b1069442637090869f73161c38b47f5906620e23c9c4a50f263ee47d84793819a35e210cc1e90fea1fec3c9900b0f9e086411e83390c81195e32a86570c61441e35786b3041536be141884385da0d923d5c1e90eff0b0c11d477d81f603d42c884e08eaf006c0108f4f09c90586233806f8756110a001c353051601bc0b08003001e36ba037c77f0efa1eac3ab8843000a01ba6d7c2b31b5d4416055810aa203013485750ff897a43f61dc86b4a1ef01141f684dd08451f9e3f3867ca1eb0fac0218612a1e70ee422250f182ae109c2bd50ef8eee200432549fba1de43c448080cd13f543c606480d112dd43be49889cd01962bb2876c90b00da23d24a4c9490c7a251a874c7010e2d439e36686f2a1cb12cc871c6e70d6943862028420a1bf174c2ff50dd8b1a172a86dc64b200e1c7a86cc6010d1e133a86bc6cb0de5435634784c90c0943061ba90c0a1a71c54868c1ad035600f403f50cf887e11ea862c5e10c19430e4018846a18301b485fc7770fee116a85dc6e70a2942e62cd8568a16f19b403c82aca16b0f4c1f28022866b005c19a50b18dba421a854c2230551429639485591f7d42861ba877a974b2e9402c509f80c2097284bc811212b207427b4e9d83ca0e5274bce9d06323a5a838c6d90bb23d9a770c6bd05ba41c2750c0c1099d38c62e886bb1ecd38b67508e31089e38b2750c45108a63a8274dce9b063a3b82849c729072942260818e8b0272377a843c7290ded42166d585ba9a87156c7df45458a8a350a841c1e5029d42060f28398a0e7127c2e6507186f60c9a835c3c30bfd418e34a9061900a133282fc8050d29416e2168f48a0b319c433050578aae138a82ac0610a961004210505180c2054a827c36f2097057438287db215541263f987c4a08b03040d750438b1214ec688503f8e0a1e140ca503d8ba6180281dc42d0ad140de2989033894e133a818c4a50a4e133a816c6db0206149c06584f71f72133a815c7c710351f5e2cb856a86bb099c1ae864d10021f5a814c2d3024540963bb87f30bfd4076400864ca037099c80bcccd0c99405683d8720864f0db4193501383ca3452806c59b0ad5402625d857ca00b07841ca47438e86133a801c833113d3ffe16983989ff7129c66dccdb0edd3fde6a284cc99771ae465d454d8dbe15347e34ff5a1d6404c0824fe78d161a3c27a4fd58ce61dec44e8dc2864f099c1934fbd840e082435a4f8d8d6a08241b4475b905210e641b85ba87f7121c1d183fb0eb610e27c3c0ab09393dee222844b1eeb161407f4ec3858241a2760c0e706213a4674885b10b6e3b0a748cf1d0b6a3b026e2c29f00fd370e36987209b7f0a746ddc1fb04f5226644c887a9b730ff40114cef897633ba6dbc5d30c09095e7a58256825f38940978e0c9b6b42c42b54db38cc219942214daf851636ba6d8c04301f536be03790bf219536b631782489b5720643c84da99f2e3e646d3c6650cb5368e05280ab1c1d36863988746893b013424e4d9f808e008a6cec6e50d69366e247861d07e936661b0827a9b2f19346cac37904be0d8a6c9c68b0e3d0a9e153807e9b230e0c17683629b1f164c03c81b09b1b113c2dc4d8b9ea61c7a6c4c55f0ec9361e2ce8d6f1b0236161bc90ba9b0707942c48d4e9b03148c7ea4d7f888215fa6bec31b1d2135ee2e886009af3129429184ce9adf12946b74d77908218026bac5230b3a32546b9c5bb1ae320644514d6f8a4632542678d6d902a227a6b5c2231f2935a6071830c9acf0f440114d6581d60c326b1c58909c103fe25d857881f303fc00b80f89ac30f743064d5f87c218326aec60d077a13326adc4e11ab31abc3064d57896a3fa26aac4b509c1354e24f8fbc9aa31ca438b4d4f8b92352e0e283949a9313843528fbe9a8f17fc417885e9a8b20143c84d438dbe3efa6a0c59b0b7534fe2c184b509c534f60f2872b0b9934ee2c78d3987b6139a69bc813108217fc34784cc9a6b129440984cc9a6712d42734d2f85ce0c3a696c2e7061934ae2f182270c1d34a6373851e9a4f0b946844d258dce0cba691c3e11a4312cc2724d1f87c213a268ec22b0621346e39585c69a3306e42e34d178b2e1c7a68ac06102a9344e3bb88010ca1344625984e29a1f0b941874d0d8a9e1382685c3e70c2534263738115065d341e13b83689a0b1cac0f183949a07161421f8d018aee06fc6504cff8b0a10fc2bb4cfd8b0e33ba67cc6e7022a152c28c4cf3906e16e2678c6e7022a150428c4cef82e215e2676c3e11f4533a601e807c99cf) (q (ReplayFast.packedGroup 6 0x1b8489b832ca4c3167438f525fa26e364292ec2d70db21d0292dc52f162549662c281710af21abc3598fa106ca184c23381b70359495e3588fa0a4ab1b941985253894a16746bc925190222074927c31b09ed49362528cdaa49712ec85d4ff78d7a3fda921c6bd24861e42924c37920f9491e6c88383247946ce8d98306a48b0ce45c35243900a4572920c6e10ded48fe3398b24a47b44dc8af523b86722d5a91cc339147d062e16b818aa46f07942e44d138d4e421a22cc3c30d7a1e443b78d13100620bc22c828f229939a62c38e68a46b0ce452550fd876e43f2919c7771002473a918c33914794896292852f1871473e2ec86730c9545be03684589c674894719916f02e2473a917c82f229948b616b8306a4570bb41c18364a4530e0c913c6e522bd45860369160a44b007413e522380da1e444018458a437486c18350e78c7a439a910c2ab055a487e01f807ca43b089c155521b8d26134290cc80509a5485e31e9174a42b0974909cc970561484685a860ca41f0e0c1c9520d9a8a134a905c3c3221548263718630a40f1674842520587621112901c3ab083948063598364a3ff06f41b151fd8ba647ee7c18600a1df174c87751f9836a145a8fbc87d10523d228facf4f09c2138c1d591f381ba008a7f9d1991fe547c661a898d16ee167484451ef8b3e15a28f6c6d50b3e41fa8f5cb930676269245bc02301ea22da7d2c5bb1f4a1bca8f4c59d185d479e2c783e919a1479614f8390a3c70ce45c451e1816203d28efc6b90d762c7a8eec58f07b63fa4273855701e933ce4148cf2a3b7055c0d651d9894a20ca8ebc6af0c61475625e8022a3a7134c266830321a947460da851ea39f06bc0d681d501f547360b481aca3972b341b789c8a3931b8c28a4d1b893e346a808c1b50655180e8088602a38f0a0c10481fb0c1d4716253852f232e470e8d8882aa3832cac1b98a22a37f12fc01151bd86722d728ddc3dd218946e61de860ca36f073402b51b583760cba8d9c693099d46c640a91af8602133a8d3d1a718d946b68cb84a70a5e33728d5c3792353055c1b251a18bc2468266fccdf232d469e7b49196a34b0b541b251a385a6089c15851a18dba18c28cfc59d09ed3a5e0818e96a33b19cc611519b8b3616745fd51998ce62c8a8cbc4a72171465601182f5232712fc35a4fc1894e329c7e084cca323167c61d4e77815e0cc272fce5f1ced20d6413883499670dac6594d518d8235428c7c59d0b7546360fd8612a31703446bc5189900a221486b51878d6646161c28364a307325457f518194460344615517f8d721af457a49eb86d60dcc4f5517d86722dea8bdcc7f22f30ce45bf4fc78a423f1a8bbc36b06e627c28bac77b10fa435a8b9c9d106de2b528b8c2270c2945b643e86f2a2d70b4c15851698d76344a8b1c8051af1452e2068634a07f0ce45ad4f1b8672278a75fc52912d13a461bc83969cef398473b85b51cf532f61b58cbc9a27174c6894e638d7a0dcc068903e9cbf148472f85b10b6e3a442658e629cbf397c78d85b31d7d4396568836f139939e629785231605397e2658e790b66397a867c52f0a6224e2001c2b70005221e1148886817302bc05c4cf9897633e21aec36d06b940b605082ce9d87013c7614bc5891e2f121adc2c106b51d4e04987529fc31b3c8a54ed186de3f8272ec6671cb93ac62c290ce99df1b148724ccd894a40b241ec09d1079331e2c48d0c91bb161c75848bb8b06458a432c58719dd20ee393883a90c706f405145458e4e15122bac5750cc6238c46286671176084c031806711760dc414c87af0d7e1c122bac8c50aea23ac432844d0d7e218c76848cd888e111425a88b78756139a431c8eb10ca1afc38a806900c619ac4718cb110c6200c22c84570786124c4698cc711ba33341b9836b22d6233445b4ed1917619bc1b8916c9d6305c42bd4e6982e239062bc8e358d660da2466c8cd22c6166c46d4cc78e2a1c3c662457591d623142cb916b10ca113435f806900c6019c66685751c6a3904734820d007e020c3828cc722d139a603380691da2018c72086bf10ca33342268eb1010600f47344eb180d2019c0328eb100c639040ce8e69860639a271ac8c50d7e165c8b58ccd0aea45c4031806900ca06fc71a517190ca11348b7c07f1c67006413e4575918a1afc432859722d63334226806500c6019c22284470042006c2ba827d00fe38ca8b6c77700d2018c03386990fee200414c84590ca208341de85cf0c21333633588e3199a32c28b5c37306e223ac45b91699176219438a806500d2018c33588e31962218c401880f08b215b41de83c311b6234c25a84e701ca138445a8555067a23ba8b3c3791fa545961098298a1bb078c86e516382e24502467c7770fee115a432c8650cd2233a432c8e300c6019c8b188cf0cca23ac45d8cb104260dc46638864a2c719b446751619ebe0a628afc2ed065945760669030a2b714f42704d498aaa35228acc54b0a2d455e3588636a2ab178c331860e9b6736cc32d4639824e18e28a9c2e706c945461ce83f6a29f010c07e514d878636da8a5c525094a13e28a4c37306ea28e28a3c58909c5374609b8dd0a28b266c4b283c312e9450e0688d6e847307a41608238a28312d42bc513f8d6a0ebc89ec5ed00453d563658f550e3d44ee2978cbaa27319547bd51378402) (ReplayFast.packedGroup 6 0xcec4964ac395fe24d4561935126bf12ac7d8535d8b22148427480e526ae2c64581852b12714d6e36886cf157120d62dc88350ad94d46585859915fd19d645d8674a69f1a0c3184d5985ce3526078830c8ceb19d42c885551a9213843878d58a69716742cd8af68ceb16448ad8674a64b4c9449b51f386f20e4233ac6750b224d440788b2b23e61acc17684e11e9a4c9619d8ac4a0b72c045718b0d20b62c9a8f9d34b26a203bc06e934f264a0e0c8f986c30e021ad430886e9043e008c1ff844707754c960778365033247cc9925359885a4c4a9abd355125e14b457c5325a64a18329aac5350a5224aa9a9d2d5035e006403f53518b22139c9a7c6af25e618429a6c4a1083d0a9e1538398a5e708b4979534b8b2219a49a5860d0c2a1ac42f28fa1033a4cf29a5c6690b2244829a4c1bb02954d1e99f8364a68b24842958a86a68705b496a534195264334543533f85e60bd4011533d889611ea99dc22d0c2119d633a88bb91764ce60b8931ea65f0ce419e894aa6570eac22253238d7e10b4989932186e22ac298bc6c30e020bcc2f386b4a2b712cc8ad504d809a413233ac3e10ce944fe4c78f81186d1e1e371913e8ecf0e040e787df0f0d1b862ec86731b2e370a33ac6e111b61b8433a876726454bc62ce86d520f741ec38f47678d7e16446358c6f26421de461a8f530b3a4a2c9958c668dc319d499192f10dc20dc4997933914d22ac421687290ece4c5a99cc5910e0219a46a88ab0a65f0dc4557918d8aaa1d92370c59b0d7e1de43c88f53103246343709313251610b4997527384be49ca997cbf926562fc2370c6bf0ef2209c7a9876f1042166c2c88c912642313c25590cd192a055c1bc86e106ca2e4c3598fb109c215644d2518d8b2219a47d6847b092616e429084e109d21abc359819d1f42342a33ad323265e463433a88db86e22a4233ac6752671236683d91148ceb1afc0be8be311b2236c3bc87911ea6206499d8c350b3a14a464a91150b7616e41628675067a125c810533b9f020cf44c65339a66a0cf44c5518da67246341b88a69085a4c5c9859314a67346341b88aaca66f0cec48e53358b2203942ab84e8a31b166c35f877920fa3d4c1bc8339231a4c4c945842d169a489c5f8518d8b3641f41bc833d06724634387839503c22692624d22b1b22055c89b90cd22be1b9c3728c48a31b46345c953338dca091c2f08632a65f4bc42c88669265e11ea998c33916ed4cbe03a866923e61832995c6dd218a1c3c37b47d38dca1f4a991d32318b54ca61c1915ea3e7164435785e70bca47cc273532387c231f499192f126524cac996c37115354cae35f859117d6320421693210ef230fc41391eea65319a42c8847b24ae067499452578c1a495c30a53298cd24482991c3e126454c9e25184e0a6470ce419e8b81132a4c8c1c181e1264b1c3c1ca5323a31a2e02990c4b30a7e1382978d2f1037e4c7e0e28fb6a63b0ce45a951bb8cd246ea98dc6c30cd24a4298cc6e722bd4c5e2cd906115514c5619c8a4ca5e322ec9788446a6271de441387771002166c67390b902ae1a3c346865120fe4b1e12f92c6a62319a41f3860ca61f16742948f54a5b70cdc4cb523d86722e028c6d18d1b2147be25591ee8dc31b84822c2ed25b51a661c18d910dce48f214cc6bf0ede1ddc7da8699060e0a640359044a4b303040e481aa919f01b44674e69a0da107a719c5871cd238cc3349258a27f1c0401182f3227d4c361098f84a6171b9492353098b3a3f92983c38307294c160a48394a607072c842530196ea0cdc4c552ff905620847d852fd8756112297dc4f525f3208441552f782ae48aa97ac33917254bc633483e725e21832979c21f1e9d4bc61dc844aa5df166c83f52ed923a0cec52552eb86e226ea965c70125954ba61b88213258147a62cd91e8a5cf167483052e58bb23212971cfb525c31a4418352df86e226fa96ec59b25154b6e91e8362a5b31b942f686b4a5af167c2cd8c409a8f174c8e7863d1a8d4b5613e8368928f0cf44a352d386e60dc44dc52d18d4e0d92967cf630de54b3634992b8a5970bb467752c982ae4b1e1bc8366a58b167c61c52c38d620d8a960c76f25733ed441783072572181295fc3bd09cd4af62f3821f0c1d4aee37186b4a5730ef406084e690bf473c63d483190be20c431252b78b0612d495ac0472567010c27351aba3563f7a958c673239e4abe8038dc2a31b463413e52ad84fa4aae1c28362a55312ac5364fa79f4e435a953d1d70a294a7e294929ea0c3473c803928a908f418442352a5894e4a8e2528c36a543084c535529f8b323d24415882110664a7618b84f6a3ef47dc379529b86e21e4294cc33b126146362f3918ca52f17dc7b3529587863fda949c0c1060d4a463808f6ea51f228c945528d8f223d9c40282fb099d4a2e33986d30e3d4a262538ff6a50f0ce4522528586722dba941c33914854a061e18d36a4ff0e0c913c247244d365625385d30d961af48cb859b105620b440788331002228c16a8cab1b2a3f7a937c37124dd49f617d8f66a38b1af48cb91c51ed149ee3b7882f05f649e686a8f6688b30dc422c527780c2108a93ac06d032d49ce0ab8366a4e314bc5bd526f842647f2936c4f31c4d49ae31a824f083d49a612f8caaa4cf1f3c3fd52658d260c1a90cd219108d498e1768d910706))))) (q (q (q (ReplayFast.packedGroup 6 0xde48a94bd3902a2f4a5f0c4a7102620a471a84cc97a725cc2674b5b85ce2d2e7d0876294c33da49c44a3d904e15aa4b9c0c106190a9e33a82f71aba1ca498d82a702e2161c68992d526a6006400e8d8901f50a9e33a82f71aba1ca488482a712e60dc451e8a8f14ea292c2cd85c51b122a0c3c9891c947b25cc1b88a3d0cea0bdc6ae872922120a9c2e28d8914c2244451f8a6f14da166c21684ab25fe3d22530d10914c210b425391090b36465c4158821149a247c7d88a8494c3290c53d936b122925ce33a82f71aba0a9c53086bf0ede20543bc881d0e52442463589730ec9299641588152249298651e867505ee357415386bf0ef23d4c413881d0fde29849bb90870eca1a9c7d092d506d21844100841704b1298639485c502ae2984532842d19cd29965fd859d210e4a2c36e8c0c94c31ca42e281572706299484386a70dba2982532c523094a1b542ce871f09ea4a2c33883ef2342319a530c6e1186128f633a82f71aba0a9c394931b221228f45e98b4b17c2299c36b83710b361afc83f877906f2209c806815725a2358251ec729263644242e28b5b06e2298451e8a6514c6166c3c98d89121d2d6e394931b0d7e1de47a990b117c64b745f84b4197a22d047e1895a92e714842e2855f12e6129c26780cd134925ce5ad8c0312e63f0e25585991f61358635f876f102a129c2cd8d610e1e1c547df8521099e49648424d619ac2495a719c80f251d36761de8ff69b1b0f9430842a7a65a1afc153872926361de43f7877b113a31f47e186751b1a31e49bf8a989b1b316c5f58c79085a473a6b0c3bd1f8e4a22396c3dd08e50a9e6ae8b2b1b1a19d41998d611aba2a642cb8af30a5e0a9a31dc37920090a9e0b8922b26ee161c562863b1146206419d85bb126e07240d581ad01c21cb438782a68c772c9c7ef928b222a0de431d8b229b1b0ccc0b88d611aba48ac55e833b0e5a24bc0f090d29abb358433a833302e248ac54c85971aba4c8435f817126ee161c3bd889d19222e5c7e9928b0dae0de4647871f0c770d9c1b28671226e1acc353863b240a15f26aec675066605c454c8597245635846ae8d8d06e24c526c6c17124561afc2c38675237a14bc84281c921a135761998171245648f2679c77b113a1c9262cc0c1035530f6222857c953305c42c38e330af50cce1998b0d06662cac6b08333162e05f45938a9915c623145ecc42d0a5e129c2cd9197235a33cc40788291186125424b88a3106e44542dd86770266408254cc67515e5217e06690368e5b4e0492b82f305ea42d2199cd6106661cb463747ed8bc210043d4c68324111cb63968371153a29ac9918aae8e5b1cb43d48a990a42129c35f87791ea61e44407885f201a1fb43c8880f25ee403242fc6750ef21fbc3c8880f17da4e1c2168f6d02ae217c2cb8bd925ad2a6635f87791ea61e444078c7f0a62148c4d38c51201a166c0ab8a99172a3f4c1bc8fb695330bb43738369226e3f8a3d4c72d0d7e1e4440284a7099e030494483bd0ef23d4c40787a9190240340ab938d05da1fb69c8842d232d1ea69448791103231fc5fb91a70b363632396c6750d7e4e3c60d433386661cb43f6837115324a0a39ac1eb0e6a1ea48654a998cea0dc453783831b2244dc54c84a5263229ea54cc6cb06e20e0c297830122be0cac26786e70202204453d881d233d1fb639687ed26620bb429786bf0e021de43f78a99187a128c34784a51b3a0e0c6c8825f226e19348af86730dce30c261ec52f0d7e1e444028ff7099e0ef435f87790d960bec3a085cf0c223e7c6c84a998d7e1e44402833d13160e0c6c881e10d3244dc1ca8c3326521c3c25286a31ab91fb633a86bf0ef21fbc607931d0d7e0bb461e927f18191cb635f8a8906e21de43f78c59250a0dc435f82ed187a49fc62b43339ac20ccc54c91c3207d0f2e39687ed0795470e8e19231272610b48e2539386e248d28e1d22b02ae470a81fd03f153145e62f08610a07f05f41a3852f094e1afc3c88779067220144078f53099e4034365859b018e41fc38f82c5213538d61de84cf01824e340ab900c95334cb454c4bd9a6ee100437186370a2a44dc71a4a99a47a1afc3bc87ef0f22203c54c84a705da48ac6c88157226e15ac7ac8c3d0b3e2fa45ec85e11b2f1b9481f4c3d9faa19cc2ec8d96953345e435f8a9906e21e4440784a705da48ac1c18d9102ae44dc2b5832d0b3e1b9c61e503f880218da199d395272619d41999397207d0cce9ca93930cea0ccc9cbc42d0d7e4c4c1b88a7686670bb435f8a7506e21b2c2cd879120fe203c1bc836506c6055c89b90cd0666300a9cac67517a94e4e33a8c1899e7166c67990b8a4630dc491853918d7e2fdc5a793130dae166c16b81650c8e1c7a9c7cc2926b22f5a9c6d3771f424b54309801927171c549c25389894e15aa9c3cbed26ea31747ac8c7ea70b01fc0d751c3894e14bc8e1900ca707129c7ac5381a6ee3e843074d9d8d8617846ce537f8b2e4a2a806c4a720194df61168614a6f71b443668b58a6f3179c10f86129ac319a40b493771ac13dce0da8f72a6ef1ac42f392d4a6eb31742538c1aa6e732547e98b6ca6e312947fb536f98224334602536da67e0d8a9b5c59d0f254da60f081ab0376053a9b3c33912154d960b4922a8ceb0f8433a53638b22039483781aea6c343342cc8cf2a6a3) (ReplayFast.packedGroup 6 0x426a607c5d3160a2a246168b6f04261b54605c2d70d761dbc7b38a8b180712946044b0ba65a2c5a570cb0506e22a2256fd1870e52062c1738b5b061a055c0cc839506f2316c61f8ac38daa12ac2cf8db50e45299e21691ee91bb00749a1479380ea44aa37cc5ab10c91b762c38171087647f499f46478e521be231dc975066e2d720c5cfc90dba0a9c0c58793230e2c7435f863b18be2b0c621463b854e498c36e818b0f26461c58e92d10c762a9c35f92d123d2191c5b88337131118ee35f91e90c76191e989877b113a1c7c3238165188918ee35f8729185e302c921907f0c7626220c5c6dd14ce23740c54a8b85ae1aec54f898189464ae20c5d263031616445538a8b26022b7c5b4833713012b7e2cd86bb0ef2209c3bd889d103e12ac8668f4924e6055c0b2825f0d224a3c48e8fb114952a2e35d818b154e498c2e98a8b262605944c1833716d52a2e0c58aa724c62ddc19b898c8317062c35d92630e521dec3b7881f113a2054545859b26a60de45618c0310be40144c04ac3a4c61dec44e859b26a60de43bc8827219a055c7db4a8b98662dd460786d50b3a325429184a5249d062e35d876f0ba6498c545931302ca30145b584a703152a2e2e986bb24c630d46088a8b16ed23760b892310d660da412f836506f2161c53386bb0dba498c3bd889d192a23745418b6904260b5c14c48dd82e20d941bc86bb0ef622741b4825f22d2109c46e859724b12a9e2c89282953f0b5c36d883295170b5c36d91d894cf1b7453391872696498c94286bb0e521dec3bc907f103e209c1bc8a8b161640145614a8b8d76174c5868b010956059485c4a67a4c61ca41738fd116b64dbc7ca830d02e206642d6839904a24c8c8f8470382ae06aa36ecfc90e06498c39482a70dba1e4c968918723d2299c54581e1072a0de4391889d102620a45538371154229fc52384ab05ae21cc2ec90b1153d2a9e57d8b1b219a3d240ab842d15be164c0d580c101ca35e45764a8ba4c62c741b88a47066e2462533cb0706e22a2a46dc17123091e4e9318729054e0b9c7e88b5b26de3e54186815702e203c40cc85ad07320e5412883790f2647a49688723113a20a49c490cd17fd1e4e5b88989185e47a484446dd8e06498c39482a7230e16b446d93231d5a166c3c98edb03c20e541bc9353113a204c4148ae106e2299c5418a4b0daa12ac16b88730ba22a9c36e90a51f7e29d4290918295c32bfc5708fcd0b222bc42919183878644923c9cd8924c64dbc39486c10cde1e4c2c890e89ae735cc3914eada30e236c991870324c61ca42c98ead0b363b6c0f0839506f24d4c44e88291f9a0dc45418a4b0daa12ac16b88730ba242c45534fcd95fe43340ab8fcd23493b6e9318edb06e2292c19b891c9db7166c3948aff158624d440388210a56228c41c85bb1b0a460a756d18711b64c8c2d68d8924c64dbc76d92631d5a0dc45268337123d1e4e93187931db70bfc76d90b123313b6e942859b0e3e227444f885d1042495c1468a2d144a4d7c48447938b36498c7568371150a293448f879314ed3ab62cd9263250a42c433f91991db63ab438f889d114620a440c90870eca1a9c2908fa10b76055c09490cd12554a0e85286a525054dbe08e801d05ea4ab2991d26305ce2d6c186815701e206649915353992a3f4c5b453238e520e541bc859b24b22274414938926dd496664a8fd316d5236e8c3925911b54c76291920aa6372c2c1b88a8e91b7236c5865319874e0dc49a55259a30e16b4931872905ce3f445ad8f95061a06ec0cc839904a247c28c3c171230e48c28d2caff15e235d66ba92591add05963bc88270ef6227436a8c95219a05941bc815723494bfe060820d061d4b262cd836306d20de40ab907f0d1a15aa939d0cd259232526c9c59b0d7a1dec939889d1b25476e8ed915ea5f308347ca52738b361dec3bc889d104e1fbc392900d0c9a0de49394d8b9b1616ea96ec59b0b3a30d27b4cf6921994b4636a86d716c94a3e1098298874f166c1d352858daa1b5c55c528381ca156427152698b3616744bc52578ba619327c6c7011f1a4b52918c171263e33f2917cf8321bd47f60708075035d470e23481aca03b1ddc2e9901c969705c45a551ad87b64cd28d3c019003a03ea8d0c1030db612ac2cc90cd233f4be427b515f94ca4e22865d22f0edd3f0621683c3224a3f0440b8157100249a41b4505b84a2107a81fc2bd08093fc635d91fc9f8f06ac0d6803d01f52a6625290968ceb1b6c27b42a79f8e0a9c33a933915313f1e1538e3582e22d6a6c3c3bd1fe135865ae8d5d867625d2689d2f91e912f8625e833387fa0eea153c2a70dd60cca37bc2e71ad10a9e15386f717c22d0458a4be19a261bdc6488675054e2f845858c0f05ce1ca42e2830d186603046c34be1854e2c9c33a859b1fa20b9c61389a5094e14c45f0872924c6207c2e28b931f62313a37bc6f7054e2d0458646f78dee0a9c5a08b168def1bdc689d31b0e520cca635c56121c11bde37b833386662d061738fee92e725cc81b46f7854e19d43948d890b8a1bdc579934b24c6129c49b8b01158a4bfc82d46f7a4c61ca417386f71f2a0c343b286c91f4206642908157072a0de42cd8723113a227c4148be11042339c2168b40981b08ac3084bf1897a1ad25f1c59b094e0b9c2978bd31056227c8068fdf02ae)) (q (ReplayFast.packedGroup 6 0x1b745fd85290a6a14bc46e8aff126a3e0457848dd951a209436e8bfb0a6a14bc29088dd03163d8c3c38f8115e51e1e49486c50b2212cc688889b09c203bc49383bd07a210b46a3878712653d8e719935526ba16440f080e5235a0f8c03f81b097f71b745fd8b269d9f129c617c87d10f620a47a991ab0ad52fee2e98a8d104a1b7435d8bfb0b2230bc0728f8103c206ac0ab859b154e0e0c82286e5164646647c64aa78b361b2c5628b0109563b3c5538c94985f209436e936526492fee54688250dba2fec34c8ac5264a07842cd8af3118a230c6178d951f8210bc656887b110a3d4c40c8fdf0b7616e41bf809f00ad32b62c990e71646152c20080610842108c1de846f23b5319619d893697f74d9436e8ac50dba2a345fd8c2e96b72b9c56c84ab16b530be5798fc115c52fee54688250dba164c2cd86cb0ba61aec5798b011b2a129c7678c95084e0de41b28157185e1c3c6564aa786362a9a547c6f124dd2a365468699104a1b7454788db26612a3e46d8b0c951b209436e8bfb0b2222ec5868a8d0a4214a47cf80e50672138c5b086a5248d2a369988d91226e4ca43728a8d151e319410985d10c7a439c7b1860097f7209436e86bb11b62fec58693311b2244dc99486e51f9a4c6c90b8c649f9b2fec546c6cb1fa20e9c7e68a8c9fa3084c607863d18cd3f363398f8d8c7a3d52767c89d113e21cc410929c9c6714a473c8ae697f714a42978bfa951714a42978a6c9303425443d48258dba062c038882513021b1425985910d76166c5958e3302ae2ac410983710ede1e444078a8b0ad538ce35d836506d23e341bc825f0d921b8c391907f113a0dc442e8aaf155619cc92b4c338b2e42124c0c8250ac601c42c8818b0dba1aec4c08d91245644dc0ab93290d4a1b942cd8c331c66203c9a0856b04260dc43478693258138ce451879106e22abc9458aaa9867166c5948b03164a38cc8664981904a01c42c8818b0dba1aec7678157165630cc6288b6d150e174c16b86d704260dc43b789811ecd3b3e2cd86bb06ca0de49b9889d113e1dec5958371155e293c54385d309560a52619c563095630ca747cecf063a3a3a545c68f25992096038818b0dba209446d8b0f15161a645bc4a8b89d60cdc89f482580e2062c36e88bb152631b461b85d3161e084c1b8859d104a2de46c8825f226e4ca43728c690ce63f3494548258ba6164435d8a8b0edd1b766a48071104a1b727cfc5290a6a25e22b6cdb7085a20fc413856c9b2714f46884d619f0231424b9c21d0452008a412cb4b17c64d946b48b77067626323aac6e5048e17ac1ff86368dbb01c49b28d691ac101c60c582a700e2322a22cc1591b250a667cf8cb480e3062c7e8897300e231fc54e8b1905320dc41768b830dae0b542e986bb08b24dd47b3445985da2e0c35981710b0e15f4213845917da1b7496d4299831601c454e897316320dc463f85d30d760a649ba877b0ef21dbc44e87ef052a1b845c1930b18f50a660c58a9d04261aec0b8922b06ca0a645c14071831601c4558429585ae1b5c41940719fa225cc14a82ed05aa062c35d90cb06e2084c3bd87050ef222743e38827060e0304066875500e231b45ca89a70b3640347e981e106f20e54388870280e3084c35d83710eee1fcc38287c7060e43540be85d3185a3d9c36b86d316f201c498986491b251d5610983710d761c143e38307018205c42c3928f0356097c0f083670532253a14acfd112e6062c35d88db052a2ca463683710b361dec3bc889d104e40340ab922b06ca459c5ca429583161aec0be85d3052a364412f91370eaa0dc43bd8779211222743f786e100e11d5691581571b22097c587900d105a20043269229247d0a562e9818b0d7605f4865837104261dec38287790eee422444e87c7104e1fbc3f986e100e2097c9648b7905ae1b5c93c830680e3084c35d83710eee1fcc6db83c70e0a1ebc9379165052a024c0388755104a190a865c18b1655429616382949a2b152c68a509b8802106a844c6bb26b230b41098b0e9fc71b9c7f14973831632040c58fd105ce35a484487631f42055c806882b102a25cc4d45089831638d46375007878648648a6429986f20a62720c89f19290a662c381710dae0b5c1b8829920fe097c2cb8e409fa3062c6154fcda00e19327dbc33915f53b6e5c08339162d3ab603084209b0f209c9c44b6986722da2619c6bb1866174c5578c6d06e23da2619cd8706e24d046198a4e9b0f1dbc3c88a9f101e43345bc4c33953e20aa617c59926c2361c8af4c2d8d76432a607c6f31ec640f2605c5330a4a25ea601c841102640f497f84ce96b710b494f4b0b904213da570c6db02062a9a56fc4ab154f467c2b5419f908e45320c5c2a70316067c9318b7b15be305455389911ab20cdc5884adfa30e1af40cf818b054e498c5bd8c73152a31542538adf16220dc416b9071216231c256fc19f03160a9c62a872905ce3f245ad8c39061a055c0cc8ade833f062c0cf8c7c95bf0e541bc8ac2833f3f248c3818b02fa498c0cf8adf068e2c2c6174adf8ba61aec5828a89185a2dbc57082130daa0b5c605859118063d9a0cfcadf0e521b0415382e716b60c340cf866f21d12b7e0c5918724c6164c56f8b0b181e0d1c0be8c2f8ba61aec61f8779104e3d4c36a84ab0b3e47b47b38b170e3e15ac16d82d70cee) (q (ReplayFast.packedGroup 6 0x2dec44e880107061b8482286e518e1116617382ed22fa2c420e7c07102ca0a9c0c58c7726ca35a45bd833b13210596153818b00e2059464484591636073c176924488b33564153807102ca22ec22c8699170d1166153818b00e205946448c1d08b20a9c0c5807102ca1e1a45dc2a7031601c40b28c89183a1ae45508c430b3a22ec1768abf18be2f8c53f8b1a957f22ec553c171245522ee153818b00e205946448c1d170e22ec22ccc5f17c6116245dc16500e20a9c5c3818b0f0f322491886b31696116619c8b1a82cb22ec22c8f81054e073c17682e702ca01c44a34459854e073c17682e705aa05940388aa70d961ae458a8787094e1162553c8bb2672219245dc2a7039e0bb417386b302ca01c491888bb0b221ae458a8935128e03940f08b5b03562dd40ab8f68917701c415381cf0d6648c40b282ed05ce1b2c58a82d50d721e1c49a84a508b32d6c55f8b7508b2471236ec5d90c99073e9b286dd054e073c0b2807111763e044a348bb8dba0a9c0e788bb02ca01c42c886b9162a24d42cc8bfb16ea2a9c072855726d12dd65238371157d24d67db8b64885f14a449a41cf885e1a640b28071054e073c5b8cb8916b70ce458e4947954e251c55f4aa786724a623c3d23b15d9073e46d81ce885f4d9403882a70f0e059421791e90d722c545538b1c962b2dc419c8b06954f0ce45238b6514ff0dc45fd442f8f0e073e153807102ca35a421781cf06762f8c4b74787854e01c40b2878702e2161c91883652456128c1bc8e35154e2c541b88a7314fe46c47204b15a0fa0ce42ce8b64954f2bb46ba8afa926b14d44be4787a44a1be62948bfe885f2d5c5f18b70839f2dc419d898882cb01c40c582a7191501c60c5816505ce0bb40e7807122f62c52038c42f0df201c42c881cf02ca0bb416a86b31fa24a1a37cc18b039e05941738b190d6601c42c88a9d05aa3f42038c071039e059417682e71db510be0e7816505ce2c5a0e7c16505ea0bcc35987870b222a9c0b281cf0f0e1be42178b5b05da24d25adc59105da1acc0b8857d1a920394997442f8df21e1c2c881cf02ca0bb416a86b30d76062c5ca8aaf06e21b5c2178c6d0b3641fc7e6876f06360cdc3478821134e13dc6b04af181ca415a49ad23506722bc45ba478782ca073c03886f905da4bd237cc165039e0b9c593442f82ca1acc91841cf82ca0bb416a86b31f1a073c3c3842f21963e0449a442f8f0e3e340b282ed085e14bc8de442f8f0e1be47c6816505da4c5421793308f0f073c5ad86f91f1a059417682e705ea2b147c093511f02131419d853d0f0d2d6e7c6816505ce2ad437c81cf1f1a059417382d516b6174c35d86cb161a2bcc253887310fa07842cd817d15e623145ec8cad15c52d6e7c6816505ce0bb499246f98df2073a55ac52f15e52a9e29084e309c203bc6b341cf954e059435992311f1a0bb498a86bb266249bc19e86f1039d2a9e0b282e70d6648c455a82ed1f1a174c35d818b161a3d8c2c88aa7158a39d46324ab582ca1acc9188f8d05da0b9c16a818b1c664d2c2e986bb161a2ad42c990a4956b4d6c5ad8ab7156a10b46ca4b5b8ba61aec5ad84a71b2a21cc216881f113a3e7c56d50a5a6b62a9c5798ac5160231940ab84a703c206ac34a80c122c53e7e9278fd29f1b42f47cf8f8d00e216442e9816505da0b54359818b2196293c549859b0dae226c535842d20c2436c8528aaaa19716447e850bd82ca0b9c0c58f9f161e0bb45638f8d00e216442e9859b0dae226c572842d20c22c9486d90a58ce2364c17a82f30d621a9c07780232113100c3184f9f9f1a01c42c8816505e61acc0b8857d1a9203bc7cf4fd18ba63f3635d92e89f3f164429e91f49f1b01c42c885d302ca0bb416a86b30d76062c9188f8d149e2a1c54986db0b3212ac4398833103e20ac7d893411cea24827c6c18b0d76059416a82e705da174c03886b324623e342c892e89f1b16445638b030db62c3c2cc84ab10e620cc40f882b1f62433449c8e7582ae039485e4d498b22139c0d78467119915b62cf8bfa82cb35242b6816526ca48f26a4c165031632026a3c6e30d6a31262f5913c97f712ac3c891ed101e2a3e1bc91a90ad52a362f682450c6d15b62b68165162d2a0e0b8836494eb14cc4ca456d8ada05949b28d6917020cec4ca4a63877a4c9a46ec3d509cd15b60b2818b0ada2c62412d0ad09ed15b66a4807082cb209454688dd02ca14a429a852f0ada166c5318a83123a3e0453a4a638d961aec109837120fe1dbc3c88379105e203c1b281570ad61a3c37886008adb20940b2852f0a6a23745468a8f0ada298c7c086992471298e34c93668adb166c29a85290ac61aec54585ad12264cd407291ad077a4d8c1e88a630892055c21693590ada0c1473a4aff8d2615aa547c6bb151d059646e8a8d104a05945568af18b361aec1b8833922ea41f43c8863d06f2203c6248b9282cb2374546882502ca10bc19c869914991e3e488833b147d10be2cd86bb06e22bc40e49084839f166c35d817d06e21dec9899359210a20dc21785b9013e073c24d87dd0f1d05962cd816503c22bc454284ab067230bc52690e7070641143728aa895e3166c36586bb04260dc43bd8705262641f444e87af06f21c7c1c88649214905960b29365126b0cf49b341658ba61aec1b89313067a05944c148dd904a) (ReplayFast.packedGroup 6 0x46a61f090c4a05b0ae481650dd8e5643728b8c66b22e1342e3348d0a9d631994758517f8b0245fa62fc58718bd410633591a89aab160c6aa4d838d7e477a425c04d208111de3958d8288eb11dc38a847484730c6411c477f8c46212c3bf4f8780ca3e1a6b8c5b91ae21c8a92cc4010a96108a927c6bb0ef549160658cdaa4871b3c29686f2a47f183495e90b4a47b0bac186523b8aa6451a91cc36f0ef53f1625380cb099e3f1476852358aa648da918c061022a152c0a8522985e20bbc2f08755216a4cec71948999132435a90bc59b1fa547f608c911aa3eb38cc75051f1821a0cc28f7c6a50d4e02fa8c9d33f004603540b684bf232547ae2f283d90c19000e0498002a3b74d240d451d98656092c30791c58d621a8c19751c38486082a416c6cb105946f631686b49933078c64c51b1894e13428d7c6e50c6d46ae0898152a353179c110860ea34b06c40d680b11b6130de96b8c3718b9467e011816d268d466e25e83baa327043c05f4bf18dce2fc28c3c59d10a9460e1938c5094cb29948cb517f8b4a03fa851d34515391c6e851871aa2fb0f6425b84e6a2f71b8c8c95167838a0d928b1c6ff22c545961458e52a2c738cc8714c5f82de317a871c4bb21c545361338356a27f07ec1404dd59baa04d40928ddc9ec3099c7b0513d837a0e5286ac1ad0362435405881bd008a028c873c3ab0045436e1b8836b14ad223e1b5888ea1ab00840de84338866028a865c3b7088542f6359830ca14b0cc40e0832c97231c8c7e98b90a0e71afc8bf482d8daa20b27e8c6a31636446a7e0c4f31f0d3ede17290e29f5f0db48554f9f887611ca153c2a72546304a7c6c16b0af13da63728e330d693d8e6b684d29eb30ea47204edb866202ec35a4ea18dce464a73ac0db0045390617482eb004538ce1778e3289ff142c27f86b49c6b12ec6394e3385e2008a61bc59d186d30268cd8c089b8b1b9c25f82f10d6936d62c88f4f0046037427147258e4a370c634859b18f5365608a832a9aeb038c1884d618d660cb265ec6bf197935662978b2e97231b4c5c84c0997fa167c6044565a4d2261c2cf897a87f715941fd4d538b0e35260b5857c816702cc05a86b491771b2c45d4d4385e20cb2656c6bd10a9324e38881aa98e7161c2bb4c5f898615e262cc277070a05a41b34c438b1a32a261cc0710b1a067c290872b1aa530761b8930c97f714b44ba4bd9985626a42938c5297af2f5c292853312252f5e536852d122121966ab8864970f1b8c3194b5b87fa108a5a5c3371351067e0cf80710a9e01c42c6872b03c62d2c2e44b298a362c6e0e1851495c306ec0d54a7f8c7a2c8a432c58d07b6127c7f484e9096e21943878c9290cb16342e681a1089611d2416c6d318991f5e2e9864a833f259c3eb819f105a4bd4593482d8fae067c1738d6923d51f5e38080710b1a1cac3eb869f0e2e0bb417382d50d66174c0f1819f0d7619bc416886514fe2a4436584a70e823d9c51b8811235d29fe2e986bb14fe129c57083710d963d9a570c72b03c616345708ac491b7129c2528c348faf1f5c0cf88db12ce2194038872b03c6163453f8fc116362b145a6833d04d6253258dcfc10e56078c2c6833915c62b8619d826b126d29fe5bb83391619259e038872b03c64c1a432cb5d06722bca3ebcf9502d23e82393c49f0a86426a34cc6cf19751a564b98f94833f067c34c869f00e2163438086950cde32a234ac0710b1a1a540f1872b0a8641ca34ac2ed05ce1a7c16a86b300e2163438081e30e561c5c3938c2b105a1a545578c5106e2490c13589a68d2b01c439581e30d7616342e988bb10ca0a9c3a086951022203c26780c1225606ac23881570fae4372432ca93163630da416c171238615f2393c72b03c61aec2c68af516522c0c56385d3094a1b6c34a8807093e09ac86e89390b2e3eba34cc0710d4e1a620cfc19f02d22f6221bc5a510c9067e21b819e8adb2ac41098b2a886f01c424f872b03c6163421b419f8ada1c9c4168ae1033e31445fb8c6d094a0f0c2cf84cd1022209c2b5815717b1067e038872b03c61aec2c685d312ce29fc7e083c3152630dc0cf8b0e94ff2f945ef8ae5054e167c36a8b5b260e2d3a4b3c07103c616346b4936512ce3f041e18c37094a133440b87f325f245324b3cbe517be259c5a7859f14fd2b86038856d0e56078c2c68171170d20b62b687270d76301c6148bd70ba62f640ab817118260a9c2cf842d1eb220ac41688011956097c6c88b5f15c22a7c4bb8d6915e92f66038872b03c616345c3d2d506d206b400c8dc50731067e2528213033d1c9e41d80708adb1c9c2b64b4b82d24c7a2b6cb4b0ada314a51eca3d0ef12d6e54f82d710561a542b5880502ae3164267456d8d762d6c2b68b7595620dc45954b5b8b3e01c40f1858d1ad24d9461589a914fe2e5a5a5c8db18dd2c6e1b884a51fee490c1de898f093e2c56030855d08492afe36a88250e3d29fe25286db02062b8427b8157103e06ac4098ea091771b5436b8b6c8e4f01c42c687268f0f12ac57047398daa167c2558db50e3d1c9e0f187270ab641ca171c2e30e711a663938d4284d7127c1354459894e4aa2153c4a70956301a0e7c33d1321062e2c884e282cb26442968c3880e301c41538165031631dc22c8071054e05946398a95031631dc35c81cf16220dc419c877b0eee)))) (q (q (ReplayFast.packedGroup 6 0x253a024c47d0092164c07c54119c663492a07c6e70a315036a06940f136203344d5540f8192032c515540d922223c406889089f1b161c7c6540b8b2611ca739c24b07210d4e1a98e7308a6388a1a9c455089e3882138c35304e150260938108a80f0e746cd540589e20422a01c03d01f9500602280fca7ff0b0c3a453fd9f124fee3a5805a9d370cbc0de80be9d273a4c74d4f2d957a29141098b7a99bb129c66e85689cb735b48924dd39cb63cb46e953f9877a4a229c0c3dd27014fde35c9084a7eb0dc403680d1032d4fce2528525099d4fc61f091789da30f848ad4cd799ae3b429f7c24d08414fb691c889ca1df1aec8774f6f8cda3dba9f5c6a70d6218c29f4c24704b54f9e850889c9bff18846ff51a38cd6468a9f2c6b10c214f8e20b8614a2af1a9c8ab53e19c2617f470e53df8ce240726f6cded0c9237da9eec4bb0afd4f6e334860ca7b3088c6ba53d781b2043c2a08150a0bb163c1f3905d1a154f562608d00a7a74b3c86f53d1913630fa9e7d3cd04e64db29e6c02302f24d1a9e4c277278701f415753c18bce088468553bf8b6a074a22dc45b15e94ece59593ad1855430e491893f01a223d24ccc63d134125a61c4832c8d6f1b0c36384c794fe2c7222dc3c315c90bee22d90c30c0d07664b481d92766132c9e180cd27921b0c17d899912f90bee06684c70996148417d86b713330c0c9e046b78d864efc4cc42fb8d6e0bec361899aa7931b044d453c38d821b1c59586c70d82433c2908533279224aa4b4d3b30d8a1b1c9e181372766076429086c30d8a1adc4b4896f277e25c4812c30120494f2e0f185c88c0709dc6c842fb8d9a174418182fb0c054f2649781df27914f0e09b8928a767148403080c127654f061808f84a76f01849d9c155036a0542812c5d1060647ea237c46f0e6d144e2e8902483b34ecc2898521277e4f040ec93c28d2f1a5c34e81b9036a14620ecc521276e07649e4c7130e1a16a42e453c18d864eec29993c11335305e60b853512e14f1e297853313254f0e36086c518561b0436393c3219e2c629dbc6c30d821b1436389fb27824edc48393c5940203344e953c1a77618f49e04a758a5e29d29e1c6c127594f0629989a0a77f1a5c34e93bd88022ca29ddc6c30d8a4ee660f863d18454ed629789fe8a274ecc29086970d3a144c08985188a274ed403080c10a2605429dbc6c10d8a1b1c61580d116554ed634b869d04dd4ece29080c10d821b1436386f11606301c06680d1130a282c03093b183c205529d7c53312f94eb606689a89347268c0668b2494ab028452a53ab8dae0dec1b790148ae70edc2b9844aa75302cc01153a7837e15da9d2cd3722d94e8e1398368a743089c9cfc66b0c1d4e762c783e709c147d68fa8022a2cf06fc8b3539b89661b9c08a851aa7331b1437f85830e2d4e5e2cd91149f531b3c2cc8fa8904b1b544128722a72b129436a8c950b3a148c41253938aa613a29c8c591260100de01b807e99e312cc678538fa086162429d938d808a13829c3c37b05ba0d5a81dc4ab20754e0e08a8150a70319a430a537f816202d42bc53778b22139a9bac31926e9313662689a30a4e30929bac2c1047d35863528d609e4b1884160884e82b7027c0ad4f23848e0952774c58f09d13b9e35e877a9dc73b8c7738f230c463cda771cf251dc618747744f258c42187c79248958d062254342535b849e4d6a6eec129027204f46ee5373803a03d29b7c0b301e94da67de827a85930a2c15982c8a6cf0e8c24383f4a6c7153c8a3535f85ba0d629aec339126d3cb609981c91cb63cb29adc3250721295615c8a552059029e70d8e0d1c1e38540538e168ea719243a953598eda04129aac2b3059d0a7e83c829f041503ee01c80faa6a70ec42024ca585ca010c18647ab8c3e1eac3d187e50c7d0866310821907e9004e65283f5001a004c3d05351892212142dc529f8cc64a7a9a4c2d3268b0e4c38782aaa68710fc6505341815e047299dc11502a54ce62cc85baa65f070c28d532d9c82008c06b830ca653018492c44038bd6100c31b5189894a14948c484cea64f1aec65d868b23f54c8e075855709c94c7e0788fdaa6371b34339871ea1e71abc879857ca007400c3914d519aa2245c2978910a62b29e454e85311241354629a853314e1224e37e86651aa108e618c823911260d02989d12f04b54c361b6924ea617091c19553019e9e138297fc1db25eb0e1c1c852e985a6397296dc22b17314b462208576a59b12fc28d52c99e960952961c1e107214b0602390e688c3118425047d98fb215aa80ec6bb20394ae69a380b700450c1642088130ef6181c18284d08937028424d4ceb809633aa166c0a1059a126c3ee87baa267113c8994897891a225a6d4c3b11f2e36a42f48404a553121c1d183f2841309fc13d82090cb14a8e32a86829a57199c695529f8bc6196a6afc6630bc6357a8a0c583228143161f0866b21894a762f48cbe895f029425784f68eff123c0f4877ea533109c32c528f82ba4332578c59115e102b605680a5099d4a1e2ab8d3ea50b1f541ab4e9386360c6474952838b363b3a8efc55723bd49e616c8740a4e70b543a04da19b4201623a1c7430de5495e420885d1af6495c106825f055549be2af8fd8a4d319ac82e8612a4c732fc13b92c2997f199c65f51df87c23552886c39d2219) (q (ReplayFast.packedGroup 6 0x384470981d30566387c0fc8285050e385c1008f4b1eae09f430b8e2b0c8a009415c867d1c1a12440e18e26856700a470882d11c360acc71385b30b6a389420c8e228567070c0df8e0d1b462eca0fcc029058e00446618cc103f218bc71580251c1a07040e1877083f309341248f4b00420aa4202840f00c21044205850d1a42397c488400d858e0044159800d1c3e09740fc8dad211e38aa006c2b31b8e00ac84c804b030240d400882d11c360adc1fd912f1c52185c1678e27091a41a4006873287f70b1c12e42b3830240d40088029049a3844709908f1c560acc70b82011eae387c02882d11c36159c142827d0caa388403484870e9d0b460e081bd038a38346d191231c4d060600887450f6200ac6e38029049e09347088e191c2606047a58e1705670acc143842a8303093c70c80291c2202748478e2b0c2e0914317862d1c3e20f416893551c360a1470b81c1037a071413e86571c1a383c71386451c4213cc1fd402b80ba38641258b9d1c2500463218dc70022092c70c8099030200441258313206a1c7497a40118c86371c1898e130056016c3a290350d56386c3218e131c520b3c7138dc70056090c18987df206a1c747088011226a38343a581bb02221e343d38e0f0216211488b8e231c4a385c6d7841322aa4f844cd471d836a06cc70687691c1d1aae0db81c1037a38443d08e0c8c8700a412792f487eb3e243a5879c859f070c0e281b91c1a0044708413b836a04f4708412f9c4a04bc09d81b51c210b2e09c8e11036a04260968e0c810b123c24282cb1c3d009608481b7037a07147088e0f1c4e02140328127004a371a084ce1b058a0fd4014824f1c223864094809d06360b3c3da90470ed2383c38e810887eb371c0968dc71c360b141fa8e11036606e47078e2709221aac0158e130496190c04c8e188d5706cc6d193fd17650fd60088e28810b06f40e28e0f1c4e019404280258922093c70c82b9013a00948804085838a389c24881bd1c1e01946e38097010a3f041fa8e1e810b021471440119c360c6c39f8e2b1b8e025c3558e130056216487c8e0f0e8a1d1c0df90350f32389ca04810509d613cc27780111c3e3894317840926a6103470e8e212266388a3d0c8511c1d1cfe6e380970e7e383c0df87719c361c74713473f9c36371c3558e1300560c6c42c46ab839239ca321c0ab00ca0c6c42540859b8e021415f82c50572385c70d8e19040206dc0e081bd038a38447068e0f1b46389c093824b1c2600ac87c88590e8a1d3418990350f9e09246d291230c2e13bc70f8e2508124f8431f43f580ca3e1c3dc84ef005a38941f8c4091c3908661f8862f04310fc62758021080a086610c8e1e8217026c09c93be821306fc7134059849e0e42014ce29014e00a470f824d1c260164711810902150e8e18d8e0c82130e8c70e80291c3e06dc70d902d06360422085c4191c49042627881090ee61ff444b8d98805306d46cc8e0d02161dc43de80a7036e386c714824f1c320c6c0148e2502622112085c1b71c3606cc6d1831b0d55029e0538e250216098e2088e1e821740b470a8e290c42029c71284171c3a0e740dc8e27091a0fd43fd900b0ff23e2418e823d001e222a053ce151c520e8c70e80a71c3e0e740db8e1b037206d47138e0d091a0c7c79240a78f56042c70a8e2907e2387c1318e17057607b40da81b9036e06cc7068e271c36383c05384ef063e1f7432291028217042c1d1c4171c4a38a420a840b1c460fc470f410b9c523854715861f05860e8c712873f04a23864378864310a6409c9ba823b02161e8470d43a39c5210642088e230746387a3d5c40f1c451cfe70993e10f55016602c83f117890b2e2068e2280530adc2088dc7013204b4014410989e204c40844263836e386c0da82c1037206cc7068e27063e368c355877104c61cfc8058e011c2607ec1288e1907020d1c13d828505951aae3558ba588223892085c09d1c22021411f8319036e386a005c04d063e002c8349091213a003c120400b8012002c08547dd84824064882451d890614723a7c2b710451cce1fa87330f3916c61d78d9e87e718847144219838a49b202cc39d090201641f981b51c1a06e493640598bfa00d43fe874f0ff61f3c02c8dc7043238642d8863e80b3026c02c45b1a0ca120402880a1174a06dc83482b71c3508661f88e25082e38741ce848104a2384c9f080350432093c70a43a387e2389420b8e1d073a38ac1d18e1904a21f721f8d2671ffa42bc1f881b51c1a06e471385b11b361dcc37881310fc214e2857c481215e0fe2933c4811ffa0fcc857c4f1205b06d47064ffd8ff23e246cdc1b9036e06d47138e1b036638346d1831b111536660dc8e26978b389420b8e1c974b185c0348e2100ce385c1d18e2b0d0f195434347dd8c3a4f846cd92670c7d1f4622e932a8f77103c70f47a18c3e002c0e28e2709220ad402787a1215e3ff40f381ed0fa20a1470b867d1b3209ec322835f25a9126e30f93ff0002002c5d243559c1a04bc1aa43a3a05a0ae424087b50f621eec83287eb0fba366c5e2849b07360e8c322844d088a3882a0ac8f911fe14bc48354139f2a3f6c98ac04301ed1c9639086cb0e493a2629985351829379e2978a3e89fb141c27e86b48a1b143428882049baf375c6f3812d1d11375e09f8dd69aa3354498a49499292) (ReplayFast.packedGroup 6 0x9e485a8b328277099c16e837b06da0d5a097c525241504ae6498398824f0db4567410b95c2052a084c66704ee197a083c43f167102ae332866d00e1029e388870f00f611ea04ec6bd14c1026e61b871e811b1ac4351832c811719ac113911c81133754098813f1ba1021e0438ef7051e3b52043c29105163b4a015c711036100a6230841e804b010487340138cca3272006c00d205d004610183230491003e2f18612801b199c158400b889611142c28578801318a48de4005890a0b148344001800a388c01280010906389c004808b1b8d00260088e1f174a003470a80051c4600042418e27038a386c0e18e0d063e06e470881bf1b4600942db812b26b100060028e23004a003470a8013005238440008dc70012002c70d81c1037a07147068e0f1b46389c2da8129001e389427781d1093a041c0c182c30ee61f8429c85371dce1b2c7f5400f8002371c0088262801700147118025002600046e38009005238440088e1f001a385402782c1011a1e340058e0d0386389c2da81d3082204ec712400b801a385402780051c46009400482c120d242740088e1f063e09040078411109604ac7124009800a388c01280111c3e003470a80650112383c0dd81bd037e383470d8e27001613bc5d24001805238440028e23004a003470a802b00ca00040048e0f037606f47068e1b024e216c5d8402b800a388c0128013001a38543a482c11c3607040de81811c1a383c3ce8745206a2242014c0051c4600940068e15014e06d40db8dc71c1a400470d40258136027c01240138c2e004470f80051c46003470a802b1b8e00a4708840b082238a470e8e250c3e16dc71580130022387c0028e23001a3854027808726a613ac04e808d10461eb44048499089a3e642b185ab0b46389a04ec0111c3e0ec40068e1505820aec70d8e17037a071489c4087800a388c0068e15009e38841a9839f0932203440588090fe21d444119133086a0aec15a8e130c8a385c70c806783f60a7413e402b8056003470a82c1046e386c0c083f50d5500ae30b802b1c4a04bc0b38001021100ae0088e1f001a38542048e291c3a02ac0168e2b19d6004e03380691c2e1a1c7104011800a388c0088e0d0376383c032800d1c2a013c0da8e11013e070470d82c1038614747134011800a388c240800d1c2a013c0088e250026384404f802b09e6389c0e281bf1c36383c6d182c1063e0194834884b20ca049c6e384171c5221dc70e402b810e001471180131c2200ac70d81c51c4e16d4240809f08620fe2043c00d07e63852015c0051c46004c7088481013e003470a82c107e6002a009c0051c4612040068e15014e06cc0dc81b71b8e383c7138e1b013613cc1854011800a388c240800d1c2a13c40088e11014e06cc0db8dc71c1e386c04d830a80230014711809f0b6e04ac3b6812b001a3854a0282d1005500160088e29000a371c0068e15002638340e08e1b010e4dd2009c0051b8e00440098e191c52003470a831d04a2384c0f48087047900463d187fd1c5200146e3800d1c2a106420784151c4a387c70e862122a213b427880111c4d004e71480051b8e00a4708800d1c2a0ad404e8419081e10547128e1f1c3a18841ce8013021612343d18e270ffa070c1fb84f11c19021e31087ba8023070c70640059c52003470a8011012e38440da81b3036e38347078e1b063e0b2c38e835b1f1200149fd40118022003470a80871c3e188400982c11c3606041fa82d0810f0b2c0434181836e070470881271c19021e0438e2100d200440b38e25030243ac1f8418180d2003470a8745213240d47618e1b038206f470688911c1d059e0068e150116389c3ce8745213240d47618e1b038206f470684ef1b46041a043c00d1c2a022c008840d080e04bc70e879d005a1d143a3874d06921e643e780ab1c56042415d8e170caa021c3404109825e003470a804f0e76019470781bb037a0602055c2c30935021e2008617080e38742068e25240a3e5c226849f08be46ec04381fb27c2190491283cc810f158c141834702ee383c2bc81670d6602ac1b281c11c1902167de82828023021471580870116389c2468e1f00221d143ce840d025d022e0068e15038607140dc8e0d0212386a042c0870116003470a8491010a389c0e181c503030d5470d410b8116003470a8621091a08fc71381c3038a3834015c31f1c3500468138349206a022c0068e150022185c6e6823b047e385c0f3800f0056383418f8e1b036e07147088e271b4a13bc2068e24805706ec0e18e0f1c4e122471083b10caa0a0c225834710cd004681a87a5010e003470a802b1c36004471381c303723834084c6391c2100ae0db81c1037a07147088e0d1b46389c6d2848909d64d4c7104011810e022c0068e150b2e122471083b126a610341aa81bb1c1e3dec89c86451c2e07b4138400d801a00447088029036a04246e34011801a07240088dc7049e04a470681c10721004609c800d830240d40068e19049e092c7148dc700220b3c0158e1b1c4e1d2c3c681f91c22025c0e9810b0b5e16cc7118e2509421034209844d1c3e38749f0910c83f306d41d1871c801b003404e8099004b38440148dc68023060481a8011038206f41688e0d1b46387c01281071c5608646d6400d83021fac81a8011001a1ed43db90990f1a00ac6e38029049a))) (q (ReplayFast.packedGroup 6 0xc1a530c505037603fa0e7c1cf16212606353869f130128f68bb917293f30dcc1b78aca93d71a9c4c0c6ad0d66021244bc9eb112e272a46ec4670af9225e4f5836f159d02f605e817a912312ac2cf84f491170dec7e9488196d22c9a43bc4ab25f640ea433c0d901d2008a3a4c5830e911bee1b986fa8c4b1b4c31242698dc609a205bc2f1016d0c7e115831e90cb1b5493042c988764f52049c0930591216e2fa8c38833f17d40cf48598a9e21923d1c5570f451cee395873a8e9b1cac3a6429d8dc60a72429c58f11b921462a0939a88071b8c201484f8a7a348a422c583199520f60d08ce8906b198c599483189664e3a411c6bd20c520367ef8b9090170bc476d47c38d7a1f0a404c6b922e911de2a98476852b1afc14a47fd8d7e2a7a3fdc373199102e600b80b88fe316147cf47eb8dfe438a135c58b04d50ece17792d887530ea41d984e68fcf010c7eb47e181ea03e40228d548fbb076c1c847c186520af2311c2c30c451cb62c58669093e1cb23dec3c30a5e4e923ddc59101ca155c68f45db8b3a35c21e5c5d10bb60f2a3dcc59d0f6f0dec83f47b18d9a18f465d47ada19a060c99c47ab884a220421147a585a60e423d1c0e907c613920adc7e702b51e862f0934e8f331af466d478d8d7a3fea3bec5cf0bfd1dce0e28d048ee30f44270476d93021bca3b4c15d14791c0e25390330ad60304381475b88024a9a3a8c6bd24891d3e20086e3096614523a6c58d27951d266aa87d119951d1e33690e88c5318a46b147458376147a39fc3750edd1cee2c492348e6719ac169921c86c73d2c1b1471d81a2134a37dc0d103211b761098d7a8d57180482485b6811f0ce45c7404b991e19cc648402780c6012c04780268c47123c311884e81cf039c7ed46258bb219cc31246878b563e32340c37500da3d7c14d467d8b0e05c49c24643887e340426180f7008a00f475846418d0a196231cc58f09c118a62e38f730b9117162ce8fb08b6f0b641b583068b6b417c6bc45518aa21bea2d1c0370295159e40788290f2220dc0c6c18d0b7514e633292908a6f0e0c1768d088a3b038c68a400f8cc6003a286ca530b8a297a279c21310821f04970860089e3041c357934289db1afc29880cd09da1afc0668b7289df19cc36e44ed8d26336a24ec08d0c65126e1338cb28933006407a44918bc6041c334800f1d6200fc150807a891b503c85d81191b7112267ef8487913a1f544148aff06b1120e1ba836f14bd120635e920c88cf4e9c0bd44659bf611446fc44639c5a3a7a230c019003a03da22fc0ed01b6312221ac72b21d110ce0d6803d035510c6021803f035d0fee64f92a887f302d48ea405980b20caa1fbc36f19ad0fd63638e4108661ad2134c54b04d10fce2cd8d8a87e3166c3ad856a82c3197c0b082ae879b199488943a3804209ea1cfc5290d9e12ac7a48599105621fc41086f3073b187427a435b999e18421aac66704ee0aba1a9c54b1d5902de1c1922b016e0cba1a4d23f257a333c85a937c863f4f947f7430f8c221ac4187430b87d244a2170c5e11b190b46388847c859f32945cc42cb81da0c3a159c40105650b063468cda8567091c31a429d8bd64222143c01f003603d2138c271019603344e8427193fe03245794205840a27e40648ae8840b032c06689c8808f44b402385330a6a2ff2100d3c7182d021e0438e451c7a0a1c72141999446032459540a58e1e0e4a023d12d008e3102024c49f1eed011e8968531180d00ae024804700560804044402b809208040154049808e08dc8e2832b016208041388199033a0e54101870f0e0e1c340df80a50dce3edc69482051f320ec401180ef008a010c02440a584e2066402382011a0a06fc11d8203065644242b084dd048e4d4c05242919862167462b4271840202c40239109037e05ec0d982ed040608ec692832f072a1b9439593530ac21374052c41f09420294131d2dd18b502962cf859b27a1011e05280470162055c213832b046e098c0bd81b305da0e441ca8d250e1e1c442b2824b05a62e647fc898d01ea03e400d804509c2110c290827108f9098e0238201221206640ce83950e1e0a4407680ef008a010c00d81bf0656091c14e93531f32098c024c40d00910a761958247046e34a46354291808e06640df832b072208040588157084e08dc121824b0046439c5cc898d07621df469485210aca107c138c493106a2652023c04704030cac0d98058808f011c015c0a522120cac11b91c503663f6c1ca87070e1a1c44138802b02f60bb46c88d250402158445b83e309cd00ae3888237005605842738561005234941fe8f9900ea38ca138c01f05e23a842218d390ac1011e02380a58e560b82023c237008e13941319109062606fc2b281b3014a0906120899712ee148c4c240a59c063a9478e8e7b1d8e029404b8ff4808f011c131c2370dce06fc28c40479ee2011c7cc8422808f3dc41d5846308ca119c13180471c6609c2131c25d04c609c619786e526a6108a131c6ad0d3e0bb41788b45036205ea120c241181625b2120c52f1d7d08ee11d8e8b025a37a211dc1390252377a11bc6a50d660cba10cd1cf0bb220c2101cddd1bad07e625a86cb1a7e139c29083bd27a507b6259939c83d30dd491141e786ea45820e9c3db1dd10746335861283031a8c3528cec82cf19c494f413f8cc6) (q (ReplayFast.packedGroup 6 0xd1c189833d06e6266c1c18d09244e37346418c9b8d7241f484287910ef6073440c889d222a4d4433d8c9a9ec31d8c1148cd30d8e0bb438086e5048e0cc405c869518920af48d74e77a3fa31226cbc2e51fb639dc6a34d858dca1a0c3194005942e2f04002836f0d72361437282470eaa365c030805f133638cc19e8331163a334c5cc80b91a8d365e1238c8727d2096416382d3041a3d845514d8586de321c35c8c830bb219cc2da8cd31b0a2c722dac5b5190d361663a8c870d720cf44cd8cf927da4a2a2dad01b154509061238d96800b285c2da8b1d1fb603045cc82cf05ca1b1c63a86f10dfa0c4c669821d000a090431580b9070e4712002ca1717820dbc35c8dcd188a0014981899a800b2c7447088e3023e359419f8c1f0f9a1d1c6b78839113e16ec2dc8865039a00122dacc7517821bb437886b9067a0b644cd806119f236142e786b12002307c2da8c450a964cec68481c906f235ca800c6af0aae36643d18151021a18aa2dac4a501a216d27fdc2471feb0e1c7fa4d8599f201845e0836f1ff6096c12c82d31b7e36145514ffb99f23fec7fec2d325fd2a7e25280d1153e133a7fdcbc106de2a8c7b28d8499f3165c2cd8dcd19f231826c2c6b91ff6196c38790851b0a41f27fdc6b90ce24f9c88a4ff582220caa6a3c97317312b0e0ab8ac288bf34b41738f95043a08a466a86c70e020fe47f58d4708be17a406f80d71f893fae1fc92ba9fbf1c542704fd7897a351a7e2c2e71f2a08a47d08d2d1f8302c407b4fbf870a4db27dbc3790245121e1b7837b242e166c0ae84868c5312cc2c486289f5314ec5ce46298a7618a27cfc375249d34e62d28d389ee303c47b891469f130dec7a9908d1fa6165c9af815722813b6e1698ec38e5642023a6c7730e99372e1de8ec2987305748d04843842616da1abc2d304463e546578da507320b541bc80c103920d5c0cb825f187111962598d4688ab118c09684651086113c22a8dca835f3b6c0d74f879c0a04b47534f739c660cc27b8c0f1217934be2408d2f0c09216e1068d7a8e8f12942928bd28a731d1c29c885a8d57084c35546998d9e129416e8e2f0d313d7e347906a908f0f0c3de868b0d1a211c2ff4d87a50245b2449c5d920bd159e2998750830f164c44941838b32061c8198d811022060c6c34187830e159c9c442af8cda01e41574f5785ba1b444194f258f860c1a697c20d018234ba78ecddd25a2008a77bc62b0d693ba606b86949dcf08744b985ef1bf1059e12f81669db706cc0d84e8da806008c7a78e7587aa18e26e4c0ed1ce911962328dc89bc3378409c8e8c9dab04a402a4deb825a04a46f54ed3894a1e6274ec72b1d393b0e96786069d7f1cac83a4ead889e11547254ea3904e4a3a750c5291f513a7e1b787689d2b1294411429b80da0a6a745c527221534ce2c18d329cbf0ef46aa4e4580f219b41584e43894a38be94b8ff695070b9c5414cff81e242f49bb4cc58b1233121e6c3cd0d5e33fa716c525221538ae13c83689c534b4c5198375139938964de8373146d37ee1b6836f137d35966b286b31c4a37ea713d3690cbd168e0dd85a29bf71e8c99683d11bf538961748d649c4719a41f3858f2241356e1f085551f7e1c3c3888d5a9c4316442744e1f8d461a942aa8cec9c3b032c9f94e1b8d8a02cc26c87e695170bc46844a71951629f42928a709c33007c7ed88871731003600682a89b3f4d2c6cf8b0494ab121452a4a5194560dac5284e1780ca413270ac15d1585384e1c1902e9c231aec35e8c209c1f153c706c58909d1380e7a784e697e30f0c85f424197e247d2023c04704810146028848f20cd380643384e48b670dbc2d94df98dfe37e26fdcf4f264537e635a8ddd898637726f4c269097a46fa6eec4c10045118e71684631c5e11547514dd78cda012268ccd190b992ef658c85b7177937561b7836b13a53746333916a8a473d446408c530a4630aa6e6cc750b3a31126e3c33d163936be19e8a7e9b5b199c2f882750cb53696111831097f714945fd4da3898602fa6cfc59f15f1366e6cc915b0e2a12cc36286fd0cbe3ef45f088669b3317bc2f88866809f166425590cd267213dc0ab81c90202071a026c04d009e3a526c6c0392751362e0ba8d718b5603fa4d7c36b135d34e625d85189a531a9435185790e2a196a692c3391251348e138890501a224da68fc37514a127764ee833b120133366668c52919b233468f894f0a4a250268fc5270a662db2466c93f16a214b45af476b879e1fc223cc3c3243241aa239c4790ed611ca3a4c749108a155c2228287119933be13a85f1238533ae13a820a99af12e407a4ccba73a1abc6854cc984860962661c55703a533062f8820a9967155c6ab4ca58da6166c3914c9f839614c47e24c938d7648ba2d9c4a702ba027466d85b307ed2e465c8887c98d7152c99d4c3980d60aa260bc52f2065302e10289c897fb2c142978ae8812b38cc01185f119dd01ce04a8072978b0f740074bb3818248c25d8c01f003603f23ecc15d094e1f649af448982ba12225d2cf992196146a228c21b044a008a0c2c18500050816102896b01a224b2039c45100e52e762598d6280e711fc0394b91902640ca5b4cb69278a032c0648af496d325dc48380d1127106660cc89a896673d4c6e14aff8d620bc49084ae1990214c46154a9fa056) (ReplayFast.packedGroup 6 0x14bc0cf8a1b03960cf40658a7f05ca334c7ed8aa928260dd400f80b70162159c84284811b2e129c2cb83c31eca319c9ee8f9109e23dea0cfc739000a18f463c852f00221bac3e089a10dce1ae419e8a7f0d6e0b946698b99059e3f6c70c8695155203040cf8c67094e2f8c66d836d178d067e55480c1043a083437f85871dce16c487f8c8d033e38d48049007178e165c0ce8f9106da32b424984748f83152c03081db26751ce68008011800a18f435c80110e72312c56f89a10a5a1cfc53f8cd317320b3c7ed8aa9043a1f0450d837519f2308c7a78dc720311f067ed80c119a62aa439581e3263e4c1c6118bc7094a0db466d473f8c7a0b6a39cc6e5048e206c39c87c116011ce640d8ffb0dca091c3aa8d97126e14b439f817d00221ae447487390fd62c32474d27f0dca091c3aa8d9702fa28f457982712499206e40d8ffb11230cf44c1481b867a1bc47fd800524fe255c16c873f06e60bdc0be82470dca004436586b91c8625d439c898d0fd712ac37287eb0b3e1ac4805473f848e1b94008873f03e227443e0c7551b2d1cfe7fd801103e21bee19e89048023001431e86b9112231e462585290022268437d81cb067a29fc6698aa906ea481a37dc0050c7a224400889a118f2312c29486cf1436167437d8a7f1fb64c7c0608c23094a35e440890351b011bee002863d1122004416dc33d13410046002863d112231e462586b91a12286c0088a7f05ca35946698c2315521d1c39f4011800a18f46848a1b00c2047c29486cf0d720dcc16d93bb1846155c3b080110392481a008c55705ee01840aa8153018203a406c801104b2096c37d82d3178e08cc0fd8d908023090c008802307a21f0421046fb85b209641068b7285b70dcc4748313094a03448168d79178e204440d881324563d4c40e8785106e055c0ca86fb012216748a188651c5e13dc162935105b6212a684c5290d9e18f435c8fdd14fe21ac61184a5205a4d945e348919ff61b941238755209a1d541238ffb0dca41244488755048e3fec0be86e50d721b3c93f8d97147a418c19e8d0915a9418e0be86e5048e365c93f8a3d12ae34262ce86e5247241fc44e83791a122192826cd97205541264c18d97067a2c02823c33d12e940ee1768383236a48aa81ac129212940b61b582d91c5d22463728005048e1d547fd8d971122241419e89d091231b9412387551b2e49fc2da902b11224294668c5910d6638cc1f18cd0a0572c5c810c33d1329224636586e511222bcc58084a50b3a402c358808d06620de40809394a0171b2c37291af0c660fbc33884f5215a4452448c6b9067a255c4c1897506d60b6472145b58b6a30fc29689948b6b14d42948982800b001444886e70a8616d450b8e1d20421624259915b1b2620c41e88e3320322c7407a8373003a046405b848d1a720cbc5e08597201540864cd8a170a861b9c19e8b1d05ca2e641678fdb19a6504c10e83f9091a2a8c08c80b70b2e16941ba832f1782402e8058c60812b1bf404a501981be351a805c379091138762a1806103ca4cea583c5430e99227e2d2924a91233114805899b0a5a227c64185b5142e00145838c611122204470e8c1f067a2c745cc82cf1fb6037c10e8f4f1a8e371e1e88cc69123167c3678f53103a445430e8890960f266c50b9019183e2c1c6e350198d723874402833d163a334c55183750f21402e56f80049c2b0af42104da381be008a67cc4a50ea12c1e7ed854f01be35541e88d4695bf07942ae80610222054a44fc6e5113e091c3aa8ffb1b2e2bea541c5810b4e172244fc5b5000a3fec93f82470dca1ae43aa8d971506227c56f8b0715a2326e255859f1d3d2b7e93f86b906e62b7c296898912a61da6255859f0ed12b7e93f8adf06f2326c19e8e1513112b7e93f86cf2616040419e898912a6167c0ae8ade95071b9412387551b2e49fc39c89fb113e2a0c4988aed15a212941b7856695072afc5414c6b867a25ba55fc52d0a4a25ba541c373067a3b4c4b7489f939a0cf448047eb8b3e12ac196833106f20404412478d87a2219a39cc5810dfe1b142a78d571a7e1f8405880b30bd243ca33dc2f123e116d60f8800488ff371c4cd439d8aba1d320f8c3871a09001663a80050d7207c47ee899b0a6a11fc6418fdb1c322e6406080ed01e2307c1ce85b517820e0c5f18a8318c116d66698aa306da16d43c68c608b6b334c551836d0dce0b9436387eb1dce173c64386730b690e760f8800508fe3f6c0788c1f0182320c3668fdd133614d41728c451af21d1c2528811113e20746e6839d10c911fe1f881f082df05bc6d143f18dca0b941cfc247214907c658e90191906402c00281f10a5e14a460f8f81188907c6030800503c233e44358c1f03e231ac62241f183c2047c47088e302fa129430c8bc1070648ac0f8815718c20fc49b08739073e027c23f867b204121ae03080e50aae4ec230cc2d90d9a1ae4252886b0202052c0608d7910223d4c93c8619222921ae55f84f70c3221aa80ccb1d1ff6402e19e899aa003090415985e90d053d862d8841e95f725f419e8afa9a1319c424e4c9b867a254a43cc6c50dfe4adc43c400598ea1bc450b80051a122c747b08c83142e334c55183750ec6083469688e111c60bb41a386b9062648ac6c880b104be326c0f38cf91b9a2fbc44d94129a131bc447088e305da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0425283b72332001483186cb06261ae40549069020a2c5a054cb270bb2230c4628ae30f323d9c80b8ff71faa00cc1a781f301520efc17140e78456039c68780d706b51126133849b21e2193a0eec22720c105be19e80050892178c9d08663010a30d40b78975069201840868e350aba07740a94e35980a1ae47a88c190b3a481c83e81c906f247641c84c3585ee00141b8836b1c4a29746c8922b027f05b409f416f8de211240428005106a0ef433192bd0d962bfc1a4816f0cc63f9a0b7c983021a120494480c101a230d40b78a0888930cf4224837106d60dcc71a80050d862b7c48f8957209a241271ac449000a0bdc7b9866b044e18541b583e520c238d44ab506185a6427a799c3790c3511261db808508923ccc56f89749e673ccc2928adf13053cce83086cb15be260c79989a4a0d34e0439683dd093e109c9a993db083e018412689a5011a0de4958506195be26827f3c4a50a4a18647fb85cf237111261db80850d72112460c8c27233a4bc46024449810a3d4436583130892260c08289949e6712942ec86198d724a32224c0851ea20edc22486cb000a0c4c35c8619045a087c3bc8f531e6619cc2ec928b202e097c6c8906111b64b747f350619bba2f2a799cc4f020a31f25e5c7790fde3d4c339928b239e370c2cb842706f215fc2bb81bb0e2a4764091461980c2001435c909f04b20b4c12191371b221de47a987ef0c324a2c7998263a5ba098c2cf8c3e8c33313c63e861917953cce339928b239e370c2cb842706f23ccc35791c5037615fa799c60f0c221c541f28ddd0aed227e81f841e889302147a886cb0626312c0828c78876f001416dc6832665021600282db010a0eb43e090190cfe4b6c5938b2315e624dc8cc85330a86143c44f903520c23ccc2cb920508920edc85d5067a5b62bca832c6b90ef21fbc83291cf25b640d2832d2db164d418e96d8b22a09b19ac2c68434a0930b4c75f50478cd632a2287c6e70cd23e5c1a481191a710b6e00283ad010a1f0480c867f05b61bc4287489f975e481444f450f85ee0cf44ba89a50ce6150c3a680f91a4639fa042c005075a406437380850456089c287902d946e40b4822cb27164617643398a370d723f5480b837904ce411456a450f800a0214113822b075a1f0480c86e71dc60b6c19e85d91349021600292db208e143c35486af000a19ac30a83e5075a1b9c3618e35010a1cca823c005075a143c2e787c120321b9c35c8ee3164e28dc5919199200e40b61b6837515aa01c44e850078d62173c3bc90171ea61fbc13386e115a93b9e5798d2313a20dd42404ee38d723dcc16d833d134a247c3398fd5202e0de4133904512ad143e00286c30c1e1c24373861107ca0f4c71986b50946371485a82432702458c1d6844917320ef49d087c1203219fc773850f200e3b8c81a902d14eb29d460c853512e940d65718b27085a2c32816cf731fee411a7b9c37106d638940388a5c9dcf001430886c30c1e1c246e290b504861b9c1f283d31ee50eb637386c30dfa178c3319155106a3b9c9d092bd20164b042d883ad05da389a80cc5e10481402e116821f00453f8633191a89f173d3c7c54f9787ba127c39688351f2e106a3d0c1e51a9d104e0f28154880f45e42038413223a1c54387917922aa3f842e64407a23a1c54387917922aa173420387a09fbf184430a86af1fbd0c3e308830f0bca179c40d5009865606ec0da90d2a00f0b6c5914e358cd641049cf8e350d4602da7f3d27917753f8620487a09f17219c91d45a78b4e172a7bdc53d038a1462773c6c30dfa178c6e24e35a16a333c3064e1987c2155c6d74dc7870e30ca1f5c0af01ea010c1f54dafa3d6183435785e71c010fae30a860f07d6333a6d1c0c10901365e8f583e71c4618342f3886697ff15040f64ba7974e14b44a94abf957e4ebc5ff49619202258403689189803365c600852d12e1365e299852512fd2646216923290e70dcc0688798904b14d4294897e8f1b155c69f878d1aa906461ba81908c3712942ce88251ade35cc0608101221d1866252859d0d9a1ae430c82d9039216ec41b883910e6208430d8fe692df2644297896e9a6b0f446da419f8b3a0184903877b10aa072440f849302a6067c93b4d098b021c5a656c1bb065532362ab927698ab4b1462a4c6783ae161c0b590d08d0f12ec3434209841219720a7c557029d30ce0eb8394982b12d42c188dd016215f25f1c565067a367a5b9c6c50dfe12d435a492b8aae18cc31a86af0bda17ac2038e0080730f8c01c842491d31b147a78f68807300e4272487987de3f8227acd35113904162ce86b90ef21e447a9881d100a21949f984a5221612bc27a84f7020a3e2ca0346f98df23052191c6b30646147a40dc0f31b451fae2c787398d6e138c27083d510cd1ade2c784b71e9e219c1f484e88acf4e3427144f189e224a42968ae689e31494299892a833f0fbc08084fa802312d443c4005800a18f40088739033e150c70e89a109e2308c8218b9d07a240646d744f18c7a1d3450d89a10dce1314299833d14fe0b946698aa928260dd408c87511a72129c633419f8e720044002863d0d7231e43e089a1033e14d461184b30a7a13c450d81cb067a29fc6698b99059e2aa410e837518661232278d31f1b5d067e002863d0e72004437587c1134231e437386b9098a) (ReplayFast.packedGroup 6 0x170424f86f12112176a2e0c6b90fea0ce451b8ae3163a170457947f5800a2e2400286b9149a443c4f1909516991cfe8608aa28b8342544e8446f88de1fd454f82d31db6170426380050e7e478a2e0c5430e561b8c20091132392146c2e081c1072d2a7e3fa8a9f000a11dc7f34a9f8fea127c76d8891800a4c9454f8bfb11211fd623787f49bd30dcc4f1446fa2e211bc8d1492b970214a45b547f58fea00145b884a11bd229fc562892b18c937a631e8005011e0ce44958ee68feb1bc43fa8de9211300145b8908914fe2b14371913518c9422631e800506722e3c77388738dc644d23fac4930bb700145b891230d7221cc5938b1716022b1457985d3094a176c2ce85b9062a1fd2439c0050672443c4f1887316d51d6e20086e324121d6c0e1911a8e8b1004371874490e712944394de9800a42247a88a7500c20b4c12e825b044a086c8978de9021e1a0c14e8450a113124c8a3800516e21a0c8448a7f158a0b4c200829d067624dc84f8353066a11423a2c74527b942260028339221e278c773908905a6083484f4a9f800a2a7c5b85147800a448c5b89147164e2c5c5718b01158a2bcc2e984a50bb60f0c18a8822a28f001454fc339221e278c5a683c306e62a7a8a1c9e30672274289ccb170a522c0289ac40106a62a341e783df0046043c6f45133983e14946224ab5956a2c5a896c005221e14bc5c04b658d9e1b445b251238d9e1b445b5512182aa02bc0a951138d4a1abc9a7492b8aae330c7f484b70d4a219c1228683125509a613982688e93160c3a4510f800a2d72886c53d1a41441e1ed847ca20b0f8c02184e8a2073d3c3b880f500460f4470147718aae138c2ab877110cd31568f48c5496232c442978aec96c714945b15101884610941ff83eca1f305dc87c857b0d66459a87cc1770af905ce00f801702e64d1a879c40d07750d762ec835c970b152c212815302aa0f9408780fc8d9b1a3436886cd26f62e145a446f9a44a1be25c2d295170941a63669068a1e325142998b5485230a442cd9190913f338c030854b113d43b6100863d12dd2d6e2a58b5aa1d748143e884209cd34d4c73441458f1a12cc6908e0107fa108422381452236466a744d25b15dd2df65be852f16b125be744896ea1c74c4c12e4b31966a14a45984cff81e233fc18690cd87c60f4472050bfa17e0db41b58a24a17f28ec1b88ab2a17b1b8c200853d09662ca2856cbf1045208748564269848a441a089c11304d142ee1fc8b28a15f1acc5944bf19f2a0c440768e408b4f1b8c2008a8d053a4fac2d34ad1878601846d5848117e20724060806b23b528ce0e281c10a2d07ce0f98ad106da28ca856ce410b4f3724186426f8dc6100413744ad83be169a028c4ad00a14266876893ca12b0f0c860509181d64a1a13ec27d196b0e1465a4a2786ea0dbc5134d6780c21b8c259840127ae1e8c1a98a8d1acd423e2ab8d54a1131ae4840c0d106e61dbc4398fb524c938ee109806d1c7541d61b88375138141a636786d116cd419e3389396a0cb055c0ca5063982a34fa826ca4d169a43044f15045800a3b9a816c33915a93fae0028fe79dce3f5619c8c649dcf2b142d1c33d129906c62c880e503c206c42d181aa9dc71ae43bc908d06722c9c51b813b15a93a2e0028b708c5316a431444658d8a119224dc15d093538d640d830c9c4b4a1444e4daf949a0db459e4da3949a0dd44f14d9d9b460c42687cd2301f20002599ca4d13c62ccc5a64ca18a8e1d3261ad12516190d3e712834f17970dd44e84b3380da03440004a9f9fee120425280d11571259e1b98a9e85330e1414c48178b022372327cddd02ea3282319c37506e2270a1f5c6c70e020b9c3b18d2d043a08a406b8c491fd507ce1b5837114b105be624863281cf0f5c9ed40a9816603da042c3e102dd0016002808507c20c3c41a82db01520f8441a8b2722e207cc59186b907d6039c83243eb87c220d49ed86a320890c3e115830e876f3f7c97984e081530014054883507c202121a7c2f706e23892054c33d015105be2a78cc725e63f7a054c005010a0edc17b80a902dd0b8e3348e2301ba0d220b7c3e122e2041448f83711342269435c82e302de2592171c99101ce26320b7c9a1134a17648b882f720d24f6c3518ee2820b0f84030855721c2179425b8fa281cf12d45e540a9810a001437384b307c214f44278ed11f461c542c886b11b5e0fac7bd832e810b00140b780a922aa08ac57980e70a6600140548835077a4554116822b0cc64af42f193a1023e05bc0428a37160212941e98ff71dce0db408240a982de0014833800525b60014042816f01ce0b6c3658b2716462c0433985d9015207cc8b883bd1d16205c400864d04be1cca0f9ca3706ea0db44e8896715a902a625285331b3a12945918b270ce614cc36183130d7245c4054866927b633e435486a313a240b42c98ca881cf00140738835077a4554116822b0cc64af42f193a102de02145798a371602149425283d31fee0dd41b689d1020b2b541c1919e81cf05bc0029067000a05bc07392db126d039e002816f076e418c04280e725b62c9c58091990a4a041433593a122e20d241de810d2216471440883791665041651b837506da274456a8adf00e1039e073800502de02141de92db160214949b840e7800a05bc04280e7160214940b78b27010a)) (q (ReplayFast.packedGroup 6 0x1ee45d0405794ee309c3bd889d0e0a1e1446988d105ce34b43b18fa10182055c2ce8865240e065442a84850cee073403680568c7f0514002932922461ae43b7863f0d721dbc41787050fb6185c994819f07de001489183b7188a2a142e9871d02762eaa38ec06105ce34b469780d7077a1a541ff841e8b472e045c48b6b263a2d32137c1450d72168c8878c1f184e174c3b7871d0a960fac5d08f57094609ba38ec6b91832124c7a891871809168e0a285a3080221cc1a984f907da0a76341829c8b4705147a8800522461ae43b785a30c7f321c6278e4305aa1d1a2d1c4f9000a448c24986170d720edc61f8c4510aa36ac1e2859703922f742d180c101ae1e6425188db0b0a15dc21d85dd9c821a522d1c061061a055435386b1081a4d3a27cc2291d810fbe1698223213d0f161e18c2d041a36721dbc6b90ede2054252874727e60b5406280cf1ece38bc2ef85dd11c6238418bc63f0f9e1cf20cfc00522461ae45c48b6b1c8612943b782d517a505160a2819f000a4c920a2c19f076e00542638085028a2c541f2855d00c20c5a1dbc3b705c246ec0458083033e0054042814513a22b8c51b8af300da343c2ae927726520efc9028b010b02149481a8e48876f067c00a8005076e0d3c5628edb18c90ede0cf8015028a00145628b1d076e16241df8c64876f067c0028ac5028a2bcc63293291602149427c419f833e0edc00a43bf8aba34f21dbc373069e3b6c37d419f867200142d1819f002a153c0a285891a7909a61348f4e862f0794209912101f90b8611682e084d71cac0f2826a85bf2fec60285331305067e00281450de2067a132ca2713560db44e141f789761d120f7d0f10a5e14d449f418383062d8c5aa41838a5e14a45a84015828a060c00a83e103de00141f78ac483df060c1db801583061b0c0a280050e3a2b1400a83dd23764f6c35486b10d46227c63240158e3a2c5c0c18005002a0d3c0458a9e802b2c9c5718005158a2bcc29789d1028a1ae43bd876f0ef21e44382881f102a1e0c19d893700c2005459181ef1602152c5c29277084a072439b9205077a4fdc8d184cd224a165c51b84a3161a15fc0368157032507be35c876f102a12947169071077a0c5c43c841e802b001456286d1164e230c46285f50d72185c04593290c7e28dc58087e5094a38b46bc83bd078a0efc0629179002a08340f782df04ca177c0fb471d800a1c743b54a9f844e468c399825785a6325c12b476b800a1dac448c33910ef2e042978b5c8ed70514002819f8672067c3b5833d077a33944a6476b96ba278c107c0d10901067e5ae89e316d603447694183828a00140c1820f158a067c1ed83ef86763d346718936833f083c0a284c70ed6060c0cf83ef069d1dae58b91390a6a4ca449b43ef95c62c5c0a283ef217a2c022ccc4b30dc64ef21f7c005158a1b445938c65191a1dac1f78b0d0b3221da0cfc005041e2b143688b17098e060c0a286b906763d3449b9329160244e40cf482398ea18f463c47498aae338a107c20f06e61d223b5c2d30f1a086c84f420f86723a2c0c186b9000a2e4c3b7882f028a0cf44a6855719c60ef46db820d0426427c1698a4c8307060c047c08f098d060e0028b71028a083c5798b17158a14bc41184f9030622445804183869e19b451e86d115e614bc4e886b903062c343b58c6505a6018484f82251e664f3a27cc005158a1b4435c877b0ede207c40a833b126e4ca40308b011c8612947168317077a13e41f7841e9047083c0028ac5028a208c448d32918c9208e0028b7115e62b8c1e18b170a5e2b143688b270ba62c0444884a500c2208c18a861a841f00145b886f1000a083c38ec3731e35083e00286b90ede0ce440a8b5d13c6083c2fe871c919f286c31e8a16876f00141f083391dce155c70c8715076d023e002808f0c7a478a3a4c0051e35170655e852f156d11be0028b890c7a2e3a0a2c5c1028a19a4002846f1b2e3f9a237c5c1028a0f749ed9381093e46ec2378005041a1ae41a78749146e2c9c5919199200d1d2678d8339041f1ae45c08b5d0a5e42020a2c5c1041e1d2423784930d720d3c0a28a3715c6274481a88ce8e930f8425a8cc7094105161f086c3000a1d2429e84b31fda06047ef81ff028a3f9a3a4c005010a0ce43a4492ba0ea28923fac55d2025176e29784a98a4a2be2107c00508de083c1a780810d721de43c8908d09520ce451b8b2715c62bcc4e8813b00da2b54687872b03ca0e141ca44a9900a200c0408493149a2b145ae89e3169a2e4c59980d100da2ec49f98457088a2dac2168baf16ed083e1a7808109261ae4341820f067228dc5938ae315e6274458b90c100da14bc1de8d0f10aa167458083530a9610048cc8e52841f0d3c35c87910f0629348268ac511922e045ae89e3169a232c3a483bf078a0cf429780d127ea01b44a6908119b607342a58061041e12a46d08dce8b83176c2e0846f069e124c24f889b000a1ae43a48339162e2c0489c91868e931ae45c08b6b1256461a2edc5c10d9611bc1a784930d721de43c88f531006176c51b8b2715c62c744e890c100da17f422b81e7206a192468b87488bb711bc35c85c1000a1b2c19c85da8e7f2fbc39f8a168bb70d3c3c888030ef23d4c2498a4d1712278c5a68b93042601b40f384570c9210b438f8b770b2e1d222e0c46f0926) (q (ReplayFast.packedGroup 6 0x2bcc30d8b008bbf01c42ef4269a66a2bc41f183d1097211441344747828a00541f7842f05330a643b1472781ca16440d546998a961a0c3ad46318c6227b41ba8a588c630db41b789b88c330dbc1ba8bc719aa2aa21d0c3a11fa9177e7b9851d95aa0db451b43a18d8e0e842d3851d002a0cec48f836d12ad169e66a80708a3b0d5c6d282d31ad61c3c4f58399034242a2266c91906da254a264c6830b4d10be21789f106da26f2217c36f06ea29721e5c66d06ad0e8600a833b120a0dbc1ba895719aa247a1adcbc119aa2a8a18bc945067a2af2157c543018f10043718a8d018d059621781648217078408540c7a15e3e5418682292175031639390ad1d7e127c1ff83cf0d0649aa02bc1e100fe476a028c95b0a5a2f4200ac00500a21d1c0628b93018e2e242e98057002a2b14435800517121ae45ae912d0f221ddc38288050fe61f1c37691d30c3213242fe926480af001406280c7171211bc5c9874700a2015c6b493d9215a1a9c358883107fe4f7c3184057818a031c028800508de1d1c5c086b913c6015c8488fcb1ace1de45bb8b3d1d462daa063c747000a03145c98051061e00543dd8877000a1eec5ae830f158a17d446488cb0d721e4438288050f8e1bb40f082af099a133c30c8033018e0e842ef85d9062d0abe3dd8b5d061e2b140308693094a2dac2a58d15224203040708481060e0ef4106835a818b0314028886b00a21d1c06283cb0a3a0abc00286b903c22dc43788339162e2bcc3c888050d322c04439932915c6124c5684699962e1ae46bc8699263a030456a8ae31b1e01c228ec3cb018a1d1c028851d0f9f35d46b490ad07fe455c12580e300c207841c885f78382052a28ecd6905aa33fc07180610da21ae441193b90a5e1de440e81e10a3a052c3e78101094a13dc7178dcc87970c3c3a380c50796022c0388ee28797014406281e1061e01843dd87470d721bc419c8b2716462bcc2ec87790f221dbc846880507962c042a58d15224203041a487990e1e19ac349839500e240b451b837922990f2e35c84a522163d5c1de8ad522e201c2062c74700a2051444f80c51aca015a062c14500a235943a3889f10464ee4297814500a2018435c84f9018a1f3c2a5826f092636ac0e491aa84df152c0308ce324ee2d6c7ac80cfa65a007434a40c5913e233c3a38823028a1ae43bc87ef103e14bc36884a511a211341378cdb1fee0e8406780c50bee23841e58c8291a312940a28747113e208c29786d10dd61ae47c8826f252a1a4464390711905227e187814484df1ae4137487980c246aa3dbcc2714ee04ec5d0474780a21d162ae83c583ca3a74030863e80a300141e280511dcd0f160288fd4855f0ce4263405180a233fc157431f8a9e3dc2157c747000a3f9c3db831f14ea177402880050d720f145c9846f1712174c2d387450ce2405c12f883104460aba418cb9300e229341338b3c878b01442ee831f0f6e29d419d89a513360edc1e284010b4e259433890ef215a109c1e785eb23351ede0028fe7000a448c2ee86b910620cec5c98b890f6e2daa418c6b9134a266c4c187b78ba609be252826f0edd0c7e3a38051160e00143db8461063e1ede3db849f00a234140e290dc903f23ac65888e28f6f177416f8745067626944cd83c512c91d160028b9317120f145a647278b1a078c75f8d05215a0b4c00d807f037a06b22eec30f1fd511869ae894c863f001419d833d15890c3e1158f95054b1ac417482eb216a30320cfc2a500fd01460a28051033e0f84187419f80a2051468e8fef063e118417590b480a300143a28145033e001435c80510e9e1edc2ee8727167a2dac3b48b768bbb153c8218831173a037c1e885dc8fcb07043c447cf988a18f46254727828a067c028874f0e4d1ede2a7876b9aaa355c83183d108891c9e19d86b912ae1c9c3bc474f8b12153c39586c721d233543b1866f043a08a47a78fe88e4f3e24825898c80a301442e3c46f09f70cec1dbc999133501460cf80510a4216642da4051833e001435c8051076e2e040e593f70b2e481c5b5853d0e9d0ede19d805086af1b1c11182d319aa35ac4f582aa80a3185c0cf80050d72253445a89a51336265436885d300a242f44c140518ef622743c88807240e167464a8865039a0c5418d837f1ece014427d419f828a001435c819f0a4229d416f873d0e560d5c2998c27183e18f42e9876f1846117c371840117423d5c2518b2886af051435c8905134a266c31e87910ef226843c1908d08be255c09d8357123d067e3a3876b0b8e051400286b9076e2e045c9894d08de2e240e580cb078a36ac9fb87510902067c5a684930b2e128c25383bd0dc6100484d851f16ee161453043b78ed6051435c86d1067626944cd863d0ef20edc4d0908d1306100422f86e312ae04ec48f8d6b0d624d3a2e3c1450ed61d1c00286cb0e561ae4393894d134a266c31e83c5076e26844b28983093e162c2a1845f0b8e255c2cb87b68e4f0014065833b172611bc5c48481078a067c1de872716991dae00287448e8f35748874745920a0cec4f1473d96ba14cc4a6471d9dd234b233bc1e51d3a18fe0e0815280af051400286b900ae28544f18a1713fe287c29786d10ba61dbc1e289f510e62824252826f8e8e0b547b34057828a001435c826f26523d44891863f1832443c60283ef00ae) (ReplayFast.packedGroup 6 0x17de2fb83948c3f187c6ff4a279bea37cc6f78df71bb2289c30e908a90d30c7443440918122407a52eca5d063a0c6474c4a5d9afa3b7a52dcdeb1bc129668348cba948f291c7c3463f8c7e0e52167cfdb059e3f0491548eb90fa204c43f84d311d61dba525c2d3085e1dea434c33f10e21f246ed88691bc50fae21783ea8d333a9c776831d0d31291e08e82e513d1290634186348127394477d80931e0d28ee18e8870944f37b46f84a138492096a505c71b0725281e7cd83988e8f3d1477f86491e691a56629859f18dd18e62c784fb0c72138c1ea80df0e8e1a524f8c6b1077527be4c28c410396282a14dc375053527ae1338a7893d33e5418680431ef1278620086e3215e146c7ca830d097e4c524eec36f0f31270e63e8c4f1ade309a47bc8f7062111e62e88478937b41741f3858f0cd245f499e803f1c064f0403d48fb896a23ec1d5857c93771b3c2948cba937319cc5c749a5a0ba342c06c80e9199d1b363668cba9333379c5224981965e2cd459b86891659256e9388b56860b3d7c1824735a0ba0f9c9e082311c0512c62a084b30c7110762588cb10fae32ac15f8734809319a42ae91bb07ba1cb424f804926a641b420e41eb895607aa2edc5db15ce14a4575495591fe219a4a8d3c10d6e4e724a2c66907ce4e749bc86b69233174c2ff8a630e81240e1f38d3291ff0bcc13992aa91f712d461e48f9877a030471048e191f2149447d48d191fe14a447d489f925214bc49747f1887615f21ebc66907ae1fc2429c0ef01ba333a423c08b044e19ac96482aa8f2f28fc8198a4284e3348c13889748f2b1a9c85783fd1c811d1e35987468e3b0b9c38e44ad8b0212b2191c6a706451a2629788468a73164c29c44f386e213ca319c36d0c650b262c282c88bcb1c2c86a40e78bca039a321c6b91c210d7e1af89808bd712dc42943058d7e0c122e2c6bf20491336380919487f7161432142198ce60862160c68905810dde172941286af1abc7e8434d805a0fea1a5c66727910a262c28d00842b300462641eb8d7e4972062c0c509f20fbc03081eb0417038c02b41eb818a13e410580cf07de10bc010827c818b0fc40628521018e031429088e104161bac0f585c50e9a33fc02341eb91c20a62062c3f111a242b414e88d11206031485683ff06ae238401082810bd6082c00a86eb023a158448c89451df607ac10a828d05123b5c6078f0704961b2431b42158ba61ae410a8a41121628ec36784a524860d2c88f42158d721b4419d86f3122621f444f887a83d73bec75381eb0456133419d8a4706da2cda0f5c17d05ee0c4476b828d03d608543cb8377069a3ad40d9819d1d923944094802f0f2925163c7836d165e0cec4a84919a5da0db44aa833b1675240e67f88d091ef01144ef48eb91d60dbc68f48eb93d20db44d848d187e2234208ed341247a0472468c20b11c20d5c2e2445f88be0dd41b689ee8b8b17141ba836d11a117162e28a3b06de26b22e2c5c506de0cec48645c5867623c222fca5b06de26ea1abc8e106ae0314038435784160b9c69688e10ec63e84058869524fe117c1068fef002a3f1427d86cb0de621f443d8841103a0f4466385c506ae0dd44ee45c5802a40f4300868f0b8a27841ba8a4a8b8b4cdc1ba8a13140e171448148e1844635ac1988bf111a70ffc34193ea866333541698d6b04461b1c1e58330913f174c44f48d193aa0cec47b489f894a49cc601435792320cec523420b8416088c3b1835690630eec35286368f6f111460a43578416088c36383571b4a3e5416983cb0e1e27ac854883d07310cc612e89eb192e42a2105c30f04150abe1348cc684170bdc00a820b023e0abc18986e505ca091c7f1833117323f6c93f8d65227e051c34c9133048e005435c87770fe618646c243eb8d960faa2f6c06102150abe10582af03ca3a740e090510d9617b2157c20b1aca0054157912307d73d4465d42af87d61ae444680150d961d3c89d87ce8417082c15782df0bbb1b2c2ee474f8f6e2d72157c20b0d9600541578a751975082e3658015217a082c65d874f0b69082e85e84fb0d96005465d85210b6a082c6b1481fa11a1f3e54d8c7d170204ec5dd475b903625cc188474785d2206c1858e408d333bec4388eec8c33173c35892f90c01033e72080ce8bdb14842eec015197513ee35984b9096e1a52105c3e307a2390413485ed043a091413f820a84d30f8c1e8881b1e9e4d8a0a2c36d06e22b5200ac269061e051427d80610b4e0e7400a45a7844e0b4c12e401584d20c3c0a285df002913ee2ee826887430dc41adc36b067a2432134c3a1011e0e842378269002a0d6c467874d0aba13ea1d0c269002a0e840a2839d04d200547f583a1818a168c1d0842e8b471cac16984c983be0e621d0c74f0e8a3f12134c015000a0e842378b810c3213242ef8ac506d62cf4169904500c209a40f0910f10ee0e4436583790d32186c5b544c9874218640028b891726174c23780150d72169c67f84c91b5e443c8918b6b079635ac25285a305aa417a30cc015000a05146d189e306de335459e43a1802a00141d0874700c218643e7875b0bbd1f3e03080e327b235d411480578216164c02b4619802a0514467835b86de0dd430c863d06b51d6e16990e28e8f0e843a381e10da2005403087cf10d6177c169839106f21a647a88339162e)))) (q (q (ReplayFast.packedGroup 6 0x1ad4853871902be1d6431180068143007c6248a41189a20c2026c04d0d8e0c447ca86ad0d4e1ac41748b9901da363402f908705d61d8c15d8255066205f467f8e4506be45ac15581a7034240bc7a583910c2e0ffc0e081c50942195c78e8c050ac2011c1318f271e0a3cc47528f391d8e4d9c05081290f661fe2198c2550d8e0c447ca86ad0d4e1ac41748b9901da363402f86b3140e277c124870f219a0cc41ff82ab0cae0eea1afc70f06bd0aee026825505763e545cc80ed05d2092436383111f2a1ab435386b105d236341ff93eb0d06075c1cc83910e2206f430f81ad087a00da15dcf950d4e421c02686c706221ab435882e9173203b46c6805f0d661d8c50389df17821c4486684e10a4210441dd825504924d3c9f584410ce208e44c2428d917630dc04d889d1146493c40c85bb18ed08e635c842f04c62362039cea70d3204a4764404d809a33fc7ca80ed0d8e0c4435686a70d620ba45cc8d8d0f1e1d8c169827b049e0e6c84386b301820bdc039867f057604742b08047051a161c0988eed1e863a9c76b86990efe04a47948ec926a608e2146c0470ac219fc2d68b15008e158433f8f431df63b5c0258a59051a116215dc073009a33fc7ca80ed0d8e0c4435686a70d620ba45cc8d8d05a6017c84386b301821d8c1fe87950a42105c1dd84270d0e3194098c015189d01ce0268cff1f2a03b436383110d5a1a9c35882e91b1a1e3c3b182d304f6017c8438aa90cca01cc2b081310d0a198211cc1b30af904c69a983ab017b128420d407385d209ec35886b307fa1e546208417077501365cc80ed00be2f0408e8f950622277c86682d320da1b1c35686a70d620ba46c6878f0ec609ec1279087054a1acc11c84e10c72355438a80bd15521a1446784470776103c02680151f22120c0258b3708c62aac098842d131d013602685b50906012c5558ef51e7a3c8476e8f031cb20aec01a828f00e5233e2d688cf162b0054525c04b186e3d02467cf431496012a11ccf950d4e421c5cc80ed00be2f0408e831113be433416986c70d5a1ac41748d8d0f1e1d8c12782a50d66148420884db0776109c467867f04720054241804b15560b24337826d17f643bc6238c7725ce3212555cb3721de322a11ccf9501da1b1c18886ad0d4e1ac41748b991b1a1e3c3b182a5210e093c169805f1782277c86685210d6610441dd88cf0cfe136c17b8aab059219bc1368a4b00963bd476e82391e31233e2208aab130a233c35c842f04c60edc9818822955730044c2ca2318a626a45cb8bcf190230e4637478f87fe2c52076c0ed04b91166834878f0e86129422c8a7a91ef31ec5e48aab06da4212076cf9517320ba4188876305a609ec47b8cff17e203b44c2851498cb313c86b887d10261f543658bb5976a32ea627cab119222f3c5cb8ee118552ed661e87cf0e9e0db460b8bb498832aa421e870f0e2a01fc0eb913d0359261616986a7210e1ac435983ff27d626142b089978842108c1e784a0930b1a0c0eb89970a3e07140df8984932f06ec0e08985872a1c3c388865f035a10f403f48f7973214547ca86a7210e26140dc81b503921d8c17482d304f60a943588259189e23dc3218c050ac2011c21084250c5e124c2508da7018a120c6d58c41142a265c67c8c1a980b1a9c35990b2930b09645cc85150ec63e5417482d304f60a943588c05023a313c2b088f70c86080c21084250c5e12846d380c5090626144ac894f132e22ec3dc4c4f973214547ca82e905d61ac4359875b219a0ffc20f93eb07761a0c626c43d094130165cc85150ec63e5415286b10622030485e840111ee190c904841f0ce21a0c25083fb180a24144a693ab12ad30163218c050b670cec59e8b8116ee2d742d989e2987b2a6c53b8cdf1521308e48588f1121a245c2438914981b10bc4044c05979e288c9d58b9698072cec600c42f14b12fee6288b951d2e269a525c6b921ae292c43e4bdd8c8610bc3bc908d0f9e29d43a7853113512f067ca83110f2a14f44ef488d8cca2aa23aec36d111a3eba38dcaa31712307c6438ee117810d7e333835e8063028c3ae871b049600c2241cdfb090627ca5e9ca1918c62f0c8278b8a97a31b2c22fc45f19752f36368913a966f2cdc5ca4bb19ce60cb25d7c42f197523ae35c88eb21ad0b0e161851e8a2b3e5412c82e904910b0e0a3851485770b0c15d8f02830b3c1c75a8efb1e2239f40c28e5097571bf42f4917b1fae008a037c06f0c812e867028ea71d92394476a8eb4973b159479f41399c0a04e47c381b51d91038e07193b097273cc47a086491df109f613e87010d8e3ef465a445f88be303c3184b858366454a329c8310ca618d2397cdbb0cbe1c3c39780a496c748ac1c18cac96af11d45a78455129d2cde6448a21179a2cdc6364b3b93521a5411d446388c627dc5cf8a6b17ca099c0ae8e82937f26142cf898e824341e4090462192422a4c5278a5f153a2a1c61c89be8c3b188430e435f814a0e6441e835f05512cde35d904e96673e1c34c4b2f9c8238d2596c58f08f52ca613d8a9e962b093c8ab4b07887a033a30fc38504f6197c387872e8c3b187c6f7861d1bed188652d8139025a3a1c3108e848f3b1e7450680971c712b46752831d1dd52aa6342865a953f1a14546c62b0cb5298e3948398808b01140544a619d8a3acc72380551bf9) (q (ReplayFast.packedGroup 6 0x14660d981b9228108e602680df043a1d6c1ff84fb07a208a462483bb01da002c11180c5088208e4288c385068908e6503870f047218d47b28a8c847319c411c44fd87fe0f441148421083609340504345970a0e42076c00b009a08a4076834501ee02c43c7447995c226a2239cc1f20663182225ca23191e31bc64083750da64bba20acbf91916323c23c8c2a881f0f0c6154345809a087406f875b0a7a019c1fe8711073206e48fc40ed809a08a410e800b061208ac1118a070e22019c07b89e901da27846c580f7003e281c39487110e1e284c8368dbb0d0a0d142258415081e13f499e444ba0da11f4239840b089613f688d8aa8868b110c32e84fd17ba0d12076c00b140e1ca4026822b043a1c44033830913d208a407b83f9044603b2285c0c5189d03b66c580ed225e1b8c200851f0a0f06e41f6c1c5072103b629080c104b6104407683ed0689019e06f875b07a2456a005c00b0476019a281c97f1ade25c20d3c87d1082204c0d3423b82d21e3a033c04d0016221c67f824b04a2088c17b8dbf00ce047411d8765008e075c1018501880605ae260858702d61fc463344038b5a15947528ef914763baa11dc067001633fc2b090870d4a08ec0eb8f8d038a424a11dc00b00ce0474060804d19fe15848438f7f04a2075c8498379047509b623483ba80cf0134005888704a20ff44cb804d0452088c00580db1b7e092c4438cff04da019a1fdcc6918f6166c47b43f398de0fcc640426d9f92100c34281310c5609b2033c04d0016221c114821d07f20c24033434d8e220e3c0d641a78c0e134c60f40678a4201347e4824b08060ff46df8cff04a208ac1118229041a1b1c34281d7034e296c033851f0d461b241368c4f21ae21f4420871b181e35ec4cf40678dea148428186b50b9e17bc03390d7189d09b66208660834f1bd429083fd09d6142c27f83af21fe173c2f7806721ae012c7668f211c163cdc79780970699019e43e88410c021c6a005c04d00ce25cc058878f001502e62b0804704062e842b28ad11291002e005826d00ce02e48588404817301346df800b04da019c4b98223045602e410e8229165e092c12880c1041a1b1c17b8561008e1d845998627034e101422e858507f64dfc00a81b9038a080c52e894e88bb128488041a7808e15846d483b507ea43841de81a687eb17a46d943b58b5a005459b8c371725002e136804d00ce25cc05880b5044608ac05c821d04522cbc1258251041a0bdc7e484010f1e36fc00585010a2206e40e285ab04060fd461185cf076a252452e90ed0eb10ed63218b33282a0dd43bb87f30c0225bc4ce400b809a019c4b980b104da1e3c6df84010d0a3f2405a8223045602e410e8229165e092c12882f7076a14647be845d27ba34a4005445d9b66117427ec0150eb111765ee8b32876b01340338973016209b43c78401043a08a4597822b1f92190c16383090182088c10686c70a42141c1da8df91eea1174236cf910b8e11ae511868115611176026822b0c8608ac111842f08ba2024645445d9f0618621dac251041a0ed41f6c6430eb216cc1db43b58a42190c37a84fd0b9e0ed43f986010c6220245e943b591061ddc86b8482868b10bc404875884db013403389730162088c11580b9043a08a459782510182083436383450eca108421183bd07da1174235846d0062193c1368b4522a6071c6df85ad13b2278488d8da717ba069a1a2c04d00ce08741148b2f076a158439483450c3b06e46a54345809a019c4b980b10f1e0d1211dc2630476260c4ba8d6f13290d16026821d0452019c59783b50ac2421c35190b10dd614844b980b1016a088c11580b90496094406082f71b7e1a1430e841f077a43dc6d3800b0afe1a641a281c904c610bc38d86bb210a120460c461d8d0a36fc24984a11b4e002c2bf8263085e1c6c35d8855103e1de21a2cdbf20f2092c128861d0aca0d143d3874b0f3a289c4348dde8c3b08ec30e82908d33098c34c8ef11d72058c77f469984c61d1c4e143b58a42013403389730162088c115821d04522cbc12580c10a9203b41da86a30a061a641de878f041a069a34cc04d0496088c033897301da08741148b2f0162094420f87190d321e3e1c291528eff451453046999b7e1a643acca23185631bc5e789a9193e320238cc0b11eea128234ccc0d002a2aa433284a0876b013412582230456019c4b980b9016a03b410e8229165e152429083090d8e147c0dc91670769195e2e388988c730cec23743b58d0a0944060820d1b7e0ed401880a91f6619743878d4a876b165c32184270b56069c1de841f09260ed424188551836337462e43b5981a10bc42a8822834f069c1da8483090230aa1dac42f09024ee20d3c8eb090612047c28c2081db1b8c44a863480cf0134128830904521b1c00f80f709f60f44033876508420ff41da4067809a08a400f80f707a213ec125825106121b1c2aa853d023a0ed420f80a10dd2069c07680670c560eea0d3c04d0452007c07b853d0aaa13ec363830904a20ed408e85210456088c65a81a6876b0ffc9a983b50dd200c435a41a7803e03dc1e8824b04a2107c05086e901da0eec2f78683182a08340d381c908b31164146c0150906012c14641a784a2069a22cc5ad17a20cc60258c371e89069e2d681a70577005459d41a78b5a300a076c39b0772) (ReplayFast.packedGroup 6 0xa686b887d0faa1b2c1068251005206bc2c981a080530ff40cf83cf0052466a07fc6b104f62aa43878c32814f0ff403387a881271a9c1fe86b10d66029c1dc90870a7a024c09840a78d4e0ff435886b30772421c29e8521041a024c5e88c4e81270ff4033827b15521c3c1ca81b923a1019e31b824b049a3d94397832900130eac9a6400380ce08ec03380f10012442402680030ac2011c0498005070e0fc488483130612088c10e82f704f6029c33f804b06823bf478987c90fbe409c88b875f1d6e3bbc0d98e72814f09ec05340938012442403380f10006011c2b0804d070e0c4c111821d05ee3c4413d8efb01fe1ed43f191171d6a06740d981bb0126092c03940ffa13a1f343af833f1dda093409c40a7814e1a8c554888d2012092c052400380120e1c00140dfa046094437a400380121b9c03380db009a0c24196824b049a0e4c3838331009a00243738309065a092c1c98707014a019c5d881a30366088c81c81c9048e3d941268235065e036c114822b043a1b1c29085050a1213fc07f8a9f0be60ebc20f849300124424026822b00ce03c4321817d0446000c002804b07f61b4c1f940038cfe037c0258f191d7a3c0c72c80031e1d037e36586f3197621f4441888510821ffc40c86190b7a0a2c3128c7080cf0024026830901be0ddc4f480b1016a019c1c39109008e15841f882cf009a088c8e2832b049609347b28391014a048c0dc8aa90d0a15e40b180051495058e5238b9c81bf037c0048383009a2d8c125834481bf058c00482bd0d4a0e1c06f804d1a8e0f44270871102460e541259010873712843d54331843a1b1c6a385b11c290ca621e8b38857b0af402641638aaa1484004806707e20134115822307360e1c0b1416b84a20e240b541638d921a8c10681630656092c7b28391014a2aa4342851903720cc40028c370906012c6e0907a82c71b24351820d036a06ec0e1832907220e548a08dbf0e1e2aa43428331000a30dc0258f171d763bcc0b18f008663117c198439b809a002415ec309070e029a0b5c5ad14b6159472a8e071d96015475c40a7976206d419740678012013418486e700ce27a41c3832e80cf002402680a7070e013418486e701da0874091806681db092c4b440a781be087405383990e22019a053c229043a0944011800b8a7a0f441fe84208013002411d804d044608740048dc902d603b408e800901e2013410e8dc9014e0c24363800b05790d5e7828f311c9e3d043a98ef8863b17bc39742bd8eca1ba402385ad0736098c7528dbd057a3c9c1248eeb0d0a0c743118f40801703b400480f1009a088c10e8dc9014e002c060822b0a421584394908714c6284c1c986a50d461b240e4841708220de41dd8427187a0d5c35d86bd183d0d5e1318d73187e2eec62d836d23d903b6004823b00121a1c076428b977e0db455041a1802a1f3c3a7871b0f7a303c5fa40ed809a088c10e80091b920ff407880a7001608ac145876506ae03b45198391034211e451985070cfe012c1408f091dfa0fe48b28a4e87f30e4478981b506363aa2076c28b001203c4026822b044608746e483fd06ae08340768a75002a0ff486b887d1082112c06083f885170134111821d0012372407880a7045614842a4828b04f61a1462785ef08e61982283c72f08e7109c21e8c811856322c5fc8c6f07862992145c521009a088c10e80091b9203c411580ed002a435c43e884105161a8c23944db882e096a239c521002a435c43e884107fa030410683f90897466c1de86070e350fe600a90d710fa204c3ea86cb084e2ed2145c04d04460874076822907f200246e483fd01e2002c184822b05160ee60e081c50a3d0a2e00a86c707261c1c35a86190e3503b60268229043a002406d862b110e0ff40538cff001603041158223041a09f40e0827b0d0a198432d8da7084e1c3c1cc81b90a2e14842e390d70d9a21f44208813187a11cc1b68d7b178d029e004823b001233fc85886c7009a08a410e830901b6221c05385611892002c111850b0dfa03b414592c10e5d0a2e35283ff0776313420d427d83ae0e42076c3ff075e4fbc31b40a797560a72004c00b009a08a405380f7051603b4004804d0016029c1dc822b0c86088c13e834506f2136c2258ab089b70d141bc804704c6195a13ec0ed014e002400583b901821d64026822b0c86011c2b0821d0492047411182f71b7609f21dcc729140d00260268229014e03dc00580090517281c388850726fd002605390b1009a08a407b80b100121e3c3ac4009814e013411480f701621e3c02682230456030405380ed2162011c00580c5140e1c3c2f486fd0c86158411480f7016a047418486c705ee36ec32d800904fb16cc20140a78016013410e84fb01be1d6c1e880a709c208e63888a06814f08e406f804d043a1d6c1e884fb01da002c184822b044608a4290855509b61ba428880a716e60ee460a8577068a165c1bc8ab1101a22745118f9f1915029e37483090d8e09f461b85ad0dd2281c31087070d6a0ee42f780a70cfe012c89f83a51e1a3c041458e568a2303b411c85550dd2148406f804d043a1d6c27d800b061208ac1118229041a1b1c288827d8e023bdc13e4511940e1c1c35a85ef09fb00545e8423981be013410e875b01da002c85884fd0a4208e428889850a320e440de81c52281))) (q (ReplayFast.packedGroup 6 0x840394029803e36fc54f400780060fbc0018061000e00a4044c1db0c7d00a600184f9019e3e5400380290d664c141bc81c5037a35fc0018d65061e3e5435390870c8601142418c3701fd011613180c680531a9c35983fd0a960b0c28d81c50f11001e7ca86a70d66000c27c80cf0bde007c37e80610d8e1c3c7138b0707620eac220817b000e16b40148045084101ce13d8aa8808b05240a381c680530e2c84f40078d4e1acc2a58ba503860b0a001c0030d8e001c68e8da51fb60c441868d2d043a08a435686a7005201cc7208067210e01ec02288d301b60f3c164849f08ea109c1d8841b014e14841bc80f700962cdc0448801114222ec39040f7802a300206dc067041a1cac33787170b02029c1bc80f7002a1b2c16f845e808b001c6d28003062208a43638fdb1a5a0c3435680670d4e421c68e821d00e600a472082eb0d66011408e80db014e0de407b40db85be036a08ec441102d036e3658baf023a0eda022c72b07fe455c12584c8800f000c00381f10006001c02283090e56036c0018045043a01ca06dc9e9070e03161c9804d84960caa003c0450452088c00186c7018a036c3a68d051d7e156c0e0824b04a2048402686830d421bd40af800702de00544dc8b9482431b1c37e8066818b000c022872b018a094450340f782561a5407b411d885e18e440440ff917641fa07bcc2b172e333451140c5808a08a4001821d00e603dc058878f00061cac0628a06818f10bc83e40c5808a08a4001821d00e603dc058801f04461cac090830913d208ac6df80ff018a04d408e80c6826b1cac30e40c783be20ec00f872b0406353c34287150b16110c19a865d0efe00544d440c5800620ec39581df1506031c001872b072a080c6a783790e2a162c221812b13b2197406240ff808a08a4001821d00e603dc05a80b10456088c07f813902c615e409a41638a86007c2e1858b066a101420f41398e5616fc6a54135858e0c244f481df0a8620ec2908643041a1cac1ca85cb06f2127c09c8135025504e6321846d181904d62368a5a81ff01141148003043a01cc07b80b104461cac090830913d2029c1bc8389038a03fc08ec58126fd03fe0018543107636fc125801f043a01cc11582230e5603fc2e587150b16110c19a89d90cba031459b8b5708c604e409540ff8a8620ec8a5867101fd02a62418481180e28046098769174501ce2c4826909f63432022c0030d8e3e5435986ad0d4e1ac417482af00ce02a402f825d05a61b1c7ca86b100061acc174876317320abc35386ad00ce02a402f801b210e1cac13d8073023a011405383790712080c6a78a830e2a162c22189d90cc204ac00a82df181902e62998050808b2e6400187630d8e3e5435886b305d20abc35386ad00ce02a402f807304f6006c02280b906f206f41c481c50a2a2e6408e86c700061d8c7ca86ad00ce1acc17482af054a1a9c843872b04b204d4206862f095a0fd40628b3a827311540818bde826b1acc20f93eb0b8619c42bc80fe8257120c48389bf131e253c4bb87d912b103fe59d86430d9610bc80a40b98006029e395809383be0e52044c7d725ca192a039cb990a86031c28a40679d7e0b4c026c72b1a0a078c2c68c43037a07140d690d308e2172a014c5430f29000e001830d0d4e421c175804d04463f6c1148e410d621ab43598d2d043a1b1c17b8029023a019c13d81c500121a14039809319fe15840238089014e0ec46398c4f04c6005479f40a7814e31cc1d5843b0179029e0be8093037a04ac0538593034a111c1318356814f06f49c281af10ae0f3c136407380ce000c6968fdb009a088c18682291c82087413d80090d0a092401481c5023a1a9c84386b10d6608ac17b81b7037a029c1d8857f0cc202e45038711075203fc02383b500e502e61289079057605aa053c003061a019c6968fdb036e013411182291c82087413d80090d0a0924014811d0d4e421c17586b10d660bdc05380b9140e1c4407f84e3008e04c403940ff8ac2136c70140b9809a08a40018fdb1a5a0c3435882231c820bac10e806704f6002434280a7037a06dc1248029038a047435390870d6608ac128907901fe158405c842308421f442bf40ff8bd643349a640a786522a34330870f0756281c250905a80131ac435383ff269e455c194824b049a0024397406780063f6c014811d061a1a9c843804d044608a47208d2d045608740538cff00ce03fa044c24b04a2022428040ff808e15841248a5d171e2e246d787b1172d029e0018fdb0052047418686a7210e013411182291c821ac43598d2d0456087417b827b014e019c12480ff0272094409a80891eb2109427284a1008e0b2420141398722048c0e481b30372138c2bc804708060224836828d030904d6128842101120f440238a5d12922cca07fc32915520294128839a80cf1ac435383ff00ce4d3a053c0031a5a013410e822304f600a418686a7210e3f6c1148e410d621acc115820d0a4215842f590cd09ce34cc38a871102460e5412881c90942107c1d883ff0cbe276422c402980060c3402682291c820ff401486a70d660ee2049c329151a06f49c54029809a0874111822b0452000c7ed830d1a5a39043ca80930d4e1ac417b80a701fe029c14090870a7a1484124827d0262094433f802900963c647408f031dea382c18c813510e1) (q (ReplayFast.packedGroup 6 0xede335911c876b0f941e9919e87630b4c81143af877a45e21d4c59103a2214c93443a38b223b443dd9356873730d457943538a3a0d4a1c7c1e30d86310c354861320de1792093c12714610e360368a30871728bc1ba89c886ef27e44e3435786e60dac4ea435586e60dc44d6431d8e560fb42e442c1850e1eda12bc2c10cd645ac399808b04ad0bae579903316190b06175800305760c741a7835311220ce465d8b5d13c60344160435395e62c5c5e68ac4868b0b944e5434183de0cec44f431d85d6000c15d834f063a202429083c506721cf218ec2bb00064554175834f01022bcc4e88a3715c601b440483350a42149418e8b00866b03e4138800086630c24299831186220dcc1b889b0863b07940308d1522421fb4026801901f90c46515837513890c3e15d880885d70bac186c52104050c26184837306e223c2184c90906ea23ca17dc9b706e2272a172c37505c90b9e593837305cd0bae00182bb05d30d3c40442e7a5d62c9a172c37314610b3e19c8b4c85870f842a78fde82c309dc0b04041869601041aa42bd8dc61332067c72b019d0aee8aa8014855f14ac98442a58926215214ec6fd1ded0a66367876c851b14bc539423b8476428a145c5411a41067e64b9127029900fe01f819e84fb1ae43b78cbb102a1a3436786d1099e2d42136c8d10a6a09b2137c3c30a2509b62968a0284d3240c4de423b847614d429489128477245c2968a7c84570f0c5ef4229906a0052111c277255508762c98ddd08763522071c7991da61a4c071420b822e3a6a101c3e11fbd071e35d886c834f090c03941a5881e2fe20d1c7910eee20143f986050d1e17442688c24834314ac7f2418f8d4a4d8a0c4c34b007a0d520c2cff9267905ee656836482eb356459a416f8b2e21120b5d03309a60f0c5f2416385be2f6205fc175017d057e00c804c828f37742bc413982e2161c26084410af904d661489eb174504c635286a3077504ae35989f082431bfc7dc411d8bde0e8c19440f787621902076c27b1671038e5d69183150d036e24f86651eed035e37e886e819f1bfc68440c78d7647ea004c01f0b06110446e4007a54a1e62001c00300c2001c2ae8676800f00240038cd50531028663f859d18a100c655883751445002600380031aca13e40048cd325b62e647ee8fdb2212083410e80d70c8600c406380a107e2033c06d848300963e443bc882d1ea61c841bc87dd058e11aa06dc003001213e45cc821d1fb6035c06380cf00620fc488480a11aca030496d85230829033e1648022818f000c0048fdd19a6442405084831aca00c496d8643000e13e43bc8f53019e1d54054c04b013720b404d40a18062000c0048cd31fba359400283ea8063000c0048fdb01ae2e6417280610dce152c99d8d27071a03b45058330801300241698223018d00260018007061e13e406780610012038c01882c91aca1d9405480a10006018428a40c78142000c27c80cf0042018412482528153083462780150d96117c00a871b085e01147f88f850786309a050c00309f2033c030800900620b241878d6508b900c600180090eca3594187806101c6001c063820d0446313c01880150d96148c22f4031800613e4067806100120ff425e8031061a05443538b1a8063000c00384f9019e0a7425e83fd061e031c111820d1aca018400480e3003e05ec3b2864300421b1c5ad835309260ef41e790e70b2a19bc05480310e2e438c364838f189e0054050845e818f002400184f9019e008400380611f2a234c063824904a60e2c1c4863e818f3e54188800309f2033c0108007018e0b4c1e5835f219220f41c840c78006018400384f9019e00247ca88d30d4e1acc18887651aca038c05481310a4616b433f8c01149502a61fe932f058500260018009044602a427c8061041502a6001830f000e0024111820d0abe359429084fd189d002600184f9019e008400380611f2a1a0c004804d84920962004c3ff27d5001e0018061000e1d8c6968009070648ac0148149028e01341c840a18e7e01140508f8505f606240c78eae81434ed450a404597d614bc5ea40098012001c0018061070a0b9c1b28029837606cc0a94009800e34b4001814900120e141c840098006157c6b28007168234b40a3854b0a421d8c38e824b00121c3c1c2930480130b9c95583850bde0b9c37e86c700121ba487e864080130b9c1b281570bde0ffc31b86350d9219c432a883102ee459c1de8009186e3a4c5af915f16f1002669680c10ec6083400482631d2644547b1910e8013069c37940078006001c5cc92ff04963fd2003c00309f2018400393d90415001e0038003061a0c446d284f9019e0084030802904f600245094029800e000c18884f9019e0184014870f03b617da003c00309f2033c2f78021061e359403086c7000e088c18480c7014201141c9839904f6052419484a10c3e0ec490140458bde01841258dbf00520ca404487151b12030400f80210dfa14849828379038a3c7425080450dd240fc7b040458c8617bc1ff8653077a011405440a1800e031c1848223000613e406785ef00421bf403086c70e1e1ca4014831d21fa1ba412d827b0c5a196a014c5ef049636fc014865f07fe0eac050841e818f0c2400184f9019e007c37e86c71fae031c33284f9094209ba063c223000613e406780a78bde) (ReplayFast.packedGroup 6 0x91c27c426f8d721ddc3f9826f14ee27fc10986808993427c28a426f8d7214bc1e1826f20d6149488885cf14fa29141208a96858712b4404837321ae27d443e82c313fd12b60288515000600bc35c851d002a131c266909f162e2bcc57182d30a5e4a541e184a5095a132228ec00300a20c3228ac5150a3a0dcc37d451d80a212f40028a751011145e00288088a2b000c0178b1d0006014425e80050619133600184cc80a31d1402844f980c20962028c4f90e560144285c387195d0146285833d005e01444cd450999362622028c4f91732142c19e830900a2142400286b910121dbc2908fb5105e145447889130a221b9493f80b3121a326c48a45158426444406383bd0d224a4c707451193421b7448f450b89f22e64395850b04ca48ac0d993068a1713e45cc893709f22e6400285090d721e4440487830a5a04f409b8adb138e49d451640518a1200bc27c80051732142c19e830900a2141e55f880880a313e45cc80050a12142c19e8b990612001435c880900a22f5c47082130d02141c1638f228a170d3c27888088a1300bc27c8005173213f407c85091c5227ec285833d12c20204000450b95da24c429988088a1313e45cc834f09f22e6427e8501067a400400286b90a0f1dbc417897512ca0f0c13791111235140600286b910121e443b78783105e1404493892904de41ac49985058b9e0902280c533027a04dc5158ad924ea271227fc1c3261513f639586288077363401d8d3289f7095412e8c97001913e600184db8e8a3f9a266c34f25d228f2264c9d115c6430451b44bd80063f9a256c0611602124c92c4325864a4392244c21300da38f2239c33b067a14b455c40b38d8a1bfc69f8d550fc20ef43be80b288db0c2419d833d125511ae37584f106722332231c33b067a14cc55b445f9a4a24fa22ec01f003622da093d0db024d051e2c38146801312d400444558b0623ea225c0170c9d0ca62f78328885f12dc73a44299c3e356a20ec6bd1c85106e36a861a881b12cc7bd44079b360a2a201c6d50f710fee31e85c487f3149c67c43eb807a3a320fcc58303f10f2e2ef834e87830dbc244420582fa08121d4c2ef15fd0866369821887470b9450a434b91e60dbc492430d861a2b8a1a3ca3114521a245154335877a380a0c4c277069601040c4801b1a660cd435891ff1a0d0cd6221810885872104161432586e60dac4f6430586f24b0a01ac841164e437c81e8035077a1ae41e08305068e2c5c4e8830f11862c9c42e8829206a2c3420e90b8861f160c847915b126e0abc580430d962e1a245794305947a1dea161c3c306090afe3958547246d0a361468a94857719c494c421797b614a45f44153896615047004087848633aa033c1e1073100be017806707c20ea4017806722aa000c15d82c3040614840a94067805e455403380870cd645c4399904107f20ed41fd408780ce0e1c8aa802f1a0a000c04382bb14ea054e35c83cb21ad021e017915500ce000c15d839d03c2018484f85a70d960fac2908153224240143878348805f019c043838300060aec01783e1040645c415f402f80ce021c1c1802f00060aec10b830d05a629d421d430d842e019c043838300060aec0a982d3057f148421d4217805e085c84f8a74842f019c043915500060aec225866b07f20aaa043c217061a085c1f0915500ce000c15d86b921ae21f48b8840f010d085e10b802f14ea00bc10b852100ce000c0308f51022a4e0c54594010805085e10b915500ce000c15d82bf05a6115215fc42f04ba0294909840c84ff2c9c1b98a1e842f019c8aa8003057601842d3825924be10ea07ec0fd02a9021e132877a805f0c3c290820322aa0c3c033833507060aec01785e10dca101c9cf80810712079413f808720322f5a017c067066a0e0c8aa8003057617d4017821705a609fc040867f057d085e19a802f00ce0c3c2908153871201840a9832504b100be8aa8067066a0e0c017866b074500be001806722aa0cd476180f90cfe0e0c15d85f504fe0204043940d1d0200047368e651ce20ae40178216866b0c3c290820300ce0cd437281df080d0cd621482d30576000c0338e9d0102455420d827f0cfe17d415fc0f904e20cd47368e651d020a3c01782bf042f414c10b44598bb2406a187c45905a60c3a22cd15500ce000c15d84558d96103c1328cba88970e0c21dc2651011106e3958d91226e0cac0da9306861f4554033830f0cd6106c8e382aa861f000c033842907060994187442f84ba02949f143a385560e8c0e885e70505103612a8081226e1032127c24f02a510868318d3f1aaa0eac3db441b8e56483a20ac1e30b1a4342207c2ed0706364489b817a881b03e477d8ed71ca239f4147940c8807471430842c1858234ca132c2650c660dcc4d743fba0820a0a1fcc383238d0fd61c1828287e70e0c13c92b906550fc60e1914087df0c840a943ed83c24cea1e2c3831b2209e49e640b983ae4bd2028c051017214944ae43a38e6e0ac2033c06704af0b4c423406784ae000c15d806722aa0e8c1e2830d00e242fc40443c580ce0e8c43b806704ae45540388003074642fc18743a384ae4554033800305760ce41e283a30da20fae35c86f3079721f42ef877a878b0aec001825700ce4554038838f86720d4a033c257071e1b0c384806687731b0c37e86631885))))) (q (q (q (ReplayFast.packedGroup 6 0x16c5918b1715aa14a4380834085fb0034106835f1fe1016e3398625239e4c6c6e18427085a165c18c88451575002e8a1800d041a1ae4005837306720cf49938f85018e1dbc29083bd07861a442e88fb5060e030402d828d1aaa1d5c27284b9077a114422183a509423ab47268ce321310a3649f8b5920aa060a02dce0d0e8a24fa005d14300b612b4333830f00b60dbc1ba8333061a1bf4006822504360b4c7a7840705fa1034294844f00c2002c14689f8889f42f49ab43419fce0d04580440d957a0cec20642fd8bd20dd41b7820d21ae21f443d888510823d4c40c8607077a0bf2206c92f04721dc2203c2d30cce0a34569434180c2002a199c30d146e199c006820d1af61fcc44190d70c2e089458b85350a5224dc580806127ae2b5431582771551016e187800d041a4c9c7c280c70a420ef434785d100b635541a083331aaa089410d82d31e9e138485e81231b3e4922199c00d041a3e141de93270a42355406385d10d1e173c35c8791101e2b045898b09067626ec112821b217224cc57e8f4f1c02109c1994341877a003410686b9074a0d0485e85ad1b3e395403684531ed628ba1a0c6cb0d722c4c51a8b0913761a049778afd058e0de4091915a80b70d04744905500b50c3e187835f86be0d8676d8fe686bf0dd451b430f801a08349938f850a420ef41e1830f0b1213a46b1804309721d1407a430f88c61d1422f42fd962e28dc56a830f197e419c58642c38cce0b4c146c2772441002e36284b300164f5c37181ff0f46008a11ad121229d0866213825f0cbd085e1218fe283eb2e4486b405b80b61a242948ae680b712a4575402d805a016a0e7c6711b59044e2f48f68816717a41204051885a392a01acab306de2702006c00d000a00bc01a828c801b00d4001802f001a2c741b98a16801b1b2c028802f006a00340018cbb016631d4294800316e2103462240b3839e14d44cd4035806a1bc408982d3213e02cc01a82170a5214d40fa811305a6003419c8f23217a2502059c1f501660b0c1b989f48167044c16980b300c2094c11a81f5006a148400682c306e6133450d8a1f0c4a0864426842d1082283c72f91188587044c16980b3006a07d43658521001a0ce416192ff171d0b0e35c876f105e144c6bd83bd05f238c425184e509c233a4145c71522d502ce0898035042e14d40fa8051001a02cc1b9890481670b4c00186b90ede20bc3bc8f530a6a148423085b513421b9c28980b3077a26348ad8fb71949085e0fa805102264084169833925fe2e02108c2d306c2485412e8255014a325c1548e131e9507d608982d300a200d400681f5213e1484001859926ad07d601a800d02260b0c29a800305a607d449b806104a608d400182d3099a28f45918b272332189410c884d0ffe40d442e9257114207e41af86e083eb0b0c294853505fa0b4c001806104a608d435c87790fd22c0459185130c4a0ef4593828b039b33a46e8411380060d3c0898051006a003419c833d039a14a40fa8211042e13e41238d671685085e19c8217042629a210bc6b90ede031c7da86910ba20c1c5a48bb3042d084635c890f127a25743b78213200220bc6bd896283eb044c19c81f5042213e4040824713c61224526421183ea1ae43b7882f1f6a00d40e685290226148400683390422101c5248a81081b12cc3738851022a1e8c1fe840d2821101e28983bd1aaa29345488a8513221b9c4288aad1f32101a108c2132222031c6bd83bd0d220c1c0608d21189507d60288113006a0cf419c86eb03ea0204108890b200208ea108c2130912031c136850511e907d635c876f105e14420e6c05117d6014450a81130d72408454d8213097a1a02089c035001a000c1a7800315c60b0c2948003089e28dc00186b909921c143d7806d213e0b1c34082971602084425981cd02262c8a0e6c8c30d721dbc417879110321e0c3bc8f530d9644641de830f05162c3406092ef13224e5c0cb81950cf207340fa44c98006274225ec2c7213d113e29a82fd800624da161c00300a22c5a0b7c13d026e065a01ac2c3006a133400a403585860034028803506e628544fa8373095a0b4c86b887b1ea621f442086cb0d72133450f816f0ba64f4c81e825f077a0bf415482ab0e821c3c38a84a322b6139c504883d1d2232520b7d0d710fa21743658a1f0ba64f4c3288427089e10b47d3816f141d00d60018ae321ae221440c887d058600340018051095a0a142668034895b000c1a742c39012001416182cf00062b8a161c809000a0054006836105860ce425689e3149a02042ab8e3a895b001425e42c3802a0d84002800d000601440178fe7098e2c5c4e88a370aae359c27c806d01022c04122859d0f1a16b4727404584264c9a006c02f008a0b0c006436185a6199c90a42c3800a0a360018b70801b011428a800300a200bc16185210df22c44030833912b64e0c99d883d001a38a4146400d85a6094c8b582a9001a02941b0922a851b00bc161804500a20a3428a806100062c4437c85210d721c1419c878512b64cec0e48c1f0a5e2f9c29793f514210b0e0228515000600bc40490611c5101162568045002a1334378826f800a0b3c35c83390eee1e4488787f3100a0f0c8e94045808a0b4c26440458586000c0288045062214bc1d1404580a212b4161833909920b1c13780448a3b) (q (ReplayFast.packedGroup 6 0x435c146c87d10260a34175427d9fce002c2c985ed1fce09f4030854b23550b26005807111220d4a13ec183018209f20c1c1830672176a13ec00b0bbe09f2146c813067213cc3cb40f787fe03da111c0ef0f2507be3628db30d5e1ac48f3829d01ba34ea033c2d300cd07668988da704f2008a0e7c0e10f25065644f85330a6a2baa0bfc593089d05260838f651b7613e207fc6bb0bea2604049c36b0ef500d61a0919e8017000c0058093006a3f9c83085571986086c2178866806b024c0058035002a199437886bb1fce0d3c13583db1136155c6618fe919661d2413180e90946124c03d8b2d084e21547b58c5a8127002c01a80150c7a17d40498fe720c209ac106822501fe09dc19481ee81ff3f9c378801501fe0ce44e88b23162e2b541648487161903fe4f18b3d158a2d7423782d910e6259c5b54093806a1bb4378863d00161aec049833909b62c5c7f3834f16462bcc3bd8873113a2c0420e83151929024e01a86f1001617d44f18ac516ba0b3c7f3808f01a221cc7698b6a806b000c0bf8149001603fc19c8035113644e201ac03501fe0ce4593809302fe0524365800b21ae20249e9887d110a0ef441488191fce2c5c4e88b0d09621eb458040ff82fe05240058223092900d6001817f0292002c01a833901fe0654290889b051a4d5a0cac809071611b42ab828c81ff024c0bf803506720cec0a4800b0d76065444d8d9f01fe0ddc294889681ff1bac07f837b159e26ec565419590120d2c132889b0aae3fa46cf86b7039e3d5201ac00b02921aec0ec81950a4200d4146cfe90d66101c35b40358d76002c049814902fe06540ec80350a4210bc1468cc320c2086c433428d851a1aec3c8880f0ede3ed43bd889d0a4219942fa8cc311363fa40608d991662128c2db8f2d04260ccc521428d957a26ec44d8ab884472e04294889b16d507660bf814900161aec18b81950a6a14a444d8940832b2024230838b006905fe3958149001605fc1af83de82ff002c0a486c50b1e1cac06b41758f22203c38287db0f0a1dec44e815d07ee0d642b8819506fa02420a4c003029212a41b784ac829305240ba84ad067212f20bac00306c205d20a4c00303b2112c1b7800b03b2112c0a4838b02fd07be99f822282ff07bc0c180030b82024c35d83550ef61ddc3c888370fe62014407817f2222084c1de8d7b0519112e04981d90292002c332800321ae21f443d88291ea60e2c404831907460c4425383330d624a0a1c5c2d304ee397419482251f7d07660a4800b0cca000c2c5838b086a05d429081f9000603e40ba800b089613ac0ec8cfa83f31cac3d0417580162024135846c8293000c0fc814902ea0dbe19c8ab482eb05d40018035030607bc830820d018e3e142e883bd051b41545be41758006024c35d826502ea0ce41b7828d20962ff2146cacf0a5e2b220bac00304ca1aec0498791101e20143bb87f30e0a1f1c927883708c605fc0ba85c12222084c2db83bd1af6132c1464149812607e400586650006435c0a4887d10f621044148f5309120ce419d8809112e0d2c830820d0c02173c347833323951226365803519750e3e0ae900c83f3000c049800b0d76168c132814908c607e419c826b124a23cc825892c83f3000c0a4846304ca002c35d87050f8e09ac1328923127e24ec48588f505b2084c06883068293435c43e8265249d024e005848908d61224001800b071e0b0c2648339164e07e404986cb0d76435c9e9887d10f60ef47f38b171ea63554258835702922c0416991f319291326005848908d61252049c72b070a024a244c003091212a42568339156a12f60018b270d9632ec607820d00063f9c83083ca895b21dc24a44a98016000c1358fe6892b000c16788088913002c229838e88c3000c36590d7197621f41aa89c121422892229c585089f10fc87c438f8016000c1c7844f0672114c230846b08bd11860018ab508bf1b2c51e8cba88a7000c1b0444f8006002c01a844f0912117a227c003006a113a1c7c003001609942298461071e1226235880888eb2ad440444618006002c230843b08d714846ab44618006099422fc8771011114e00182650016113e4048521089e355c225444f8b0a169468d444b84d611aa206c58f0aae1ce21a0c27926d90b262f48341087e0b2408382750896008a203c27925550d7e1ed835e87bf127c2c583db198a153c6638e0f0b9a15cc81c847487171bf4336858b19521a7c111436f84ca27044e28bcd13950d7e3958f5d198d0d5e1a7877a868301dc1ef8eb086674e5c15d90b886330e2c1b9838b06e226d201ac35700690b3e6f48ac4858710fc25a8845037e4d0a0adc9d1161a2bcc0ad8b1682ff26b45228a3f1486056e2978c17201a05fc6a0400b8bea000c0ad800b059d056e571800ba286002c31e82c306720dcc37880150c8a3f9c23788cb11921d145c082fd16d61ae42ce920725e241f442a82c5092a056a161c00b0de200548a1800d041a1ae426d8a7f1fce2b1458b85e905fa2c0418c834f058628f218cc59d1186231420192f110aa2b543388cbf14aa0c3e3408a3685fb018402dc4a124b1002e8a1800d041a002c02d837306720cf47f893271f0a031c4a583bd0ba22e3482a88810e8a14a45bf405b801a08348a1800b164e3fc41b782fd061a1b2c1068c0f207a20fc7a987e90fde) (ReplayFast.packedGroup 6 0x5542908027070648ac0dd80290656090c12687eb0019009e04c82b701a6055409785ad0dde148408f86bb0626099409c82911b3e0cfc03087790f2241f483d87c90052209c3c18027142a2be45678c9b1609009e162852915ee2b2c45f89c702ba339c6f2848b1946009c04b8192827316b43bd8779113a209c09c8a151512295c64d8a7c8273148408f8529074e26cc5298a7b07824454030815d1d3e339c1be80291bca128c24580271fd204e471b42918a42001435d82131f0a03fc06383bd01820fec34784e50d660a4450a806102a20c5c62b8bb9193630ea148c52109ca1acc294806102a20c5c5d4829118623a7c502431783821f4a097c5210bea0b346c8812f19660032166cd3f01b212d42c185671aaa418c7fa824321cd05560698114825f4adc0974115800a435c43e80990d760d5a07fc6bb01fd034e1ce886b03c20264069852102aa04541f6838700b1055629081e1000a1aec53885db00c20dc41098155018203fa069c34b000a435c43e8829102621040f0886b023e026440480d3059a0c5c1918d9f068e28bc2c9870286470bfc18090d8862f29b46048a5114de12ac18ac2ed185d0b3600290d710fa047c1898045261a0cfc6cf87c91eaa22643ef82c50701034e002880921ae21ec40e887d0d9605f404c8313154e049c15c8a511a6e0f1c166833f145a1f2c8c4859d117212bc06942cd86d60c048c48a528573051440440ed8dca17a417e80ec808b0dc4022421785de085a15bc89b1f020d4c006427f8ce23272138c665087e19043578d0282730e940064113a3322c9a04cc0030131037e37e811281330264395850a81330b4c04c83870619026616980b905a60264006866d056201dc1558ffd06b2097409c831701bd04e62268285000a163c7a7889b22060b241ed8419082244a41e480b1254648ac14182c317c616b41c38f0b1e2a3cac7a28f3b056e123c166409985a602e4169809901be4bd4096c225070e1b9c0dc81b5065e504419583fd0645037e7fe8270813304e444d81391ffa4bd4112821b1e9e477400f858f0d8a19b400281b90d0a101406f8005062606cc0da857906562f8c1268f451e56381c7858eb91d56123c15c8099025a385a06fc0df10ad04e67fe800502723ff4112821b000a3d3c13f86e7062a0e441cc837901be1c4419a883f0fe63d4c44190d70a421bbc24685970e450cd63628225041a180419a85cf26dd0c56112821b1e9e14f40dc848c84ff3ff410680050d9616d486b887f181e09fa0c6c8130d761dbc18a818c86b3090c83b43558dca091c33d875508a214721a9ccf10a8207140dc8d95049a4cea19ac20d0436089419a860684c716b41318ed886530f44228421d843a008a186c391036a4c2a150c58f06520f5421e82a108f504e60018a7521ae21f4186884102710d2e030854b07d904e619e880905fe0c046bd813912e10c5e1a9831706950d4e395854306810d2e0018005032a435c404887d10f621747a98a3d16460bb430186e1164d0c5e00283170a4229d439583418b16127c68c43178d76435c43e887f062a1dba138c6cb000a1bac02386f310fa204c404831515e609c449b903116010c5617f8314831b2c4c57e8aef139e16740c68d78862b204c4208d7b0c02493c34783730602133c4fe42fd85de090c85242eb9a6a4e42164cfe919ae074a043c3db211e021a13fc6bb0ede09fc3018a3c851b094c146829f9e9e1dc2146c2d30246137c0e0815084a7155c112821b05a608e498040878cda163c1ed80610aae330c270842f01b21abc35986b708a2090c0438253053e4cf213ec665087a0f3ca05426f82da0da2097c1fb046504ae21e802281c3000c02d408f8b0e317c78e4067887a0f3c2f78be080b7038437686f1002a002c7f381e110d601841ce805b0cce019c83082d30e22086c1c8825b0bda04ac12480d50bd2114407b808f15c62bcc58b8ac5025e2c042a58a32811f038402d8fe720c2086c00581e105a60e44030825b049221ac1ce812b06f21bc419c910f1702106c17e8b6a80b717d400580e11fce0e74030886b0dda1bc4047827d04de2b8c5798b17158a04bc02d8b00825f04bc252828d083509be378833904de0dc4526427d801603842fa8fe70de2023c1ce886b0dda164c43985ed018209f45798b17158a2c049298d6e851b1674928427d8de20ce48878a4d16d60dc4769414980f219948b5859303ae4692070c00b01c241240a48fe68307075c0954149801607840c180e502921c9a0c1c183061a060c19c887706721b2c5ae8d871699060e070800b029f078409541398d96435c65d874310fa0bfc3478d768257164c03c81ad037a1e92070cfe700160e74005812b0362002c0f0812b01c2060c68a80c1061a1aec19c899906e2084c07fc76f25c6031a070c12b01fe053c00581e10d961bcc13e83950e2217b406080e1006a04e4146427d82560e1407fd0d701fe21f20a7c00b025601c407f887d0592435a07fc30d067203fa0a4c1bb029d04ae7f3812b235a002a095cfe704d6002c09581e11fcd04ae7f381490016073c13e812b079e0b3e1c2803482573f9c0058593029204ac0b481aa8257052400581cf04fa164c33280d50c560e1401a843d08f606741b280f70255052600585930bda002c0e7827d018203543158149059e148443c8182859f))) (q (ReplayFast.packedGroup 6 0x2f3a0c7cdd515ae0dcc4f9418d95ea0dac5d1416f82de28e41b68ad682df0dc41b58a5e8133009c3e08ffb0006442404c415584be012c80e8c90813300446158c8f1656174435d882d18a6148c04c414383c2073a08ac4f510c9044635d927a8133129493e8ed28107167483d405d963239e457a402d8d761ddc3b787f3102a2cac8e98c2a804f11dc0b78011023e0c4c1a187a70e9621ac013808705a603640748115023e00b41aa867f009601840888083186e16b4786805d1c11020e2ab878d084209cc6c8402d81320f4412981cc804f004408f831306861e9c3a58143004e045408f8ffb0cfe012c44d806119660f6c61b85ad1e3e00b4704402790d605bc07480830286036406081150022047c18983430f4e1d2c7fd867f009601840888027186e16b40c64027822a00c4013414382de21ac0a1858f01b203a4001910304863fd20a1c86b02de03a408a80111b3203647fd855700c204440c78c37005248ac0ca814304b6090c0d387150ee1050e2ab8061005248ac6cc86fd01b203a408a86c502aa1c540d3814307120fba0cac4b709b243820a1c55700c200a49158d9901b203a408a8d610656050c0aa81918e220e520aac48300c2155c001910309c200841de80d3041a36fc0aa418f8aae1e341668021078906367048a0d1cad05ee112828c82df155c9db41558d761ddc3f986050d16110c82c907a81a70f4406941158ab23f62088c2171b722142063cfbd2785026606c80e910ce11447198cee808b01ec59640338d761ddc3f98d7b01fe2c92013c6bb0ede3ed43bb87f300c2000c3c6908f04860ef412c820d0c0a1a442e883071649004600181110132011401380110a421d3419886bb022a00cc19e813d026e14cc51589c515d21e441fb878315924bdc0c8403380220444290874d008a009c04c83310e5600cc27883410a0100ce00881110a421d340228027022a026419886ef000a1aec3c8876f100a00cc48a940d1222129c07f84d105f217ec41940338d761ddc3f98033000a084c60e80ff018e35ec26585cf048225c208ac1110a4201140088027018613c419e80450222009c0088521018613c404c874d066200ca061c6e722fe06ec69c40338d761ddc3f980050dd60c4c5eb88e10426307407f80c71af600cc26580c30baa175c10a88a9114e1cc47d582470f3611340368081047a38fa088c11503e20042022c0270022026402285210e9a17d4395852102220f6c16481d3007a036c1ef41118a42162400691050466007417e80f5031d02963a68589096a34fc2b3824c808b004404c800503e210ec2c486c50e560bb421a8383081e05ec05280d704960032008c0030022009c04c86eb008a06546a8837104261bac023800501fe031c1fd85cf04820802022c099000a0ba40228b17002201140aa8099004e044400290d710fa204c4428819101205bc1b6818d2456055c4148af3201a2c320b7ca2b02de28ba0c6cac9159a05be81b81331a8104460028929125a044486b84a70b360c520aac045154e001404c82b9146d0446484892506da2022022c011004e0264002833d02220114488891510120c040fa4111804e02640028aa7008a0d6c40440118022009c04c86bb02220554377818d26ae066c1a289cb125e1e443c1889b02de0e3456e419b800a1aec29a8309125a166c3b7889b20f620bc0068671041a0acc6bd8932831b055437781110022009c04c80050dd61aec19e8309031a08ec48a89170b361dbc83d882f0ce2226c159800d10b6246a0c6c33d0a4200141098c1d01fe0ef406083fb09ca348435286b3214a06341238992831b091c4124155822200440138099000a06340aa824f033628bc4d586cb0b36072c7d2424f868a20220cdc111000a0264013818d179620220c6c33d02ab0c244044111804e02643758591031a14840cd823b09663444270856701ba05541de802701321bac11d800507a202542078110833706340138099033614842c8800526ae12cc68884e10ace03741de83d1012a103c5938c9306da049c29a89248337148400283710426307447c80fe823b047406f418d813200140c690d7101221f44208a37004e0264002833d06b649fc288418d8b2200443628099000a06341768383245601c40b690d710fa2104404819b0dce12cc965829d0b9e03bc95f85fe8337009c0028be30b5a06ec7aa91c5005619c432c870f072a03140cd8263052639520c6c0050571004625a8583002214842b38d3f004e02642fa818d049b1f8400e82331aae003211ac24724a90636008809908d6319a0aac9090a6a28c2088c33d06b6324c48e401181320014008811108760b0c2074011804e026400285f5022200341068011256e1b24119801d01ea372c6994111804e02640028aa7101205141ad8a3681a7332401140278006034c013847703ca1cac0aa85210222162c1cc800d04a206320c9c00d031b08d4209411183ca0c747fa8111049d04e610980fe825f010c119402781a60264013812f0f82148409c8061005248aa09cc2650a42001453885db00c2084c07f80c102220542097c02701a6026400290d7025e2024132831107460c64176853726323b3a097c005013204bc29b843a825f001486b8885103221ec7a9887d10ba210443f8099087649fc176818d1af61b84106800d1012114c173402781a6) (q (ReplayFast.packedGroup 6 0x16600880270012001c0168053000644245b48095041a0842029c0532162000c5b480f9011a029c858927f0dca400417e82811cd604d4769822b0901014e001910916d201ba016c0090006009c07c800700221aec8848b6900b20a14169866d0f221dd4016808d27d2014c03b80470482100402f8e7680ef091c30b831319ea33dc7338e6f056a08fc3cf909d0f4e1ed41a1842b028239840808f9d10ae4c2a016c00316d203e433f804b005a01da02cc0070012009c0088059000644245b480f90d76007e00f80a7a002011a00fc08d24fe1b9480082fd003e0a042c28e6b040204d41bc80e2811b158434182b280b3009c001801122122da407c867f0096016403bc4791cfd01660088027221200b6025867f000603e45b48521185600b47404007800e01643438009004e000c008910900ee11e404640778012001c8848011004e000c35d8791103202cc03b80a712ee304c60d8133026e3502053d3ad165501de004805922120044001802702924d946158077014311e4016cb2b0d761dbc7da8791100a00b42fe91b280b3001c00480270022016488480a10976340c05982d30c06000c5b48095041a13ea050c00316d212ec6818003016601be2b6809480b3002401380070022442402c800316d201ba04ac6bb0066068c61583c31f1d01be35d8791100a30ac23c816a80b302cc03786e72076016416992f480b319940018b690d0a016203bc6bb0ede3ed404a8791100a00cc0e69033219e084c6a8406f816619940018b690dce40ec342913100b204b40db8dd1036a01dca0840598d7630ac10487910ede109c595880f1f6a02548cb898f1526084c27640078012001c01391090022011c001808c800f009c0048059000e2a9c0018149087e03b413840598022009c00491090ac2000c5b480f9008e0164730806f1da627ba037c9771836072c5004059804e002488480470ac2000c07c801116d233d400381b9011a1bf43328585079a2d1442b830d0d09001e004802722121584023800300221aec02c85ad186e01bc7638007008e02360d2802c800f0a9c2c98791100a201c407800712ee301c09486d509ed001e38180070266263a037c1d700b344242b080470006013e07c8b69003f16b461b8e7a801344240088009003e364493f8154803f00240138011003e013c02c806f1136013a037c02700221aec02587910ef6206444e80a9096a0a2421390ef18fe269c62880a10342288202cc06f009f016404686bb00961dec44e80a9009e00e629e84b30dce046c250851b07fa00e4a08408d848e1b941c386830939016600182c108aa06ec10a84210a7a0f4402c401f8022002435d877b113a007c04680a7113602a2053c19b02310236372859105fa02bc0fa91e707b61d549bb805d0045007e00480110d761dec44e801f043a012c05486e7096614f412682eb05de090c196804f86f21c92015c2ad056207ec1fa401f8dca091c1c3804f065900260138011003e002433282c3011a0e0c915927f037600ac8e28640811b01bc1c386fd0d8a023437384b30236073c8e28dc50cca163c001868500e6190489888b708a20c2c01e8dd0811b0b0c03783870b1e1aec3428c372262101404683db05a64bd40e481b5046e13842908099a10a3202046c06f070e19942c780030d760f6c3b78fb5011a069c35791c509ce030404a84e1036a4d6c29082a5083d025658c8a9d04262ef2046c08d1ac20cac03984e7022e1262037c3870b1e000c37282471ac2350c04c91dc8013007c0138009070e01bc915927f037606cc8e2802b260e1c3c320406f812a0e1c0018685014e199c169812325ea06d411b91c50cb201bc221828709cd029e34283870006029c3878715072a06d411b832b238a090c7b28db308ba1982053c6850412029c2214095870e1bf436286e5048e17a46b0832d07660c34169827b22ae1d547cc80df0cbe1c5404c4009803e002401dc177245500261c3803b0b06002404a8059870e12d4202819b0656146497a80590942092c9a6842307c6137471980bf01a500ee25a86fd0d8a1b94123927f0bd20ecc00480df256e0964362803a803f00441c3801e809f1d54668401f844a1b1435d801f03ae02e411182d30f221c14403880f10321ebc08e86852262013c08d9410809f075c11186c501720b4c08e8685226200d47198665009e3d940d386a303dd013e2d680b9058e164436280d7065602346b090a5037622347f486c9069a097c290806b052e2a74543804f15250476123927f1ac2047200fc2250b2208f405c8dc705a61c3c9b286850412432c221824d0042007c594424d81de0f8c9bb423da61606ec0eb80b9035a10cc4f34225896a087421f8d52843b02e41698c66842f150c0614215837a4c2a100c247261613fc6b081bb0af107d626a84d71c0606be03a81ae82330f6c08c8243070e0caa0e7c6fd05de090c0ff8fbd198103de33280f7087a0eea0e6cb0f18d22edc54985d10d55066e0dd83f0823334cc25a91e701ba087204ac53d0966456c2b383d12822046404a40af885e36d41f480ef09d1026612386e500be0f8c85282590d664aca02ec2f1015e08d2013c745004e000c008809922121f0402e8383031a0b4c96191c0831b00445ba405da2120184001801102de0b4c0ca818d163201745818ad708360c146ea419586d6) (ReplayFast.packedGroup 6 0xc4c042807718ea31144718bef1916148c60f80050d961bcc2528dcd261e226443e8fa705320b142428813092e02b442540858072000403082d304ba155c030821b02f501de9378038809f000401c814f00720004043800724de311458e8a171916307c0688005231100e6000802b0cd634ac1a4904127421a8c016c733016e0a0a015c007221200a623f8c8a801316242a98f8b1e9e0f64270400180520004004847703ca0e74135855d00c2064a000c0290e56371c0148039042e002401680010052003439580050dd600ac1328076800300a4004802d0072021400683a5000a001c71486cb0126024407c89fb000232ec299896080730024016800d005200e4361804f09fa03e41d6808d0e12182c3048dc52016111c5f0408d8dce0d241d484bf0415013e004802d001a00a439580050dd600ac132804f00ef1b2c0b18cba809f00a4004802d010a00e600683a50e5600140038e29101200e427e809101f227ec2998961000100e635c800715f600ac5d3852d0a122402016c02903e2013c016802903e200e4027c08d0052085c0038e2900122bec04c809113f62afc252804f0ea201da04cc009011a00a4049c54f01490236014872b011a1a6c0468029007200a4016808d81260024014872b000a001c365808d03c61d34983852103e632ea046c0070d96131400286b90b5e38a44fd808d10122bec29986e7126222c44598901131240ec253895305b205d2049c0290e56371c0148093005a024c01c802881270024014872b000e02446e38007011a13f457d409198d62bb2046c0071c521cac00284eb0a0e01ce24f858b0a9e3462035c58d01ca0f9c9c9404f9da625f2016c5430a1d004629d81ec801300a4395800909d6151400881f100d6150c042802d20320eb406190731c3a012c33f8f9716d203e473f8073010200040278a1d13ee2644510404f809602340368b9f02ba013a046c9210a1a04f41fb4073809631b46348a9308b22eda035c029001207c42a280110b5e001c6c18b1f143213f46108543005a030c5e18c6302ba129c0688aa511ca239c04e89dd197a398c1fb85a104c204f40484039a37600e2027cae5173e2fcc5358bf705b20d72023ce250e41002601480950e8a021439580a11b8e442483980110e5620b4004840f18a626a45958c8f18562f3c64884a522ba0b644494009a21220d48aa83bd041a0024015d22b070606ec0624009a0e61e4440287050f8e2da4004921b005500e624f872d0cd20f747348f768053011c3e08039205600a2023c039008e01ac014910900e6013c291851680e7001403585b5101101ae09382e505f648ac6c8813f081d011e01c800718e900e60358029000a011c37383ad0f82491c01c86cb00e62bcc1e5913a80e71b2c19e83a1227625d201cc89b070e00e2023c02900d6011c0398b010d960014294859d11323d547d283790ce2044c0e4883522aa4a7c1c883e507a6092c1f98dbe808f1b0c3728755237648a412385e12666011c017407380520cf403591090d9600140398371011a260c02785231975023600289ba80e72a1436580050d720c4c294859d0de622647aa8fa51f4e21f4162809f1012024c1b9876680d700a403587c1000e11fa035c029000a001c5518b1d06e226ec6224029805244246404029805244245954029805244240469019221200a404683ad0d7e103c0b7806a808f08d4196900b21f602ec1904029a2122cac04a9109008e00a4372851d0eaa091c33d900a80531afc990802900961dec44e886518a500a6030883522aa178c33183e507a6087c805810d00e648ac1e280b1186e00a40a5852103920262027c557020a080c7f6875505c2178410f88e8808f1afc04d8047081e05bc16d806a808f1b0c37e883522aa178c33183e507a6087c1a4804700e61b94123880a808f1584023922b078a05b4027409b87c220d4207816f013602863729229073d026e35f8779211a1ddc400877b113a012c41688650e3e026c5438c51175a165c2c18448812b4424046c007191501de19e89cc80bf017c2f3931080df176480b406b991e2ac4648840f0096176480d8bce80bf039c4338e2280bb3f945114059934a00ba029d14925bd009e25286d50b3a009a015c18f005500ce2138f6a804f009c0998129212e35e2013c4a50b76360441c81251615007e6bc8fcf055d00468a4816f0706341496f89d2800f000c00891091656001c00f910900220dac0138383179d009e1b5910905a600441c88bcf036648aa00fc0072212000c0c64007800e07c48848027000600440cc8011000e442400f872b195e0e0c7ff81c906f2000c35d87910ede1de43c18fb5211a2f3c59582d30b6e223c106825f055201ac0cb8a22803f44240088027003e000c0cc402d8dce40ea015c93913a60fe4581401f800e442439580030022007c0ef9306803f2cac35d876f1f6a2ac410985b7179d001e015800705a602e2004caf50b6e2e8a003c02b000e002401380030022442401993b300e21aec3b78fb50f222014001802d003e029c269845b07864a848d9401f803e091c001805d1b6203ec12c4033985600cc4d185d10da62cac1818110806730ac050856d006500b657a8ba3108629e2015c0070012009c008802d00a60b4c02c86e5048e1d549f48f23192e017c2288e331a8608d401581b51111)))) (q (q (ReplayFast.packedGroup 6 0x2d1c5bf90eb0166014208ec1db2355010e1f382691996010c05ac0b509d1046e2cd8cf2805f332c01740af8b2202ba024c049019104660028b2a822f1acc95641138d761c1206ac1e7043207a202bc0d500ad02b635f929a80e70f6c24f80731ff202b2088c5b700022cfa04ac095149d04366898fc2820f174c0e3406b80d615542ab89a880d7155c03540ed896a15e469992b723c1037e1de8834812b02545c540cf848a13e2064c08701920cdc01d8994819300ec0018b16810f00ec0438001170102660018ac4810f012484386df010e00045b54087810e01243b28521000202640138b5c81334634024c0990092031600180a1800203844a34099800600045628001010e026419e8b9681333f24214808700022d745b58ac50a62167436a915d011e204c0948438811f2a648ae40878002253201dc03b107602164d4806b8006043201dc00300023f9c41d803b009300045cb403b90760cec19b801180062caa007c0cb01922ada005cd05209207140de90dd093e1052002c06b146e012456a800515e6003c58680110d720004562837b05ba0c9c593803b162e2ad4005403b8d72003c586806b146e012456a8001158a0dec16e8327164e051400883b920962742005c5e30cc61b2c00580c500761bca035c04915aa0044002806b164e0054000810d158a022c76d837b156a3fca035cd2b002101260088049164e01ac020c227008101ae035801100922c9c2f18663000a2bcc0078b0d094e000456283b90da22c5c55a800b0de608a41de839b10223d4c413833280d728dc0088049164e198c38086c30d722744035810d0e5643a4761808501da0b1c571820d0d0101de5e2802e80d7001455a834f13a20044579800f161a000456286d100d621f437993f9045101ae51b86b92141012600286b90c8a00540248ab500022b1436886f310fa01ac51b807121422742035c049000a2ad4322801500022b1436886f3110a206443e88291026003c008804f02b5012638080110d861ae4395808515c600bc10680490b1a27440868ec3044e0b1c187404980221b0c380872b010a023c0248087001e2c340868d05194210541bc8ac31601012600780110d861c04395808515c600145798b0d094e1ae47b685970b3e01dc580400f80920054007806b0b022024086852103f1023e361904680d7003c0248015000a11d2007c6ff00221b0c0358b170b02021c0078145019e19ac51b40878d86411c1a7400f80d62c5c2c08049002a0014579800f002200bc0b8843703fa10c40a38b010b2e14948c48f550182044c045867c80d7003c0248011005e16bc11383ca80930044007802f044e00440028af3001e01ac5808525094a021c0248808810f319c1a7406b8b5600440078ae3146e01ac25d802f041a1ae404388090eee000408682290fee087c11683bd011e2744340916f058e109c0fb80611425021e0a28cfd069d01de15f810c80d700145798ab50a6616042d282bf126d01267fb803b877a08a2007c00f087e0264008400f800a2bcc0078ab50a6609ac49b400f802a16140088669089a1b0c46188c5001e01244e88435162e00ec562806b160205dc6b8406ba1ae221440c887b1ea632542ce930f231e0dfc7d39351236d012633486ff0d8601dc62180de801f2c9c008800515e62b540008ac5001e01dc7708a36801f005422f400b894e021a002c011001e01ac006822700d627440078ae3146e0d3c0068005041a012458b86b9043e08b47a783e1106a2c9c4dd81e71602097c133853d15aa33b435892aa800b01ac002800b163a026e1f0822880d7016c58e800f0002043412b81b080930044007802f021a087c1168008801f003c008c05b1639003e1f3800f162e00440838491161a0284088401190d60432007c00f00d60432007c01107ce041c007810d01360122083c117020e0f9c6aa85530219045e083810d04d20f9c334858f0aa603a4217895100f701ec99e410784d22744083811196022ffc0864107962e041c1f382290d721b3c379887d110a428440c8a3727820284586859d055e16e449b849307ae219a050c6cf07ce08a475080a10926109c7d6410d80023f9a083c52911362c0207ac03d0162067407a4101898e2caa07dc00315d603ec0008b55066e36244b640fb983600045aa833900062baa076c58b0b1a0032072c195165502d607c80f5016a138202dc00100b5038e394869a81bf05fc03840d7a3022caa069c6d706f64bba063c59b232e0aec83d40c59cb6485a061c01926e5025e04b878a817f2e5c02d8b888177158c2d640b981de3d3a029c0532292274a05bc4ab0b3e2e6a020c66b0bc6316413b800f02c2041c020404f85a6089c02740b393b601b452240ad8e1e0b42054c00101c1029e61b80e118a902960fd80030465028629491f6813f341c358810881370884334858f0542219c39a40998bc646ec3348640812b084c0018ac68127084c59040918a9e074a046c49f220d021e43e887b10523d4c19940858cd23d6a03bc2d3044e391200bc01d002e08ca000c003000100b633585e70442184a003ccb30f1a12d400c81ff018d0006000802d000e00ae1138038800f001c3e0802a805b000400380950cd61b9c1d68349208200b2027ce45005d00e69c0802e800f000400381dd0071001e01c80011db6013c01c811f000e) (q (ReplayFast.packedGroup 6 0xf6c336858f09c21acc08b92ab0032030c0528762808702cc44d8c37000222ec019866d0cd2003c1ed858f0aae330c07480eb09c210bc6c1805309461e443bc880f1ea615ac0ab934706f21c8a019c0650166226c0218c370006360c019807480f703cc2c7881b023e23fc03d40338b1e0f6c059800f0aae330c074840d09c223fc251805300660112032c0b31136010c2d6801100ca0f6c8b84065a376163c44d810500ca388a021c89b0d9602a435c80bf005e0054379887f0086000c062840d11fe38a43b740438102000c02140818aae0202021c58f00d6010a05fc3db023e103441a80c4816703e46ab405d80ba3202040c9510101023e2c2800e80a307040c8401f8e76070c2a99082801f007c7e4801f001e10a488487651b12156c4c6805116c2000c19b8af680a3263462d86d5003e1d94290859d011e201c41088a310720144391408f8b3a2ddc60888db1f61003e00f883b0006007c6c4800f001a24da007c01f1b120004059801f0eca15546c4812b0252003c0068564801f1b5c00f87650a42003c07d89870206023a007c01f0eca148439480cd26d6003c4ab836b01b1003e02a936b094a1b5c16b800f0a72257c1e180bf252a045474a837906e219c42e9891524c6262a095c01f1b12026c4c440bf992a35b498e40bd83ae4732059c00d1285003e000800f003f31bc05f80031619003e3b285550ab636242a480bd0166000c0078521210e1b2400f8129801a25e200fc4a5099e204440e801f0b3a35bc27b831b010d007e50a801f130d02f600181291391007e00f80bc80e701cc04841298eca36242aa855b0a9224dc5748b17003e2bda08fc27905e647fc092405b80b615b202ac0550e1a281a02ac6c10d8e015408640a7863619d204bcc370152315202ac06100021d14169811f02521c4c386869d03b60e540e281c1037a052c2bc80a71a9a32e4698809700aa05f47fc8cd8814f1b0c36080a6825304a4363800d0d861b0405089a88253152c03086972355032e11782ca803f032c00f4127894a1ff2092c2f31c5503f689080fc82430c9465d410f96ca32ea086c00d010903e6001806b801a01aa07bc00301ee00346c4897e81ef03dc0018afc81ef323c000833916cd03b68f588670bce183470d860e804f009c52a40e79ba6052c4d440e18b02169415f40d98d76100a051c00d01450336006896a801f003c60540bf80024cc205ec33716dd003e102800f066e23f2059c96b066e2d4a052c2a3014901d600689a880230bdc008406980d6074a032c3e70cd2185441a82e301ce03b40c240638d860f4c15e40278006000401388c50672232a014c0f90d8a4dba013c027107623ba013c029004e23bc00187651b12018c032800d0aaa22a2032c065126e1d9403485492212230408688bc80cb01a40328ca71056205442f88b480c7362400688ac804f00a446f88d70eca14848848003118e2c5c01388d50a7e153407d88af019a3382013c7650a4201942cf8787004d00a647787650136009c04d80030eca1ca4360802900c6048403a4063800615d2014c7650e5215d49cc80a300521d94032806301a21fec3c088151af2157c2a488aa81471d942af89368137000c00640758abe2292014c55f1151009e2af88ae803b164c332940b08fa01d4095400d801a0cdc19d80110eca148400e8029160215540138af28053003419b833b1f92004200ec00d066e0cec008883b162d003608f8086800f000c00683e1000e0004323801d01c204645a580be803b00341f080070006191c014400da2b60b4c11c4007800e456c44d853d221a423c006844701b21c4425993230f463e048308fff08a23e4c1fe81310a350036003889b211e0074010800c803b001c0a9800707fa3ea429e889b0179003633385f10039001e003800d0e2206dc7ff400d81360644003c00d07a212cc3d18d9301b218ac011800d0cce0f447c080a311361b1413a8dad0166001c37186848137003433383d109661e8c7c080a311361b1439b90291b262d1406c8861056207ec011401d84ea02ca006c3e109661e8c7c080a30a7a226c000809b001a1d946b28d83021e1dac0c78125003a03dc38a8589024e4f0a07bc0f70b520afa07bc89b1f0212cc3d1809b021e00041f080f7001a14f43b28d650ed6063c092801d1b06028c9a4812784be081c2328123166e012c80e4125853e1c5414193c2821f14f47c0889b013603dc1e884b30f464d1c9b681bb04e6255414f819f0515026e05183d109661e8c29e86c5024a07fc0118867021e026c0a841258a7a0ca408780d923de06fc8ac81b308160532091cb8b18ee318c0698bc2823b008c99f93a281ef14f4519840b0a7a0472051c6fd11361bfc385915b25fa0ec405140b38886197a04dc40b082e4b32024c01116960122007d0c3001e275c06689c080b30f3c07b40518b760de40e49092805f00bc3a28058805f3d440018059000200bc29480508103163c217826907ce19a40748d5500f500be02c8521010200bc1f0821f020a08b47a785e11f45020600080e1000624d2028cb170672014202cc01505be02a401d800302ca4d5c02c8521005e1bac1b88373047609b4110823105d501669ab83390002408423989bb128101460288d89170501462ab80e116f61eec8ef83e1013601645b789451abe018411380810e92) (ReplayFast.packedGroup 6 0x42c1b286b301cd040605b810b020102de0b4810100ba02f40b48081016e48ac02b40b7814210b42cd80c5000a174c35d86d7016e1a4c16a90b906ca203c1bc88a3242d040613b838506cd03ae2cd805700ca1b5c16b84a71f764e2205bc0a1085a2e6c05b84a70172001c03240e781fa003c0dc81ad070a47941b340d981e2045400740bd8b2601e405e40c5818a022c07440c5a2e2316430b804b00ba176482083b5216a0de4075825f255e1932059c10b01fa04aa049c8271ea617a404080b90272109c32c867110c900ee25284d0806700cc135803a806703a400285d10d76007c001803b1db602cc019810100aa2b7c02d805705ae1b6418387c50f7e1fcc3a0809309460ef466380d8806700ec76d800301d2001405080550232016c6bd80331d86212404b82c7026902ce01d8edb00060e74029406b816a01ac09d80b2803f000c073801f018220ec3fa80c481cf030464c872b0b1a078c3b985cb0356039c807886281cf030464c872b0b1a078c3b985cb209200b42388037035606ec41d80e6803f03042a8801f009104e60408f49017104de1b98096808b03d402241358f5e0a6a099c02b01ea138a098c477007504b60ab800f8af2003a095c57b001d04a62be800e824715fc0074121887e003a08fc177001d045e220800e822b16ac00741118b4a003a087c179001d042e0b8800e8207130400740ff8986003a07ec587001d03d62c1800e81e7160400740f18976003a077c6ff001d02de36a80b680b317bc02c407385b20b5c03940eb85ea09ba002c0051915039e00280e681cb001407240d7800a035a074c005191d0386002816e80a7001402940dd800a063a06dc0052301036600281a4819b001462740c5800a2da2025c0050095030e00292d6817f001447640b9800a314a05ac00516d902ce0028bac815f001458140a9800a2d3a052c00517bd02860028bf8813300145f64097800a288a04ac00515ad02460028ac6811b001454e4081800a320203dc005170501de0028b9e80eb00145e74073800a2cfa035c005150d01a600289e480cb0014615405f904e3d4c5478fd280bb00146484057800a2e5a02ac005156101463a2803a809f17840708b87001e092c1d791b080930014024403998be003a015c4b5001d002603081e10296014408540058006001400080550dd60434004801107c21d243a284a0801300045ae8001009e00243788229077a02641b9820e8013013c0be86eb021a018401c822d043e00241068057106a0ef401586b906e603443e18d452435015e027817d0dd604340308039045a087c00480570057013c000802b144a2c5c36583752275015e000804f02fa1bac0868061007208b410f800906e6015a027c001009e450a004c1e50aba002407e404f800a013c000805581522e22027c0010dd6013c086839d00aa01c485f800100aa0e74435805790ee177202ac06100ee013c331822d00ae0d22002c339000901162bb800e80874504007403d807a1c2416982ab218e095201ec707007a09441d88392807b0b4c3838a0a80670bdc01940359ed6056483d4033873a0072018c15704be0d3485b402f8e2a0ac2016c0551885008602a87e6803301547b7401580aa1c5a008d18d0006004403580208023004400a80c48023004400c40218cd2005401083db0b1e13840e980b50d5e43d200cc075002b00c401080190166003c00083db0b1e226c2ab8cc301d6138406084a3005a19a4336866504ca00541328d830f221de4382876f101e42343e3802f006a00cc01e830705ae044201ec095042617e43fe8a86806703fc09c8033012a1b6c5434035962e274c56b928f160500ce3b7882f0ef203fc09c8095155e0b5c48c402f99122c7c50c8bc309362a9200ac0a9005e0054087402d805a000401980a900be478a016c033198603ac01880b300421ae41ed80e9005a0114213801904ca163c2ab84e10946003c44d8d9f1ed500ce00c8cc301d6008401880b3001e00040198b1713a62b5c2438ac6806702cc01083db198603a40168045084e006407582650b1e155c27084a3001e1afc7b580310166226c61b402d8b1e0f6c206802d0aae13842518cc301d600c401080190166000444d8097006600d405486cb005e005409040359b06003c45d818f166e048c3c885d3101e3d9c2b5907f06a22f3a019c031113602cc1ed802d198603ac2c7855709c21abc2518021003209d46d68b390ce2109c04b8d83001e00cc0c78f6a8067003c2b4880f11464452018c035006600c201ac70f0cda19941ef4033893e163c1df40318122163c046803d0a9e008400182c8804333fc010800d00d1008617180f107b64cd400ec0a100e900660598019003a00841ed80ab0b1e17ac018803300f20b3c0384033a2564cf40db80348063163c0d7402187b6006400e80b301ba03bc01080af0172008c018807900e210f413e862b21e500c600c858f0179008607783db0156163c0108031059e4cf2018c079033a0494038401d80320f6c99a88590122127c18f80db01ba007407a8124803302cc1ed80190a9e02440398cc7085e19b46eb88ff097201ec1f54019913600cc334866d0cca0064054802f002a20240018e28803300cc33686690166226c61b80431352322c35d803100ba148400c81d280bb1dec41b805c803300cc33286690086))) (q (ReplayFast.packedGroup 6 0x6400d80210756138200fcd8300a6007c0418080806701c400440318012001c0168105004600940258009000e03a436980131b0621ac03e80dd018641ea016c011001100960988008804700246af803301d200246af80050ba2004c6c1800f003e008c00087791ea6020408c805710ca325416b81eb0ce20de407a802b24c63f3402a40238012357c0098d83001e007c04080750806023200fc009000e02e200cc02b0089004e0048d6500910026004800f8006002e08c80e506e60dc403d809680130024009800b001e020403286bd0f22201400c80b91af2030469680d68033019435e800f01021de44138013005a000402b86d70032166c2539197201a017c213815705aa027c01a805c8033004c016800100ae019435e87050f8e0024005801b041a000c08c80d72459004e05b800900ea01940098097001e020435e8779104e0e3c0478791100a1dec44e87050fb6036c6bc80010172015c078888b2156165c096401380ea002403286bd0e0a1f6c009803d00f200640008057270e00c4855401380ea004c00080cc8027015403286bd001e02040048593011a0b741bd86d701a61d740098157008d003e004809b04d60212004c009003e019435e85a30102008c000804100ae003c03a84030171008e03280a10012168c04086bd0f222014002931d01720004007c00300ca046400f80090b4602041698667050a1af43bd889d0e0a1f6c02b82d70dae00e4078800f00ea01ec00d820d0049003e85593871116055c12f8597001e21d443080fd243d002600f80650d7a02843c888050e0a1f1c001811900ce0034011808500ea00ec002805b0b6e030400480d68077019405086bd0f22201400f80030232019c01180750002015c36b87050fb60dec9c3816700b1008e011802d012e00ec05c401f8142019402e801f000a30b4031800300b5018e001806f01420174032801f000a30b4106806280df028402e8065003e0014616820d0d7a1dec44e80e9009602ac03782d306f2097c9a2401f80ba019435e8003003e1ccc04580ac803f046403286bd0f2220143bb88010e0a1f6c3e3876f00aa02f407480010166015c106813b05ae0c1c0128075003e00ba05ec0550bb213bc12f826700ea00b46c880b9024e015a059c05500ca00048bc8057077a04ec03a802d0172129488584d1003e148a055c0e90096370a023c1210cca04a435786408027199409085e90026197c338825f008d00ee068803a814f029c64a408d8002015a03ec02b01ea155c09984e107a202ac03e4067877a0f0c0334071800e041200ac0fd0029019e41a8004805f008c0598070804b025c02b806501ae0dcc16b8f24803702cc1c2811f230a0d9c359827705a60094388808f005e0e5c00d81b9088a048a012c11f230a1acc169838506ce09dc02e825f0f1e046417986b102e602cc0948427017a0e5c38782b1004a0744033800480fb11140944067826e45a2017c08f00fa00ba031c3b720c20072016c02d004601c46508048809f042c0074039894e00e47b3402d8002001c03280b701b60bdc02986bf005a031402787910ede20147da91b101be019a027c00700ca00b406284a7016e000402b82d701b60bdc02986bf00ba41c419b87910ede03a404288051f6a3b0c0338683009d00b604080b70002015c16b809700aa001c03280db05ee014c35f86d70ede3ed41838067041a032c07880c7005a1b8c8bc85e1262e0f94031402d80ba1e443c180e9005a0234147906481971e4440284a70b3646c401a83bd106a0172063d155041a3c92062c0f302220afc02440b1820e0172056c25f005902ae058844508cd001e055853d0c8e000c0038ed11fda1c540c080ed0219001e001800680cf019c0568004800f191c00380671b06001405580c100021dbc7da80ad80b60464916805680cf038403380528157191c003853d0966213c690818b000a0ef40018053217a03a42e8805b038d00b607480ad00b9008e03386630e0200b40558067004605b41a440ad809601ba055c0110166027201cc791101e00e204ec09b0139019e0008057000a01ec033821306e202ac16b8337060e021406080088157001403d83710f8e044a04ec1b10109019e04e81188017002c0088066813b1bdc02440678156019a046c6730da601bc963901480f702cc02a40398b9e1a2c06340238072019404080b3016e000c839802306e20152011c023016601c400087910ef220144078f5310be02140f0819106f2166c8cb811b101a109c13f40678b2600e40ab80b7000641cc059807100460004062808d00f603ec05683710dae0b5c253880f0ede027419b88330ade030c04285cf084e050c32f827900ce464a062c0b300e200040b68157016e000c83980230b36019402b80eb201a1b5c2e78337101e021445181430e3e19c40ec40238216008a05bc0030231016602a811906e2405201cc1d7086606b4059807100fe46143598059267d008e01187010059008e07e80b300e202dc09280c50866467c01181c5007103160ea8048817b06e40db9201001d02de0818117025102ce82480bd018a0014080805d0ba602dc07e810b0d7648ac06c88bb022a0de407380b30252165c25186b3020603fc801811d0196046416b805681cf04541bc80b70216040402e8427240a1a0c95880e901ce1a948eb4115816e) (q (ReplayFast.packedGroup 5 0xc0d480c10016092400680c9010e001c00c804d025e183420486850025006635f82511d1e0bfc9774017800a1ca47ff4015800a1ca489e4011800a1ca41ca81bd000a002400185931b121ca41ca8183030e20ec07190b11f920de43b281ad03563f1c060800b002e4904124804d038a1a0c20880110027000c004800d0192001c7728502802300142c9872901de0054234812a801f001400180a28017000c8d38009a31a0012003c59f0b3625ea002c0090262002c03a8013001200640028fe11b06001c00e80c300220004005800f01c21dec44e801b09563a7c445809d00d1006e00480070035003e0048019000a3f840098d83003a001c333800f01261de200dc88b016900160048011003a002c00080190026017400f8119218a00142e9801b06d601d200dc6bf00361dba00fc05d0012001c06180e102321afc382877900421f6c413842d1e8e01aa00ec009005600745788048803b00240058019003a3f84011401d8012002c000801301ba00ac07a80191b061c143e3801f00e600742ab877102660304183820d019d008e004801100fa0122005c0090022002a00dc009000e02e402b84ab0529002e009800b0036008c00c85e902124a743388009005e062400981190d7e001c00088bb0012001c83d901501860de407a802b022e32dc95a933e8037004c08c86bf0012001c02e800f0ef2006c41380b90142299c015401b80ba004c01181190d7e00bc0008009000e1c143bd87790f8e20dc41380b90102015c04b82af05ae021400d8a670141006e0098119001203d400d820d060e030482b4023805200bc016801300a6009c02e80250d461a940048007000222ec01880050172020405f8055012e028402d859d004500c600483e101f23e8a013c029005a00bc00c8009016e00c47f0808100aa0014109801300a602840048007017202fc04b92f1004e1a02018c01900123f84014802d002600bc0298009000e02e40408055012e02848c3801d2182148403083bd09421092014c0130d7e0462012c00900220094017804900521c3c004855700c20222014c029077a01540098d83000a014c018800504260462018c019016217a405080d5012d00a6250801300121d2400e4025803200248d48019001200bc012821f045a178400987010e2a182c7a78e031f46155c014402580324fc4004402380da1e4483d81e70d02200c324802708ad00860048007014a0264054840300ed007e0048007015e2c5c04a8403012100660248025004603a40098009000e00c401786d3009600cc6c18557003e00043748019001e41ea00cc7010012001c2cb80c3008603d40158133021e) (ReplayFast.packedGroup 3 0x51b12000400780090c76001404d8d891f9200040288003001e1d942908983129a2654482918b094a204440e8f530b3a029a001c003000e07840644003800a3f24858800b0006442400381e1036a07243b28521210e021c35286a7001a35cc1bc81b906c63a4a006c5970b3603f4027400b8da61b5407b4003800a001c0f081c9001e1afc3b285210006421c36f800d0192021c4ab836b240e003c19b8982800f00140088729073242c400b9241000e00dc01f815f00fd001e0028fc91076005c00a80110e52434407e80bb21a6421c36486a31b1249043f290b1072a0e641bc800f0eca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40068 : (runProg 6 (evenMask 217) (s40068,get4 s40068 0) p40068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h56 h63 h64 h69 h79 h84 h94 h96 h100 h116 h120 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40068 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1799 100),Z5756,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2582 u54 54),Z6869,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3861,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1074 u69 69),Z5280,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1984 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z7172 u116 116),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z493,Z4745,Z493,Z493⟩,⟨(R u28 Z1300 28),(R (R Z5387 u56 56) u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2220,Z6176,Z2220,Z2220⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7686,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z654,Z4872,Z654,Z654⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5491 u56 56) u120 120),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u126 Z2377 126),Z6476,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5052,Z897,Z897⟩,⟨(R (R u100 Z1868 100) u116 116),Z5777,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2623,Z6895,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z344 7),Z3884,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,Z5299,Z1108,Z1108⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5964,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2954 121),Z7267,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z547,Z4782,Z547,Z547⟩,⟨Z1379,Z5408,Z1379,Z1379⟩,⟨Z2242,Z6244,Z2242,Z2242⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7817 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,(R (R Z4895 u56 56) u120 120),Z689,Z689⟩,⟨(R u1 Z1669 1),(R (R Z5548 u56 56) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u63 Z2415 63),(R Z6596 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z5213,Z943,Z943⟩,⟨Z1914,Z5800,Z1914,Z1914⟩,⟨(R (R Z2690 u20 20) u36 36),Z6976,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z440,Z4279,Z440,Z440⟩,⟨(R u7 Z1146 7),Z5322,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6030,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z568,Z4804,Z568,Z568⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z5454,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨Z2272,Z6316,Z2272,Z2272⟩,⟨Z3327,Z7850,Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4937,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1718,(R (R Z5574 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2489,Z6705,Z2489,Z2489⟩,Z3564⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3806,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1025,Z5258,Z1025,Z1025⟩,⟨Z1954,(R (R Z5825 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2771,Z7078,Z2771,Z2771⟩⟩,⟨⟨Z477,(R (R Z4681 u56 56) u120 120),Z477,Z477⟩,⟨(R u57 Z1254 57),Z5369,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2183,Z6108,Z2183,Z2183⟩,⟨(R u121 Z3048 121),Z7602,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4853,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1487,Z5473,Z1487,Z1487⟩,⟨Z2291,Z6400,Z2291,Z2291⟩,Z3386⟩,⟨⟨(R u96 Z796 96),Z4962,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1752 100),Z5728,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2535 121),(R Z6762 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z5026 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1846 100),Z5761,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2593,Z6882,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z309 7),Z3868,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1078,Z5285,Z1078,Z1078⟩,⟨(R u7 Z1992 7),Z5858,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2933 57),Z7198,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4768,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1322,Z5392,Z1322,Z1322⟩,⟨Z2224,Z6192,Z2224,Z2224⟩,⟨(R u126 Z3197 126),Z7729,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z660,Z4877,Z660,Z660⟩,⟨(R u96 Z1640 96),(R (R Z5496 u56 56) u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2386 126),Z6500,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z5197,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1873,Z5784,Z1873,Z1873⟩,⟨Z2652,(R Z6899 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z395 1),Z4011,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1123 u94 94),(R (R Z5304 u56 56) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),Z5980,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2958 121),Z7289,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4789,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1387,Z5413,Z1387,Z1387⟩,⟨Z2248,Z6264,Z2248,Z2248⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7828 u116 116),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4901 u56 56) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),Z5554,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2434 79),Z6632,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3521⟩⟩,⟨⟨⟨Z87,Z3783,Z87,Z87⟩,⟨(R (R Z969 u67 67) u87 87),Z5217,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1922 u69 69),Z5807,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2735,Z7023,Z2735,Z2735⟩⟩,⟨⟨Z452,(R (R Z4357 u56 56) u120 120),Z452,Z452⟩,⟨(R (R Z1203 u20 20) u32 32),Z5330,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2145,Z6044,Z2145,Z2145⟩,⟨Z3018,(R Z7484 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z585,Z4808,Z585,Z585⟩,⟨Z1450,Z5459,Z1450,Z1450⟩,⟨(R u100 Z2276 100),Z6332,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3353⟩,⟨⟨Z758,Z4944,Z758,Z758⟩,⟨(R Z1734 u36 36),Z5579,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2503,Z6723,Z2503,Z2503⟩,Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R (R Z5265 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1960,Z5830,Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z7112,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z481,(R (R Z4699 u56 56) u120 120),Z481,Z481⟩,⟨(R u121 Z1270 121),Z5374,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,Z6124,Z2188,Z2188⟩,⟨(R Z3069 u127 127),Z7622,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u79 Z628 79),Z4859,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R Z1498 u94 94),Z5477,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6420,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R u1 Z814 1),Z4969,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5733,Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z6790,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z871,Z5036,Z871,Z871⟩,⟨(R u100 Z1853 100),(R (R Z5765 u56 56) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2610 u116 116),Z6886,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3876,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R (R Z5289 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R (R Z5869 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7223,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4774,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5397,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2232,Z6212,Z2232,Z2232⟩,⟨(R u126 Z3202 126),(R Z7792 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z675 u46 46),Z4883,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5501,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u126 Z2393 126),(R Z6528 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3486⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z5201,Z909,Z909⟩,⟨Z1888,Z5791,Z1888,Z1888⟩,⟨(R Z2660 u116 116),Z6912,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4025,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1128 u94 94),(R (R Z5310 u56 56) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2102 57),Z6004,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),Z7337,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4793,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1391 u92 92),Z5422,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2255,Z6282,Z2255,Z2255⟩,⟨Z3319,Z7837,Z3319,Z3319⟩⟩,⟨⟨(R Z704 u94 94),Z4927,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),Z5561,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6652,Z2459,Z2459⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z5225,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1928,Z5812,Z1928,Z1928⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7032 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z459,(R (R Z4577 u56 56) u120 120),Z459,Z459⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5334,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R Z2161 u46 46),Z6068,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3022 57),Z7506,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z596 u92 92),Z4816,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1459,Z5464,Z1459,Z1459⟩,⟨Z2280,Z6348,Z2280,Z2280⟩,Z3372⟩,⟨⟨(R Z780 u15 15),(R (R Z4949 u56 56) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u100 Z1740 100),Z5708,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),Z6731,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3586⟩⟩,⟨⟨⟨Z269,Z3833,Z269,Z269⟩,⟨Z1049,Z5270,Z1049,Z1049⟩,⟨Z1966,Z5838,Z1966,Z1966⟩,⟨Z2825,(R Z7126 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z485,Z4734,Z485,Z485⟩,⟨(R u121 Z1277 121),Z5378,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z6144,Z2198,Z2198⟩,⟨(R u28 Z3091 28),(R Z7630 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z635,Z4863,Z635,Z635⟩,⟨(R u62 Z1518 62),Z5482,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2321 u61 61),Z6440,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3428⟩,⟨⟨(R u1 Z827 1),(R (R Z4976 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1779,(R (R Z5744 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u121 Z2551 121),Z6812,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z888 u20 20),Z5045,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1862 100),(R (R Z5771 u56 56) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2614,Z6890,Z2614,Z2614⟩⟩,⟨⟨(R u7 Z340 7),Z3880,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1101 u54 54),Z5294,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2052 u36 36),Z5910,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2950 121),Z7261,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z535,Z4778,Z535,Z535⟩,⟨(R u28 Z1346 28),Z5401,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2238,(R Z6228 u116 116),Z2238,Z2238⟩,⟨(R u63 Z3228 63),(R Z7796 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z679,Z4889,Z679,Z679⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5534,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2402,Z6580,Z2402,Z2402⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z5206,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5796,Z1897,Z1897⟩,⟨(R Z2664 u116 116),Z6943,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4221,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z5318,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6018,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7395 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z563 28),Z4797,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1398 28),Z5426,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2267 u36 36),Z6296,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3323,Z7843,Z3323,Z3323⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4931,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1704 65),Z5567,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6680,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3800,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5229,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5819,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2766,(R Z7036 u116 116),Z2766,Z2766⟩⟩,⟨⟨Z470,(R (R Z4637 u56 56) u120 120),Z470,Z470⟩,⟨(R u57 Z1242 57),Z5363,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨(R u57 Z3033 57),(R Z7564 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z605,Z4824,Z605,Z605⟩,⟨(R Z1470 u61 61),Z5468,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2284,Z6368,Z2284,Z2284⟩,Z3378⟩,⟨⟨(R u79 Z788 79),Z4958,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1746,Z5718,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6751,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3595⟩⟩,⟨⟨⟨Z293,Z3854,Z293,Z293⟩,⟨Z1067,Z5275,Z1067,Z1067⟩,⟨Z1974,(R (R Z5844 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u63 Z2842 63),Z7164,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z489,Z4741,Z489,Z489⟩,⟨(R u28 Z1290 28),Z5383,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2213,Z6160,Z2213,Z2213⟩,⟨(R Z3120 u92 92),Z7682,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z644,Z4868,Z644,Z644⟩,⟨Z1553,Z5486,Z1553,Z1553⟩,⟨Z2344,Z6460,Z2344,Z2344⟩,Z3443⟩,⟨⟨(R u65 Z840 65),Z5013,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),(R (R Z5750 u56 56) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2564,Z6857,Z2564,Z2564⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z5022,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z5757,Z1805,Z1805⟩,⟨Z2584,Z6878,Z2584,Z2584⟩⟩,⟨⟨(R Z298 u69 69),Z3862,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5281,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),Z7176,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z503,Z4747,Z503,Z503⟩,⟨(R u28 Z1302 28),Z5388,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2221,Z6180,Z2221,Z2221⟩,⟨(R u62 Z3190 62),(R Z7687 u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z655,(R (R Z4873 u56 56) u120 120),Z655,Z655⟩,⟨(R u96 Z1580 96),Z5492,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2380 126),Z6484,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3456⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3722,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z901 84),(R (R Z5054 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z5780 u56 56) u120 120),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2632,Z6896,Z2632,Z2632⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨Z1109,(R (R Z5300 u56 56) u120 120),Z1109,Z1109⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7278,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,Z4784,Z548,Z548⟩,⟨Z1381,(R (R Z5409 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2243,Z6248,Z2243,Z2243⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7821 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z691,Z4896,Z691,Z691⟩,⟨(R u1 Z1672 1),Z5549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u15 15),Z6600,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),Z5214,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5803,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z6980 u116 116),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z446,(R (R Z4301 u56 56) u120 120),Z446,Z446⟩,⟨(R u7 Z1148 7),Z5323,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z6032,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7465,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z573,Z4805,Z573,Z573⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5455,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u100 Z2273 100),Z6320,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3337,(R Z7851 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4938,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1729,Z5575,Z1729,Z1729⟩,⟨Z2491,Z6708,Z2491,Z2491⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3808,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1027,Z5259,Z1027,Z1027⟩,⟨Z1955,Z5826,Z1955,Z1955⟩,⟨(R u126 Z2803 126),Z7079,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z478,(R (R Z4683 u56 56) u120 120),Z478,Z478⟩,⟨Z1256,(R (R Z5370 u56 56) u120 120),Z1256,Z1256⟩,⟨Z2185,Z6112,Z2185,Z2185⟩,⟨(R u121 Z3058 121),Z7612,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4854,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1495 u94 94),Z5474,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2295,Z6404,Z2295,Z2295⟩,Z3388⟩,⟨⟨(R u96 Z800 96),(R (R Z4963 u56 56) u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1753 100),(R (R Z5729 u56 56) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2538 121),Z6767,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z5027,Z859,Z859⟩,⟨(R u100 Z1848 100),Z5762,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2605,(R Z6883 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z316 7),Z3873,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5286,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z7199,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4769,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5393,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2225,Z6200,Z2225,Z2225⟩,⟨(R u126 Z3198 126),(R Z7730 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z663,Z4879,Z663,Z663⟩,⟨(R u96 Z1641 96),Z5497,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u126 Z2388 126),Z6508,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z5198,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1876,(R (R Z5786 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2656,Z6900,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z398 1),Z4015,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1124 u94 94),Z5305,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),Z5984,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),(R Z7290 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z553,Z4790,Z553,Z553⟩,⟨(R Z1388 u92 92),(R (R Z5415 u56 56) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2249,Z6268,Z2249,Z2249⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7830 u116 116),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4921,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5556 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2440 79),Z6636,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5218,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z5808 u56 56) u120 120),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7025 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z453,(R (R Z4359 u56 56) u120 120),Z453,Z453⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5331,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z2151,Z6048,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7486 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z593 u92 92),Z4809,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1452,Z5460,Z1452,Z1452⟩,⟨(R u100 Z2277 100),Z6336,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3355⟩,⟨⟨Z771,Z4945,Z771,Z771⟩,⟨(R Z1735 u36 36),(R (R Z5581 u56 56) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2504,Z6725,Z2504,Z2504⟩,Z3582⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z1044,Z5266,Z1044,Z1044⟩,⟨Z1961,(R (R Z5832 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u126 Z2816 126),Z7114,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z482,(R (R Z4711 u56 56) u120 120),Z482,Z482⟩,⟨(R u121 Z1271 121),Z5375,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨Z3071,Z7627,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z629 79),Z4860,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u62 Z1507 62),(R (R Z5478 u56 56) u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6424,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u1 Z817 1),Z4972,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R (R Z5735 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z6791 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z5038,Z882,Z882⟩,⟨(R u100 Z1855 100),Z5766,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2611,Z6887,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z337 7),Z3877,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1093,Z5290,Z1093,Z1093⟩,⟨Z2030,Z5886,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4775,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1341,Z5398,Z1341,Z1341⟩,⟨Z2233,Z6216,Z2233,Z2233⟩,⟨(R u126 Z3205 126),Z7793,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z676 u46 46),Z4884,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5503 u56 56) u120 120),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 Z2394 126),Z6532,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,Z5202,Z915,Z915⟩,⟨Z1893,Z5792,Z1893,Z1893⟩,⟨(R Z2661 u116 116),Z6920,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4027,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z5313,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),Z6008,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),(R Z7375 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4794,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1392 u92 92),Z5423,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2258,Z6284,Z2258,Z2258⟩,⟨Z3320,Z7839,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4928,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1700 65),Z5562,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6664,Z2461,Z2461⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨(R (R u84 Z1017 84) u92 92),Z5226,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1931,(R (R Z5814 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2748,Z7033,Z2748,Z2748⟩⟩,⟨⟨Z461,(R (R Z4579 u56 56) u120 120),Z461,Z461⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5335,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R Z2162 u46 46),Z6072,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7510 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z597 u92 92),Z4820,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1461,Z5465,Z1461,Z1461⟩,⟨Z2281,Z6352,Z2281,Z2281⟩,Z3373⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4950,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u100 Z1741 100),Z5713,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z6733,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩⟩,⟨⟨⟨Z270,Z3835,Z270,Z270⟩,⟨Z1054,Z5271,Z1054,Z1054⟩,⟨Z1971,Z5839,Z1971,Z1971⟩,⟨(R u63 Z2836 63),Z7158,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z486,Z4735,Z486,Z486⟩,⟨(R u121 Z1279 121),(R (R Z5379 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6148,Z2207,Z2207⟩,⟨(R Z3092 u64 64),Z7631,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4864,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u62 Z1519 62),Z5483,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2332,(R Z6444 u116 116),Z2332,Z2332⟩,Z3430⟩,⟨⟨(R u1 Z828 1),Z4977,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1787 u36 36),Z5745,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2556,Z6815,Z2556,Z2556⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R (R Z5048 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5772,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2616,Z6892,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z341 7),Z3881,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1102 u54 54),(R (R Z5295 u56 56) u120 120),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R (R Z2053 u36 36) u56 56),Z5918,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z2951 121),Z7262,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4779,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u28 Z1347 28),Z5404,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2239,Z6232,Z2239,Z2239⟩,⟨(R u63 Z3229 63),Z7809,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z680,(R (R Z4891 u56 56) u120 120),Z680,Z680⟩,⟨Z1659,Z5537,Z1659,Z1659⟩,⟨(R u63 Z2404 63),Z6584,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z5208,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,Z5797,Z1902,Z1902⟩,⟨Z2665,Z6955,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4243 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z5319,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),Z6020,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7396,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z564,Z4799,Z564,Z564⟩,⟨(R u28 Z1404 28),Z5427,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2269,Z6300,Z2269,Z2269⟩,⟨Z3324,(R Z7846 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4933,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1706,(R (R Z5569 u56 56) u120 120),Z1706,Z1706⟩,⟨(R (R Z2477 u46 46) u64 64),Z6688,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3551⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3801,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5231,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5820 u56 56) u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2767,Z7038,Z2767,Z2767⟩⟩,⟨⟨Z472,(R (R Z4639 u56 56) u120 120),Z472,Z472⟩,⟨(R u57 Z1245 57),Z5364,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2175,Z6092,Z2175,Z2175⟩,⟨(R u57 Z3034 57),Z7565,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,Z4849,Z606,Z606⟩,⟨(R Z1471 u61 61),Z5469,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u100 Z2285 100),Z6376,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3382⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4959,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u100 Z1749 100),Z5720,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2522 57),Z6752,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3858,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5277,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1975,Z5845,Z1975,Z1975⟩,⟨(R u63 Z2843 63),Z7167,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z490,Z4742,Z490,Z490⟩,⟨(R u28 Z1291 28),Z5384,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2214,(R Z6162 u116 116),Z2214,Z2214⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7683 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z650 u69 69),Z4869,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u63 Z1566 63),Z5488,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2345,Z6464,Z2345,Z2345⟩,Z3445⟩,⟨⟨(R u65 Z843 65),Z5015,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z5753,Z1791,Z1791⟩,⟨Z2570,Z6858,Z2570,Z2570⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z5024,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5758 u56 56) u120 120),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2585 u54 54),(R Z6879 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z305 7),Z3863,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z5282 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5855,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),Z7189,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4748 u56 56) u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1305,Z5390,Z1305,Z1305⟩,⟨Z2222,Z6184,Z2222,Z2222⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7727,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z657,Z4874,Z657,Z657⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5494,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u126 Z2382 126),(R Z6488 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3732,Z35,Z35⟩,⟨(R u84 Z902 84),Z5193,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5781,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2635,Z6897,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z389 1),Z3975,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z5301,Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z5972,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z7287,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4785,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1384,Z5410,Z1384,Z1384⟩,⟨Z2245,Z6252,Z2245,Z2245⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7822,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,(R (R Z4898 u56 56) u120 120),Z693,Z693⟩,⟨(R u1 Z1677 1),Z5551,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2428,Z6620,Z2428,Z2428⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),Z5215,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5804 u56 56) u120 120),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2719,(R Z6990 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z447,(R (R Z4303 u56 56) u120 120),Z447,Z447⟩,⟨(R u7 Z1149 7),(R (R Z5324 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7466 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z574,Z4806,Z574,Z574⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5456,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2274,Z6324,Z2274,Z2274⟩,⟨Z3351,(R Z7852 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4942,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1730,Z5577,Z1730,Z1730⟩,⟨Z2498,(R Z6712 u116 116),Z2498,Z2498⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3809,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1030,Z5260,Z1030,Z1030⟩,⟨Z1956,Z5828,Z1956,Z1956⟩,⟨(R u126 Z2806 126),(R Z7093 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z479,Z4685,Z479,Z479⟩,⟨(R u121 Z1265 121),Z5371,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2186,Z6116,Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z7615,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4856 u56 56) u120 120),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1496 u94 94),Z5475,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2310,Z6408,Z2310,Z2310⟩,Z3390⟩,⟨⟨(R u96 Z803 96),Z4964,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1754 100),Z5730,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2541 121),Z6776,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z5031,Z864,Z864⟩,⟨(R u100 Z1849 100),Z5763,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2607 u116 116),Z6884,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z3874,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1081,Z5287,Z1081,Z1081⟩,⟨(R u7 Z1995 7),(R (R Z5863 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),(R Z7200 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z522,Z4770,Z522,Z522⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5394 u56 56) u120 120),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2226,Z6204,Z2226,Z2226⟩,⟨(R u126 Z3200 126),Z7731,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z664,(R (R Z4880 u56 56) u120 120),Z664,Z664⟩,⟨(R u96 Z1642 96),Z5499,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2390 126),Z6512,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z5199,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1879,Z5789,Z1879,Z1879⟩,⟨Z2657,Z6909,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z402 1),Z4019,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1126 u94 94),(R (R Z5307 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2097 57),Z5988,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2960 121),Z7291,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4791,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1389 u92 92),Z5420,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2252,Z6272,Z2252,Z2252⟩,⟨Z3317,Z7831,Z3317,Z3317⟩⟩,⟨⟨(R Z702 u94 94),Z4922,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),Z5557,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6644,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5219 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7029 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z456,(R (R Z4411 u56 56) u120 120),Z456,Z456⟩,⟨(R (R Z1205 u20 20) u56 56),Z5332,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2157 u46 46),Z6052,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3020 57),(R Z7488 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z594,(R (R Z4810 u56 56) u120 120),Z594,Z594⟩,⟨Z1455,(R (R Z5461 u56 56) u120 120),Z1455,Z1455⟩,⟨Z2278,Z6338,Z2278,Z2278⟩,Z3357⟩,⟨⟨Z773,Z4946,Z773,Z773⟩,⟨(R Z1738 u36 36),Z5582,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2506,Z6726,Z2506,Z2506⟩,Z3583⟩⟩,⟨⟨⟨Z267,Z3825,Z267,Z267⟩,⟨Z1046,Z5268,Z1046,Z1046⟩,⟨Z1962,Z5833,Z1962,Z1962⟩,⟨(R u126 Z2818 126),(R Z7116 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z483,(R (R Z4721 u56 56) u120 120),Z483,Z483⟩,⟨(R u121 Z1274 121),Z5376,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z6136,Z2194,Z2194⟩,⟨(R u28 Z3080 28),(R Z7628 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z631,Z4861,Z631,Z631⟩,⟨(R u62 Z1509 62),Z5479,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6428,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u1 Z823 1),Z4973,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z5736,Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6806,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z886 u20 20),(R (R Z5039 u56 56) u120 120),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u100 Z1857 100),Z5768,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2612 u116 116),Z6888,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3878,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1098 u54 54),Z5292,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2032,Z5890,Z2032,Z2032⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7225 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z529,Z4776,Z529,Z529⟩,⟨(R u28 Z1342 28),Z5399,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2236,Z6220,Z2236,Z2236⟩,⟨(R u126 Z3207 126),(R Z7794 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4886 u56 56) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5504,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2396,Z6572,Z2396,Z2396⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z5203,Z917,Z917⟩,⟨Z1894,(R (R Z5793 u56 56) u120 120),Z1894,Z1894⟩,⟨(R Z2662 u116 116),Z6926,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4039 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z5316,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z6012,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2964 121),(R Z7393 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4795,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1393,Z5424,Z1393,Z1393⟩,⟨Z2261,(R Z6288 u116 116),Z2261,Z2261⟩,⟨Z3321,(R Z7840 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4929,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1701 65),(R (R Z5563 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,(R Z6668 u116 116),Z2463,Z2463⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3795,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5227,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1937,Z5817,Z1937,Z1937⟩,⟨Z2761,(R Z7034 u116 116),Z2761,Z2761⟩⟩,⟨⟨Z467,Z4595,Z467,Z467⟩,⟨Z1235,(R (R Z5337 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2164,Z6076,Z2164,Z2164⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7520 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z598 u92 92),Z4822,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1464,Z5466,Z1464,Z1464⟩,⟨(R u100 Z2282 100),Z6356,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3375⟩,⟨⟨(R u79 Z785 79),Z4952,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1743,(R (R Z5714 u56 56) u120 120),Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z6744,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3591⟩⟩,⟨⟨⟨Z291,Z3837,Z291,Z291⟩,⟨Z1056,Z5273,Z1056,Z1056⟩,⟨Z1972,(R (R Z5840 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u63 Z2839 63),Z7160,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z487,Z4736,Z487,Z487⟩,⟨(R u121 Z1280 121),Z5380,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6154,Z2210,Z2210⟩,⟨(R Z3118 u116 116),(R Z7632 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4865 u56 56) u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u62 Z1520 62),Z5484,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z6448,Z2336,Z2336⟩,Z3437⟩,⟨⟨(R u1 Z830 1),(R (R Z5009 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1788 u36 36),(R (R Z5747 u56 56) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2560,(R Z6816 u116 116),Z2560,Z2560⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z5049,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1866 100),Z5775,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2619,Z6893,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z342 7),Z3882,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨(R (R Z2055 u36 36) u56 56),Z5942,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2952 121),Z7264,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4780,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1349 28),(R (R Z5405 u56 56) u120 120),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2240,Z6236,Z2240,Z2240⟩,⟨(R u63 Z3231 63),Z7812,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z683,Z4892,Z683,Z683⟩,⟨(R u1 Z1663 1),Z5538,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2407 63),Z6588,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z5211,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1903,Z5798,Z1903,Z1903⟩,⟨Z2668,(R Z6957 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z4255,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),Z5320,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R Z6024 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7397 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z565 28),Z4802,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1410 28),(R (R Z5428 u56 56) u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2270 100),Z6304,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3325,(R Z7848 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z4934 u56 56) u120 120),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R (R Z2480 u46 46) u64 64),Z6692,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3803,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z5232 u56 56) u120 120),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1951,Z5821,Z1951,Z1951⟩,⟨Z2769,Z7049,Z2769,Z2769⟩⟩,⟨⟨Z473,(R (R Z4663 u56 56) u120 120),Z473,Z473⟩,⟨(R u57 Z1248 57),Z5366,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,Z6100,Z2177,Z2177⟩,⟨(R u121 Z3046 121),(R Z7566 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,Z4850,Z609,Z609⟩,⟨(R Z1472 u61 61),(R (R Z5470 u56 56) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u100 Z2286 100),Z6380,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3384⟩,⟨⟨(R u79 Z791 79),Z4960,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1750 100),(R (R Z5722 u56 56) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2524 57),Z6760,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3859,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5278,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1976,(R (R Z5847 u56 56) u120 120),Z1976,Z1976⟩,⟨(R Z2848 u56 56),(R Z7168 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z491,Z4743,Z491,Z491⟩,⟨Z1293,Z5385,Z1293,Z1293⟩,⟨Z2217,Z6168,Z2217,Z2217⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7684,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z652,Z4870,Z652,Z652⟩,⟨(R u63 Z1568 63),Z5489,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2346,Z6468,Z2346,Z2346⟩,Z3446⟩,⟨⟨(R u65 Z845 65),Z5016,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1793 100),Z5754,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2576,(R Z6861 u116 116),Z2576,Z2576⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z5025,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1845 100),Z5759,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2586 u54 54),(R Z6881 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z5283,Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R (R Z5857 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7195,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z515 u15 15),Z4749,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1313,Z5391,Z1313,Z1313⟩,⟨Z2223,Z6188,Z2223,Z2223⟩,⟨(R u126 Z3195 126),(R Z7728 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z658,Z4876,Z658,Z658⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5495,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u126 Z2384 126),Z6492,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z5194,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R (R Z5783 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2651,Z6898,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z4009,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1118,Z5303,Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z5976,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7288 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,Z4788,Z551,Z551⟩,⟨Z1386,(R (R Z5412 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2246,Z6260,Z2246,Z2246⟩,⟨(R u126 Z3302 126),Z7827,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z696,Z4899,Z696,Z696⟩,⟨(R u1 Z1678 1),Z5553,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u79 Z2431 79),Z6628,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z5216,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5805,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2731,(R Z7014 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z450,Z4343,Z450,Z450⟩,⟨Z1182,Z5325,Z1182,Z1182⟩,⟨Z2140,Z6040,Z2140,Z2140⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7483,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z576,Z4807,Z576,Z576⟩,⟨Z1447,Z5457,Z1447,Z1447⟩,⟨Z2275,Z6328,Z2275,Z2275⟩,Z3352⟩,⟨⟨(R u79 Z754 79),Z4943,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1732,(R (R Z5578 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2501,Z6713,Z2501,Z2501⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3818,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,Z5264,Z1032,Z1032⟩,⟨Z1957,(R (R Z5829 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z7103,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z480,Z4687,Z480,Z480⟩,⟨(R u121 Z1268 121),Z5373,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,Z6120,Z2187,Z2187⟩,⟨(R u121 Z3060 121),(R Z7621 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z625 u15 15),Z4857,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1497 u94 94),Z5476,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2313,Z6416,Z2313,Z2313⟩,Z3412⟩,⟨⟨Z811,Z4968,Z811,Z811⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6789,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R (R Z5033 u56 56) u120 120),Z869,Z869⟩,⟨(R u100 Z1851 100),Z5764,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2608 u116 116),Z6885,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3875,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z5288,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z7212,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z523,Z4773,Z523,Z523⟩,⟨(R Z1339 u94 94),Z5395,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2230,Z6208,Z2230,Z2230⟩,⟨(R u126 Z3201 126),(R Z7732 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z666,Z4881,Z666,Z666⟩,⟨(R u96 Z1652 96),(R (R Z5500 u56 56) u120 120),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 Z2391 126),Z6524,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z5200,Z907,Z907⟩,⟨Z1885,Z5790,Z1885,Z1885⟩,⟨Z2658,Z6911,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),Z4023,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1127 u94 94),Z5308,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2099 57),Z5996,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z7305 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z555,Z4792,Z555,Z555⟩,⟨(R Z1390 u92 92),Z5421,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2254,Z6276,Z2254,Z2254⟩,⟨Z3318,(R Z7832 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z703 u94 94),Z4923,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),Z5559,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z6648 u116 116),Z2454,Z2454⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z5220,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R (R Z5811 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R Z2743 u54 54) u61 61),Z7031,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z458,(R (R Z4543 u56 56) u120 120),Z458,Z458⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5333,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R Z2159 u46 46),Z6056,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3021 57),Z7498,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4811,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1458,Z5462,Z1458,Z1458⟩,⟨(R u100 Z2279 100),Z6340,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3359⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4947,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u100 Z1739 100),(R (R Z5584 u56 56) u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2507,Z6727,Z2507,Z2507⟩,Z3585⟩⟩,⟨⟨⟨Z268,Z3830,Z268,Z268⟩,⟨Z1047,Z5269,Z1047,Z1047⟩,⟨Z1963,(R (R Z5835 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2821 u120 120),Z7124,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z484,(R (R Z4723 u56 56) u120 120),Z484,Z484⟩,⟨(R u121 Z1276 121),Z5377,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z6140,Z2196,Z2196⟩,⟨(R u28 Z3081 28),Z7629,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z632,Z4862,Z632,Z632⟩,⟨(R u62 Z1510 62),Z5481,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6432,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u1 Z825 1),Z4975,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R (R Z5740 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z6811,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R (R Z5044 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1859 100),Z5769,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2613,Z6889,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z3879,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1100 u54 54),Z5293,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2045,Z5906,Z2045,Z2045⟩,⟨(R u121 Z2949 121),Z7226,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4777,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u28 Z1344 28),(R (R Z5400 u56 56) u120 120),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7795,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z678 u46 46),Z4887,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z5506 u56 56) u120 120),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2401,Z6576,Z2401,Z2401⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R (R Z5205 u56 56) u120 120),Z935,Z935⟩,⟨Z1895,Z5794,Z1895,Z1895⟩,⟨(R Z2663 u116 116),Z6929,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4111 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5317,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6016,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2965,Z7394,Z2965,Z2965⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4796 u56 56) u120 120),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1397 28),Z5425,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2264 u36 36),Z6292,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3322,(R Z7842 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4930,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1703 65),Z5564,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6672,Z2472,Z2472⟩,Z3548⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3799,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5228,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5818,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2764,Z7035,Z2764,Z2764⟩⟩,⟨⟨Z469,Z4623,Z469,Z469⟩,⟨(R u57 Z1239 57),Z5338,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z6080,Z2166,Z2166⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7562 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z599,(R (R Z4823 u56 56) u120 120),Z599,Z599⟩,⟨(R Z1469 u61 61),Z5467,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u100 Z2283 100),Z6360,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3376⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4956,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1744,Z5715,Z1744,Z1744⟩,⟨(R u57 Z2516 57),Z6749,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3594⟩⟩,⟨⟨⟨Z292,Z3840,Z292,Z292⟩,⟨Z1058,(R (R Z5274 u56 56) u120 120),Z1058,Z1058⟩,⟨Z1973,Z5841,Z1973,Z1973⟩,⟨(R u63 Z2840 63),Z7163,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z488,Z4737,Z488,Z488⟩,⟨Z1288,Z5382,Z1288,Z1288⟩,⟨Z2212,Z6156,Z2212,Z2212⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7641 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z641 79),Z4866,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1521 u32 32),(R (R Z5485 u56 56) u120 120),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2342,Z6452,Z2342,Z2342⟩,Z3441⟩,⟨⟨Z833,Z5010,Z833,Z833⟩,⟨(R Z1789 u36 36),Z5748,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2563,Z6817,Z2563,Z2563⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),(R (R Z5051 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5776 u56 56) u120 120),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2620,Z6894,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z343 7),Z3883,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R u100 Z2067 100),Z5956,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2953 121),Z7266,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z546,(R (R Z4781 u56 56) u120 120),Z546,Z546⟩,⟨Z1358,Z5406,Z1358,Z1358⟩,⟨Z2241,Z6240,Z2241,Z2241⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7816,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z685,Z4894,Z685,Z685⟩,⟨(R u1 Z1666 1),Z5540,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2413 63),Z6592,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z5212,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1905,(R (R Z5799 u56 56) u120 120),Z1905,Z1905⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z6969 u116 116),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z436,Z4277,Z436,Z436⟩,⟨(R u7 Z1145 7),Z5321,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z6028,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7463,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z566 28),Z4803,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5429,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2271,Z6308,Z2271,Z2271⟩,⟨Z3326,(R Z7849 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4935,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1717,Z5573,Z1717,Z1717⟩,⟨Z2487,Z6700,Z2487,Z2487⟩,Z3563⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3805,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1023,Z5233,Z1023,Z1023⟩,⟨Z1952,Z5824,Z1952,Z1952⟩,⟨Z2770,Z7077,Z2770,Z2770⟩⟩,⟨⟨Z476,Z4667,Z476,Z476⟩,⟨(R u57 Z1250 57),Z5367,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2180,Z6104,Z2180,Z2180⟩,⟨(R u121 Z3047 121),Z7601,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z618,Z4851,Z618,Z618⟩,⟨Z1484,Z5471,Z1484,Z1484⟩,⟨(R u100 Z2288 100),Z6392,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3385⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4961,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u100 Z1751 100),Z5723,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2525 57),Z6761,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3606⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3860,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5279,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1981 7),Z5848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z7169,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z492,Z4744,Z492,Z492⟩,⟨(R u28 Z1299 28),Z5386,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2219,Z6172,Z2219,Z2219⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7685 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z653,Z4871,Z653,Z653⟩,⟨(R u63 Z1571 63),Z5490,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2347,Z6472,Z2347,Z2347⟩,Z3447⟩,⟨⟨(R u65 Z847 65),(R (R Z5018 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1794 100),Z5755,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2581 u54 54),Z6868,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40068 ok40068)
