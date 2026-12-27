import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s38710 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408225) (lf 1044936278955327514) (lf 155653)) (node (lf 1318945) (lf 8053489704) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 1026932872340865100) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274537) (lf 1103509466953613406) (lf 7047274537) (lf 7047274537))) (node (node (lf 79174032212100) (lf 85770967351324) (lf 828759099599880230) (lf 79174032212100)) (node (lf 127005875298467) (lf 918828887621337132) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174317131) (lf 1130514566271811592) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 8560027915313891016712) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 918836587893719098) (lf 7674755369545411149892) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 125351037239348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 1130500273828397082) (lf 5436465225) (lf 5436465225)) (node (lf 3293443) (lf 1071941383104970764) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 864776894657495068) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886417590) (lf 102261695610938) (lf 12886417590) (lf 12886417590)) (node (lf 12913153249393756454942) (lf 138001058709546) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178801) (lf 1044936278552674324) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3441003) (lf 828759099197227040) (lf 1335431)) (node (lf 106113677893777) (lf 105560230330408) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 8053932116) (lf 13624729795) (lf 13624729795)) (node (lf 1908964) (lf 5534689829625983565832) (lf 1908964) (lf 1908964))) (node (node (lf 95118293082253) (lf 6442778631) (lf 7674737338654227218470) (lf 95118293082253)) (node (lf 10920940892388331929636) (lf 1026915281094344748) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921925) (lf 1130496974353940492) (lf 44535388921925) (lf 44535388921925)) (node (lf 958517) (lf 7305703361494888349704) (lf 958517) (lf 958517))) (node (node (lf 12013756563) (lf 105562445381696) (lf 12013756563) (lf 12013756563)) (node (lf 3288702993) (lf 837769594302578742) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 1130507970812559392) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 828759097855049740) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 7527109337371195686940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 105561169920064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789635) (lf 1103496269726875696) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 7674539171474529533974) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 7674737335355692335136) (lf 4630618117)) (node (lf 15235113123) (lf 1026940568519524392) (lf 15235113123) (lf 15235113123)) (node (lf 125358017388738) (lf 137998642356244) (lf 125358017388738) (lf 125358017388738)) (node (lf 892973) (lf 5903633718300100444168) (lf 892973) (lf 892973))) (node (node (lf 253959) (lf 94567328989228) (lf 7305793455477668479024) (lf 253959)) (node (lf 1417261) (lf 918836583665713204) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1130491477332590612) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056379) (lf 8560226073697495678984) (lf 2056379) (lf 2056379))) (node (node (lf 1252017190627065862) (lf 112159515148364) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12282388643) (lf 100062001266742) (lf 12282388643) (lf 12282388643)) (node (lf 1728663) (lf 138001058660388) (lf 1728663) (lf 1728663)) (node (lf 3211543) (lf 1071965572361142284) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186389) (lf 85769960620060) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592287) (lf 1026926276210622528) (lf 4362592287) (lf 4362592287)) (node (lf 9003056068993060733092) (lf 16846274744) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 882806692101259286) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3408255) (lf 828759099465662500) (lf 188423)) (node (lf 125355869642914) (lf 94565113954348) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503843527) (lf 1130488177992351752) (lf 15503843527) (lf 15503843527)) (node (lf 202317388120144) (lf 6125039683181291503624) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1187857) (lf 837769595577647158) (lf 936859785516154954) (lf 1187857)) (node (lf 130304007577771) (lf 8053653556) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 1130500273559961622) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 8191020978444014092300) (lf 1810621) (lf 1810621))) (node (node (lf 12416376969) (lf 125353654681700) (lf 12416376969) (lf 12416376969)) (node (lf 101717107957927) (lf 8043645209526441345082) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 134702523793446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 7231844334202947633172) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 1035913683316555804) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 125351439925320) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 1130514570432561222) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244369) (lf 6125039693076896153626) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 7453376403172240179226) (lf 286731)) (node (lf 53328528777233) (lf 1026920777309929512) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595545760) (lf 112158239965260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032805) (lf 138004683096168) (lf 8121032805) (lf 8121032805))) (node (node (lf 614411) (lf 85771235967004) (lf 855785095410728998) (lf 614411)) (node (lf 126456052375686) (lf 981879282807242796) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829979607107) (lf 1103509461182251016) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 7010510420318724866056) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 1026922978950807610) (lf 8191291228506517274698) (lf 14027202705)) (node (lf 3154468903) (lf 125351439925300) (lf 3154468903) (lf 3154468903)) (node (lf 5436448785) (lf 1130512368456482842) (lf 5436448785) (lf 5436448785)) (node (lf 3416479) (lf 7674566187574735667212) (lf 3416479) (lf 3416479))) (node (node (lf 85231410240267290920763402) (lf 85769020932124) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 8486484160886587736122) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 1130514568553513002) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 7674728321559367811092) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3408241) (lf 855785095008075808) (lf 1597579)) (node (lf 2885984291) (lf 125351037042728) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1026940568922259546) (lf 1613893) (lf 1613893)) (node (lf 58830516477995) (lf 6124985639985762959368) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479093893) (lf 9329000488) (lf 1071984265803923494) (lf 112710479093893)) (node (lf 58827831894059) (lf 837769590141796404) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710733) (lf 138001058463756) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147495) (lf 891813890416492552) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 9060483144) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766673) (lf 864791190456238134) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 1130512368859136032) (lf 1794259) (lf 1794259)) (node (lf 3293453) (lf 1071953477733056524) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539877081226) (lf 837755299711893532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559227) (lf 918839885153534016) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 138004682637360) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 1071944682310991894) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 8560226086891635212320) (lf 9463472261)) (node (lf 55528088969251) (lf 125351037239336) (lf 55528088969251) (lf 55528088969251)) (node (lf 1026932878448541828) (lf 138001460928574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676941) (lf 6493929528659879837704) (lf 15906676941) (lf 15906676941))) (node (node (lf 647215) (lf 102263909990452) (lf 8560181059691454447664) (lf 647215)) (node (lf 24741897609229) (lf 1026922976333217844) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 134702523645972) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 5682263784414951669772) (lf 2056429) (lf 2056429))) (node (node (lf 1237139) (lf 9329115220) (lf 1237139) (lf 1237139)) (node (lf 837769598262853778) (lf 981884780768084022) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023623) (lf 1130512369127571492) (lf 2023623) (lf 2023623)) (node (lf 3326231) (lf 5903633724897170210836) (lf 3326231) (lf 3326231))) (node (node (lf 6936696433977169445004) (lf 85768350105628) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228309039) (lf 981896874993221704) (lf 4228309039) (lf 4228309039)) (node (lf 57731273252903) (lf 1130517868430622782) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 130854232965142) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3539327) (lf 8560081973902582349860) (lf 1237127)) (node (lf 1368103) (lf 819749698234925100) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1103473177297993736) (lf 40136939708425) (lf 40136939708425)) (node (lf 974965) (lf 7231844327605877866504) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 918834388870463542) (lf 1044957171689521246) (lf 5435957261)) (node (lf 103915460059277) (lf 112157300195380) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 1103489670912180246) (lf 14027448519) (lf 14027448519)) (node (lf 25636552766) (lf 5903633720499123699724) (lf 25636552766) (lf 25636552766))) (node (node (lf 1319061) (lf 9329115242) (lf 1319061) (lf 1319061)) (node (lf 135802102669479) (lf 864793391090106426) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1130511269750145062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227943) (lf 7305649324896429572116) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 94562832187432) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 981896874993287244) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 1103509465343000646) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 7305631313796454940698) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 6493992592248802672672) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 102260219002920) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 125351037239380) (lf 1597507) (lf 1597507)) (node (lf 57731139051561) (lf 5903588682303826657288) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1663115) (lf 94560953106439) (lf 936849888703545382) (lf 1663115)) (node (lf 57727112241189) (lf 94566053740588) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 1103463281961631756) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 7674593206973476683784) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 102263910498362) (lf 1071984268622495824) (lf 1812127763)) (node (lf 35737416622125) (lf 7084387493895012302902) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553310987325458780586000) (lf 1130531060154433562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3547567) (lf 7010501415318493364236) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 819740898920677404) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559979) (lf 102261695709242) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520556703776) (lf 1130531061228175402) (lf 193520556703776) (lf 193520556703776)) (node (lf 3506485) (lf 8560181044298291658772) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7231979448788838760480) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 112155823800360) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 125351439925344) (lf 46734412161093) (lf 46734412161093)) (node (lf 13355929156955920744490) (lf 7231790284410349322248) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7526974222789667537028) (lf 819749699509993516) (lf 7453340383171314171946) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 100061195714612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124497688531386380) (lf 1130514566540247052) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7986798647) (lf 7674701293364533772296) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 9060679752) (lf 46732801122309) (lf 46732801122309)) (node (lf 12886352016) (lf 100061195862070) (lf 12886352016) (lf 12886352016)) (node (lf 14698569875) (lf 1103509462792863776) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 936849886958714892) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 105560230494272) (lf 12953559197) (lf 12953559197)) (node (lf 107598678076773038304280644) (lf 138001998348358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408193) (lf 7674584207470803320854) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 828753601907441700) (lf 10000375941)) (node (lf 55528357437477) (lf 125351439925288) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 16846274677) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958118) (lf 7453160220494521352200) (lf 1958118) (lf 1958118))) (node (node (lf 1302673) (lf 119856096297012) (lf 891817192172601406) (lf 1302673)) (node (lf 59926672416781) (lf 105558753935412) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707800064226900869260) (lf 1130517865612050452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105581) (lf 6272559594774731063308) (lf 2105581) (lf 2105581))) (node (node (lf 12282159251) (lf 125351037239303) (lf 12282159251) (lf 12282159251)) (node (lf 11363716796102272647188) (lf 981884782378696758) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 1130525563267301412) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 6272586620770541846548) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 981870487788011548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405471) (lf 6443139144) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777123) (lf 1103490773510832196) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457353) (lf 1071964473520586774) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134925950981) (lf 9060483083) (lf 7305766427282834440228) (lf 40134925950981)) (node (lf 30239724199971) (lf 837764095133827116) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729796874309) (lf 1130500272620437512) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 8191075019440519381000) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 100062672109575) (lf 7453376422963449479230) (lf 3288604689)) (node (lf 130304007577741) (lf 125351037141044) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1130517865746268182) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 1071939184081682444) (lf 3162371) (lf 3162371))) (node (node (lf 12416458889) (lf 981870486713860124) (lf 12416458889) (lf 12416458889)) (node (lf 135801968320663) (lf 102262635036730) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 1103496269055787046) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 7674593213570546450452) (lf 3162411) (lf 3162411))) (node (node (lf 14966595743) (lf 1035922479140667432) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 981896875395989580) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394278) (lf 1130525565817438282) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 6493992588950267789338) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 828753601639006240) (lf 1335429)) (node (lf 106113677910173) (lf 102262634922024) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 125351439925332) (lf 13356277955) (lf 13356277955)) (node (lf 66527500509225) (lf 828739306377019400) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80999653353768227677749252) (lf 9060286504) (lf 7305766428382346068006) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 1026915279752134700) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982156300426) (lf 1130491476795719692) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9224480056518695862450) (lf 7305676339897124077576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 981890277923356679) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 837769592691966006) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912791199888) (lf 1130496975696117792) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227913) (lf 7305658327697637818380) (lf 3227913) (lf 3227913))) (node (node (lf 120409073885339) (lf 8486322014807327686684) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 1035930176930496570) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 1130507971886301232) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 1071971070456234004) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3506547) (lf 7674728328156437577760) (lf 2483101701)) (node (lf 11476983971) (lf 6443139112) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1035953266674679908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742797) (lf 8191020976244990836744) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 94567328809004) (lf 891813893100847152) (lf 253969)) (node (lf 94569476931722) (lf 100062672109620) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082829) (lf 134706147459084) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264583272) (lf 7674737322161552801800) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537312389) (lf 981896878281670732) (lf 10537312389) (lf 10537312389)) (node (lf 3557187619) (lf 8043699250522946633782) (lf 3557187619) (lf 3557187619)) (node (lf 12544308434414017740820) (lf 1130494776941264932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178773) (lf 7674728317161321299980) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305586188) (lf 864776898415689756) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244527) (lf 981890279936835648) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474425509) (lf 134705074077790) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522881) (lf 7453250300183650320406) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 6494019616045590200356) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 94562832252972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106405347334) (lf 1130484879457419272) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040902862) (lf 6125012661583527231496) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302663) (lf 9060679732) (lf 936856486981271620) (lf 1302663)) (node (lf 11068532857727317475340) (lf 105561169854516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 1130491477466808342) (lf 1695823) (lf 1695823)) (node (lf 2007261) (lf 7231790286609372577804) (lf 2007261) (lf 2007261))) (node (node (lf 1237141) (lf 125351439925255) (lf 1237141) (lf 1237141)) (node (lf 11437512784544503578662) (lf 1026920778652483638) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275482) (lf 1130496976098770982) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 7674539170375017906196) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 85769021292572) (lf 2214846487) (lf 2214846487)) (node (lf 105565935583390) (lf 119853881704520) (lf 105565935583390) (lf 105565935583390)) (node (lf 131407277777095) (lf 1130525565414785092) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391821) (lf 7674755344256643710998) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605864921497911300) (lf 819740903416971292) (lf 6494019617145101828134) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 864785693569187884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077023300) (lf 1103489669972656136) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13651122103079349665842) (lf 6272631650169745866760) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805715085) (lf 100063611633671) (lf 7674737355146901635140) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 1026940568519524404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 1130491477735243802) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 6493947545257412608012) (lf 3227907) (lf 3227907))) (node (node (lf 828750302433935496) (lf 774704904928591900) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076626847213796245654) (lf 918836585679126586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338127) (lf 1130531060959739942) (lf 6510338127) (lf 6510338127)) (node (lf 3309867) (lf 855785094202769428) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 119852807651368) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 981896877006602316) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274597) (lf 1130525566220091472) (lf 7047274597) (lf 7047274597)) (node (lf 3211615) (lf 7305703371390492999706) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 130854232997914) (lf 286725)) (node (lf 35736342749213) (lf 837769590141796392) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197630113) (lf 1026932873280389196) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755017) (lf 1130531064717836382) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 106507) (lf 981870486713761799) (lf 7305703377987562766374) (lf 106507)) (node (lf 100066766635142) (lf 918828888426643500) (lf 100066766635142) (lf 100066766635142)) (node (lf 50032947060803) (lf 1103496267042521096) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 6272640657369000624136) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 102263910203450) (lf 8560226106682844512324) (lf 14026940553)) (node (lf 3288719403) (lf 126450683084852) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 138001058578458) (lf 53331750395977) (lf 53331750395977)) (node (lf 3318163) (lf 6272613637970259607564) (lf 3318163) (lf 3318163))) (node (node (lf 50029859659795) (lf 981870486713958428) (lf 50029859659795) (lf 50029859659795)) (node (lf 1531963) (lf 102262635135034) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 1130507971483648042) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 7305766418486741418004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3457387) (lf 7305703374689027883040) (lf 1597575)) (node (lf 864779649745649808) (lf 105561169854504) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161633475) (lf 1026940568519573594) (lf 14161633475) (lf 14161633475)) (node (lf 59930565173323) (lf 5682263782215928414216) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112710479126669) (lf 9060483112) (lf 8560181054193896308774) (lf 112710479126669)) (node (lf 1400875) (lf 1035922479409578028) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1103478675124649996) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 7674638242969750470664) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 112159246352456) (lf 14161240211) (lf 14161240211)) (node (lf 4362477609) (lf 7527136373262611120182) (lf 4362477609) (lf 4362477609)) (node (lf 5704933443) (lf 1130511269347491872) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 7010555458514021908492) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 837755298235498524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150619963546) (lf 918839882737614912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369789603) (lf 1130517867491098672) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 7305631311597431685142) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 8560181050895361425440) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 1035947767908483112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112163408068740) (lf 137999045009434) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315693645) (lf 6051207670890045292552) (lf 7315693645) (lf 7315693645))) (node (node (lf 385031) (lf 94567060668460) (lf 7674728336952530599984) (lf 385031)) (node (lf 26941055131685) (lf 102260219002932) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 1130493676355878932) (lf 130305886871693) (lf 130305886871693)) (node (lf 958573) (lf 1071971069650927624) (lf 958573) (lf 958573))) (node (node (lf 1252030385236402182) (lf 125353386082388) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12282388627) (lf 1026920777310175286) (lf 12282388627) (lf 12282388627)) (node (lf 1827015) (lf 1130507971080994852) (lf 1827015) (lf 1827015)) (node (lf 3227927) (lf 8560226075896518934540) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 918820093004709916) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341815) (lf 1035933475465379904) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 1130511271360757822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 891813891356016662) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3441023) (lf 7010555471708161441828) (lf 319495)) (node (lf 1026915284114751620) (lf 94566053478444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 1130491476527284232) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317388120112) (lf 6272613635771236352008) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 1140957193) (lf 864791188308672523) (lf 1044946176573243466) (lf 1140957193)) (node (lf 103915460059301) (lf 112155823800372) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 134702523662358) (lf 6375989323) (lf 6375989323)) (node (lf 9445858999802391134396) (lf 8559955859918876213260) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1237129) (lf 126453166309478) (lf 1237129) (lf 1237129)) (node (lf 105015777091751) (lf 864793389479493690) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 138001058676774) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 7305631310497920057364) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 1035913684256079900) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 125352379449416) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 1103496271203270726) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 6272613645666841002010) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 7674737332057157451802) (lf 286739)) (node (lf 53330676293661) (lf 100062672109608) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 119853210615892) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047258185) (lf 5460866824533992112136) (lf 7047258185) (lf 7047258185))) (node (node (lf 1155211) (lf 85770967646236) (lf 882806693175001126) (lf 1155211)) (node (lf 1035927981061849222) (lf 94564443127852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1130531058946473992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 7231871349203642138632) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 102261695397899) (lf 1071971074080112714) (lf 1204243)) (node (lf 4228243499) (lf 125352379449396) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 1130514567479771162) (lf 6510223433) (lf 6510223433)) (node (lf 3449251) (lf 1071944681639903244) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 85769960456220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 981886980462428218) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818512) (lf 1130517867088445482) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391797) (lf 1071964473386369044) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3441009) (lf 891813892027105312) (lf 1335443)) (node (lf 6644080675) (lf 126450682888232) (lf 6644080675) (lf 6644080675)) (node (lf 42336097181763) (lf 1026940569861783642) (lf 42336097181763) (lf 42336097181763)) (node (lf 1630362445917470794) (lf 6493920521460625080328) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 112711552835717) (lf 9060679720) (lf 7305703380186586021930) (lf 112711552835717)) (node (lf 58827831861283) (lf 864791188308672564) (lf 58827831861283) (lf 58827831861283)) (node (lf 59928820162629) (lf 1130507969470382092) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147447) (lf 909828288926007304) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 125353386082376) (lf 46732801122323) (lf 46732801122323)) (node (lf 105564995944592) (lf 864791191127326774) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728707) (lf 1130514567882424352) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 855785093665898508) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 837755300651417628) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 981890277923520576) (lf 12685107373) (lf 12685107373)) (node (lf 59930430971973) (lf 138001461477438) (lf 59930430971973) (lf 59930430971973)) (node (lf 3309887) (lf 6272631657866327261206) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 1071971071261540384) (lf 10000343173)) (node (lf 29140078338083) (lf 7114326056) (lf 29140078338083) (lf 29140078338083)) (node (lf 125358017388676) (lf 138001997799494) (lf 125358017388676) (lf 125358017388676)) (node (lf 15906676909) (lf 828744803935240200) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 9060286516) (lf 1071965574777061424) (lf 81605370723245044590002182)) (node (lf 59926403964965) (lf 102261695397940) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 138001058529300) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056413) (lf 5903624713299868942348) (lf 2056413) (lf 2056413))) (node (node (lf 12282224791) (lf 119856096346202) (lf 12282224791) (lf 12282224791)) (node (lf 29140480991253) (lf 8412697182392592056374) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630359) (lf 1130514568150859812) (lf 1630359) (lf 1630359)) (node (lf 3162395) (lf 7305586274501646270484) (lf 3162395) (lf 3162395))) (node (node (lf 8117288054694580748428) (lf 85769021194268) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228309023) (lf 112157300195400) (lf 4228309023) (lf 4228309023)) (node (lf 56631493189671) (lf 1130525565012131902) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 7674701301061115166742) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 9060024331) (lf 891813892295540772) (lf 1368199)) (node (lf 30239321546787) (lf 7084387488397454164012) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729796874311) (lf 1130494775062216712) (lf 57729796874311) (lf 57729796874311)) (node (lf 958563) (lf 7305631303900850290696) (lf 958563) (lf 958563))) (node (node (lf 2214731785) (lf 100064886947894) (lf 130857454469224) (lf 2214731785)) (node (lf 130303739125901) (lf 112158239719476) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1103490770423824406) (lf 14966989007) (lf 14966989007)) (node (lf 210014640521278) (lf 6272568601973985820684) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12416360585) (lf 837755296490520604) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841255) (lf 981886979388538938) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224362949183415074970) (lf 1103490771497566246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 7674584206371291693076) (lf 3260711) (lf 3260711))) (node (node (lf 10805829787) (lf 981879282806915112) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 112156629172300) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 1130531063107223622) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 1071944682579427354) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 7305649331493499338784) (lf 1106053)) (node (lf 10625756967207516225552) (lf 981886979388424232) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 126450683084884) (lf 4765294659) (lf 4765294659)) (node (lf 8121032777) (lf 6124949611188743929864) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155085) (lf 9328558120) (lf 999900283486847014) (lf 1155085)) (node (lf 26940786663433) (lf 8412697176895033917484) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416439491) (lf 1130484879725854732) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 8560036922513145774088) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 105562176553024) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622121) (lf 7527109351664846848054) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027440332) (lf 138004682457114) (lf 14027440332) (lf 14027440332)) (node (lf 3383707) (lf 7674584201973245181964) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 819740899725983772) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399648923) (lf 102262635233338) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859683) (lf 138004682588202) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 1071965572898013204) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3359091) (lf 7305766425083811184672) (lf 1089541)) (node (lf 11476967587) (lf 1026932871938015272) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 125352379449440) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941613) (lf 7305577260705321746440) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 837764098019508268) (lf 7453376411968333201450) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 981884780365135924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124496039062568972) (lf 1130517865075179532) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023655) (lf 7305793433487435923464) (lf 2023655) (lf 2023655))) (node (node (lf 10182836931262867980292) (lf 9329115208) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 100062001168438) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1130531060557086752) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260687) (lf 1044936278015803404) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 105561170018368) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076773038304280612) (lf 138002266783818) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440961) (lf 828753600967917590) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 29139809902597) (lf 125352379449384) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027628456416746422278) (lf 1103458883646619656) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040902862) (lf 7674521149379438624776) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695889) (lf 125353654517812) (lf 936853188446388286) (lf 1695889)) (node (lf 59926403915789) (lf 981890277923356724) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1130525562193559572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105565) (lf 6493920523659648335884) (lf 2105565) (lf 2105565))) (node (node (lf 10805764245) (lf 8053850119) (lf 10805764245) (lf 10805764245)) (node (lf 1387172460461588500) (lf 100062672453686) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909905995) (lf 1103509463061299236) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391773) (lf 828747003763834900) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615890572) (lf 981870488727535644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015911309471) (lf 7114227784) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608643271) (lf 1130512371275055172) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490121) (lf 7453376400973216923670) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40134926016521) (lf 85771235426332) (lf 7674737337554715590692) (lf 40134926016521)) (node (lf 56628003266595) (lf 837764095804915756) (lf 56628003266595) (lf 56628003266595)) (node (lf 44535120437257) (lf 134702523547656) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 8560009900915381501960) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 100064618692662) (lf 7674737351848366751806) (lf 5436088337)) (node (lf 103915460010125) (lf 7114227764) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1130525562327777302) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 6051225687487578062860) (lf 3187075) (lf 3187075))) (node (node (lf 1319049) (lf 85768349745180) (lf 1319049) (lf 1319049)) (node (lf 7010591510958326464662) (lf 918836584202731578) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 1130517866820010022) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 7305703368091958116372) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 94565113888808) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 8412697194487219961932) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076843046387410583718) (lf 1103509465611436106) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 828753601236353050) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 7305658338692754096160) (lf 1597573)) (node (lf 12953329823) (lf 105558753935400) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 125352379449428) (lf 13624713411) (lf 13624713411)) (node (lf 15638249700) (lf 7231754255613330292744) (lf 15638249700) (lf 15638249700))) (node (node (lf 81000833945388945089052676) (lf 9328721960) (lf 7305793449980110340134) (lf 81000833945388945089052676)) (node (lf 57727649128485) (lf 94565114314796) (lf 57727649128485) (lf 57727649128485)) (node (lf 981896882577490058) (lf 1130493675819008012) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 991349) (lf 7674611221371986198536) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 105562176749632) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 8412553067204515938358) (lf 3288703017) (lf 3288703017)) (node (lf 14027440272) (lf 1130500274231050272) (lf 14027440272) (lf 14027440272)) (node (lf 3260681) (lf 7674593209172499939340) (lf 3260681) (lf 3260681))) (node (node (lf 120407194820755) (lf 819740901202378780) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 102262635315258) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181459523) (lf 1103489672657010736) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 5903651740395191353366) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8191237162221244547104) (lf 4630585349)) (node (lf 12013854883) (lf 125351037141032) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 125352379498596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742765) (lf 8559955857719852957704) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 981879286095626284) (lf 936849889374634032) (lf 385041)) (node (lf 102266125508746) (lf 100063611633716) (lf 102266125508746) (lf 102266125508746)) (node (lf 121509793849541) (lf 138004682342412) (lf 121509793849541) (lf 121509793849541)) (node (lf 1693419988264583272) (lf 8560181037701221892104) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85771907383428) (lf 1026932874287022156) (lf 85771907383428) (lf 85771907383428)) (node (lf 3557187603) (lf 918834385984782390) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650685190164) (lf 1130496975964553252) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3195157) (lf 1071964472849498124) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397525) (lf 85767544700956) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592315) (lf 105560230592576) (lf 4362592315) (lf 4362592315)) (node (lf 128108474179749) (lf 138003608961118) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 7305703369191469744150) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 828755800930730020) (lf 13221798021)) (node (lf 125905692565667) (lf 918828887084269612) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 675614718748180488) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315726385) (lf 7305604282303086018568) (lf 7315726385) (lf 7315726385))) (node (node (lf 1695879) (lf 8053489675) (lf 1044942878038360132) (lf 1695879)) (node (lf 11068532859376786243596) (lf 119852807815220) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 1130493676490096662) (lf 5436465227) (lf 5436465227)) (node (lf 2007229) (lf 7305577262904345001996) (lf 2007229) (lf 2007229))) (node (node (lf 10805764233) (lf 125351439925259) (lf 10805764233) (lf 10805764233)) (node (lf 11437512784544503578646) (lf 1035927977907241014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224209946) (lf 1103478676869480486) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178785) (lf 1071941383641841684) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 85769960816668) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550622) (lf 119854821228616) (lf 105565935550622) (lf 105565935550622)) (node (lf 131407277777063) (lf 1103509465208782916) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 8191291199919214952470) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205152082650513412) (lf 837755301926486044) (lf 828755801064947750) (lf 9740205152082650513412)) (node (lf 88859811120682653817520134) (lf 864785694508711980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532530700077006856) (lf 1130511267736879112) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2023669) (lf 6493992579054663139336) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 100063611633675) (lf 8191246189211708604484) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 1035947767908483124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 1130493676758532122) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3252619) (lf 828747003226963980) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 774704905868115996) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 918836586618650682) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338079) (lf 138004682555430) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 882806691967041556) (lf 3391789) (lf 3391789))) (node (node (lf 14966579351) (lf 6442876968) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 1026932871938179148) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500755045) (lf 1103509466014089296) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 855785094605422618) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 7305793443383040573466) (lf 548869)) (node (lf 53328528793629) (lf 100060390408232) (lf 53328528793629) (lf 53328528793629)) (node (lf 7121298999747529801888) (lf 1035940071595622476) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500754985) (lf 138004683014238) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 221195) (lf 85770967449628) (lf 7674638259462424887334) (lf 221195)) (node (lf 126455045701766) (lf 918828889097732140) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979623499) (lf 1130517864806744072) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 6494001586253917896712) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 981886982408585274) (lf 8560289157077627813956) (lf 11879587985)) (node (lf 3288719399) (lf 7114326068) (lf 3288719399) (lf 3288719399)) (node (lf 5436448841) (lf 1130507970409906202) (lf 5436448841) (lf 5436448841)) (node (lf 3326211) (lf 7010483400919983849484) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 85768349843484) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 981886979791339578) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070879) (lf 1130511270018580522) (lf 14967070879) (lf 14967070879)) (node (lf 3244337) (lf 7674701299961603538964) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7674638256163890004000) (lf 1204363)) (node (lf 1335331) (lf 112155286896680) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 119853881753690) (lf 15235375299) (lf 15235375299)) (node (lf 59930565173291) (lf 5903624711100845686792) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 112711552868493) (lf 125353654517800) (lf 8560226090190170095654) (lf 112711552868493)) (node (lf 25841543503907) (lf 1035922480349102124) (lf 25841543503907) (lf 25841543503907)) (node (lf 59928551710789) (lf 1130500272888872972) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023543) (lf 8560081958509419560968) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 9060384840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477585) (lf 864791189650931766) (lf 4362477585) (lf 4362477585)) (node (lf 5704933395) (lf 891800695001890848) (lf 5704933395) (lf 5704933395)) (node (lf 3244301) (lf 7305703363693911605260) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539944263818) (lf 8043618171436002656284) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9224218816401005428890) (lf 918839883542921280) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007363) (lf 1130525564072607792) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 7674566193072293806102) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 1071965573703319584) (lf 4630683653)) (node (lf 1351717) (lf 119853881704488) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 137999447662624) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693613) (lf 6124994647185017716744) (lf 7315693613) (lf 7315693613))) (node (node (lf 385055) (lf 94567329103916) (lf 7453376415266868084784) (lf 385055)) (node (lf 26941055131661) (lf 981886979388424244) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1130494775867523092) (lf 114912724033677) (lf 114912724033677)) (node (lf 25502318700) (lf 8560289124092278980616) (lf 25502318700) (lf 25502318700))) (node (node (lf 10256632915856606773254) (lf 7114227723) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 100062672355382) (lf 12550824099) (lf 12550824099)) (node (lf 2023647) (lf 1130511269615927332) (lf 2023647) (lf 2023647)) (node (lf 3277079) (lf 1071971069919363084) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 918820093944234012) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341807) (lf 105561170198592) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041038983332) (lf 1130512370872401982) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 936849887629803542) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3473791) (lf 7305703376888051138596) (lf 581639)) (node (lf 125355399856260) (lf 819749695013699628) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 1103472077786349576) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317387923504) (lf 6493974564656153624584) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 2214731789) (lf 864791193341919286) (lf 999913478834339920) (lf 2214731789)) (node (lf 95119232770189) (lf 981896874993221684) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 138001058545686) (lf 6375989319) (lf 6375989319)) (node (lf 7986733119) (lf 1071938084570038284) (lf 7986733119) (lf 7986733119))) (node (node (lf 1515671) (lf 8053932039) (lf 1515671) (lf 1515671)) (node (lf 105015777091735) (lf 8412580091001303466042) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 1130507971215212582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162407) (lf 7674566191972782178324) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 85769960898588) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 126451891093576) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 1130517868967493702) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 828750302701420570) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 6125057710773940551712) (lf 548883)) (node (lf 53330676293649) (lf 100063611633704) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933327044768) (lf 119853881704532) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047258153) (lf 5534653800828964536328) (lf 7047258153) (lf 7047258153))) (node (node (lf 1269899) (lf 85769960259595) (lf 891813892429758502) (lf 1269899)) (node (lf 26940786663461) (lf 1026915279752036396) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 134706147426312) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 7305658325498614562824) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 102263910383674) (lf 8560289163674697580624) (lf 1543675923)) (node (lf 4228243495) (lf 126451891093556) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 1130517866014703642) (lf 53331750363153) (lf 53331750363153)) (node (lf 3482023) (lf 6272631652368769122316) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 6863008536317934354460) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 981886981401952314) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556818464) (lf 1130525563669954602) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424565) (lf 7453376399873705295892) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3457393) (lf 936849888300892192) (lf 1597587)) (node (lf 2886000675) (lf 7114129448) (lf 2886000675) (lf 2886000675)) (node (lf 46734143692867) (lf 1035947769116541018) (lf 46734143692867) (lf 46734143692867)) (node (lf 1630362445917470762) (lf 828743704423596040) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 112711552966797) (lf 9329115176) (lf 909828291207708714) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 100060390408244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1103490769752735756) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 936849886690279432) (lf 974951) (lf 974951))) (node (node (lf 29139004465157) (lf 126452897726536) (lf 29139004465157) (lf 29139004465157)) (node (lf 12886352044) (lf 864791192066850870) (lf 12886352044) (lf 12886352044)) (node (lf 1728659) (lf 1130517866417356832) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 882806691430170636) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 7527136358968959959068) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 105559559405632) (lf 12685107357) (lf 12685107357)) (node (lf 57731139018789) (lf 134703329247300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 828752501456273430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 6272640672762163413028) (lf 11074084997)) (node (lf 55528894275619) (lf 8053850152) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 138002668888144) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 7231799291609604079624) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 112159514787892) (lf 8560226095687728234544) (lf 1187979)) (node (lf 26941055082509) (lf 102262634922036) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 1130507970007253012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056381) (lf 6051198665889813790732) (lf 2056381) (lf 2056381))) (node (node (lf 1302679) (lf 119854821228551) (lf 1302679) (lf 1302679)) (node (lf 1387172460461703204) (lf 8486484158687564480566) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14966907031) (lf 1103496268921569316) (lf 14966907031) (lf 14966907031)) (node (lf 3195163) (lf 7674521155976508391444) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939732) (lf 85769960718364) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96111964126363120197550110) (lf 112158239719496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400238713586335814) (lf 1130531062570352702) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3342663) (lf 7305793441184017317910) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 105562176487435) (lf 936849888569327652) (lf 1630343)) (node (lf 30239724216359) (lf 7527109346167288709164) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 1130496974085505032) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7453205256490795139080) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 981884783653765174) (lf 7305793463174249873470) (lf 3288473609)) (node (lf 97318390243469) (lf 119852807913524) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1130512368188047382) (lf 16040730831) (lf 16040730831)) (node (lf 25636356158) (lf 7305586270103599759372) (lf 25636356158) (lf 25636356158))) (node (node (lf 1220745) (lf 864776894657396764) (lf 1220745) (lf 1220745)) (node (lf 100617327796375) (lf 102261024423994) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1130512369261789222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309863) (lf 828753600833699860) (lf 3309863) (lf 3309863))) (node (node (lf 10805829783) (lf 94564442800168) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 112157300260940) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805189808295) (lf 138004682817606) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 6125057707475405668378) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 7674584212968361459744) (lf 1138821)) (node (lf 10625756967207516209168) (lf 102261024309288) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033730115) (lf 7114326100) (lf 5033730115) (lf 5033730115)) (node (lf 8121032745) (lf 6272523563778688778248) (lf 8121032745) (lf 8121032745))) (node (node (lf 24740152582149) (lf 100064886702120) (lf 1044936279760633894) (lf 24740152582149)) (node (lf 57727649128487) (lf 981879283881033772) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 1130485979237498892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 6494019600652427411464) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 105558753935367) (lf 3422773267) (lf 3422773267)) (node (lf 3288719401) (lf 837769591886659638) (lf 3288719401) (lf 3288719401)) (node (lf 114912791199888) (lf 1130493677161185312) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178761) (lf 6272640659568023879692) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 8043600157037493141532) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 1026922976736215098) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913040483) (lf 134702523875376) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7674755343157132083220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3391859) (lf 7674701306558673305632) (lf 872488965)) (node (lf 12013838499) (lf 112157300195368) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 126451891093600) (lf 55531042054213) (lf 55531042054213)) (node (lf 893035) (lf 7453151213295266594824) (lf 893035) (lf 893035))) (node (node (lf 7527046286980976582794) (lf 94567060275244) (lf 7674737340853250474026) (lf 7527046286980976582794)) (node (lf 102815948431523) (lf 100062001020980) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531337228) (lf 1130525561656688652) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16577781943) (lf 7674728314962298044424) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 112159246417996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 100062672257078) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304900) (lf 138004682506272) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3293455) (lf 7674701295563557027852) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635348) (lf 8486367050803601473564) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 981890278326222912) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 134704134553680) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473729) (lf 7305658333195195957270) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 7674593222366639472676) (lf 13221601413)) (node (lf 55528894308389) (lf 126451891093544) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 1130480481410842632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958094) (lf 8559964864919107715080) (lf 1958094) (lf 1958094))) (node (node (lf 1302667) (lf 9060565044) (lf 1044939579503476798) (lf 1302667)) (node (lf 11068532859376786292772) (lf 1026926274868150324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 138004682407956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105533) (lf 828743704692031500) (lf 2105533) (lf 2105533))) (node (node (lf 10134659209) (lf 9060679776) (lf 10134659209) (lf 10134659209)) (node (lf 1499191) (lf 100063611977782) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 134706147655716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 7010456383720266088468) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 1026906483659112476) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 8053751880) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108608643239) (lf 1103496271069052996) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 7674737329858134196246) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740061023700435124228) (lf 774704907143184412) (lf 7674755351953225105444) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 837764096744439852) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 138001058430984) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 1071944681371467784) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 100062672109579) (lf 8560181067388035842110) (lf 5436219409)) (node (lf 130303739076749) (lf 8053751860) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1103509462121775126) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 6125012663782550487052) (lf 3195139) (lf 3195139))) (node (node (lf 1515681) (lf 85769020833820) (lf 1515681) (lf 1515681)) (node (lf 9076653869361651925158) (lf 8043699252721969889338) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1130525563401519142) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 7674638249566820237332) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 94566053412904) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 8486484170782192386124) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 1130531063375659082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 7305658335394219212826) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 7674593220167616217120) (lf 1138823)) (node (lf 10805813393) (lf 981890277923356712) (lf 10805813393) (lf 10805813393)) (node (lf 14161584323) (lf 126450951569492) (lf 14161584323) (lf 14161584323)) (node (lf 15638249700) (lf 7305541231908302716936) (lf 15638249700) (lf 15638249700))) (node (node (lf 81000834017446539126980612) (lf 112159246352424) (lf 7674728331454972461094) (lf 81000834017446539126980612)) (node (lf 57727112224777) (lf 94566053838892) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 1103473177566429196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958565) (lf 828759097586614280) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 1035933476472012864) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605713) (lf 8486340043499488362550) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027423888) (lf 134702523744288) (lf 14027423888) (lf 14027423888)) (node (lf 3293449) (lf 828755799320117260) (lf 3293449) (lf 3293449))) (node (node (lf 120409073901723) (lf 819740902141902876) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 105559559307328) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181459491) (lf 1130512369932877872) (lf 7181459491) (lf 7181459491)) (node (lf 3359035) (lf 6051225692985136201750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1071964474191675424) (lf 1409392645)) (node (lf 15235080355) (lf 7114227752) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 126451891126374) (lf 125907840311491) (lf 125907840311491)) (node (lf 893029) (lf 1071938084301602824) (lf 893029) (lf 893029))) (node (node (lf 647185) (lf 94567060471852) (lf 1044936280431722544) (lf 647185)) (node (lf 837764100167843978) (lf 864793387331960884) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871749) (lf 1130485979774369812) (lf 130305886871749) (lf 130305886871749)) (node (lf 206716307161204) (lf 7674755336560062316552) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 112157300195339) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 918834386655871030) (lf 3959873587) (lf 3959873587)) (node (lf 1827027) (lf 1103478676735262756) (lf 1827027) (lf 1827027)) (node (lf 3227925) (lf 7674737324360576057356) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 85768350007324) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592311) (lf 105561170116672) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041039229124) (lf 134705745166440) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178821) (lf 7674638250666331865110) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3359103) (lf 7010528450110397169700) (lf 1105927)) (node (lf 125905692565637) (lf 981879282806980652) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486173379) (lf 1103464381204840456) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315529777) (lf 7674539163777948139528) (lf 7315529777) (lf 7315529777))) (node (node (lf 1695903) (lf 9329115188) (lf 936857586492899398) (lf 1695903)) (node (lf 97318390292645) (lf 6443040820) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1130494776001740822) (lf 5436465223) (lf 5436465223)) (node (lf 1941725) (lf 7453151215494289850380) (lf 1941725) (lf 1941725))) (node (node (lf 12416458903) (lf 125353654567012) (lf 12416458903) (lf 12416458903)) (node (lf 11437512780695877238806) (lf 100063612059702) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 1130500274633703462) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211553) (lf 6272613642368306118676) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 1026906484061798428) (lf 6375612447) (lf 6375612447)) (node (lf 105015844192414) (lf 7114326088) (lf 105015844192414) (lf 105015844192414)) (node (lf 135805324288199) (lf 134706147917892) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490125) (lf 8560226081394077073430) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205152083120300038) (lf 864776899690758172) (lf 7305676356389798494246) (lf 9740205152083120300038)) (node (lf 88859811120685952419553286) (lf 94565114118188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 828752500516749320) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 100064887242806) (lf 8560181070686570725444) (lf 14026940557)) (node (lf 8707709976289488486540) (lf 119853881704500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1130494776270176282) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 7010456379322219577356) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 819740897712701468) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653868811560468630) (lf 981886979388637242) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087631) (lf 1103478677137915946) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 891813891221798932) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 125351036878888) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 112157300359244) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032807) (lf 134706148016208) (lf 8121032807) (lf 8121032807)) (node (lf 3318163) (lf 891813891624452122) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 7674728324857902694426) (lf 155659)) (node (lf 53330676293663) (lf 100062001020968) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545776) (lf 1035940072535146572) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273269289) (lf 134706148212840) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 352267) (lf 85769020735499) (lf 8560081975002093977638) (lf 352267)) (node (lf 1035927981061849222) (lf 918828890037256236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 1130525561388253192) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 828753600028393480) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 981886982677020730) (lf 8560226107782356140102) (lf 14027071633)) (node (lf 4228259887) (lf 8053850164) (lf 4228259887) (lf 4228259887)) (node (lf 6510223437) (lf 1103490770692259866) (lf 6510223437) (lf 6510223437)) (node (lf 3350935) (lf 7305631306099873546252) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 1026906483658752028) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 8412697184591615311930) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177917086) (lf 1130512369530224682) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309873) (lf 7305793440084505690132) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3375473) (lf 1071953479075233824) (lf 1335435)) (node (lf 2617548835) (lf 5637734440) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 119854821277786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930564976683) (lf 6051198663690790535176) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95118293049477) (lf 126453166161960) (lf 1071971071664193574) (lf 95118293049477)) (node (lf 58827831877675) (lf 94566053920812) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 134702523580428) (lf 42336231399437) (lf 42336231399437)) (node (lf 991351) (lf 882806691161735176) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 119855827861576) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 8043645207327418089526) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107586627) (lf 1103490771094913056) (lf 6107586627) (lf 6107586627)) (node (lf 3260685) (lf 7674638245168773726220) (lf 3260685) (lf 3260685))) (node (node (lf 8043618171440365453450) (lf 837755299040804892) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 918839884214009920) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504007331) (lf 1103509463866605616) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8560009908611962896406) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 7674755349754201849888) (lf 4630814725)) (node (lf 29139809902627) (lf 119854821228584) (lf 29139809902627) (lf 29139809902627)) (node (lf 125357547602052) (lf 137999716098084) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315497005) (lf 6272568599774962565128) (lf 7315497005) (lf 7315497005))) (node (node (lf 647199) (lf 100064886702132) (lf 7674737344151785357360) (lf 647199)) (node (lf 59926672416811) (lf 102261024309300) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 1130496974890811412) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105595) (lf 5534689831825006821388) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 9329000532) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 100063611879478) (lf 12550824083) (lf 12550824083)) (node (lf 1826967) (lf 1103490771363348516) (lf 1826967) (lf 1826967)) (node (lf 3293463) (lf 5682272796012252938260) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638221) (lf 981870486714220572) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228341791) (lf 112155823800392) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 1130514569895690302) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 1044936278686892054) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3506559) (lf 7674638258362913259556) (lf 1122439)) (node (lf 125355869642884) (lf 819749697295401004) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 1130493675550572552) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657384043480219696) (lf 828750301493461000) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3288473613) (lf 100064618414134) (lf 1044949475108126800) (lf 3288473613)) (node (lf 130303739125925) (lf 112156629106740) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 1130507970141470742) (lf 14027448523) (lf 14027448523)) (node (lf 25636552798) (lf 5682272791614206427148) (lf 25636552798) (lf 25636552798))) (node (node (lf 10805747849) (lf 8053932043) (lf 10805747849) (lf 10805747849)) (node (lf 101717107859607) (lf 864793390150582330) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 1103489671985922086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211559) (lf 1071944682176774164) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 837764092583575592) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 8053932104) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941383) (lf 1130525565549002822) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 7010483408616565243930) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 6272631663363885400096) (lf 548899)) (node (lf 10625612834976808796176) (lf 864793387331960872) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602263833815416992) (lf 119854821228628) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500738601) (lf 5682227753418909384712) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1400971) (lf 85771236081692) (lf 909828290939273254) (lf 1400971)) (node (lf 22542605918217) (lf 94565114216492) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 138004682309640) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 7453232278088559411208) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 102262634921991) (lf 1071978771064275024) (lf 1812111379)) (node (lf 1450033) (lf 8053932084) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 1130525562596212762) (lf 5436416017) (lf 5436416017)) (node (lf 3514795) (lf 828752500785184780) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 7084369465202851627036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 1026922976333529146) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457250336) (lf 1103509463463952426) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 7674737328758622568468) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3482023) (lf 1044936279357980704) (lf 1597603)) (node (lf 3422904355) (lf 8053653544) (lf 3422904355) (lf 3422904355)) (node (lf 46734412128323) (lf 119854821359706) (lf 46734412128323) (lf 46734412128323)) (node (lf 1630362445917274154) (lf 7010429355525432049672) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 6346382602072256233604) (lf 94567328546860) (lf 1044936280029069354) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 918834384642424884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124497688531386436) (lf 1130512367516958732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974903) (lf 1044936277747367944) (lf 974903) (lf 974903))) (node (node (lf 46732801187861) (lf 9060565064) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879678096) (lf 918834384642572342) (lf 11879678096) (lf 11879678096)) (node (lf 14698569923) (lf 1130525562998865952) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 891813890684928012) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 864776895999770652) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 1026926274868314176) (lf 12953559213) (lf 12953559213)) (node (lf 59930162274341) (lf 134703463465030) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 7305649325995941199894) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 6494001601647080685604) (lf 13221568645)) (node (lf 29140078370853) (lf 1035953265466703912) (lf 29140078370853) (lf 29140078370853)) (node (lf 56629748359235) (lf 138003608412254) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040902862) (lf 7305586267904576503816) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187975) (lf 9328820276) (lf 1071984266475012144) (lf 1187975)) (node (lf 59926672416805) (lf 918839882200645684) (lf 59926672416805) (lf 59926672416805)) (node (lf 8117504253868195217548) (lf 1130514567077117972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105589) (lf 6124985642184786214924) (lf 2105589) (lf 2105589))) (node (node (lf 1499287) (lf 119856096542810) (lf 1499287) (lf 1499287)) (node (lf 1387172460461703188) (lf 981884781439172662) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1108007568218308758) (lf 1130517866685792292) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244315) (lf 6125012668180596998164) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939724) (lf 981870487116922908) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691405495) (lf 119852807913544) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400238713586335782) (lf 138004682752062) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3424585) (lf 7674728322658879438870) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1122313) (lf 112159246352395) (lf 1044936279626416164) (lf 1122313)) (node (lf 56628540153895) (lf 8043618180232095678508) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 1103478674856214536) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 7674566185375712411656) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 100064618610742) (lf 7674728344649111994430) (lf 5435957257)) (node (lf 130304007577765) (lf 6443139124) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 1130514567211335702) (lf 13893198023) (lf 13893198023)) (node (lf 2105536) (lf 7674521151578461880332) (lf 2105536) (lf 2105536))) (node (node (lf 1515669) (lf 918820090991149084) (lf 1515669) (lf 1515669)) (node (lf 105015642742935) (lf 102261695512634) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 1130514568285077542) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 7305658332095684329492) (lf 3457321) (lf 3457321))) (node (node (lf 12819112095) (lf 1026915279751708712) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744825) (lf 112158239785036) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266394310) (lf 1130517869235929162) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 6272631660065350516762) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 6494001599448057430048) (lf 1204357)) (node (lf 10805829789) (lf 102261695397928) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 8053850196) (lf 5033746499) (lf 5033746499)) (node (lf 7047028777) (lf 6493884492663606050824) (lf 7047028777) (lf 7047028777))) (node (node (lf 42334217805837) (lf 102263909990440) (lf 130854233096230) (lf 42334217805837)) (node (lf 57727112241161) (lf 981879284820557868) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 1130488178260787212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 7010528434717234380808) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 105558753935371) (lf 5570256915) (lf 5570256915)) (node (lf 4362477615) (lf 8043618185729653817398) (lf 4362477615) (lf 4362477615)) (node (lf 114912791199888) (lf 1130494776672829472) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211529) (lf 828753600296828940) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 819740900531290140) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 1026922977675739194) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 138001058758704) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 8560226080294565445652) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 7305793446681575456800) (lf 1409359877)) (node (lf 15235063971) (lf 112158239719464) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 8053932128) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742821) (lf 7674512142180183867400) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980775231620) (lf 918828891312324652) (lf 1071965574374408234) (lf 7527046286980775231620)) (node (lf 837764100167843978) (lf 1026920777309929524) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 1103509461450686476) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023607) (lf 8560172030501967134728) (lf 2023607) (lf 2023607))) (node (node (lf 10537312403) (lf 112159514853452) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 100063611781174) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650685304852) (lf 1103473179177041956) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3326223) (lf 7305793435686459179020) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 864776897476165660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 981890278997311552) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425541) (lf 138002669437008) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506497) (lf 7674593214670058078230) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 55528894341157) (lf 8053932072) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 1103463281693196296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040902862) (lf 5903651732698609958920) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695883) (lf 9329000500) (lf 891820490707484740) (lf 1695883)) (node (lf 11068532859376786292748) (lf 105560230330420) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898083468) (lf 1130488178931875862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007277) (lf 7010429357724455305228) (lf 2007277) (lf 2007277))) (node (node (lf 12416376981) (lf 8053850123) (lf 12416376981) (lf 12416376981)) (node (lf 34638307581975) (lf 1026920777712959542) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 138004682539044) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 7305604288900155785236) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 1035913683048071196) (lf 2214846491) (lf 2214846491)) (node (lf 105565935583414) (lf 119853210615880) (lf 105565935583414) (lf 105565935583414)) (node (lf 135805726957799) (lf 1130517868833275972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195211) (lf 8560181045397803286550) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 85771235524636) (lf 8560226089090658467876) (lf 9740205138888510980100)) (node (lf 88858040197222780681601030) (lf 8043645201829859950636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 1130507969201946632) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 6125057697579801018376) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 100064887128118) (lf 1071971073274806334) (lf 9731940489)) (node (lf 6936768500368374268044) (lf 119853210615860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 138004682424342) (lf 16040714439) (lf 16040714439)) (node (lf 3219847) (lf 6272586616372495335436) (lf 3219847) (lf 3219847))) (node (node (lf 1515657) (lf 85769960357916) (lf 1515657) (lf 1515657)) (node (lf 9076653869361651925142) (lf 918836585008037946) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 1103509463195516966) (lf 6510338139) (lf 6510338139)) (node (lf 3260715) (lf 1071953478269927444) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 4832264232) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 981896876067078220) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 138004682850378) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 6494019610548032061466) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 7305676353091263610912) (lf 1204359)) (node (lf 12953329821) (lf 1026926274868150312) (lf 12953329821) (lf 12953329821)) (node (lf 15235326147) (lf 126451891093588) (lf 15235326147) (lf 15235326147)) (node (lf 1908966) (lf 7674476113383164837896) (lf 1908966) (lf 1908966))) (node (node (lf 95117487743109) (lf 112159514787880) (lf 7453376409769309945894) (lf 95117487743109)) (node (lf 57727649128457) (lf 1026915280154820652) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 958549) (lf 7231916385199915925512) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 105560230330379) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 837769593363054646) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 138001058627616) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 7010528436916257636364) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 7084387479601361141788) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 105560230395968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 7305604289999667413014) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 7453376406470775062560) (lf 2483134469)) (node (lf 12013887651) (lf 8053751848) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 137997837049864) (lf 125907840311429) (lf 125907840311429)) (node (lf 893005) (lf 5682272789415183171592) (lf 893005) (lf 893005))) (node (node (lf 385035) (lf 94565113888779) (lf 7305766433879904206896) (lf 385035)) (node (lf 102266058326154) (lf 102259413696564) (lf 102266058326154) (lf 102266058326154)) (node (lf 112713566560397) (lf 1130488178797658132) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 8191291192222633558024) (lf 2056411) (lf 2056411))) (node (node (lf 10256632915856606773254) (lf 112159515033676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 918834387595395126) (lf 12550856883) (lf 12550856883)) (node (lf 1728711) (lf 1130500274499485732) (lf 1728711) (lf 1728711)) (node (lf 3162391) (lf 8560181039900245147660) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 85769021095964) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592303) (lf 1026926275271098432) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041039229092) (lf 138004280049768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 1071953478404145174) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 3383707) (lf 7453250307880231714852) (lf 73735)) (node (lf 94569074278532) (lf 94564442865708) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 1130485978969063432) (lf 15503777987) (lf 15503777987)) (node (lf 7047094321) (lf 6051252706886319079432) (lf 7047094321) (lf 7047094321))) (node (node (lf 927828394321723526) (lf 837769590141796359) (lf 1044943977549987910) (lf 927828394321723526)) (node (lf 97318390292621) (lf 7114129460) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 1130496975025029142) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 7674512144379207122956) (lf 1941693) (lf 1941693))) (node (node (lf 1319063) (lf 125353386246244) (lf 1319063) (lf 1319063)) (node (lf 105015777091763) (lf 864793388674187322) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733439131) (lf 101166210785318) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244321) (lf 7010483405318030360596) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 1026906485001322524) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 8053850184) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 138004682801220) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 1071971070590451734) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9731907717) (lf 85770967253020) (lf 7453250308979743342630) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 94566053642284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 1130512367248523272) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 7674584199774221926408) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 102263641669690) (lf 1071965576119238724) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 119854821228596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 1130496975293464602) (lf 53331750412361) (lf 53331750412361)) (node (lf 3285391) (lf 7305604284502109274124) (lf 3285391) (lf 3285391))) (node (node (lf 50029725442067) (lf 837755296490618908) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526455) (lf 102261024522298) (lf 12953526455) (lf 12953526455)) (node (lf 6376087583) (lf 1130500274902138922) (lf 6376087583) (lf 6376087583)) (node (lf 3522861) (lf 936849887495585812) (lf 3522861) (lf 3522861))) (node (node (lf 8191210140627843104918) (lf 7113965608) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 112158239883340) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274569) (lf 138004682899536) (lf 7047274569) (lf 7047274569)) (node (lf 3342687) (lf 936849887898239002) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p38710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489c9088d3501ca020c9148d93242a48b406c81fd03f207d47028cf71a2606bc0888061239e477490380cb061235ec1418355027e1cfc3a086f30dee1d6c3a682110aee062a916c607244e1b0491652158c0e489c3609215245b47cc1ec52159976181c91392111a6a00ac9008d13035e48a46c986cd0d920bfc1188d7b0612018c01780e523ba020c35f80dd03fa07e424e8e0519ee37dc8e781110aaa4852915c84d0e9948a665d8607244e484469a80e523ba020c16086c10d7e0b7415f8d57005600bc01f92011a2606bc04c87210de61d2c91483d901ba07f40fc849d1c0a33dc6fb81110aaa062a914c60723e6489e36686c9244b1b0417e83012443023c91051c58c0e1b3436486c1019a03441ec8329238a0bf4911c301244308cc15f51c58c0e1b0406883d9065236a41ef91c501a6033416086cd0d8e1afc05280fd01f203dc24c8dff1a6a103c6478df723ba0d8c02f80891af60c1414991d4a43f1afc8b984bf097237b46ef8dff0826119490c8e05243b13c42c3521b90961f0a90cc4dd00ca078c90bc0cb0e621bec3e38452a42b062c065874d24272134397521183de1b041f883d88c0f181c6e0520f8eb60842903c11100c2481a8dfc6cd0d8e1b048df520d8d821afc901c08d0349474e8e981af011632ea8ffc6c107b94726348868500d201ac1bc91c88c0f1b048a486071b520fac1ec80d10655452636081ef07da0f62303d1f11b26181c1618d57058a32ec029808b06061b0435f8d3523ba480c6479149035602bc06891c5034a0d541b283631a2633dc6bd8111045a47fa8a4c05f01e247741818087229207f40fc81f51c0a33dc68991cf24170444904c0cb240f1cc4902c6fb0e8605028a4c303010e1b041ee83d906c60f7c6bd822d2291480e029808b0d9a1b2c07b825f015e00ac0b581cd240307d48d55149852603c48ee8063041e1d6c3af86f30df61cb43b28719019609e403e80750b8e1144280803b1bda37fc8a48ddea3ff018c14991fd827e09dc8fdc745104a1daa8fcc13f00ea47de39f884b0e291cee426873aa3eb0fb46e051f387d637028f8c6c123df023c15d51ed897212628d9c10b022246ca8f5c7030ed947a68b9854ea3cf05c464751e590c2478e429881ea3c31db406587030e69476e36086bf23b5477e36082ba84cf4504702426184c2006413351dd83aa1b0435f81d703b2344c67b808d23b5030606280c1238f08b413b46078c0e47248e351db823a06a28ecc32701961e048ebc84b0e59475635f80f5064e1e04379872d0196136c26e91cca3a706ac0d681af19aa32ec8e8c051015d473e35f84e509c647366f691731bed472636080d907b946f68de8080a38f181c36083d707ba07f470291c7191e47246e083eb1b520a4c14c8d7b239747046ab51c98d7e27ac2bb89eca38f05dc6e051c58d8203441ee51c380d647061188282905b198c386c70d1059181e30391c114fe27d48e18da9065e04246ff850b1539470e1918a7b06fe37028e0c5f7076a46ea8dfc101081e0f628dec6c90d1a19f4026804f0b8546ee35386e913d3448435c46078c0e27a470446078d1a38243428a7f13ea181c55291a70be146e600d91b7805e097a8dac04f228546ce8d58d12a3631ab48d7c6e9235b2174389884f909e1b128d5c6c10d7e46a604681a8a2471a9c89151a786c637028bdc6b706fe053c1a083768f37142c309917a8e231c443cd470987161e743cf87130e121e2441e8797069a1aec1488358a317462c3ce51a1847608f434c517f876215cc8bf470f8e1e211a8ccc69b234246628d2c14f06f1180e35486030d71468e0c081b4a3430ed42ba919f907a1c4c42e919d8d4e1baa8cdc83f231f214c3c5470b90821c2c3d983e28b1f1b142c7918f10a1466635386bca32f08dc01851958e261eba8c9c6af0dd51e5642f8794a323162c3f2918f90a620023c6c78d07ca1c2c3d9518d90ba462e42f8788a3130d3c8b1c6c522c61e328c3c69b0d7920de41b86788fcf210c3f347ef90be1fba8c2c70b0f320d6a8c1c6c107420e8c1a282b8a303210c3c6517f8442028c0e7517d8dce198442e885f104d45ee35c851d8b16210442188028a27144c069851c93d3184c30a89e8a2f3005c0168442a2ef08d4119916ea2eb45bc047823305714536210914ca2e702442778421093945c63b2884b0f010e9636083ab074945be36083a4a2db034406985868f4b212c3d2516b8f9245a641287448bbb01b427785d388c6174c2ee8698a2cf035c06d8030a2cb1b1440691639086215211bc235046e1a628b0c4f901bd457e2bb858ea2bb033c06c8222a2b729ec1d58b68a2b313ac28d515780ce45560808080a2a7019c0405151820a453e1fe8330a29b02442778494a29732042aa8c86a27b024420d913ca29313a48a3c06d0832118a8a2c4e90a35450e0338103010145060f8913f89d6161a89ec4b709ce125289dc6c507c6214442987b0a27315cc1d986e2a26f15cc3715135890a18e42ab91338d8a1fbc898c85f109d44be31c84850c5d44b634d86bb0b6620fc405c853101544ae16a91298d8a1df44178856a24f12142ae51258d361a9c2f985f722471aec3749121907a447e42f885ca23b1a6c35586bca2370cf41db8388a23308e414551178c7e12ba88ac31f0c820b5235cc69b0d71444e282850b17fd) (ReplayFast.packedGroup 6 0xf0c505837f06ed4bfe4218840a5fb1cd406552fb9a0a476c6734ce599ca05d497b52f9a422489a97bc6c1142e1b3436392f7076a0eec1e18a2114160dfc2044ce599ca476c68147e590a61f9297bd2f710c227fe429879f13fd4bde35f8a4514ae46742bb8a4aa5eb1a8419b834ea5d70cdc1c549ff8d8227fc50b52e387be1b0497592e2a5e31b0497852f38d8229cc1dd8a78a5e34bac5b352ef99fa341434886850d82335c1be835725d62c7a976c3eb1a054bae1e183bb16554ba61c5919587c646543ce52e78be217cc972c4f70ca94b8e1de8b1ea5c3498c96fc5c70c9d4b7619b834ca3bf02348ef52db83ea0f7296cc2a307fa48bc64d8ca5059234fa8edc1f323b54b0604686bf0d824b0296bc08d0d7e1b0401a803719563334960c119037e069a930c33d07860e2a0e2c0f9038927fe1c5833713fd46fe276865491232244303514b81a203fc8df4891a5820c3c36686910d0a1b1c360926107ba0f6420792d706f222446b1829302b631d24f3d14b18c122468f892610d0a1a4436083dd25824b5c1bc91db24764b3c1ec83df0d7e279c4f588910caa136427984ed09f24b648ec80f51bf237bc2aa8d0ca5b306142bf8d0ea5af1b0493083dd06de1944342868f0bd64b562a792d389f21952930d2c1061e1a1434780dd03f207f40f7865925924982968c4ed01bd4b3e18183051ab14b3627c8586a597105c00852c98bd6153a963c6c103f20d941ee52c581ee48f2961c11924014b0630392bb25694afe118825ea3a3034406a91d0a57b4af495f8c93035a325a95fc1b3035e32fa95eccc119f206c464c52b58d824ad2959c6a125654aee06e8654a573476495bc4d90ca94ad61ee837f07b14ace19b9292a5134a2466b81d719b14ac609f8111021a32fa94fc2af0196484c3b9477190961dc264dd29f19363282957c6bf1b1245cc6c351b3811e1b0415d82bf058208948d952ad806a026a955c0cb255349148e352a790761da2952c13f19bd4a8e07680e718a94a86146829318cd4a7e16682c51a754a763af871990761c6294dc6bf190245cc63f528780c60a4c943529980c2050294bc06124854a5607a80caa5270d348c5838aa523217c3ce528f8d7e02448b98499195e12e46f2528d81e203b4631528b82e231b2944c1d903be33e264dc2c319354a1e01b8074a50b1e2c1a652838d821a4434281ef22920de41ee5281909a1c8a93fc355238d44c633c86c5226220ca93ed1ad0dd51c4e389885d0dd549ee88f8808a4f303f493bc053015d49d64268772a48b49143b4527380c6498a938c1d7035e032c04d926f8e5a212c390523d8116012405751ed8d9a1b2c0ad815503991d9636686cb0092012c0e8470789ce47b2381c7cd01961c1c39b46f38eca1db437987030e2a1f2c91e526d8e62032a37dc0cb0e5a1cc437986fb0e2a1f1c91ed23d00f149ae06584550e6249a641d87c6a4cf018c0328d6ca4cb089415f5263845a09e28f6c08b0d7e47b2930c6cd0d8e1b04348868506f2103c1eb525f882e116a92ec02b057d496e03186c104ee471c11282bf1afd49669178d1aa4af367c8b98d9ca3b702348ed5255a2e6379a929cd0922e6342a928c075000204fa927c04d22a51e0e4268782a49b024427380dea497491c065524990761d0a923c743248b20ec398524381961cc4920c6fb0e8605123c3c7030f0d48fe0ef81e319e548f60028454a47702140438cfea47303d40768c84838b022c0e291d0a46f212c39f520b80c2482a91ac061007203ac919c0752463032c8ebd1d70e29469e035836305051d4641287509b2f365c14c8c749a8b351463384691a911bde36092328c0f1b3436486c10c0e1bdc04591a7238a48c417c923384720afa918d1c523ba3702916c229010e131425c8ddf1bee011c20a8010a3bb1b041f5836307ad47168d38d570dee47146bd91dd051e323c903c06723e7012404051dda34e355c6bd822700c6181c16086c123e602e406281d523ba34d49088da907ba0f648fac35507be45c28f9d1a71aae35ec11380630dee022c8e286070d8247d46d482df1b26021c184920723e60f741ec835507d609dc3b4883b23921cc406f84d9019547ce30386f705be364c184808700c61b040fe8e05239e032c39886fb0ed2471c1aa91f2a40f1bdc8fa8da9242234d407580f3191e37fc0249142a3e747cc1eb46ff8ed61bfc3a2813ea3eb469c6ab8d7b044e1bdc045860705821b3436486c1061e0be415f802b2402344c04291f5236603c469a91491b8147d636086f701160afc01091c509b2473c06f81fd1c0946ce18280630d82032c8ec873107be1bec1eb876906aa09da8d3c6f70c0e0b941768d931b52021c18191a703aa07f40fc81f503de381467b8d131a6a473c03080f12415099e35f91d523b237fc8e78266a34f1bdc30382ed1b5248b464791f523660a4c8d38d7aa3671bdc9038d35245e344c8fa8355245a323c02f860705da36a41728d93060648c4379873f0eca471c6bd836f19ee46cc0ef813ea4631bdc30382ed1b5248b464780ed05ca364c18182c10d821e0419383df07b148be0de920ca3eb481c69a86c123ea0f5a916d2071a6a05c46e052298de61cfc0a05171864e45c413b521590961d92903c2010dee181c17686cd0d8e1b041ee83d906fe103a37bc6f701aa48b237bccbb0c0e)) (q (ReplayFast.packedGroup 6 0xfa456b92d907fa35fa6cbc365011a09140f5922f235600ac5cf86c100de27fc0b391db10ba2984539834b06fe29e2663c9ff048a0d94046879f03d646ac917802b161e093c5538b9f8d9a1b2436082bf05fd247e33886ea90bb1a4434283772422365a3cfcb0f02ce0d9403792c306fe27fc3608bc517360d2e1dd9194855f27fc127829d053209140b3836500de4b0c1bf86a123b6023436686910d0a1b243608c49055e210419b834b10862d9c53987b307c60ed41be86f7123e0bfc9608cc6855f27fc14e86a102ce0d9403792c31892210442188030f6620f442f885d107e214c3cf878b0d4e093c1238299048a0dfc02f91db011a0d5435f86910d0a1b041a792ef01d60abc1f183b503b60efc1dd92f306fa2e2c485891f173e032c398883b0e861bdc66f810d25492e7e2be86e6923f1b24366931c855f1afc360891f176e2d9c1c7838b06160abc0ed8773173e2134397875d0196084c2be84ff0b154bbe1b291db02ce0d543608cd907d2043448f8b67071e0e2c977830b260d4c76151931b85f24c6617f930181f60cc28cac33725660e2c14c9194a587476c348868502f24b0c1bb52c9a5921962977c1e703ca46741c592e990c24ac6429879ea4ef017c07581d9041e04fc65fd2490ebd313e068833098870414198472b8f5a1caa620c71510961cfc0a1436586ca32fc0b78d02969f1de44c4c7fd0e5123d667d88f381f61fc6176832a86cb340c0ba8d0302ce33e43f881db25120d9468247f18fe2340436686cb024e0734681816706fe23cc95e867d19f603ec0458355131234145a7836719ae1bdc1958061256233fc91d82c10e8a0c2c114882511e92d3e0b38d0306fe27fc67e92ef051e058463049898fe2340436686cb024e0734681816706fe23cc95e867d19f603ec1aa836306ca33f466b832b00c6089c95882c105be1d1467f923b104a0c2447ac777055d23ce3608989136e26a4478c33707764ba23f8c12719f203c40b38d0306fe0d544ff86bf02ca05dc66b928918c20184958803705261cfc67e884b06c61c543ad8d0500ee0f845db8bc504261c2635385770f3519f604580fb05da49da241d2111a01086e97f87b282cf1fc433e83c30d9a086c10086cb02ce120c0e68cbf13362ae40978b4489071b1c366867d25c64bc41da821b0402102c0b387f111e627fc1e1870903ee46ac0158283090633146208ab9261e2d7419b834f19861e4c14887bb10923122241c9ff0cfa1fc40b3821b09060f0c55c86a118851c264ff867d0fe2059c10d848307864c046698c4f1885120e1e183c50d7e2d3c8ed8201090623c40fb870919e523c636386cd25c64bc41da8201261e102a241c6bf169e23d447891db011a1b1c36692e325e20ed420586cb0d82336c55c824704a6093c5339317034a46ac0e980ad005a042c16f8b3d0936337c67782af09061de400887fd0e014c5e8ed8b90a62b0bb419746bb8d764c4e362883f10a62142988c20f240a1d7a985c82f0edd31162ef854e843719f43f883c304350f1e342868f02be153a10dc1670fe219f497192f10d7e1b0447888f5169e23dc1e283c7188a4c2c10f821b034a2d4c65f8577006e343c2c3914109b213d46868d0901de11b48ebc0cb23ae01da985c1730cfa1fc41e383c50d7e2d3c47a92e325e231848ed81eb235648bc62f810b18aa2d4c2bb8c75190e0ff42c38c7109b2039c94b4c4582ce33e46228cc123b6310c66c5303802e01240e981a69887043433e87f1078e0f1447a88f113fe04fc3a28ab916ba209419b86a70d7a1ddc41f88530f161e7c1a6838f048e093c15741678cfa1afc3608167011a04640d381bb18854c0635f8709169d310e36692e325e21b1c1da816f0811059e33e83b525c64bc40b38c61024e1fc462188f3878623ca621cc430fe227fc9808ab916ba0cdc1a787930f762124624829d052e33ec8e08cfca6031fc41e1867c82cf1b34363816702d6102297bc6551a2547fe0ab815308112e4606e865519ed1fc63608b1f0d5e1afc5c58acb17361a845c085210d7a20fc42987f117221562387c70f0fd519f64ff867d0d822b2c35091ff173618645b751ff8d7e1b045c591ff17354a4e4d4812f170147fe624883d10be21748ce8b918aee2e423cec6a1066e093c94947098aee2d4a33ec70915721c244ff833707161e7442f8789107a2d74350867d0d1a1b2435386bb069a17dc30782450b7e2d5a624c6a70d751c2697b86c1067a4c0c122870907ae31249498ad68e131c246d591ff03ea340a384c6c126020f7498081f503fa343c35789ff0d7e1c22980d3030d5e27fc35f8d05260236641fe930f03ee372c384d30b0e122bf42bb8b04a61f023435f86c10352069436686cb0056005c08c930f04bd4c0604686cd0d7e1b1c360830f2602102a987c2ed03a54c3642987f0a6071abc19e930307161e8c3dd886926161baa981c6af13fe1a6c38493030d7620fc429879f24c14c0e33e868d0d9217dc30785bf16111c2634d833d0e114bde4ff9303067a4bda985c6bf261330bc2bb8c36a60f0abc09f9305a4921dd2981c9ff15720cdc97bc38b0f3a217c3d78ce586460f8a4ffc6c125ee285c6728a21077608041f289ff0f61339697b8ce5260634141f68d02a6074bdc35f88a90d824c060f5821f03493396672813d0d82285c3488685076a) (q (ReplayFast.packedGroup 6 0x13846f38e051c0717ac32c4c41988a07dc1aa827d1aea4c946a8829d1c0631047024c45988a4cce13e926f81ba49ba622c0dd188a345632a91ce988b07ac0fa805f188a1f0c42587151a2a00e49998d2101d601d46e7829d18823732999cd15007231143e1884b0e2a31240f5805f266634640758075053a36446208d92a66731143e3883b0e6207ac0ea80dd00be021c18580cb263b03ac99a4d15988a1f1c41d873106aa07ac0fa81d500be4c949998d431a2a021c18580eb019531161aa80d9263a31148e080dd01aa017c03786bf1a9645cc24e8d490822106c6a28452a66731249928d3a988b4c746248355262e07ac0fb81f523b6075406e80d901aa1afc342868f05060a24017849d1a56371c6c48087061648d414e8c451be94c9606c91c0a63b0d5406c805f263a4c9499985c724be472c2f591c11a91472e1aa80d923954cce06e80d9051619641188d56a64b0224624931703d607d40ea80dd266619640448c4900be171c92f85eb1b8a34a49928d86a667373c69a8d93264b0c2c91a531d81b2017c14182890462171c92f8deb1bda355c2ef829d1c1137ae2f58c411a920a746f553158b8e0a12932c3df0661310606e85db0cb109f698b81eb00de09f462080eb251a346a620c27d266607dc0ea80dd00be3104149828f1a7e4c94412933898834ccc0ea8c41061a33028fcc0d50d82471c13b92651a31330602f92510ffa1db413b800b000647e213ed33303ee075406a805f0d824c54620830d198209f492887fd0eda471c13b92651b19494602f871d0e8e4942660d31518820c3499981eb03aa017c07580e319324b0494e8cc11a32043437f91c684fb4c54620830d2666075406e805f267a2094399876b04ee09f4004931ca67b4ccc99c5245a48a09f2620d33303ea07ac0ea805f25ae34840758c4100e94c56068931506614cee35f86c107762c5a99cc74503aa4cae02f8142a62b07ac147931501ba0f7c99593390caa355a99ccb6f01ba19546c953379a322dbc68a531581a203ac0718d15262a3262995d33303d607dc0ea80dd00be4c9441287450ec24cac99ac6551a694cae0ea80d500be1afc360813f041e042c995533383ea037498b8357266319546e7532f87be4cb6160832aa65706ac0d35329999a04340a0532789c6032a670cd9906ae3382992c309045a021c399876b019609fc2e3865926451fc607080eb01c633e464b83fd0fe14c8e8e78e04a5b71b0496d53218222077c043838706ae06243c59221a4921d3a909c0110196484c37a47798ffa1de269fc6c11a7e48846bf531f845a4c7c1e6838725ed4c7e3d387ab10761ff43b4873504fe4c7606585c70cae473a987d30f1a252dbe1198b6ea61f0e1c6c947c190761f02983c23305f94c163d687cca5f303ec94e8d5906163594977c3eb06614a7604586c105be0aea942c4d924df19546bd51a7a4de032a6bcc05305ca34ce119825e998f1cbc0654cc39afe0e1c6cc4c49811e1bda5cfc21b07d12dbe360808f05ba0af256bc1ab041d27fe94e820e90bb08c48d34841870e06223cfc7190e491e2e088813e8edf0e1c15646bd8d820d2e0fa83d8855f021c15641a580de1a4434289ff02ce0d948ed82af06962e7c42e879f25860dfc3b78c490d7a0df40fa930f034a0a5c6ae46bd93fe059c1578365069621743cf806f25860dfc3b78c490d4e1a6c1348cc30c321af441f884110a6210c3c587b315ae0f8c36083bb16dd330e6238c9b85424c2c4224c498d360a7c1498d79188e34cc1b1883f1b9a214c1f0878b15ad1dbe1b2816713fe01bc157834b10ba4b0c3cf869b06fe476c34886850bee311c41f884510a620bc3c5876f15ae06940fa837d04d20c8c15041a586ca059c037834b10ba4b0c8ed86910d0a069495a837c834b0d2c5cf89ff02ce0d94157885d0d9a023435f86c1034a1b2c8d5811903a60b94085806f25860dfc3cf869b188e20fc429878b15ae2114417876f0582476c1aa805f04d20d8c15083131892336468c8d21010e07941dd813f260a0ac2624c69b07c2448a56bc6c116ce4b7456b485da3b6023436686910d0a1b240f5922f25f221741bb4c478d3631225cfc34b06ca023462381eb235648bc0158b9e988f0abc623836523b6336c1a5808d02ce0d544ff805f00de1b3434886850d921e7c9618d150d4e03ac0ec92ef06fa09a437b82ff05f24b041878cc3006e043435e813f108a1cfc417884b0ede1c54150861900ed0d2e157836502ce27fc0378cc70696326c961837f250a4bbe0fa92b4a50b477c69d8c470d82350c97992d91a7e0a7c18c8c4916ce2b5c41f838510a64a1296cc08d0d9a1b2c35f86c10656034407d81a5232b46ac08c81d299370d941578cc723be02344ff81670d7e1b040f581a5245e350410f821d232a350c9798c9b065634fa8cad21106c634fc1498d3886970d943cf808d0d7e1b040f581a513fe087c5e28b9b06962c3a663c36502ce331c12f91db0d221a14015823124020df2663c08d0d9a1b2c35f86c1002e015c02981a7035207ac0e9485d86fa1bdc8a882fc855f331c34d89ff053a0a641b2816700de1b04624884110861ecc42e82af25860dfc5658ad71b2f0eec1f1485d93fe0a74663869b1892210442187b3053209141b291db011a059c037820103d621748d5922f00562e7c8ef8d97049e) (ReplayFast.packedGroup 6 0x75406e805f05260a3c6ec8cf91a8a340c6808cfb07fa2dbc3f888e3263e33fa6ecc28f05260d5c18681d501ba017c6ec8d1b266e08b41c383cd0f4e20ec3b4827f25be34d26ecc28f05260d5c0f88b291bb236ec1fe8da4965333141c38d3f240a0ff45938577165148166c08b6f1a81331635f86c1198a2c5a8dbd1b723d1280e13d8a03236e34848fcc1751b5520d642988350cf147a606e9330a36f09ec09e80dd25064cd268ac05f0222075437fc6ff23f1280e1ef926f04f604f413e86910d0a0ed41ab837d1a2a35146b48dd914052626042830d01aa017c36083870302363415f82bb253a08941608cb504ee038c01a809913121db2501c6c10776280a6ecc0d105260cc46d24d6986ae0c346b44dd7845a0e1c6e1c2c1055935a60f8811103aa034402f81450e8a20943b591f905260cc468d4d459a1e07c467c4d1586ae4cec1dd8cc58d8215dc58c4cc3877a4cea593c6bf0d822c9c1e18b6084f709ec06e88f38caa181a145c05f051e00e403a427b851603ac13e81d500be23cc6628cc304f634146cc81110f1649dc39f81ab035e212c6b48cab0e2a01dc33e80391a8509ee66288f3051609f406e92f703aa03ac1868cc1051e080406e805f0d9a1b1c3c58743107609ec3d3840b079a19541c388f4998b23cc13e828b01d6075402f8cfd1aca04443c58d1524ee1d0c64f81ab035a20ec66287a723a235146ac830b1b0b0e1c1e648f3851623cc9374d458582017c94e82e51aba34e4183829900720c9c03a87190f09345613e8cfd010a0a2c07581d501aa017c36081af041e31143b08387104a356439382bb058200d404c4c458222021462248f384fa03ac0ea805f06ae341408888f319c306ac98848f384fa0d5c682808501d604f40ea80d101aa017c6b48d451b9236140198035007200ec6558d431b8602bc058867d058212fc6708dc705260c1426d91d8851703ac09e827d03aa034406a805f0d820f7c145835507ae34541ab8d05010a23cc6b48d451b9236140198035007200ec6558d431b8602c433e84bf19c2371c149830509b648c403e4d8584fa341408880eb03aa017c6c24d459ad209f4682811101d6075402f8d451b0b01dc91487149a8b034406a8033006a00ec6558d451b8535a6100813d04fa07fc6eb8dc91ad2370c2348d849baf11b46c2c5431b8935a613e8d050222021407581d501ba034402f81410e7e212c3908d690a2a127c26292ad195535a606880d5035a06bc6668cab00a2351626280b091e71b34365820104fa073c360835507ae0d5c6828111027a07fc0ea80dd01a2017c0a0873f10961c5447985431b8a11a42368dc31b9234ee262851491e71b34365820104fa073c0d586c106aa0f5c1ab8d05027a07fc2ba80eb00be01dc03e8039052623cc6704d1587be1b04145835507ae0ef46b24c4583120ee6902874e85170f7c075827d03aa034402f828b04f633f4042878b0e7e1d1442588250e421c54399928501960ee469c803900ea0a646ae8d6306564be41608c45193d0ee607580d101aa017c1dc8075006600d464f867d015e357417292ce877309f467e808507be03ac06883131aba19f41958c9f058200d4622427b84fa07540688cc304f60cc4680427b83aa330c13d80eb00be1e2c39f87451096209438a876b189e32941dc8035051e01d2661c0eb05260c146604c45835e026247acd9316de355a13dc1d501a2017c47a878b0e7e1d1442588250e2a1dac13d8293051e0cc41dcc0dd1a7e08b4184827f0b8e19646d4428b87be080413e86cd0d96073c14588f5010a1b34365820104fa073c02f81d511ea1e2c39f884b0e2a1d14412876b04f60a3c149874310761d3c08881ab0772062c0c4855511e634fc6d282a303fa330a479d29d11e6354469d81fd2642350a13dc0eb03aa037402f8cc100ea0c141848003007234fc13d929d0b8e19646c948f581d609f40ea88f519820c141848d01253a33fa47ac27d05260a3c47a43b983aa017c1dc88250e8a050a1dcc20101d61c6c62283b891eb23d46804c458ed61ccc36686cb040209f40e780eb03aa037406a805f0d7e1b0401d8c4522e6126438384bf015a374c6eb82bb09ba361418480ca988b00e40018d4b1a2a0a4c6224d1581d6075406e805f198209ec18685c71b8e19648e243b98d9a1b2c13e81cf039a017c037807500ee0a4c14783b91a9631164798d9e8773014406e80d50d7e45cc24c849d097e351405691b685171b34365820104fa073c0d580eb027a075406e80d500be1afc67e808502221e2c39f87450e86212c412883b0e2a1ccc3a7818903160a2c6b7917309321c1c25f8d6d1ae635a4236803b00ed0a2e04281d50d221a142aa8d7503fa0df46b292e30772121c065427da66607dc8ed80dd18920a2c6228d1504f9311635f86850d1e021c04491e91b1109f60fb91db04fa312406e86850d1e4b246c9445786160c0c6cc427d83ee07d48ed81d501ba017c342868f188a09f4065830b2592373a13ec27d262e075402f84570e6131160f58c4181ba4c7222bc83b0e86050a145c1f701ba1954702427da62e09f40f581f703ea075406e80d901aa017c35f8355188a35d46e58d2f189203ac6c6808706164c946a88039188248d403a871510961f0c99c8df122e612746f3802f0822106c1458dd90b8e11a422b533981ba)))) (q (q (ReplayFast.packedGroup 6 0x155404281d50d961afc36482b1012213cc24c849d0836135c07c80de8563017c3608d891bde023c37b80ef056121068df84e50aaa02140ea86cb0d7e1b243608841012213cc24c849d005e104420d84d70126325466d82bf141d336e04280ef08da486264ac6c1060e037c15f80fb1afd210602f86c11a5636246f780eb011e1bdc158c2bf08da35bc119830d1a9609f6065828f0072099e398871900f1075606e81d50caa49ba0eac1d504fa099c624923b056221040f681ef19b6037432a8c450e9e20ec3a18cf702224bda158cc9501ba0ac407180ef251e351467d8dee9a8b21042aa82b101de07c46fc8d2981ba33ee068851a992b35144204c4199761c1c6ff4a0f9b1a32846c585550e0e3622420cc410563099c13e80dd23a20ac46848e0324dd0ac68e8827d04ce312491d81d501ba017c158884103da07bc0f88a0f19f6032c397884d0e9a32547018d93188b33dc6228dce992b33b46c38dc5188b04441c3818e9083075464a81fd03f64aec62288412639311695d8c9503f607f415891d104fa099c624923b03aa017c35f86c119b6311467b8dcf02220e1c5c5818f0e9e34d48e6883b035e136c24086f90e8632ec3c58dff16ea48b48e54c4599b64aec06e826723a232540fe8a0f056209f4624923b03aa034402f80cb0e5e21343a687731889336e95d931c992b099c64a92bb01ba47443038a0e992b4aec13391d119f60ac413e8c492476075402f80cb0c0e1cbc42687730e9a48ec0ea8c95031a364c1c38dce992b07540688d93188b34d46e791d3070e0b040c7800b05591cde39b80ca8563474415881f126210ee6679855519dd0ac68e8826703aa037498b81fd03f60ac464a83b91c0621066e7838719ee017c62243b983f607f48e8827d04ce312491d81d500be33b44208111077132566248d871c06364a507ca0f061637147018dce941f31246c18d871c064952420cced1b0e371408888408563325495d8d3504ce31248e88d93141e09f491d80d100be0ac223fc83b0e864bda158c1af019205fc0c086c1239a474c65d84db090e11fc16082ed1bfe2de41588d57245a1dd441d86f8992b4c5c0fd81fd04ce31246948c95197b49546e74c95a62e07f40fd8d2904fa099c624923b03aa017c065872f0e62213441d87730e8634d40bf8181035607ec507827d04ce312491d81d5035a06bc97b8cbd192a19f466d531d84ce37ae6248d929a5306ac8e88a0f04fa099c624923b03aa037432c8e031a5233b46c38dc5035e0c2c657867d1bd648d46a44cfb81ba1afc32a91cf1bce4ce467d5317a3a24c4695d92f99c0a15548e6c6bf239947a635f8dc51b9645cc2aa8dc6a3c34abc2aa8d8ca3a347440fe91d103f248a28e8d1e123d1370e24f849899b7337c64a8cdb23a208a46e152f780be05028f0c26718924aec6c992bb24de09f41338c49247647840ea805f24aa032c397884d0ee60e1c97c82ad05824bda97cd2bb24de0e1c13e8267189248ec8f081d500be49540658733104a1ea450780d101b20894624925505060d5493283cca5ef283c964c0d1065d4ab6144832b06aa0f7c1e6528580be032c39988250f521cc441d87c70e5e21343b98469082611542e38285051208941aa82ad265e0f32937c27d1a2549561858d92a4a715d4914c44d240b1a14347854ea3fb0d5414151e1a57611341338c4904fa075402f84e509ba33146898d930c0e38146ff87071b9e07c40fd8cbb070e34d467b81af188946de24e8d889bb31c643f04a0f941e037432a8da89ad30c2c1c3800d001e063c24482b29a8b1134342868f03da07c42a74a0f81ba195450746fb853e11bc02f86fa9a2b00e414c8074941f099c62486071622283c13e923b03aa037406a805f0d7e373c6898d35261e07b40f88cf71c0a04448e780cb0e5e1cc4426883b0e9a1f1c0c785551bee45cc24e8ded0822106c22984691bbd33ee8b98df0941f037432a8607141e0f846e74a0f84ce037432a86070d8e1b34100840b141e3124588827d0d921b046e78d131b262ca417c823104ce312413e930f1a26075406c805f050637041aa8367079a33dc3d381112481283e06e86551b9e0c6c18f86c1141e037432a827d04ce31249874cc59bda13846fb4b918e5a032a594c3e1070e29aa588c457060e360a133c0dd0caa099a501c6bf09c61394929427b870e2e12133c26703f209ec3f8cd7b061a373a13dc7f104ce07b40fc827b04fa075406a805f0d8235ec6898d351b9e38148e7808501961cb442587151406364c15f82330516355a501c27d1a2602140ea805f239e032c397884d0ee61d3406e80d101aa1afc1c3822d055a0b048e98189031a003400085551bee45cc24c849d1bda127c20d92711bbe32ec2348707243237fa4c4d2551be11fc613381ed01d634d237fd1e104f109ee0fd826797221a44342813d04f649bc50191b7076a0df413383570fe233ec088830d076a04f413e81d500be1bfc0ff89891652089c8fe46ff83aa0d5c18687f119f6044402f81f10dfd26261da827d0d8207fc6dd8da507fa2c9c4c48b1084cf09ec9378a03236e04f43488685076a0df418792bb04ce381467d83b50d9a1b1c0f8840b1ad1099e02f830d06ae1fc407692bb19f6021413e81d501aa345466286c104ce4c3c16082ba99f709f4471c0dd25ed1fc61ab830d04fa) (q (ReplayFast.packedGroup 6 0x487632a8dce82ff05fc35f81d5243a161a9a7c077000a114a9a6c6bf1b924504690528982f61b040eb92891a424d2e1b783dca6931afc8a092111b914d1e35f9345812212728e4d1c901bd487690e817f268713e46e7533f88da017c99f534181961cc441d87c708da4cfe20b8452a62f00d420b84a301361c9441d87c7262d48760bf81d50d7e48742c3533d80d6037a99dccb3253a362a971cd93253a32ea90ed21d01de4c7c0bf521d82fe075435f921d25c54cde2398510a5c705fc0ea86bf266e4b8a99cc6bf03aa4cde26c8586a5c74b8c99b817e9b8707840428dc2a66f4cd40ea8655262a37b299ac4f509f237b2999c0d3065d207e40f885310c21b9a971c17f25c64cc69698df6a5c74b8c185808503c2017c065873110761f1c397884d0ee61d340bf8d69262e4c960ea86bf0b0e4c7e27584f91bfd4c5e02f9316a5c705fc97184f1263d4c76624805f082e4c7498fc1d50d7e161a98ec4eb1b164c5e23684529a2b023c396884b0e2a017c36082bf0466345469c53158d7e13d42c352e382fe47441da86bf0d221a143608d931bee023c37b8d7b262a331426d84870a9a37fc1be8cf722824b8c08883571a6a2c7c0c09276a62b364c04786f71af60ed43f881e1010a017c065873110761f1c9888ded0a9a370c67b531183aa1afc20b931108da44fc6ff531180be114a47ac72d10961c546c9808f0dee35ec14588f4a5970a4c660c35719814b1e9638de109b646fc6f252c789c213748df8deea51f0c1c1868d5ca3c3017c3608d6d1b0e367404782bf0526089413c51d18d7e075496642b1a37e0ac26e1c11118830d5c94b417f82fe38148f0817f23a2373c0f18085258e0c2c96591cf0616017c065873110761f1c396884b0fbe1c8435f91731bda36a494780910d7e31046ff82c509ce370c90f52cb83aa4aac8e7805f01961cc441d87c70e5a212c3ef86bf22e637b49478dfea557024435f92aaa58f038c0778c40a557139c08491b7a36e1272947c05f08da024435f857708a61444208849f093549be1ee836f0a9d47860bf91e11b9f181c6e7522d80be35ec6f68da91bbe0a4c01d846900f147868e8817f245a37ac8f0522d8122075436080e101da038c0778a0f057e008406f84e71b464a7465951e182fe0ed43f891d1239e078c042805f01961cb4425872123c1487e01a809ca3c3024404281d50d7e1b046c982bb057e0b0401782330936355c24f921f0072027465d51d182fe15546fb4df582ba36ca658c0d3066125be02f91c7052636cc1f58d9e82ff48640bf427d8e321dd20bfd1bf02fe19520c1c4db00be105c0c1418580be060e236845482ff06146f88df901ae13dc6f3841708da09f46e5817f1b1a060c947923e8f17471c64a86f283071b040ea83dd08da06146f8841709b6017c65883551be2136c077808500be1f1c3e4883b104a1cc43a280cb061235d41b7878b077105fe0ea86c107ba0d546fc80ef010a017c37b82bf1aea08941198d51051e00e403c871510961bc4008818302fe25ba13ec18509ee379c236841701ae136c077808500be078413e8d8d06163516065873110761f1c658c455192b171c328427d80be1b0437b82bf1aea08cc186827d1aa1210607680e31949099e13380ca830b19540c285550d0a1a3c27b84f323c2153a0c2d1bf0309061e360808f057e00846fa4185a432061c1858d450aaa078c0c2808500be0ee46f7811101de137c065872d0e5e1cc4425884d10761f7c3a687730f8e1da40c488410cb2171c9168de11c0635bc1ab822d04fd21066f784df01de035c06d80d309ee37842368cb1192a0ab20c3c55503c6021435f8187108202442798023093935168df8d4496530b145944df58d9a1b24360808f05760afc06f823323a13516034818510820c2c90c855503c6021402f8def01de137c065873110761f1c3b48d450cb2171c9168de11c0617646b78df5052e498a916c4df00be11b422c4d45810a15546f780ef03c6017c26f80cb0e6220ec3e3872f109a1dcc3a6872d10961f7c03480d701a613dc6f0846d19620ab464a818919f700342294cb180be0894007822d08aa4c546b74c9583561b2c36482c1192a02bc05a8055099932566f784df1962025c2bb8510908315540f18085030e472c9578c951081061e3608def1b12137c04786f7057e0ac411282331a8906160c28181030e48b467d8cf303aa1b049378dcb07ba0f641aa83df24ee34bc8a48dbaa36f008c06f4cfba43233ec2aa922d030e06040ea86c10772371c1ee83d906aa0f7c93b8d2b229236ca67dc5550d7e1b041c38cfb0042007401180db057e46da916c187030a48b49378dcb251f4b1c6dd496f9bf2021426d896f1b1a0c24955496f9bf2136c23e808502f61b3436586c92366369494e9211196a134c0e784a312dd49be04286c1070e363404786f723960afc6ba8df1044a08cc1868d51051e00e493791bf1bf149be02f80ef09b61bfc06585c70e5e196442684f70dea4b2c6f3522d80d233ec2aa91e1243313cc32a51e19b8e4b1c6d94cfb8aaa061404286c1070e33ec8f0808f0dee0afc1128233239637846a284e90ca9474607e8300a3971b0404782bf005e1afc279849c9a8b017c6f08def1ade352c27b80ef09be0c3414786590b8e1bfa67dc387030a21048df8c9499b7024406f4c9589ca) (ReplayFast.packedGroup 6 0x1b0447a88f3870e241c06f81091bfd045608a817d022e4c7c702411789f213b46fc411582fa02d4624817f00be23cc65e8dcf010a017c065872f109a1dcc3a680d302fa02d4035817f0d7e1b0447a838717164a140c786e51bbe002c08b811518a237fc89e82ad1bee18ec314913091e7021435f86c109e613b46f78dc9189a36dc6c5427b870e347a0bec0b500d605fc04281d50d7e1b04479827b03c2077c9449211020a32a467380df0a9a022c04889071b8a32ac6e3817d262d09ee13d83b511e648724a5c589129509ee479827b0caa07548eec6bf0b0e381213dc0b51892021402f91dd197a032c6e788f3016a3124035817f02f6075435f86c104f6041406f930f120d09ee2ba827aa3bb23cc32a4dd7894624e2479c0b511e647746eb86071b6313dc6d84dd791e6181c34788f3016a075436083dd06de1a142268dd389f2153a479cdd311e6078465484f51b8923ce4798dcf016a31244798cbd010a017c0658dd71ba723cc6e9924583c2373a6e9c8f31b9e02d462488f3197a021402f80cb0e6620943d4873110761f1c397884d0ee61d346e980d300d605fc9228387031e00340058185055a171c16092aca48b31246c684f10e6220ec3e38c49263a36226e9c46d11e602d4042805f01961cc441d87c7248a494c6e98daaa48b021402f80cb0e5e21343a6872d10961c54236817f26b223d26e9c06b06ce0a242e3845891e702d4624817f010a017c35f86c109f213cc27b8ca911e637146258d871bce37846dbc3870616347e5c580cb0c4e18a4372872f109a1d346e9818e995307840f18dca91e7021402f8ca9019623cc68f830b1b55347e05a8c4911e636021e2c589078932a647984f308da4d546d548f389e613e406980b51892021402f88f30562032c8a78d2106163462479c0b5189205fc042805f0562032c1e285891b960c2c6c643c58d7e1b045c28c2505520f146c142b1992a1cc441d87c70e5e21343a68183030a4d4c6e340b5816a0ac426c88f285630ac447980b4988b075436083d907d6484468f42b18562181c05a42b183aa02d436083d907d613b41588db68b97491406542b1816a484427c85cb09ee1b040ea83d907d60ac46d845cb83c6075c69742b1816a1b040ea83d907d6358c05a84f30d8207541ec83eb010a0ac41848c951b66105c0c186c103aa0f641f5817f010a1f1442687d70916128c6c0929d19510ac60ea86c107ba0d5402f80cb0e6220ec3e38769192a0614007827e816b02d490e82b1016a37242768dce816b075435f80b509b2161c95b9322816b02d41589324816b311432a8d7b03c2021402f82b1188a19543f880cb0b96113405a5343821232ba05ac1e1010a017c065872f109a1f5c3b9874d02fe1afc3608dff11ea47340848387045a35a42458907031a0ab424f809703560b0405a8cba8b971fc434686850bea37b4397884d0ee61d340f0817f010a1afc3608e0518a223d41c3822d1716063c1568b890dca045c08a863b0b9644c2622c2b1188a1fc49a1535b9bda13a46ff534383c2021402f80cb0e5e21343a6817f0d7e1b047028c511bfe23d42738df7070e2e2c99fc18f0c4e18a43728dd3822e04548984c4583c20ac4042805f09e613b427b8def1ae6379420b830d01961cc441d87c7192a116a158cc4505624d0c90e4d498f8a33ee42687d6988b311426c84dd09b619548e64c458562075435f8c450b0d32be04780de8933024424c47cd80be11b43e64c4583c20ac4042805f09ea13e427887f101961cc441d87c7188a35b499f8d6e988b31142369334988b02140f0805f01961cbc42687d70ee61d34396884b0e2a13e427a84f102fe31146f08dd31a92122a622c08503c2017c065873110761f1c397884d0e9a05fc622838719f6063a622c08503c2017c47a80ca85630ac46578989188a48724c4c6bf09be136c4c44c45995e0ac432a87f11bda02140f0805f019623d40f0808502fe1cbc426874d0a9631129acc387031e000403b535780be032c396884b0e2a01e400186fe995f0ac46578dc509ee373a657c2b100be05fc65784d9010a07843f880cb1baf1cbc42687730e9a078404291cd11ea35a4397884d0fae1d340f084d901a6035c0bf8085239a23d42458387093e1284251818d1bbe32ec0d58055016132be0f084d901ae021436084f309ee37846b6830d01961cb4397884b109a1c843a687730fae374c24580051ad2361c94e82bb195e0b0404e4dd3861a034c06b8085093e12842518dd3195e4a7402a8d871bae02ca6a4c1e1010a017c0028d6900f2361c1478b6f1a910ac6042805f09ba11b415886550fe24d646e581e326ad4d6615886550fe211b426e808500be07849abc0cb0e6220ec3e387cc84f705fc35f86c11c0a34d447a858904f51f362298411082e4d1c6fb42b18562372c6b281e31b9e13740bf808500be13cc6e384170f9a4d3e64a81828f9b1f143e3884d10761f5c398848b0196128c1848cab253a360a158c4dd010a017c0f082b10fe2032c398883b0f8e1cb4425871508da1374395c05f269d0ac627981e101ae11b426e808500be1b049aa80cb06160c341588d59082e4a7415d8453193e0b043e684a30e56487a9aac05f0e5e1cc4426883b0e9a1f1c229935383c205fc042800d082e063c1c382b0a6a3075434886850d820f641ee83eb2349))) (q (ReplayFast.packedGroup 6 0x2daa08ac0b501de038c07680e102fe075435f86c11b463724659933b070e022c48280df09f213dc05a80ef01d60f1c69640b5816a061c30340b5822e02d40bf86cd0d7e1b1c36086f7030e473c6d481150f020e1c7029141081634d43c5c3e116c11e0608b8187239e4ce46e54735858a29ba37dccc3164d1bde08b80b502fe061c8e78da904ce0452158c3e1164d099e36686bf0d8e373c6c98e05011e1bdc8a08d7b081634d414983e11439045608b91cf022a4ce46fc4187a56e045e0c38607030e04540ea86c107ba0ac41338303022e46fc1aa80851ae60dbc678811103be4a5a08bc2b104ce0c0c0ea81870d820f741aa8115010a017c14991c70eda1ff439a80cb03c6045c32a4267856204540c391bf03aa1b041ee835507b20f7c02f8d8b011e1bdc8f882bf1ae60b041128293060a45c20c3c2671b9e1bec13381150f86021402f82b1016a061c6248b1101961cbc42687730e9a05fc35f86c1070e241c0c7818d0016043c0d582ad05820b141618dff19aa32ec6ab80570f151bee0c38c491b26099e08a87c3010a017c15880b5030e312458880cb0e5e21343b9874d04ce1e046e484ed0cb2380c2e385db1b8a1bec6e64781822a05fc04286bf0d820e1c483818f031a002c08781ab055a0b0416282c3237e33446598d4f0caa015c06980ae84cf31246c584ed0cb2380c2e385db1b0e1bec6c84187822a1f0c158808500be099c3f880cb0e5a1cbc425884d0e2a1d340c38dcf1af604543e1808502fe0e1c0c7800100be0a4c03a42bd811e032c396884b0f021b042e586ff06aa089466182bd05820c9a3c5c0fd015d061e1338dcf022a099c3e1808500be1fc406582b1030e34546ac4187816a04541338dff03aa1e2c0c38d928f17045413387c30fe20ac436080d71b260afc3c582ba84cf045413387c383c2075c9a68ca884cf1f0c13380b508ae0ac40bf808500be1afc36080cb0e5e21343a687730fae35941c38907031e063400581ab055a0b0416282c3193e49e469c47d78e6220ec3b484ed00be0a4c9704267856204540bf86bf0d8235cc1338dc88f8746fc3e147cd893e145a3e1c2b1022a1b046b98d8b1b920c3404782bf057607843c5c22505821e2a158c0b51b5202d408a91bf1b45045608a84dd09b626248e891cc84f70e1c1ab8b1684cf0a4c133417d8d7e495a08ac17d0c0e05f43e18c49197a021402f817f022a09ec6e781e101961cbc42687d70ee61d34396884b0e2a05ec15847c382fa373c0be87f1022a37b46bd854b1b8633da3c5c08500be032c398883b0ed205fc14991d904ee0d5466142b1a39a364c9878d6905621414245427b816a36a40bec11503aa1b0413d83dd02fa19541b18db082fb02d40be865503aa1b041ee8355010a017c27c84f71ada379c149830503c646cc06592a91b0d09ee08a80b502fe021402f86bf0d821e2c3e18c490caa2c4427c84f309ee32a46258de11bce371413d8d868f8704543c58655016a021402f84f909ee32a46b68dc5061a0a4c065873110761da464a8d6d00be498c8f0478b816a05f69728d9c822b05f4303817d248a05f408a8c49016a1e2a08ac17d022a021402f87f10f86491406547c38e6220ec3e387cc82fb195408ac17d248a02d408a8c4902fa181c3c5cda9197a11b4042805f01961cb4397884b109a1c543a687731b260ac41c38dce856305fc042805f031e0004005807906360ab20bec11503aa1b0427c817d19524d2c91f417d89f2045422681d50d0a1b04347926f09e602d4042805f056213cc08a8c4908da05f208ac115248a02d408a87c30f160a8c2368da91af6021402f80cb0e5e21343a6872d10961c540bf817b052601e40008dcf261e063a3e1d1c50fe11e2e36486cd016a035c36084fd022a364c15d82bf04660c04017844d010a017c065872d0e62212c41d87150f8e1e2c27d93111bed1e2e22686bf093612fc916411588da02d40ea805f0d8213e408a80c503c632a46ba8da507b20f7414983df06aa1f0c3c58d8c8f87035c36082bf057608941609170822b02d43e182a3022a23ce96783091ab904563e181d50d8204541ee835507b213cc042805f01961cc441d876911e625bc6b748f3810a017c9a047c38d82045427980d708da02d4042805f11e60afc1198c5119f60c146b78d3900720a6403c871510961f0c9a74cfb816a017c6ae8d9f1a7e105c01c828f00f2339e38a884b0f86114a628c0d70d8211b40ea83d907be23cc15d82c109e6017c065873110761f1c3b48c510ca247642e38293030635ba628c1d50d820f741aa80d71aba34fc147925a91e735fc6ac8305052632549ab4267870e284a08ac4f301ae11b405a808500be1b0462888f3057e08cc08a8d651b32350c18282930072099a08ac46d016a021402f928f0229314627980b5010a017c158c4570562032a479c4f302fb02d4042805f1afe360c1838115a6aa032a05ac0b509b219548e793391c0902d605a81d502fa04540f0928924224d246544115822a05f405a8c4900d605fc0ea88f50caa373c6c986bf0d8223ca47ad35b09da13dc6f24115816a0754360811507ba0dbc47a865524a6477247ac115016a075436083dd06de23d43034c4d819633ec39748f5889a1a143478dd2822b045432a8dcf010a017c05a8c4902fa045432a8cbd019601ac0bf81d50d7e) (q (ReplayFast.packedGroup 6 0x181c95b81870d7e1b0404681d50352042c015920d0356476c05a805f07b20f7494182bf07be0d540a0808701961cb4398884b10761d6c3a1820f027e33620c3c115016a0ed40398d0119fa061c26c921c830f0a4c0398d0b011202d40ea805f0d82032c8d9873119fe20ec3b4927f07b904569a880b580e6075435f86c1022a341404681a9005a02d46e3849d09e6373a05ac073022a4bec68286bf0d8202340ea81a90216007c01580b5108202240c38d651892115c6e78267034a079c9698dca834b017c0d280ca84cf13642708e031b89069602f8c50830f0224039811525f6341435f86c1011a07540d48119199a48340d580b510824b5c6cc92870e2e2134391818703ce07646e58d21269a48bc65584a30135061e05a81151b3201cc97d8d050d7e1b0404681d5035204646668841250e1c54425873f02164bda08ac11502fb486435f91730122075434286c10d1e061c0be86f6830f01cc8ed8d1282fb06a4016849d09e2153a08ac1150dee476c622811502fa312437b86bf0d8202340ea81a9021602d442091db24aa061c02f82671bc233bc6c48087034a032c8e785431be1099e08a817d18921bdc35f86c1011a07540d4810b016a21048ed925500be022448280cb198a138c2a18e04834b11fc398417d822a1bdc8ed8c45016a04540c387f10dee21048ed81a5162205f20d2c1150fe202d40c386f700e6069438182a30f0236a4271848709b6099c6ff478181121afc360808d03aa06a4085884123b6017c4c4470392de1c0a0c3c115016a061c62486f723b6210462292550dee1afc360808d03aa06a408591db089a331402f87810112032c482c73110761d0c97b8cf68f03017c6c48cef010e48220c3c11500e61bdc0c38117120a310498f4187816a04543f886f70d7e1b0404681d50352042c01591db1082061c2c381150f01061e36082bf030d2dae2a99130962335bc9658cee920b01cc0ea86bf0b0e045a420c1d501d603b492c8840822b045432a445788ae2c446bf4115816a13e408a91db0d0a1a3c3ebc4f70a9d045603984f9022e13b43eb84f709b2017c6808d0b1a1a34241838089268102d608a8dcf022a02d40ea89050ded25be2a18dec8e0701cc08b86bf0d8202340ea81a90216476c02f8d931c0a25bc04391cf0e8a209439987030195241636686cb0d7e1b0448240b5816a036c08a86f723b61afc36080d703aa06a4015810b241a06ac348868505060d541bb80d322a20cc41ef8cf724ee34d20a0ccdf24ee346205ac0b5263e23d4342844d016a01cc0ea868f16d64aac0a04b6b80e6045c08a87f101ae075435f86c10dee476c0d4802b02160afc0c3870381d6038c38140b589b2036c06b811500e6075402f86bf0d8203bc05a9335022e2dac62492550dee476c0d4802b021604641428c4b08fa45cc9578ced010e032c628c2830e620d549204c4b98924954039811701de13f426c805f09f6177c6c9808701961cb4425871501de017c66a8e09006e11dc03b4b6b80e602d499a8117022a1fc407784d901ae075402f86bf0d821bdc8ed81a90056042c15f818708fa45cc9578d6d19da021c1ab9242830f136402f8b6b09b2035c02f81871ab2337c04483570196491c95240b581b6035c08a81d50d7e1b0437b91db035200ac08c82bf24aa310414285c7189613c4622846d01de136406b805f016a061c6678087006e475a625c1150f031e0437b4c418d82035c35f81d5035200ac15f810b23b63104622c1e519ed310692a80ef09b2017c6c98b6b810e2626065873110761d0c4b7cd7b00be33dc3e1c357027d1e068ed92288e0734d49178cba8def01cc689411580e6075436686cb0d7e1b048df87d7022a34146e4808d241a06a400f81190e0601cc68292d700be136427984f71b8e371420b86f6822b045432a417f8d961afc364808d0116024464b84d31bae342a08ad1bf00e61a1434784f909ee05fc08a8141828234320bfc07309f2045c27b84d901b6035c8df87d703aa017c35f86c102fe3424043830b23b606a40658ced02161cc441d8743027e1f0c1ab8d6c822b01cc27c84f709e61a1434781151a1605068ed854e822b1e04624807309f2045c26c80db01ae46fc3eb81d500be1afc360811523b606a4015810b050a171c0c180b50f920c2c4128cdf0e8a050208ac781189201cc27c811709b246fc3eb8cff061604523c0c07309f2045c27984d901ae46fc3eb81d50d7e1b044b78d6f030e342c18680870f0125be03984f9022e136406b81d50d7e1b044b781a900560afc4c4830b164f0c346ac4989882e022423691bf0fae017c90b496f80e613e408b84d9237e1f5c67e830d02292416046920d0352007c08c87038e06037a3ebc07303aa03ac07180ef1a5a32cc9178d0c8f8701cc0ea805f0d7e1b0468491db035233b4015810b23fa04fa3c0d1db035233bc0858c408e0703ec08281d28def11b46738076878f486c38a417f80e6075435f86c11a1205fc6c3418780e6075435f86c11a1636240bfd25d0351045e0f281e919e6476c6874115992a02d602f80890e06060a039c1d5016a038407580ed01de01cc08a88411a36368c045860709da45248e4411580e602d40758c4480e704546e786bf0d8205fc03980b501da04546d480b501c64b8c08ad1bf022901ce1c38a13016a05fc35f86c100e6) (ReplayFast.packedGroup 6 0x1a143608ca11b1a362c2aa84a316ea0f0c0b8837516710ee604a8115251e1b3435f86c708161b94966818d81ee018c0f080850e060e1c116876d0e5e21343a68773055a0b0491e873f035606340c4811107711db63a28da31a5a37e407893268e8b136c06580f501e6346a39fc0f723da48f2381c6bf1afe34646c68d8b0def0f842aa858917691b9636386cd012a102c36586bf0d92134c0e792cd0d9a1b2417e86bf0d821bdc1c386e50aaa26945ba8b8516c229bc04b820b19311bde6bf8ca11a3236346c584a307c216245d24115a51e0784042807318d632146368c7100c603d426d8387045a032c397884d0e9a1dcc15682c1058a0b0c62a8c670116014c08a81c501f23164057810f0356062208ac3870d7e4b3435e4095812a045447141ff82e633e208ac1150dee373a0d2c1711b55045637b8df70dee025406a86c1034a025408a81f10e061bdc06880d9056647cc0ff448980c64c820ffc6910d0a0df436686cb039e364c1c386c11af634d465d8cf706ae06bc4c641158d221a14381837d0dee0454226809501aa1b040ff8489034b0afc0d282b28913364c1c384890d7e1b0497c8b168e0702540f686f701a21b3436382b302c2102419844fb8aaa13ea37bd2bb01291b963608cb51a5e37e40d784a313411af603986bf0d82279c6438c8518c616245c2449d8d7e1b0458f8b17090a2c4a08ac09501ba19546e7809501ba19546fb809501ba195434280d101b21a4408a837d0d7a07c4342868d0bea01cc36686cb0d7e1b046478d7b19ee37b424e83571c12172458e8b4d261e060494e81cf13311af690281158d0a025406e86550d9a1a4436381ed03f60acc0b083750812050437d4095822a0254159450d8042006404041d5821213a406f4095812a023c36082bf034b008400c915482ff04240aac4eb01bd045603986850d1e195427c84f7022a055463041158caa13dc27c80730d0a1a3c08a8c7702ab058c2a74115810a04548df8095011e1b0415d82c1253a2dbc93392c702fe058c0aa417f80e632040398c6b190a319c62a830d007e128c0748117a34e027204ac095022a49146894115822a34149698116822b4b4c6544095a47604540bf8d13034a373c6fb86910d0a0df40c382b30202075404a4489828a1bec1fe8dc0828b15541dc83571ae902561c386bf0d82237c4708b17163e121c67b8489022235ec1168dc3028a1d143a1882510761bf43bb874f00220ab40c48033012a0b040d580af197507566bd835719ed06966c9817f8d221a1408a837d00e61b2c36491bf03aa0d946828d0b18c233f466b8d0d00ce04041ab815509ee037c04581a502fd0e16372838516d5075608a81d502aa01b422684f7262a46fc348868506fa1b2c35f86c904f6040406f808b09a614346e391e91b92375c655450d8d7e1b041c388e1120e243448083b9090a0d5c6b7427b8d221a141be80730d7e1b046358c5f18ee279c13d41d5a37e1a44342837d00e61b2c35f86c918da360c6c48d5919be019c080835702aa13dc06f808b11ee23b40d2c4d3090a23a20aac6850d1e4b5208ac1150566056c0d281151a26055428682b31b9e344c1c3854d089a1afc3608d3525f247b40ea89a5035e32ea27dc4fb1c0914361598dcf1bee01a435f85870d0a1a342fa81011bda38142aa849d0a1913ee35e8dfe82ab04540aa815b0565055608a923b00d2069415984fb0a9a13ac0c38dcf1bfe0e1c93384d901a635ec69a822d01e6032c397884d0e9a1dcc15682c123a60624087815519a913ee27d844d1bee38142aa88f51b9e1af635f86c1070e2e142c48d3489f7034c34686850bea13ec27e849d1bee3814342868d0bea155447a8dcf0a1b1afc3608387171235ec2e48e08893b46f430e42b380e6323a08ac655022a01cc159815b18c10ace27c811500e637d4159815b190d0ace27b926709b204540d2818724760acc426872f0f8a1fe4065815b0aaa13dc93384d9237e01cc6428c7f082e12742c042b382b61dcc3a6855500e631ac63b8c3f045a0e1c99f82b2822b045432a449d8a1a114a241cdc901e6348223fc07318c603cc64241a5834a364a0eac049020201a404041a580e631b40ad91bf1b1601cc636810119fe362403486bf1a32045496980df1b1a15544a54187830e0c2c1848d64830f2c9c6c14115822a32c20becdb3028315546dd41158d8e1b340b284088183155405ac5890b0101ce05a818702fa01cc05a8607016a07548ed86c107b20f7494183df06aa4b4c35f86c1011a07540d4810b241a06ac8ed8141018249dc0f38d2e818333640ee8cf280e704540a080b9018a02d403981d500be1b0467e8d010526030404791f1057e0b041ec83dd044a47d2060c29300e6342c0a080b503aa1b0437b8cff07ba0d54060876d0caa19443fe84ed09ee171c3e58d0d030634220a0c0b5028248643034141816a05040c3c1d50d820f741b7836307b21b343638187241a069410f840e834b1b040c381d5016a0f7403792112585061e37b86550d0a1a3c27c87d6828302d434886850282061c8ed88410d7a4b6c1f58378830f03b407580b500e6120c67c4141816a075435f86910d0a1b040c383d907ba0f7c1aa81a5011a476c90681a925060de40d5802b02160fac15f88f30281069636080b503aa0f640398cfd060a4bb46804187816a))))) (q (q (q (ReplayFast.packedGroup 6 0xac41568deb070e0ee40e2454d846209920e2c103038913ee1188262855b025405a86c70d9a102c08a8c490562364c1c383b9055a01ac04086bf22d90ab638184fb070e369469783e105590ee636586bf0d921b0402580490eca013c95e84d5134a26a424289a08563025405a86c70d9a102c08a8c490caa034c27c82b1077107160358080822b31240e292d3056502d604a811525a602d21e2c07318da11fc6428c7f19160c2c26d8065082e11ac93540b5812a312491d8ca9016a371c6e585551b9e372c2718d21189246fc0c68dc9090637141e2858900ca0d960658733104a1fec2c040b5812a02d408ac2b302020cc40808c490d9a1b1c3648409022a0d9417f832e86cb0404158c06b23e502d604a8c49237e02d408083310d9a1b1c0bb8408831b13dc701411580d60dfc8e040b580e631b41c386bc812b025405a8d0300e605c46304095816a342c04a8d05251e340436686c7081633e408a8d131a0a33f41b286910d0a063427084871a121534158418d81e2076c031808901961cc441d87c7031a46fc686418d89f2197c3278d110b8e176492f8d08822b025405a8d0519fa4a3c6808cf901e2342c04481db00c6343c50180cb0e5a212c3ad83e1022a46fc68941159a1e33e40788d0d0b12084a05ac11523f202d20a0c07302e231da05ac115012a371c6e78d6525a646fc69081d7010a36640788063060a372c27180cb0e6620943fd8555016a372208ac115031a050224ec3bb093906360c68dc08def13d42fa42bb859a039c8ec418d80e6479a0a0c1151bee050406a86c70d9a025420581150d8206340fd86f7057605841728d3505821a44342837d0df64a3c0f080851b520f8407892f1090e35ec6ab8063051a476237bc6910d0a0df436386cd08164a3c6d48d350df6078404283e101e24bc42438cf700c2032c39988250f5207846bd8d9306ae36120c6c6c70d9a02542058073031a1fc463842ad8d7e1b045b085551c09050608a8df7012a04540a08da9031a058469a928f1af60f840f080850d7e0ab42c342bd82221f0a156c063011e1b0498f82bb05820b948ea828d1aad063604a8115031a0514159418d8d8e1b3420586cb039e34d41f086bf1c0a32ec2aa81af1361058604786cd0d921b0491182ba828304541598141028b03dc9034141812a045436386cd081636a436486c105fa364c3c581410d7e44fc04a81151b52364c1168063251e07840428145109a1cbc3a28dfe828b0e1c0428773055a0b1465d4141812a045436386cd08161e040e2874d07720714947818d09f635d208ac073028a4aec08a88df1901045636486cd012a045404786c105760afc1198301028a03e4010928f03c2021495b80df09da13e427b92670fae05840b881410eed0586360808f057e08cc0398c6b13ce48e49508c950579051608a86c1011e0afc11982bb0582025494781e1010a05146b78d9f1a9634ac031828d07c203c495c4145812a045495d86c90d9a023c36082bb057e08cc180822500420b0494781e1010a01cc95b814509f2037c07b88f318e1051636386cd08164a3c0f080850d7e23a447980f701be13b427b9267028a35cc68b86f71ae9051604281e1251e1db4398883b0ed21b1c366840b0d221a140b0837d0df615540a28d51051a09da0b0c08503c24a3c3b6873110761da464a8279051a05846a048f380e631ac631928d2542018c1f091d891d301cc35f86c118e2346c6d280f70aaa037c2768da30b122ed41dd8b84822b4aec08a478b9a2e2ca464f474d8f1635d42aa874c8f031b1c3668095081635643c58702822b0254039811519021e0446fc1711b65210607a84df01951e066c483871b3e1b3435f86c7081634ac1f092cd04f71afc3608b611be215dc5b14115812a045442088df04f61e0435f91410aaa05c46dd48e38d9a1b1c0b8840684f71afc8a0809500e609ec4f3815d0eed1cd603986bf0d82279c39a8c548faf01cc63887d71b49237e35f91411b1a15543bb80732515210608a84ed012a1b3435f86c70d82102c4208d591aba345c1c383e116c215542c38d749083045427686bf0b0e1e2a2a6c54d06f91fe639980ca8f17018c36386cd012a102c94781e1010a1b040e283b90f160e1c3f8874d0aaa34bc1f080f116ce121c0658733104a1ea46c2814502c236ea3a6c6c70d9a102c34886850e991fc634886851b4a15543a6c7770e9a1bea3c5c0930d8e1b3420584fd0d221a146bf8d19141e0ac43bb874d82c20df21dcc6cd0d961b2436082fd039e0ee41c3874d0f1615546978b2919691e2e35f86c116c229bc1f082c519311d3635f86c11a3632946d281af0aaa26921dcc6bf1afe328468c8d8d035e0f842aa89b0838b01cc35f86c118da31c463189e7070e1e2a08ac095022a07141dc81711ac50ee60e28d59070e02546ae86cd0d7e1b1c360840b1a2e0f845b08555259a35d20e2c095022a1afc1dc92cd03891cfe26d92948dcb121453641c580c64a3c0f086e50e7e0e1c11687d71bf2136c07f80851b4a03d4065872f109a1d343b982ad058248f40e281ab19a6043c0c4473f8fae3632372c6cd0d961afc36486c105fa134c37283870fe21cfc6d18df9058a155453747f1996a1f5e2aa878182e21dde36686910d0a1b1c1ba84070df51cfe35f86c1094629b45ba82c50aaa3692372c6bf0d22) (ReplayFast.packedGroup 6 0x1e8e3dd87a28f271eec3c9477f8f761dfa3acc7bb0eb11f6e40388048faf201c3fb47d3900e1faa3e8c8070fb91f1e40387d28eaf201c3ab47c3905e208a3dfc82f10351eb641787da8f5720bc3e847a9905e203a382c85f0e091e2e42f881c8f07217c40a47818f5a1ffa3b0c8250ec11bd642686f48efb21343df4763909a1d8a362c85b0d891dde42c86c48ee72144362476d90ae1b123b4c8550d8919e641c86788e0b20cc33c40118e0a0042380c70100211bf637e80108df31be400846f58dea0042378c6f100210f16075805f07891d961c381e106160f321c2c1d707091d3635092dc8e97041c8ac44958122125205bc08b016d02ce04580b28b7f1a8c2df428380d60a0a24bc091092d126e048849a850f01ac143428580d60a12144c06b05110afe04782be856f023c15b42b9811e0ae21d0c6c10741159e35f85668ad31afc2b4456b8d7e15aa2b2c6bf0ac9118e03684628163022c05840af811602ba2dec6a30b79171635185c48b831a8c2e045c38d46170a1d3c6c1074d0e8e36083a2873f1b041cf41a3811a068a0d0c08d0341069e04681a68adb1afc2b640b588fa02d20a0c08f02811d16039929a8e8701348ab473f8206493a39ac06b22311cce0398c868e6301cc642472f80e63202396c07318fd1c8e0398c7a8e0701cc63846fb80e631b2372c07318d51af60398c628cb301cc62f464f80e6316224ec07318a9120e0398c60881b01cc63b440780e6322a202c6490dc50f164ff807487730b0412f4385810a043c0d68188857b1bbc37142b18f1e0ab6417877c839703b494341c983961b840e442678c9a0be20ffc7830ee506a60f081a9197e083a0d4c1e100c60af20d2c5bb0889059e42085890e5a212c3ad831f0425032e3fe87aa8183103436a8404816b02d404086c107ba037432a91c4816b1a4434291a501021b041f58c4f07b10256425874a810303046d98081018236aa040c095016a02040b980ca810303040c38095034a019c0b380d10101059e04a81a500ce023436686cb0d7e1b0490681a90232074c07b8080818302d404a8073018205c46408c77019702240f5920d037606ac91791db00e61afc6388c5f2546315462c830700c2079401e816701321c8c426872f0e7e032c64284e32282321a0b3c07305820b148ef8c6c818301cc0ff807302ce02d40608c4908ae1b1c366840b012a05dc04491db00e631c49468c5f18c601840f283e104ce316408682ad03ee321c2719208855b01cc8ed8c5f00c23384906426780e631b46388c3f0d9a1afc36486c12582046462a82fd23560b149798a7703ee29ac3138629070a321a060c073018207fe0bb8c76818301cc060816782ee3202060c09523b61a44342837d0d8e1b3405a840b02ee1bec0bd8167090e022494791db0182023403986bf0d8231ac638928d18be318c1ab81e507c2032c3968731109620ec3ad874302fa316408c8ad7034d05f6086813e816b02d4035809523b6023435f86910d0a1b040be81eb035200ac141915106ed05f605a809502fa36ac0398c7700d604040ff82830056373c95d91aa82fb02d4624806b012a476c36686910d0a1b1c364817d08120ddc96c91c1263105f60bb80b5012a01cc640817d191d07fe1bf8330838b02340fb817e82fb01cc63181db01123124035808d0d7e1b040c691bf022a0f142e38659050a037401581a882831b0415f40b5812a02d48ed86910d0a0df4039817d0d7e1b0404681eb0352005c00f8105245e05ec0b391db028202040c3c07318e905061fe81710df601cc36586c918d6320462f8357090a050464791bf09a502d604a80b51b8e01cc63b808d0d9a1b2c35f86c1030e4a7415f802b034e074c0b58daa830f0224690817b25f607648ed80c1030e373c8df8dc90906136c065873110761d0c6d581d900e631dc0b59328816b025405a8067020202040d2c04b011a1b3436586bf0d824c0a0a0c49d16450306030806319b902d68ed808d00e631ac6408c6318be0c340ed8357191e022403180730d8246fc642847f09b6032c398883b0ed2325413f8225045a0afc6364095816a342c04a8c491a260634684841709c2341467f830b00e6318491d91bf022a3434688846b03fe01940ed80f31a8902d60608dab0182050405a417d834a31da060c0b5018207140b8815b1b821a4434283770df64b4c0be41c5816a03040e288e2818303041c381c5016a025462480730d9a1afc36486c118e20acc13382b114262d8418c8a6f18ea0be411882ac856301cc96989e684cf025436686c7080e0ab400c8c4904ce03e4045807318e201ac36686bf0d921b04156823118ce0be416180af14de08648b089e6855b063403586850d1e0a0c1b392d484cf01cc6388c810d9a1b2c35f86c90d820bf462a8735058a45045398a6f09a61b920e2c09500d602d462481c50d9a099c36482ad05fe01240828080855b041419741c5820a0714198426782e2099a13dc1ed01bd099e03586910d0a47040ad8376838b01cc1fe8c74822b176c32840c1812a02d40398c4918da05c46c040b5812a312491d80b5022a371c6e791bf04ce34840eb8d9901e2312422b818d1b8a01940658733104a1fec6e4865509f203046e541158d8e1b3405a840b012a312408a8d9f1a5636241f08387266209ea08ac095016a1b1c366840b022a)) (q (ReplayFast.packedGroup 6 0x8e41424a3ba3ee04fa518ca3b146210cc5134dd78d42463c3b982d306a5374e31d91b09b9b18ec153884f25220e22363c6cf0d8e372e11f82410d313726043830325f9371e11882848de3018c11386f0820b04141fe832a9b8b15bc6544dc38112138c3ea4dc1861a07a49364dbb81ce03c47084db783ea0e6c0d04db38d5a1ba26d8c1ef01bd36ae0828da983e2037a6d2c2dd04660ada690c63d1a41368e29085589b3f165c2da493b995e037c046916e9247367c49184351275367e21b843112553676989911c9b330c7c89d4d938cc636463868844988331042294d8d820e03e476f4c6189ba11b463084589b1700d4251809a9b1315542454b4f858a2d3a6c3c22d169f02645a782ae9b0b077c08881889b071f6c3bb4d8181de136c6b94d7f821a04447644d7b8dea1c5a6bac7b107c935ce030920884fb09f41574d6f858a35b611682ae9ad316ec1324d6580b600c26aec22905920aba6acc5a50d6a1a626abc329075e193405282fc83ff0c0c19381ff055d02de2e186490c9602da286c0d30a1a0a1268cc4ef1a3135460ec924b0285353e1cd82b69a9718b46a2c3b505460e7a6a1c7d710ce1fd43e1862b1a8319b43734d3f87b20e645884d39a3021eca69ac3cf067e0e7a697c3c3223a44843754d2d8ae602b40e949fd93fa28043068b0a93fb185430489fc9a57142c8be4d218b2a16ca68fc7db10cd346e34f876c9a3310842314d178eb206da68ac5b10fba2082688cd050a75112e350876c8883110400d844a9a1f1db438686669a1b015425f841b0885342619a8793069934163e987769a0715dc2c64d018d361dca67ec7e5101616c433985348c5f18d4317438d87760e3267dc63f0ed133e60cc81d099ef18ec427878b0c5d33ce0a78cf18d6e153a677c6b706ed33b63b687c30c61339e34985bf0b7a016c20e844299c31e848c092f499bf1adc0a7837699bb15d42b34cd98c121ae266bc3b5074133462b88cd099ab1d5c3bb4cd39002162a668c1990acd333e2d18030999b15dc2ad4cc58fa6211c8c34cc38a4232fe3f98cbd8fce14da65dc6a7230d32d641f9186880b15bc35184049007200440187e525fe14dc33791869967168c2d08030996314dc29a81270852074c26b820109fa1642655c199195314a42b34ca587561b8a650c21b07c9327e18f82d6993304bc0db4c978f861db2647c84f066e4a441c74c8b8f5a1fd2643c337071d32169899186990331ec3f94c7f8f4231ee97f91868abb14842ae4c778ae645fc1d880df0116073a63ac6df0dc21332638c56f0ad51d76107875d013131b602a80b098d74a043e24c67882e11bc631c45518c30f1c03c415583e2041c0aa480580c220148b5813e98bf00f403080e518aa05f462cd2370e4131560d9809898a30c1c1f083cc989f1a8c1324c4b807603b414f847500f1311618383e125fa032c1e64c41878e01da024c049016130fe2c185290ac92e960f9811d03412e4632684d49713034c32a4b8581321d741084b6f82022dae027915296cf07941ab813e96c703a402084ad0139179e084832e8bc317842f3869896c30fac5914b4d883e110a59cc40307f61b8a594c4e908c52c9e2908556964704241984b1fa2c60d421fbc3f70dc52c7601a8473095a01dc58bc79f01352c461ec83db075a2c4213dc06904f52c4e1f88c4296230cfc8b74ad787a2037a537c1fd22c129b6209845294d7016c221475da5021d72507c4f90cad280e19b838893ff20ec03a49e7895a026a4ccc03500e9262639c875b0266083c1a6918f0f620f8a4b7d29923f609fa4a5d1690df924162748514920303e428d42f585ea0bcc37148f591be083a479c5c70c3d23a6948884e907720ec38a48e38832110a46fccbf2531217e3ea920e90b745dc12f4859835604ea42bd2992442062a42ac02104bd214e27b914690a3104c22a484d83be044494c42fb89ee037a17bc2fb0dbe0bda425c63d0ee5210e8b49298908304440eb87250e421c9c92480950ec204fc0c4820f06aa0e0c1ef83d4907748dc3ff48398832111a41bc72524924a62419c6c50f720f9220fc41f083a1a62417c05305ea132c0594825a35a1b9a411c777103b1f6c2c5481b820e145240cc7d10eed205629084310a690dee35b837c86e70dcc345837a82cf03d40b342bb81060aea08bc083022d1bfe03186fe8b97018c2e5480f81ca49c22e9c06d0ba51bce03286f2901b076491a45dd884217723b7c0870edd201e0779336900b138c92f417d83b205f20eac06d03a91ffe0ec92f6830b13740c247fd8106487a3fdc05704bd01e602f807880eb017c03a407b80be01ea03bc05f00ed01f602f807c8b6b1a742da4189810a062213bc06304ed0276041809c831702140c5418f810a063a22ac06508a90266041809888a70194229445b80ca116a22cc06508b109fe031827e84f3018c13c414380c2050a09fc061027d122e044848a8137020c04d47f78a0e445a1a8c6a106a10d3e350834e86a71a841a9453b8d3e14ea29cc69f0a7114de34f8536869b1a841a645358d3e14d22d8c69d0b6116ce34e85b28fe3210c41b47eb908620623e7c8430f9d1e6642187988fbb210c406477390a61dca3ecc8530fb11dee429877a8ea7214c3a946f990761be239ec83b0e791f564258b908de3212c37847bb90961f523dcc7bb0f71) (q (ReplayFast.packedGroup 6 0x23c17b82ff061e18cc30a86629193054c470810511660fb4795479d866a0d3a1f6c79d048a0fb409388c9066a0d443c9884922390fb61d7808b011e02340e481d107fa1b7417e410582a604141f688e0918f049c0e848938c7624321f6c8970d5623241278335119a0d32082c153027a24dc1f6810510e605d47f04105804e0b0400a825f1126009c14182c1011e02347f7904d020a231c82c4105811a023c7f7802705060fac0828faa9127009c14182c1019a023c12788d3120e224c7418299065e41e2449c08b011e0a3c4498e471c2a0fac0828e971cc60d5c0d78878920f05c40b58f0110ed234e16080cd0116023c0468f9b1ded231e1498e7902e23c323cbc69b0786448a1f6c2c1019a0cbc1f644019a2e1b121fcc08b011a1e5c6f343ed87f21b8436980d51e060b040458015004e0fb446383870802097c46948c785820054013890687f304f40a98f491f7224dc1fc4893851e0a3474a440185920b0c79143f987f210041f683fd004e0a0c78888c71f3a224a463c69b112a40a4463824f113f458c3a6489385820054013825f0116023c77988930d461b8c324889f012e3c5477583571e3d3ee60a989371f3a0b0443e8fb91fc33cac7804fb990f23d744394f0d811e4164786831b10e53eae7798f0d10f13e7615388a91f3a093c46b4f9d91ee1aac8c388d71df320fc8c7874c920f3be412f89069f370b341978ff69df3022c04682c905863be2788c2c1002a009c12f82830116023c43c887310ee093c4838ef3070e234e78882c520c523363c988491bc9224e449824f04ae2292449c89304a2234a44fc89f049e23327aec6ab1e8f1a6c7a34f51a5fe37927a7c5970b653c0e1ee840a9e03023c7808f03035e06c47ae4f039e02022c0478ed1035a3c0a786c08b011e3c340d7900e9e93035404883dd01013d1e9898de58c2a1ae249cc63b127d24de1d880d701aa0074045808d043e07240e78c77024e15c46fa92f50f221e4c3e98de5126e23b449c4de58d3637926fac69b119a233c46886471be93bd6242862a9de741747d5835720993b9e30685b29bcb191c3624903890a155a476c5210a6d223e29b852111d91fee7a38ec7035e3d220a9c13d122223f40a987fb111e06044a7894911ba0cf4048808d025e0d3c3c4911f0a5215b41e18f4e8ff723f40138ef30506240c1d8833d0116023c04686dd0ae6252434f87fb118a0bf41fe81c91bca049c8c488dc8ff715c44a7857312820244045808f004e023416087fb03920fb44b482a7090a3b9c8584ef38f3a231445689030ae615c44a0894f0122023c46e8969049e0a9c242905e9dcf3ee41ab907e9bc314dc1a787ed8f261fb2483c08b011e02347798fef058a3fc2481c3b10116023410f81ce8f3b0ec4045808f011a0bdc17f83fd0dba073a0a9c90302a622b43ce88dc9207054c47e8027011a241c14188ad1206093c46e49078582055e00a802704bd054e47e833d004e23141d78153050622b446e86a1120e09141a6879302ad241e045808f011a0bfc325896104aa240e7f683571f391e5e77a83571e8e3e6c0d98ee682a70ebc045808f115a2374959824504aa0bfc3258960827b0354483813d12060f740a9415792d218d4362415382ae223c045808d0f2e3fec0a98de082af055c4474f4f8aea464a0abc15d02ae379a77ac08b011a3f847a781b31de9240e09e8f5112053d7e3b6870d0cc13d6e62782fe905b20b43b64f51878623f2782c76d0f5216c2780c08b011e023477b8fe303663d421adc7c30c5904f64818907027a0d6c06b86551e0a02347808f5b02ae400a780c08d01163c040d98feb02ba400a782c903120e04f41ad8091011a060478285290a8e15b2782c3c311d93bee17e80cd0661319e2708c669bd7167c34c4799802a009c132435b878621e2111cc970c5904f64838903027a088c43c86ab067a21cc30a835b0e221ae2111c2231df603541ee87989bcb18d431f893e91cb22bc31d88d690fb18d432088c08f331e6437086d323fd1e666f3815d0f2f022c0468de487ab165c30485b284473bec483890301aa0f54111887911ca1a6c045808d0f2e1dcc3d883e50402379c0ab8de11ff51e5e37086dd0116023c81488b105fa0bfc187824507c61ec48c7874d118d088e77d86e10dba1a6c4838903027a022c047833d0d56088c43e835b0f2e1e6495887730f66446c1f1830f058e0bf443a422381aa0f5448380cd0116088c6f381571bc202347fd4de7811602346f38dea9df7241c481813d22323bec78288789df7240c0ac81651ebe057c77d5119867a0cdc4634f5f9c12240c09e88ed067a3c161e186ab2231379e6f38f5f03623c127f3d18510c537ae6f58fe69fcb18fc3bb4def8f2637ba7a9c4171af53bee0c0808b011a3f9477d81b31ea544661ad91870e231c444245117908e4472814c63b11ed3de628d84d29eab0cdc8c44f2b804a005409d4efd8aee1562704c091011a3816294856a9c0700d403b879f0ff937fe10f84089207240c43d8907811602340ac815f0391240e4708091011a244435585410a8e15b448189070a42461c41f87e50a6e04bc4644df98fe2218a6fbc70d0ed937d62908cbd997a1da26f8cd050a691aee34d86ba9bdf212435c4deb9eaa06cc77e4de7835a06bc76b4de59ff63cac0d88f789bc33cac0d790289bbf) (ReplayFast.packedGroup 6 0x16ca8a0c8ab01b6033c28d9140a2ab167c2df514980d6019c0b78e869d4b3a9474947c78f8e211a8a0c0670a1605bc756513f8c42187c2cf85c2a27b033c310864b065d41562b08586915741540b788aaa26f0c3466048ab8a16036c06788ab226e11bc7cbc51b1f2d44de28580db019e01b489b48ab8a16036c067806d115644de28d8f8e9157142c2348e971f1218840358f710bee16ec7b5828f1156448e28e8c46a0ab142c06d80cf20aa146c7bf505582d2415288cd11908ea11a486f5119a1ae11bc86d50e5a1ba11a486c50558a16415403580690046007c0098021216211a42378e971b6a43948488fc5205a436487385450a7a03ac0ec84471dd216dc836869905161c5491b87ff028604441aa83571ffe0d241cc90d2a163036c067806d215b146c86e4ee98b763ba27f4c5bb05da098a136c083006a026c39287210e3249243ea807504da04fa77fceff1fd206c47834eff836606b477f50858d4e1b9a83fc357061a354283cc64d015a135a831c8f308b5417e20b848aa0bb077c905505981b2007c0d18b4f2351415606d80d900ce1afc2c38732a09b20fc814d18f0699383e7078e110362395a707c1b3035a383a807c067010602244378e19097e3aaa801c06d00ce3aa42358eae9ff701b40338e3b08d638ca631c00f0006318a72ac06d00d2019c72a846b1c9d39ce03680671ce611ac7354f49875a3d227fbc03b00ee10e43be87169f573eac4924e3180da38c423684731f0d38c603680671c6611947184ff188da11cc86b4fef8e2a486c2294fed8c961b8a13ac28b0e2a09d43ea4feb86460fa27f1c06d00d6019c74690530532420a7f0c06b00ce3a4482a829921090fb61f6834c9f730ed41be4fab90fe04bc465481d8dd620744334f9d87be3c727cdc3e31eb71ee44344ea5851a3a92696c3b31a593d262b8819903993cae8c7834e9e4704346b94f1f8ae6110a78ec0cf06613c561d4840a9e2315c43714f0d8fda4bd273fc06b00ce3c347889055052e39fa788c06b00ce0a4414e8e909e1b01ac0338ec1214a0a3c83b4f0385260a3c8304f018c96171277bc06d00d63bce2cf85f29dd701b40338ea9051e41aa774c013004209922dac5b519a53a5e06d80cf0a353a5636d8f5a9cf30064141472b8e361f24236872a98a3076c62846f38de609e2731c6930d2e090a70ac2bf057237d619f8de787560e826f0c57103a5350e8b384629a6b13dc2314d17897e106c24a4d15821e06c40c54cd9a3420a0a5a7c3ad226d063e2aa818e92930c0c5a7493980c2079c97e49378a56109434c4911861209fa486c56f091e30fa42bc1df022206b442b49098eda1f0c31549078f861fd247ec3a91a6923de0358285004e037a475c6c107521b8a472c647095d238635b869891a7165c2d848d1829e1adc46648cf8cde19c46f048cd8a52159468c854e919307bc657481f8c6a15dc46486730cde207c31548c98aee18d46a188b88b6b18f4305843519f914ce33985330b69014636f86dd039e073402880b291831db43d684b4917718f42cb8d150c5522e62bb8556903320643fb48b78b3218aa459c3b30c9a02b417e48b1877a0f92454c6a11059227e350889e91273a1c845846921190f563b491810699054e0a9891111c21aac1ea869b1166224c9894877a15e3ccc16290bc82a7054c4628877129225a434f8679867a19e244ac5050cc1223e2858f5e90f3009c141487782a623f23fdcd830b1919e61e18dcc8c47447c37442d38cf20a863e9853482a7054c15086230ff60b4a43ac57309a50b4e08286230d561a6c045808f10ee461c41f918f0ee61d3416982cb1e391fee19e869b01ae035400e808b011a0ec410f81cf039231dc2b881271bea0d3c3c986c50c8e24e2311c69b011602348148879076223ac3bb87d3043e073c0e48571024e223a150c2a111d6054c355869b07f3190464242a182a6041415087d30356022c012801507f204bc09d85370cde461c76a8dd7107d0fe634d83f90ff6188c04788f7054e185485747fb8d3617dc3fd902910e71dcc41f8c468ff71a6c311d11d107e23943b943f98d360fe43b9883f223a22521fcc63b11510a8634d88470eee44748144153820a22c445c833d0d561a6c048808f230e20fc3b987fb116e054c41a88c10c46189485641538122023428f852118e222ea09ec8df042504167a4813d02a6041415083f9116221cc43a48af8d56229634d8c8490eb0cf435588b910ea22bc0978889869e1e4c424918690e722c435583b11172461c41f87e5043e022c04681cf039215c409388ed11751fee31c88c087f30fe444a88f70c6a1e663538f4687f30fe4355869b0f3218cc7a38773114a20fc66c4799875e022c00a808f004e099417f43f98d561e64013828307fa0fac1ff83af0116023c04686a30c960bfc37182450ff607241fc88728ff7049c3fd8f2a90e721cc444887b8c6a3d1a3fdc6ab0ae2461c41f918f0fca1d3446788ed11a10fe67808de7070e0fe23ccc3af0116023c17e82f70c961e621f6c7a90f1d0a860a988e10d560a8441f83d59bca225a150c1051166232409e815311c20fb443d83af0d56022c0478027011a202c14188970c2a3794422930b0e1a233412283d505fa0c3c1f583fd0542379c1fc83570ff606b40d88ee887ab18cc325890d07aa2422466c3af0116)))) (q (q (ReplayFast.packedGroup 6 0x9ae0678013015e0b040ec810d01d600dc036805d0faa331c921871524ea01d40e58e2904d6388415790aa9a0f06b40d580eb00da019c39680cf00d601a402e80131a0e3bfc7fa8ffd1f3e401405881d9099212fc265900907fe022426d8ff903960c149184e358a162212719c167024e38c6034806702f1070e06c80cf003e004c0e19171015d38be3cf81ca9c5704343ff4e29a30a01b47f1828f20c9215600988549c4f033c1fb832a9c3b019c03680691c9e059c75481751cd60764086929924921d7c74b8eb901e6142c10881ab03663874079806700da01a472781d9021a4a648b4806b1d1a033c02e8013015e0b047138e9905be142c2808ea110e20c143fc4e2781e6019c03680691c9e0764086929924921d7c3a0927500d63a3406c801f010e0c241168d73055e13fc1c18211034206b472d427f836609fa710c0cf00260b940574e1b810e08b437a4451807a09fe072809a82cf036c067851b04fe059c036806708a23aa475384651d5911460b3827f02de11426e1c06d00ce39a473784651cd5345e03680671a2e3acc75c84711d75345e2878eb708ca3b023c0c4651d211bfe70f84651c35160674f84651d45151603480671c9a1194729450f88d64582228c0671c6238da1b2cd910cc109fe74b836508e609fc03690dd02de3e3a222c2cd01390d96036816704fe435c0b78f8684ff11b40b380db019e01b413f851b21c909fe0b3846908da05bc74b8f8884eb16043c0874882cf008c009844304ea05bc0b3426d80d6019c74880f31cc1098e89e83fe82cf09fc033864f0a8a059c272827520d601ac034836508de111474b8f4d1ee2079c1318edf099212fc2658f9507fe3dd4044805d2379098e033864f20d63a5c24f82631eea44f413683ff9e3a0fde1ff83f684db01ac7b880691e9a127c06c805d003e15cc2b7817503463d941368f5884c7038c01a806b1ee20174009802105260c1422881171ed60b042dd8262888b036c0678f9686cb019c8b6427f8a8a059c272827500ce11b42358e3b06ca019c22285bb1c4e143c13f44458106022470584bf1c6909fe033806b1c52089c8a080691c42079c02e926d254e111437f827f051a0d5c7158f7d1c5d111606d80670b8e195c71e436582ce11b423580670c4238ea0b3c2750a8a01b474b8e671f1e142c03680671c6611dc7c88f8300d23d2c0f384df01de01ac7b7805d02ce345c93687190c4216ec7ab416780da019c71984771f223e0c26f80691e9601ac7b7802300260d947b18167088a16ec4388f69051e20320b3c06d00d23d2c0338e331f06079c077806b1ede017424f81671db612fc7c68dc30e2a3ba47abc28b1ed1059e03680691e96019c7198f8303ce137c077805d010600d43fc81170ec2059c1098f9d1ee50d962a8806d00ce38cc7c180691e96079c26f80ef00ba0d94067806d0026020c04480851db63e347ab81bd097e02c27c1c06b00da3dbc182830d1ee63e0c7bec3eb1e39345e06d806d0106022476d8d171f19399e0b782749c5b01b403486930d0e153a3e3c0d9003e46a41d681a284db03ac13644798f8e11e242cc79306a509d674b80670a8a01ac034805d10b213947168f7f1d5a3f14848846f03ce439c774816920da40b401c828f01d601d438a921b246e050c3ff8007001a09d422d4e2d8a8a2164033846d08d638b40b48e6701e6162403381691cce01a472580230026110c24f900f00d63a1c272805d2162255242cc54500da3df486e816920561624033806d1d52216481551c58d2e1a2c2a7470f8e1e14d2136c11104d9470635c919b069d46f60768293060a1f546b98715000201d28d9cde308e637428d8c22d0dfd469e1849272a30b0c3c1498fe2a2ef467c623517187560682228c305044e0b3408b809d08a21c9495382789d0701ac033830506063a0a8a4cdef0f3941ae01180130d46111a81cc0cf065d02d605a872e9ff706644a1c33f074124d649189350866250a42cc01301d601b40358069003e11b423b8fc321be42340ec8ee920d60a2c38d876110b208427f8c0230026111c32484429dd740b4236902a915740dc23690388a8b3bac455895510e2151406d80cf00d2019c02e8ff11ff617dc0b791491c9605a4733851b1d5a143c26e90b1a0fe46ea7fdcff112aa019c0b786131d5d3fc606d80cf08da11bc7f8816f0a36439a7f8c46d01b6033c0358ff102de3ba428d88a321220a3c8364ff188da036c067806d0a3605bc8724eeb8a8a3bac036806702de3aa47f890b0917b0ecc45e4eeb915615147fd806d00d6019c0b78ea9211a11dc86f8ee91dd6228a7fdc54501b6033c28d806d02de4372712c35721e5388e011801308851516455854500da3a5c7c7806d00ce38cc23b8f911c6201ac7b78ee91c463da22a2c0db019e1514236846f1f2e15144558e971c4938e614988a29c4b11a42368f891c4a3ba47b54e2580d63dc4711c28f114509b60d7826c98af20ec145454580ce036c06785451ff6146c71b45459156019c71c887100d638a40348e2118ae38b432780d900ba008c00991411d2e38dc71884dd02ea111c29e85451c4a16dc34c81d901e641fc6a8920b1c5e0d54711839907b94506033806b1c52033c18683051c5e4bbc71547058d721c1441e48ab80ce142c455914122db3a5c71b516188ce3ad28abc5970c6e) (q (ReplayFast.packedGroup 6 0x1c5c0d2846d02ce01ac034832b1c663a5c7e29091021a2d9c869880d02ce0694236906b250200dc01180130886036400f849f097a12ec25f8f31013606ac0d8915d1ffe0fd41f3480d82ce069423680691f8a043403590910e2a00dc8708089082e1bc43c3cee920d91dd60ec873d821a4a621f8c1e725310cae0d2846908da3a5c86c41a59c3a01b419580db019e069486f847721590f9e47581a0834b0cac03681a500d23f0c74b90dd0bee01ac846850b12aa1cf41f383b506ae0dcc47743e780da42e410090d107e2246c1f387718436311a39ece1d00da0cac74b90dd0a1601ac71c908c8e53036c480471d859a0262215c1e7027d0cae0ba81a484fb0c7c1f44215842a11cc23a9106842b43e423b90fc8407079489b41a988ea37420d2ce1d02ce01b403581a92056406c1019023034a40e410a82ed20260a3c067806d01b6227428a88a30a06410210ad03905e201b469380670e5a0ffc26384c90429069603680691f460434035901b006e017401180131e0e020c07181a504fa1c9404c809b0582127c42a90130516089c38b86f50856110c81b427d80da3c1c07180691f460434035901b006e1c64924807505162d9c14b90132066410c7748b61042b40dc2399040834b01b478380e300d23e8c086806b203600dc06c80cf003e06ac77f81a10706085481981e5061a0d5c5b38cc10e8e0a3c0659013079a0f7c19582c105ba069480f4215803e03640d08383019e01b41f58db7203e4cb40d2c06b00da406c116830901c6020c02e802300260abc3ba87790e321be4394807505161ff414b9013093e10ac82181a5206d080e0b3806d00d206a47d1810d00d6406c70e80d9003e072c18287150ee248dc5b39033040606ac10a8f071dfe36dc0d0901f070635ba10ac1671c3a06a40368203035601a47d1810d00d6406c0e58715246e2d9c38e87870e2e1d8c90a8305052603b401b80cf002602bc05882c1064e0f943dc8215208611dc23a9041098a40da10ac06b00da406c692821520260b9480f88f324e50856160822704b218f4362420380da01a47d1810d024e01ac80d81cb0e2a48dc5b390330e2e1d8c39d928101da00dc02e81350406410410a9037086210b404d8e1b1e0e407c6bc90130de2022443784b9207d085603680230026110c24f84c501363c1a101c06b00da406c14980ed019e008c009802109fa11cc23b88ab20863ba422184472026127c2d482270136096478382c105861324057901f056e353c1d681cc8353059c70e803700da01ac03480eb1d2e080c0d4827d03b23ed47ea8fbb08e611dc28581cb05263f347eb87170e361d8c3b0821500d201b40358fb50046004c77484471f5e16a4113831f04b109f670e816700da01ac034827d21423f548638489821a38ea13ece1d02ce03ac01b806d00d611cc23b850b04221d7c38c80751c5209f40e5909b1dd2428a13ec06d21823ba486441a99c6609f42858e1d08ee11cc0d4820302ce03ac02e880d03b212241f582110ebe49240be8355070112260b38e1d040609f4239847703521cf4406810d1f3a122239ec06d00ce1cb40358023002635ac84d873d2145203603680670e5a01a4011801319d63f347eb873d9e3e098a244c03700da076493b83c506ae0a3c87690f51dd241c213ec2031d2e38740b3806d00d601a486e90a11faa043478e83df07d6389493b41a9861e080c74b8e1d02ce03ac093806d00d601a4033805d02f209f471a90a11faa402c39e8d85070612241ef83eb035243ca244c06900da3f5401b826b00d201b47ea806b214203ac06c80cf051641cc19582ed1b4a0b0479e90b50132122442090f28e7b076408680eb006e1d3c04a87190e7a4924145813316ce05f419a898884fb38740b38e35003e03640d0838300da01ac850827d061a0c248798db7216909f6034806d1faa01ac85080eb006e004c010826b051641cc12f82c105da0b7479e8d87216909ae086883a84073a5c70e816701d60364067806d00d601a400f8013035606cc0d6820321423f5479e900b03b202bc0d082c1070609ac33e82df20e642d41458227061209f2135c01f01b206841c1806900da3f5403590a1218e38dc0e5829319821c5487987711b6e35b485a420382ce06cc0d58e1d01d601b4033872d019e01ac034805d002611cc23b8d0704d633ac7e18fb51dda3f347eb80b1015e132425f82c104c63f4c7dd8e370112136c0e582930e2a1c743ea878704060c9a135c01f035603640b38e1d08e611dc68381a1034606cc03680670e5a033c0358013021a07641358d6b211a3c6484d90a30a0202c413184bf2106427c04484db1b0238841cd8e2920a64264183880c9b0301b4035909f0112019c39685011ad6098c841907d06063602135c167021a03640d5801f1c3a11cc23b8d07034606cc03680670e5a09ac7978f371e7e32b428082631e4a38ee41d81ca8a03008c009856f088509ae06c801f03463a5c70e806702ce049c0678069002602c4057864d04d605e42b7806d00ce1cb4280906b07fd140603680670e5a46cc1ff426b8a0238dc06780130162036400f81a303420e0c239806d097e158487d858909be21c413545019c6e036400f81d903420e0c075806d1c7614041354e3b810e022485990c507360a4c66090f09c6f01b400f8305061a0c2485f8db72155) (ReplayFast.packedGroup 6 0x43402e801103b203cc285929910e22554924907f1ae61d7c182821308a31c2c623401189ba043406d806700ba39b47398089082e3ba472f8043044e0044982845b25be39d208bc17500ce008c00981171d2e39bc41d827085e3360c2c84271807a043439441179d2e04f48358175021a01ac0338ebd1d2239bc70f84e1082e07641fd81171d464a643a4930508b617241318ec0822f019c75e84e1011201ac1788e90813304d40118013088604d401180db268e41ac04e84bb097a0ffc09a84bf013201cc03381170106387c2858870822f04d425f84bb093e0264039809d02ea06940b3812701b2019c00f82711cde399470884dd1ce603d408b81e703be39c472b85610f8e074c0d14117807a019c0358e61060a017408b82cd1dd2397a138c135097e127c04c807302ce04340d2806b00ce114470f8e131c2e137413844898ac2068a228c1d902ce04342284099896e0262228c1b3106e11421afc6810cf6153a178c10d04e307643c3426b83b20bc209ace97026904f606c92b5010104d60d2807300ce12242c0809d02ea370c07881d902ce043409a86ff04e209ac285813c84d709ac18281751b8603c40ec810d01b2019c00f835f16ce0d5c3a3924901961d7c628820f070606ac0d681a11cb90d7e0338eb5008a104c68b81751b860764135810d1d620d7c1f786210c3e167c47a80670e62320c06c80cf003e004c0d581ad015e02c405b8e5d05ea15bc0d1435f83b20434033805d10da237c107849506be3a6c70d8cc684e3019c0398489034a160468b809d02ea370c1ef83e104e213741af8eb084e3019c0398489034a160404e827102cd174615787791b9109c60ba8dc304d60c1407881d904e23c8a24ac067003e06ac0d68db71cb909c6191886a826b0694039826b00ce12242c08305013a05d46e180f103b2345c0b3810d00ba020c01e81b311be0844107850b07be0f8475a8eb108260d7c3ea82710e7210c409a435f80ce1cc464180d909ca3b0c75f8a0f07b6175c2e8835f0a7a1a62244c073013a05d40d2816700ce3a5c6e18d1703b244f481c8f1d227e0b041ef82ed0dfe00f41dcc1b304e703943ae426b80d6019c3c08e8a8133036c067851480e73a5c0d2846f08da11a40b3803700e602740ba806b101a09cc42080eb01320ee4852909d04d601d41318ee91fc10ee6075846908da203424483b9092a09ac039828b10a91256075846d006e043473f89fe87731224234846d101a11bc03980cf0772440c41790cd05da389a1dcc46908da2034039810d1dd2098c71d90c2813311a4236846f092a026479c8ee91e8502660d980eb006e004c0108e2b0e824a041dc8098892b11bc2368037021a01ac440886f214a125483b488181d611b40358f1b18ae3c4a437c0eb08d211b4406803700e6043443789ff04c63f82437c46908da203401b8073021a125413581cb10ab098c833484188d211b4406846f006e0434036806b1156407482488411e123ba424a9014908321047749014908301ac80e803700e601741138e23099612fc1ff9047204a022420b8d7b03951256113828f0106038c1458715246e48543789299089e031413c427382ce069404e846f08da11a401b8175021a01b4035805d0046004c13988ab203a41241fd8ee908863c2480a84bb0106038c14582271ea6411a139c1a508de11b40b3810d04e60fec3ff80230026110c24f80eb006e01ac3a0916925021c6c13f80751e363d0c1478ee91e2509ce0d2846f08da11a40b380d9003e09cc2b9856f0346401c42b81ad1116220462385210e1d09ce0d2846908da01ac84e81d901d6059c01b810d01b6017401188410ae21254880808909c2105c3ff8d730e821d2437a930504e6116a420c09d034a11a4236846f00d642740ec80eb02ce033c02e801301623ce404181b3110a222c62388470fb6162c272907f237a43bc7be90c2901b41ac6ea4787860a0bc60788d72813b06940b3806900ce004c01082f11c96043474b8ead08ca13748018ea7101a079c4208e9d013a00f40218e191fd239f204ec86f093e215403382f102ce01a4725810d1d2e3ab40d284dd08ca3a9c40681e710823a743c38741250238cc801806b1d0e31cc0c380cf00ba3fc47748e7d044e1bd420b8eab097612fc59c8e1901d24cb404e486f80ce0bc474b8ead034a11947118ea690ab0bc403381a51d2e3ab42328ea7201e127c711484180ce01a4725806b1d0e008c009830501ea35cc807883b893e110a406c2f100ce069474b8ead08d601ac034850b12aa20344778373076a45da406c95500ce01a4725806b1d0e0d5c8bb478785e2019c0d28e971d5a11ac0b380691c9604340358e8716ce0fc4285917712a909c601e8083021a076413f80e50e4a1c8492486f90faa09c409f472983b220dc13f432b81b6033c69d42f1865603ac07680e3034a11b417890bb1e421ca481042f181b6033c28d806d034a11b4872832b01c63cc40758eeb1b6a019c0c382f087f7008c00984c908850bc6067801306620cbc10f840307f60bc405884c90dc50cae0d2846f08da01b4035832b1d2e439484890e705161e1a1f3c4b70a290cae0d2846f08da059c01b80db019e01b4035806900ba008438b92810656446484a8fc721ce043428a849f096e13148718f33082e027470d82c1057242ba195c715246e))) (q (ReplayFast.packedGroup 6 0x3882711c425083616f2120c241046616fa710c2bf005e4d126c2caed1b0a2bca640c6a7190235ea3c3c5fd1b0e1e1c4314e1fa31a1ba270ec6130d71386e2fe91ba9c3307cc08e81a29c2f461c515c83f231e1f945154e138cee14da708c1070a35383e8268c469c1b1e343ce4dbb9b7630ba6e4ccc31af5370e3ce8b5c9b83082c0dc4d059a0a14e26ddd1331af536de0bd83b50fe20ccc6f34da5a3c6367e41486609b0f1ab43734d85903e2bba6c1c88b0cc60a342e743d387a60dda6c0d18106a535ee29088b89adf00c41a38d6d8a5a1a620a8c1510a5a04926b5c3e904361ae26a8c01b04c9353e19483009a77467c8c34d3187762e5a697c2330b852e1631a8b849a4f1f0c43286e89943328488e4d25887e09742e14d218f42345e8c0834e9a271a6c34f8af49a1707ac06f4d07887e135a67fc24506a533ae304887299d301846a84cab86fe0dca64bc3bb2565232e00888ca98c718bc31a8c9698c320fc35c4c5d802221fa62dc0111249315e34e89fe98ab082c0da4b858a16343a5b3c239057d2d8608c813a963b34c470085891bf527fe31b89fe945714dc512c677069d27fe2cb8cec88031a7c097840093d31a9c64249e78c7a30ea4c4cba50a9d255631e863516110bc610582f092931abc697491b81ca2e1225ec0f10979244636b8e9492031ab42e6472b81de1caa47ac0e7129123ce0318dc0900b03bc63047c783ce20122d8c63d0f8d140631b85b0888b13f4280403f807e1112287c46f0a1d063e0f1818e91df03a44f348eb807a315246fc0e916391dbe185876e90db15c443641a583ee0692244c1f7091109fe01e827e917b15cc83c48ab8c6e367a0fcc1f92695228e31a88b6913b03b46dd488b8bf23482442c3bd232522062b88caa82fb01840be47fd81c61ff2438c0850112342c0438cff2396344a437c6bf0d82069c016920301ba4d140fa8080813b175404e4837906e02cc00c82b890db06642b4486b833221562b3869722dd21060428087190d20de06982b9005e125a417c5070b15203e3b687ad09610b5e89482d6901b0224043862e86eb0cfc1ba47c784aa3b9a3c3d2ff188d1e0634a85f28ebb199c6c88c468e8f03b437947298d2e0de238ec04d257d1bce63186f28dff07f42c34681845a24422ebc057027516c621b8d9e8b0318d431f863d180115163208a8e87f7182c1fd450188da0852265c6b50b3e17ba263c5fd0c2a28aa24ac1010661113e8b782dd22e90ffe1fd8be30c2a28a21fdc6170c26294a1cac437086a2892195cc1f086e301a13bc5f90c1618245f240f7844e0c3413b404981ee012215bc699083e0a2e2d3803084db1a9c4f486e684c7176469a41cb84720ae20e1c5db05110696278905482cf1acc2f7409d8d0e19fc346869300bb468414240438c8616c2008c06900ce004404e81a5008601740ba8e4080bb036c067851b08da01a40ba8fa4808701a403380110cb202740d2816700d6010c01b846908da11bc1ca81c3093e01740e58e971f6e3f74777826304fe38bc7de41cb872a01a403386590dba1b4c2b790591d2e127c035806904da3edc7ee8eef1f4212ec774808304fe043c7ec84951f6101760e1805d07f6131c136405d81b6033c28d849f08d20e54075846d00d2019c32c80db01b201ac02e826d1f6e132c25f83ff1fb23ef404484e1082e0c140e587150f761f5424581dd0aa2161c7ed41c381b6033c01180130385010e00881a501b6033c01180130086070e28a844304d9010e0b3801100d2019c0e18e0d03660804021812701b6033c0e38e350a36394a0e3c57303a5070e033801100d2316c62e8659013a069474b826d1ca60fec2358e550a16098c4aa8e49188e20fc32e8772808700440d280db019e010c21484690a361512021c09d02ea01a40338011034a059c06d80cf00d60174010828b1c8a390415b8e4d0086394c28a832b093e12dc7068e51007a06cc270841704fe1c8404a87bb091615443e38e3f021e075c407818906120e0c15f8e468087019c008806900d6391404e81a502ce137472a850b01e63ba47218043044e113c72483050a0238340e181c71c7e0ecc0d688848a03142c0b381b3059a22f471a444f8dc21b6c36f806900ce19641ff428b82ea1b8436d86df00d2019c32c806b006e11b42378e9704da3f747db8ee91f620a3c7d280eb05161c5438b9281089e0ffc7de444fa42a01a40358fb7044e0c1413c844f097a3bbc0e18fa1010a043c37844bd83661c721cac06920d633a2174c293060a48ca0e3c2b7019e01a4033805d0026070c05980af1c7e12fc0e3810f1ca2390420b81d724250ade03480670042021c04180851c8e383471f82e9072a0ada136c0690a8a11a42368fce827b148429a41358a3e14d208bc6e7013344848c340738ece09da008c167013a06940338023002605d4039813520d6026409e81170022024c13686dd0da6140422190590ae6383c71a44958e42105c378426d82ce069404e8073013204d408b8011012613f4011801308863fc42694011834a059c04e8073026a026408b846b09ba13f409e906b02ea01ac033801104da3a3c7098e930a1602241fd849504c63a1224ac06700d605d473081d9021a007c94c8d7324920c1c741875f1d1208440d581ad1b6e3962008c1a502ce027403981350132045c23584dd02ea) (q (ReplayFast.packedGroup 6 0x33fe1a3869897b3049c67f4a8b8bfa1982544c1fd23050aee15d847d11022f64544881f15152f6615d8bd90c760eb4350847d1172303c5e7850b0c260d961b28c4699d71a8c3248b4e97b318ec1d686a108fa2f646754dbb9c720ef47cd4ceb9816024423e8beb0eda213c3e1911f0fde18ac25d8673076a3d0c8934bd9982e18ec1d686a30d8219242b986e30dde2f645a0833517a2184c623883f108a463c8f1870d069a18bc161866297b31a9c47e82a31c792a7e2fb86629173213c3f7876d0f8615dc66688b902f619cc337863124fa0a8c79c44bb8c5619b437442bb9e360aec7b786a109762f6454f876919d609544f94bd985763c6c25d8f6f0d422f6412b876919d71f9c8c08f6f19d604bc7734ceb93ca334e3048f1c97b31a8461d887317c1272e0978ee8918f04bc62a44bb9ede1a8460c8ceb1841100635087690eda4604156835105b2024c46342bb89760aec21486a108fa272c5428bd9080211f43508a851d2a3df25ecca9b13b23a8c5fe49cb89760aec32489cb17b219044bc812f1c2e2a9a5ecc9cb17b21a843b487e7085214ec09789e497b3272c35088731d2e04bc4df49cb8d4215145e98c2110e7184c4394943849e3aaa464c6ab1ce112ee15d841b08fa250c32488c90976272c2a2864114fa2a54285857719a635ea4e5c649097e0eb4350847d139636ec71988730c262f62612c6a30c921bbc5a74bdd8ee62c7e3d883e893972f4c6108709181912ee15d841b12861a8425d49439102126a25dca9b0c8230541d6842908fa192425d84bf119230942908769109e1f9c3f78e370a7112c61058f5703710aee78d8bdd05762a147768a850d4211f43bb87d109622792407c3b5128512c65538c090a0e025c2584401950a2a3c5f689cb0a0e025c40742bb9e360aec7c485450c823a844bc42bb9e3637245ee856f0c923bb461086a30d421b043bb87571cda0f7c4f28aa7025e14a4654817b080206d4049820509ae13f415d859f0d66170c34c8245067e2c7a15dc9650d421dcc414884f223e30f44688d871b662d7458f86650af20f2412782ba9cdb3c6c6e4856f1dda30844f28bc5025e3a2a5eecf1b0d4211f460a8a9b13b219043bb87d11cda2ff404b84b10a0a2f72736ca9b0c82192461b812f1d2d372678d847d1cda15143208979025e3722736ce6d08fa3bb47c34e6d8d4230546128a9b13b214843208e6c9e37220478f8f1a9f0f1a846dd8c209e373e1c78d8f898c822a9a78dc47d18423c6c6174f1f9f0e3bb42a286411e3e2a527c3ca9b186e19047764f838d8200c41a282b69efb20644e14f73859a0d4a7b5c6a71ed53dc620d849a950b18fc3208a849edf190431e8a9e9ed7311c896883f0cea40a27b4c7d70c861dda7b2c57724f93d8e1da870a9eb3082c2c64f578d4233527aac25704aa27b27a9ca971d622d427a8c6b50b4e1a627a6c25704aa27d27a5c1cb073d3d0e0bd91829e7f0ae48b74d178d36345a79cc3b5074535ae1058d6a9e6f049c3ce4d179ce21da43388d169493093c5244f31841622c266bd19d02f6335a684c6a11a1122de45b91e51b6534be69782b89e4b1a843b9470b8e161ae21d3c33f074d3afe1878ebe902322dc8f28d8685430a844084f21a2ca234a697c5a31a5d3c7e23e8c809e131e4c7844f1d8d4e1aea78dc69f190236ea5a7c6c1169d14062808aea9e3314846f84cb5866a20d465a45338a6644c2789d1811e1319c41a64e0d841638326e4ca951b922a6a783c17b07453bfe33d867f0bdd3bbe3c1883c999f17142df843f199d3bb63538e7091930eb42b7848f033221ac2b386930d2e45d41d085c3097e0ae40e78eeb0042232274bc69f0d8a1ddc43987930fa617dc29b853b0cee10a474b83508ac7158c34c4deb8d6e37aa6f8c69f1be1399e733911c9dd7028c10e81ce963f2c7c5ae4e8b8d3e3a2c61b4ee98d3e1da48c087e71dcf384c1a84e8b9d161b1275fc20107d13ad66a286e88bf71aa42fd4eb184ae3aae19a834c8a0310dc31c869f0eee1da44ff87d10fba12cc164850090d715c41d6886a90b321643624a5b8c7618e452d4d099a121b1258fc335163d3aa61d4833f079e0e82751c0970eee1f442594ea1825e385a74fc20b10653a6e1de88329d330c3c17c4e17919e385a74bc2450b8938361de8e0c9d2b04bc748c77722c60d3c3e986770a713a3e31c863718053a36122834c9d171d6462a817b19513a26298819f0acd3a0e27384969cff024c18045fb8bf61ae2739c12f144b289429c4e718d423212736c12f19793566360833f1ab139ae21084ef092d39a62cb863722ca16ca733c3352099397605582fc9213165c31b89089cb7167c72cc6b30d3132963608ca49c43034c7104e578666383a72ad34509ce135a63dc7a10d4e31ea729c8210fba234a728c69b0d3a2c2a498c0111261244e00889129c9b082c1de8ca0925f00444974e4ba27e1712724c02b057d391e06e8e2099a74c346694e45824e4bd2721c17b190d390631e8cea9c7f32c46234e3d8c5e28e47a888209c77142c30b8660973f2e7c8c34e398d5e0ef43744217842e037a71bc55d024e05ec0e84e358322073a658c573107e211c3f287db196138ce29085731af61fcc98687e7100232c2717c6b30be91c162cc86a90e0938ae8c58a029c531a847aa4e27a5ea466c6234e2589e6) (ReplayFast.packedGroup 6 0x180c09e84850fa6445c55c488f94b6367455747e98312028c0598a5b1a264c4c88e8ab08a832b9c56e8ab5160e2bbc2a08af6831302cc05181888f5b148424286038862140c29a84af0f5a1fa22a0c43107eb1aac4474189875a0fd40c486a111ea3b9c362884f0f261e2c2a08bdb16a230bc54b8bf90862140c19a8df1118219cc1a682c90c591506350884f223e1ddc3eb854115c6180c5f34541967e1abc2bb86e683130eb41fa81ab0a820622447ccc50279062635083830eee1f443e987d711722d545ff8bdf12ae254c7e98c27186e223c19a84310d5e44d4898848509663f3c0f1859d0b3600f409581890ea21bf245cc6a10eee1f4c4648b3b166620545a443f58d420fd447288b9179e21cc60748b991ca22e228ec51d230d22e63508eed1171239647286470c722a3a472cbed0c762a021fac6a1182e2d041fa8d9c839744cc6d140b38396028c4728af31a2602ca301c4851af502ce52d833f0d821ddc3b987d30fae20fc059860315fd02ce52d83ad0a42216c78c853702f610a40938fd922ea3cfc2e180190dba02ca301cae515b610c43018df1190a2bea52dca5b1f3e2982579cae715ba2bdc2a08ae388623c62472cae315da2bcc2428d848397028c54581ca911f2ffc7e98c27224e30da15dc37f1a0d072e6e98ee70d420cfc1d687770fa6239415d81cb1bd63f648ba8f3f003200bc2218d2f0b821b742fb888f0a4202cc0938536816707340e880f9016537ae19f839b06f7053c1bd42bb9dce1a843bb87d7067e1b048b7839f02f60ed442d8bf917b60aec2188c770a3e37c2472cee717fe2f7c61b843111c9374e77386a1075a303c60b88b9984222e45f74d0791fa072c682c3cf1cd933fe290912699d700640178442990b147c63bc6a31bd52a2e05188f495071b143c9834d0ce2321247aca851dd9216e2908efc8a83150431c863b150515065fe864715350fd65f58639182909b621e85c281473094051917f075a3f642b9864919d609b4294890d0ad6146c1a2885b1fae170c1fa8d0d039d0d162b986490152341a136c6490ae630947bc80a3075a3f646758d2b10b6170c2df8429087a17dc30f8fd70d660fd40e68127068a147c1368ee90a821a7c68245419f462bd2136c5730c920eb40518fd91ef234ac42d85c3087a16fc30f86b3068a147c2fb84290a8219241d680a31fb234ac42d85c3184a10f42df826d0c3d0d1635186c119fe3e0a136cceb1a563f5c1fa83d1076a1acc32485731ef20eb47ec8c5b18ee3e54230916f03964492051cc250c92066469580a31c5e16f47e288fd085216fc67583ad068a470c1da83f31ba6194413688f515c228045318fb10636433a47ac9f7151623d2136c649184a06646958e2f014616f47e288fd0b7e0eb41a291c31ba60ed42148f971dd209b478c82ba84db28fc5ea861704d93e5e32481991a5638bc05185bf075a0d1472ac3b50131374e35992e681331a9c04c86e89a5715cc324801b015210fc72a4a8b988e20fc42287e50e1a04f457b8adb15f63c1c2858a8a911f3ba4350888f17b509b660f8c17181e2f5435685771a55028e051808d1c5e374c21e84290bee06540cc861f0d663e0c28f8f9704da14d43f487d30e1a211c6238ee915c2280471d8b0684db2bb457a8aef0aee09b27cbce2f011a10f435981951f06147c2148f971dd237c47d1c6a1147e305c5ea8a910a160c6c6874f979c5e023421e86b3032a3e0c28f84290a821a844f485458c6a15126e9c649075a170c1a2cd3304be0d141cf42bb8d4230bc54b8dd31859028e051843d085230941e783b51c5e17dc0ca808d0c3e1acc7c1851f057623d429a87e30fa6447c4238c470e1e2aea47ad1bb15e90aee051843d011a187c3598e2f032a3e0c2fb82bb0a3e10a42a08ee91be11c3e35786e88a831c3c62342bb814633ac61283f307ea0fbc1cd83b5057610f4046861f0d6638bc0ca8f830b7617dc1c18c5b1f2e089432481ab0a8213148da88f5237628fc1278a909e1f0cd4355835891eb418482d8f0f1cfa00d447a45418ae6134c0df81450a810aee0d282ba8147028c717c1950322066404685a30b42459c7d18f96814730941e78191033202342b986490b86097c8e18021005e395405180df1fb6187c2308e2e9fb71924719921909993f6634a85a31e7d3f5e1d683a107460d1415c4fd586320f8a7e9cc270a42305a7e7c539182d3f360a281788a8315040bc4a8981aa2a227bcc08b0122033406b8f78803b023400e8f9c9f8b090415c4fbb9f2a0e7a7dbc02101bd3e0e3518f1f1f06459c035806d0caa17d27dac08d004e3cfa7d8c6130bfe2c327d7c5070cc13e8e2c38e2c93ef184c30a89f69f43184c56e4f9f8c8e2ba27cec3a10746023c7ca4f97875a3e5401881951e7d23964728c269f2b0d141a380309f23168c1214f8d8d42462272ace5509a93e2618f83e29f0f0a8c1d14f7d9dd21a846048f438a0e208a79cd18d069d22e624288b89e3f1a8c36083450b461a62472c6a117fe2a744728bde9e37121440f4d4b8b32352c6d94f078c6a190454a4ee98c6a3e22773cee70c7218ec5434ee7954e191c6044ea38cde0ed431685591d2f0a8c7834a858c6a2a1274ac64114cd3a2e8d690849cdb1adc1ba48e58eda12143d6850511c938f67cd86e89c6f093c1a64e3389da146a6e4cd93188d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb68c38533907e20f4986911f19ae1562280c31909671a7472044018d4e34ea1eac64519a50f461d681990a5222042b88f3f0ad616142c18021005e125c775893a86a31834523431980a20eb418c8c331542306c61d863b0d3e0d4434b833f0ee621841e88b5919a215d42c74351863201446198c1b18762a8431d83ad06a20f466c28c2a86a3257c1d681990ae245bc79f802f110214a454485830ad632bc775849686330c6454e8b0704ae30dc7a98deb0d3a1db43d488ab086a2f7a18ccf531bd61a741d6831906a2298c553859707a21a5c19f8a6907aa2a5c29085010a650f5655385971ea60eb40cc857119a215ac2ba8a890b0611f420088c511860eb41da919301be21848bf82210fb22a1c0e78437012612ca1e8caa7075a0f4454b85210aee0f540bd885b0fe61fd43eb87c310ce352c552850114d20f3c1bf86b51d45140619a86af0fe10f5675483a114d20ed419a86af1bf2464a1e8c8c5075a066479f83ad033200bc1d083d10ae2220429485830ad63edc8bf849686a30c646f58351067e0ccc34b8f530d3a0f547a9869d075a2c3c55d85970d5e140457f85210fe214ce3f9882110c6374a280cb0f075a06642b88cd10ad62a242c1847d0a02236446e917f01bd10067c38ee686a30c646f58f530d3a0eb42008351185e15dc3b9884f10c21fbc42d817b1d520e845ae83b523250d467a9835111fa0a8c1ad43518b2e3d4c34e83ad0f5a095c362884f0eda1e4c3f787a906b60a8c7178b51066a1abc299835086b71a741ad47ad9ea60eb455d8aff0aee1eb40bd885b0fae219c2c747ad8aee165c8b782a31dcd10067a9869d075a066475483a1076a1eb45878b5d04ae10023d6c3ad033245bc15183a1076a15c47a9869d0b2e1eb43b98cc513fe2184338847d11ca1baa3d6c3ad033245bc79f85711f6a1eb410f81cf106e38123d6c1991d522aec1d6916f05460e841e8917f1f6e123c42a886c863337ac7a983ad06321eb45538d85152d1eb618c8deb1ea61a7436287930f5a0cfc7a78f4b075a36123d6cf530d3a37ac42787ef0d8a1e4c3b9886106320eb45578b0f185e3ac42bb885b16ba05ec3d64aaf9bd63d4c18c869d109e1db43d487ef155e05ec42d8aff04ae22ac21a8bda955f3d4c2cb869d109e1e2c1d6916f054618b218cc69d075a06642b88aaf22de0c641518aa713fe11f47024aaf8ae206641d68697067e33447048585155d0c6634e8f530d8a1dfc0cc83ad22de0a8c7b78b0f178a0c6452b4f6f83320eb48b782a307420ed47a988810aea39a272cc52b0b4a39627a9c6450c6e2a9a42ac5751dcd10062b881990d5e0cd41d6840124fa0a8c2ba88549dcf163c8f2862c9bd730847738c17075a3d4c6f58c0e9ea72bd41d681991522095c6108ee70d3a213c684878b168e0cfc8b782a3179d3d3e5878eb116b93d2e322869d15fe458c7a947bb8f761c82729ce53179d3c4e11685d18606174265ac6ab19693bb678987689dcf191431b8a8e95e72bcc45546238c46209a751c33f1e960dd2054c0a9038d3a5e04891b691171f744454e6d82f60732734cbcf23ca1bb26a0cd410c590c6612b831905a938be2bb839f22de0ed40bd927d1c2719bc2ac4d858aee1a7c3b98d8510c235026f5c69d0ee6213c43087ef0f16374e2bb85970dda3a8c3734d9d8ed23e343f38e129a5f0c8c6974d858aee1dcc42788610fde1e2c376885b0c5a35ee1da8e969a5f18343314d278ee61ec413e4d078c6a3dba662c257080132168c68eaa988b349c5e7c5970c592cee350927d0ce23e321f6c3ed1e9d1ed63da83e28b6b142c2da435b8eda165c1ad4b339a720d3a57dc5990d631ac413785ce920f1574483862a85f701b417d43d584ae0f52257c485095d2bce3f7880895cb1a747344ae38b7a016c12f47b58e1a1ed23aec61506461d7256dc61514092ace34d89e8943b0c7c18d8a1c9563198c41489eb104d2a2e18d8662950310a489f4a5b8a561a624f5d1e3223e352a47dc31f105923e63f78558901f10c4281919102790c863ed8830863b0c8c4f5431180aa0742059c3db0741028e18e83110ff10146059819901460c844078b0715d6141c5318a85110215d40288ea91576163c432870d0cca0c6c50040518642203c5838d1300a122e6368840e901f028c1908d13150a1dcc43088b901650c8605180b30332203c75488810aea2a2c52d86a1150a0e0c3b988611efa0c842c7c6af0dcd0c86427878b0ee621844148b3f11f229a447d85070b1e1bb4373866503b619b41908c45090218aa52dc6a1150a2d543578824901f1a84545880f00a3028c77380b3110215d43b9880100a220bc5d440518d460eb436085710dde1b8c0cc8a890aea3b9c52d8a810a0e163c1008051019a2abe1ed918295032cfc1de895694b70eb40cc833f1e7e14a435b8f1e92af1dcc43086ec92a720a4332480f9516028c77386a1177a1dcc43080b303320eb44408575110a1bb44078b5491eb13c424b48e58aea21b245cc8810aea4212447c8450f7e173a3f4c3351f191eb6553833f07420ed43758671069a093c52b4603849e29122e0c59f0b8115061bf8cde8313128c33240b38146062452d80b30a82180c5758ae115ea2bfc3d68b0e8c07062405180b30a82296c68987e90c063674559460394b6344c44786031b3a2ab2301c5210862) (ReplayFast.packedGroup 6 0x1ba2709c577223e1fbc70986e691633d6c458506d8d3e1dca2fec5fd20da294c2fc8a54a0e3294c500825713e9364612782511615293e6c886668bfb185430485fd149d41b63068601187121e643c80dea0cb00e4832506b8526000a833c3b1039d419614c8074a0c321bc241505b806a01da28bc0d101ba145a82cc33d071541560fb81a083ff08a416181fea0a70134132825f1f37192c2de494b84720a0a1aecdb306463e6a1acc35d06b201844a5504d8af21b9a824c3a90ace15ac278841b15ae3e7265ac6a1196933168218dd31989410e2d2845f0be537e634985670ad6109447a435986b20d740f292988dd737e437547978bfa1e5a81fc7bf10c911e623c86b881830dfc10f80c0a07303d426f91d89c2b165c3d487c31c2a16ca6d2cda50c5540de02d8f828e8f0c143a34a358c6a18fc51a4fe78d5e3f9c8c950339d1e30ec816c643181140ae0f581a0a053105402386fca047177c8a3502183ce1cf280fc4e1082e114a80dc10f03ae062a809c27f18b205f27eec1031b3d39c67ee87b09c3703b403c491d83321a5c1d0487fa5621ec479f40cf9262033c489891d1252004470d88cb10fe15c40088c5d1d42249243fc6a51252232c8c3883f2562004448e85750d12159c0bd8e710416404c43f9015876e4baa809c0110d6e239a738ce71119521fe43f8cd111fd39c63528929230e21243dc83e9108e1f6c2c8865d1ce1403e07a83e8923b1a948c3883d223e033c359900f1b0e2472807c6b70d4a461c41e911f00222214473500b833240261d683a09fbb4ac49754cab80d601a46554f73825e1e727b7c33d06b13b0e0bd92609ceb11a48814e1b8aee249a067c93111961adc00888e70d66033c008892c819f0cd462d89290d66036c32b86a5230e20f488f883f231e00441ef80cf00da01a4033834f025e21fc28d8e1b1b0e087c0f485791d8639d439e4d919b221ae270acbcf048a0a8c17c4d838b2a18f4430886310ca202c3f5870d1b0524a600889289a4b372c70a44bd807a12f2395c4dd0e552bce0568af2918715c44614bcf8c6e2f3a469c64d1a49039e31b88d2807f039c01f48eb81ca23aa472c57111c939463258fdc9bdb1a847284dd78d823dba268c6bf1bda181c8b98080899f134436e84ce8ed711cc01d807680071dac38d8075000609e2620c72b08da45a43ff800d0002310258fcf7305a30b446eb8b1e9ee71dcc3b487b123023dcc1f44d118d3e3442803c69d0ee5282e19480de8ebb1d745055005864644ea801c12f25e92cce5998f3e9fff18d431f8c089ffb0afc17f4ff98aee464a6a7c0a11a9d3fd61dd8e3c9fe3022c04884d496230234048856a8f1b374c6f540d587761e3200ec3ad011a023c06a8b1100392bc62b88af09fd317142df85a108853f8e91587169fc317a434c4af195e215ac61f81f701bd3f762d1825b0b7d090612082be9fb700c40ca8f9c9fb30cfc6624fb99f721c2a52dc6b714b514ce2bb8532816707bc0594e1f8776387c3a642d5854e0b52162c703058a12727ebc3371f453c0e1278f029fa70b0c1f14fcf8586280a7e2c2a3140535b63598d6c9f6f0234047916e9f6b1b540e94fb187763f527d4d1a9039d3e0e0488f829f3f1afc7cf4fa387760e2a7cfcdd311c123960cb88e491c314a44704f978dc646540e7489180b616f2162d1f111220b1437d48ef808223ba571c695046a2b8a7c3c1f523513e0e20d80309efb126c2d0841b0b853b0e7ef85891f5139d692491690ebe3b0c82590450e5639d2761c589041e03ac7614e2b9c56298a7b7c02f00561afc8d4920101ba3d3e9a380808f1b1e341a64d138d42344a7a5c28519893cfe1dd83e49e073f5469c874c9dd712442664d0f8ae214c40cb8d0f11ea15aa687c57115e2159c24b819722cd064e0c98566979300445e4889896872d0c6874eb18c8e0b6a73ec1d91ae52f265e48e7d1e06414274ec3371b993a5e127874c9c5f2ecc1dd8b829c572b341538b0e9bd71adc6b64dd38682374a1ecc06b07b11c1634d870499af14a45784bc999ae2f226e9c3430061367e27585149b0b004444c4d3b8dce1bb43568b9907762f0a08bc6a7022d343e5b483c31659335e14c828d1d0d334e35b852d06861a62662c6b7234932fe0568874991f053c1b94c858d42323a640c3bb07112f268408f031d392d0e1de83bb16412c661dd838925d21bb210ecbb90aee2ef210bc21d042d2bce2b98b9095e315c42b24aaf8e9a0eec7154a8d866e0cd458c4a899df2311a4ffcc851c7127a62bb880e87b301a406c83d906e5257e31f86c4927702840e748e58a62159a46cc63f1a1d232631f8f46918b142c2838bc8905b0c8c41648c3833215aa436cc07090a30b242acaf3224d20de3058ae08fe713cc74b47ad8d6a17c2389c80b1b3d15662908cbf0ab118a647c884e8a033d6c37443198aea1c4a028c50100a20c646188a990c762acc619431980a2140418c8c3b07a31a6c68389e8863301441e88d07067e0ccc18c8501106e1eb43f985770a4218a241bc319110215d42b88e090d4e461c0cc83ad107a447c37583b5230518a6353869b230e320441f883d23c620d488f86291a811fce57888c916851eb6549863b1696232457c43d18632140402883ad07a22acc31d8a8d1526148435385770f590a2e35986990b4a0a2a3f8c6770ab1)) (q (ReplayFast.packedGroup 6 0x1e605f801f004a00ac4b780df044e0afc768830b1dae0a1403c8278844f009400f80bf005a005c0158c9319223e5429682850187178c7f040bf9dca195476783091da200ac15f8ee509e63b7427b8edb082e13e4770801f06123b441828ed3061a3b5c06180bf021600b400b802507063e541cd83911d92063c3a7844f1d9a089c37c803922fd06160ec810b000235fc58983c4813b0c2c768400583ca001411e91471926324403b846d08ee3b6c771809d225900160f28005000200e409f8ecd0e92371c98285c7030a3a0a899ced703ca3b1c0ed91329c370a4c70d51858bb23b928a3c0ef01e6451a8c1c46514d945fe89b8e0aa2eb139476d84e31dca3b7421082629b97372c15f514f81e203b48a3d1471d9541960769064a207176c77250d59db635a62a18ee092df4aec77242dd85ba0cba402c355050500261188d68800f001c004896e8ec70f843ea875b25fa032c1aa836718a21d9476383831d924a5c892810b162509660ec81db1d8e0dbc76b40798bb63b8c06980d1019a01e47058103187e459476f4079845209142f58edb0bb63b8c2e380e101a600e4237829d00f2319c38b8edd100a1d8c76982c304b2435432f841b1dbe12dc24b4e839aca3b6a402c1091dbe00e42e38d65100a3b6a6b2c5eb1dc908f68fb932a82b7079c0ee8ec71d96056c11e8e0a8f97324c648802b02421f2c34c8deb0d660a1a3e5c02b0bc644f414342799daa2174766400f801a003c94c91fb04f10f9e27383e680171f243e5916923d64a6400582788a1b177c2868462987f019c08080de962706ac0d04879810e0c2c936415d82ba3b5220fc41f1ac9158e0358c931922419403a8ecd006608c401d8031083e3b621d2d265042508f68ae8ed301ea0a6401c823b80f21c5490d8ee509e6407c76e41c3847608e411882f707560e7c589823904620eac17f864d0dba08ec1d282f7050200bc015806b03a6068c0e18edf02123a0c61f8878838708ec11c83a500560eac11882ff0dba074c0d18ecb09fa03cc77283ab047208c46488ecd0502171c11d823d038617a477191030ac6382c76e829d0072319a881c23904620bdc76f84dd00ca0b048a78ecb01e645d41d782ff0dba074c881914187d63b52881c2391da2021c11d822500563b5c1cf91410616068466391031d9145d611c8231092a0bda8b8cc91192608f411d912ca2db0ff476a51658cbe3b4a8b0c0ef00f1453e76a80ff229d05c60b88ed4a2bb11b48a3c1731c1545060ed81e51d96056c7634e799cf2454a03dc07b052e0a7476791c31d9944f61b18ed4a273021c8d8513782ee3b52660ccc11d8d44ce0ae8eca99c3338497551318c9644fa7eacfd51a7238da698cd31178144b62a4853f0d314496075820ea2432ecc4dc812f15b144666e98cee832715c40c951178e4a49243ba454d8d461532881d2750edd380e0718e02a1fb016409d50fb83be210a827cddf1b8e0bfa742c05521453a0600684529cf7161c70480de9cef04840d042919d020a448278e771d020a448278e7a85233a0414d829d05223a1273bc2951ced3ade23684651d6d22b610591a2913722b487d8615113543ee30988ac92bb190c31c895ca1f3141c2c850f5825e3e32879c7770eae06d2878c6a7235d43be07a81fe916322c444250ed8116023c36886d505fd242634e8908a1cb193489c48ad9266185c45650e18c6a25a26ccc6411b312cce19b8b32842b17dc2378214a09f0a5c14f829d209d2f761058bdca1bb49a480f4f798c923de27dbc33f1f6d435e047808d067e0e923c0c68b0f01435676685ad1db13d6e9828f5aa1a7023c04690cea1a3023c04683ab0745433e1d483a2a19b14a42b64ccf8c92333a594cd191652134a82ac6490b793eee31c877298e300b42978c7120aa15927b5c60f1ed522ee26b84d3085211f445d4f9d87563e7415a8fba9f3b00c40cf8f9c81f70bfc07d80b0a19318d445245018776140479f433b867604a41a750c7877639c67388f3e9eab32247aa8dfaa18b1e7c3fe491192222bd285dc46d08e642ec6f44f5588da37a2488c43715d5054e34186db004e023c00a808b1f6e24440a94def81de03b46d04a998d5637bc7554a5f93f62c041288a5e94933d545248a98a18719d41a650c18d46188285fc1991d510f1e1e3901e864f03d419350bb9bb6016c85150b9844e42d61828278a1672f4409789bca163486c3de50af898a31b2856c1e50e791dae077876a9e4318dc79050ab93b604bc60b50a5809e20e2851c6a31071428632188c0a13f1ad41be42a7866e0a9c1c7509d8d5e0f0c8d7509b8dd249ec8ab5099a12a3f1c1ab90d48f071e0c3c45087876e446c1f18e1585463a6229ec30f1c290dae2fa853d19b20dac34c4c6199fa31827b7c6990bea46847b7449b890a126c8805057856a0e927b7c36b05053dae12a8f6a9d4b192c2df478d8f1a00c26d5c4f91b551c461e186ab0c0a3a943888c469d4b09bc7b74e81a0ae3a947405057a0ae0a4c1479068a0af415c14c90869c9f017c727508386720d3a727c06100ca393a749c29b051a3a4a83fc3030ff100860178027004200641d68fbaa0fb15dc8424f4f9e9e106c040507987860cf41c445638d82158c8b750778d563792839c6490b893d6e0ed80f30e6d19ae31a8f5b0f8618ac25d866b23593d6e432876d0cd2) (q (ReplayFast.packedGroup 6 0xc036896f000e030c65740079daa001476f91471da6000c036800b00023b8c4b78ed1010e0c248d391eb000e037c26c84f51dc2059449c8ec6800f461445340059da64514001c2791db6000c19884d9001644dc70580051d9e45b476580eb1dca13e427980071dc23b74934808911e6450476b4007a26e382c8df84f3000e3b7a002c32f0dc21b740008ee32206413a001cedb004a0cbc26c91371c16017c001896f0582047c36f833105c20bbc7688ecd010e08a41478ecf1daa45441f58ecb03a63b5c07581db000a0c2c97e828905061de40e1876f0285047e1988c931922047a012c00b1db644dc7058c93192202fc76f8ee5065e0cc42798edd03064c1438f802500723b34177811f87ee3b5205fd1bf1dc900962369160801f16a430e400b8b8e19447724001a26e382c44d80010b8e056c0058ecf017e371c0078ecd0072009476d846f0475009689b80bd1c15002e000889b12de172477282fb1db5000676a800125de44dc705806b1d9e0a5c034800b1dae0c3405c400180023b92007d1371c16003c0054001913644dc705896f004a3b7c06f914708ee13dc2798edb1dba060c982871f0002056c63380391d9a371c08f8ece82b744dc7058297053a3b3c6e38ecc800325bc44d80251dbe44dc70584f31dba13dc76d8183260a1c7c27c8ee108ee451c08f8ecf0bd201dc89b8e0b0006324c6488001007600e476c8ecd238608c420f835506da089a08fd137023e382a0a4ced305ba3b320a1c1a11d91048e26e846510a1042e76d8ecf060a01948a384d91dca13cc27c8edd1dc2022420b81f9242e077476581711c16407c982871f00f903261878ee509e63b7427c8ee103f2105c0448065228e136411882391d9a3b44181815b242d02f605e80c389ee3b9205ec0bd12de23da05fc96f017a4cf2002ced5017e3b4c185808701d60d541b380051d8e3b7c674810912de136499e801f1dc902fe18582a3010e0964075835500d6017c001896f061e02fc14f82991daa3b8c766876304621364061812300ee032476c805b0215048e26c806b000600cc01d8ed902173e0c8118edd09c23b6a061c3e10e2a030c3d2838318a10326234917521a9030e001896f0e2a1c6c3d287610eca44945898ec8817f09641aa8ed3229e000c4b7913d1dae0f8406180bf1daa0d9c1b483611d8e158c0c28a3a81873b5c768808d1d920e9c1c38896817f09641aa914f00060e0c19f8c510f4e032c38c92510ac60dc476340bd8512042476f8ed5000b0d541b3836306c23b1c0028ed681733b1c0f28cc080f7106413140798212146a007c0eb02ba3b2a005cec71136453c76991471dbe25bc0ea8edb08de02f405c80bb00f23b840bf84eb00d63b3c06485c9001e002c22a40799d8e226c8a78ed3228e3b7c4b781d51db611bc05e80b900f601e422c806b0b923b3a03dc46f0f924c148b4871f02860fc41aa800100f501e64b780e1228e3b7c44d92d11dc9009e2ef91710509009608492d0803f000c01380150052024444d8edd1dc6138476d85d91a85000e0018edb03be3b2400f84e509c23b840d28edc803f077c76481491d8e01e4085801f004a25bc05f8ee11dca067c27c80df01863b7c6c681c51d9609ac76940c38186048c76540c380063b6c0618ecf22ba009400f8ee5017e3b846d58ed3047a05c470587470b8e283a11ecee501863b3c05f8ee1003e00940918ecb02e236ac70582931da5048e772819f017e3b8411e81491d8e01e40858e7c818702fc77081df1d92048c09081491d8e01e4085802b1926324411e8ee50186067c1438355252e07943e58ed6847b007c012896f01c2451c06f84eb1dbd02fe77281491d8e079c03c810b017e35cc0cfc1df1d9200b4015808701123b4476e84f3057e067c9a241df847a3b4c8a781df04f31954772423d9dca0524763808500063b6c03c801f004a25bc05f81df01be042476f84dd20b9077e77281491d8e077c04280031db6018403c84d909e613b439b8edd1dbe4c1420b81f908a5001e0c18edc80070524763800303ce35a2001c1491d8e001c11e8ecf1daa0d5c76b835512de000c76983eb07b5000e0a48ec7226e382c13c85c700f2042c8a782931086000a11ec23d000d09e6016846302923b1c03c810b09b213d427784e91dc23b7476f81e70112451c6b9400782923b1c03c810b000e136427a84ef09d23b8476e8edf03ce02248a39296800f005c0038edf04f2450c705427984f23b4c016846302923b1c08585431dc2079c09f9169229e171c03c906b1aca3b3a13cc0071dbe00944b781d4800f35a48a3802d08c6171c29681491d8e01e40858c931922079c26f9297010a001c7648ecf0242027211ec02b1009047e14b807c819325bc14a82971da630fc70540bf803e00944b780e1228e037c2768ede813b17942f6869880f33b9405f810b005601e427684f709f213cc76f8edb1dc23b74064828706aa07e404e8ec7085645ac80f409d805602fc06482871926324408e811f06e20dbc76b8d25013907e6236917e819301e427b8edb09e63b7420b84f91dc213b476f80bf0192042c0168017003e00946498c910b8e176c771846b08aa1f1491581f907063e540c780c302463b220fcc0790b8e13cc76e84f91dc213dc76d80bf021600ac4b782bf1da20c2c76b83dd03f20d54113c7c71d8d) (ReplayFast.packedGroup 6 0x221465d899c90ff154443f823d0aea32a40bd9015110b1e8c434c8691c7121fe4cb812f1c2e2d522f6c2c1075e0eac1d98889067a0cdc47085290aa21b841f287b10f6e463c95887db069e4bac0bd85670aea16342f6812f047a265a2f6c23d16810cf647082c1075e0eac1d98889067a25f455a820b1576086e10d8cba867b0b041d783ab076622244c688e105820ebc1d583b311120cf43708b071316082c2f68575195205ec43f8fa28bdb17b444248e1875e238456c83af11c22aac16083ab076622244c6c6af07861b8420091870aea20fc65492b11d85238616083af07560ecc4448337131a2cb48908b43145215d44704a29875e0ecc8908b2d066e1b84654817b1a4241624c6c3af05820eac1d988890dc214a446a898f1d422c9246ac6ab230e20fc41e92b1223e0f0c93088d5232522264448b5f157a267c0978e1722b52226444897f158e2aa41de820b19422b32444ca29111204bc4c648899c2e22245c94a2994622c524c6c9a314522632444ca33066a1abc7068889135528ce58a8e17164128c65c189a31c9a2dfa514c12f13560ef404c4a0f8c6a4a4c0e2423d876e0cf411e8884936718d40e248e19e72464a186caeb138a2dec5d488e117fd0c2e186830b20f525be1228c9692ab278c3568e1e927306b479f48f787761002479c9b3025e2eba470c20b166523662a38ba51951235e4ee81c518763a8460c48d582f6337244bc68b0d06225a453c68b112f1a4434b8dca834306842b544798c2611e21e9c6ad07a505961a1816490e70764995485788d63ada428c49118e1210e31a862c85ab18ec16a402b85323a4a00ec02b0039206e1d88d4e9033138482f480589ba460a3f8c1011cf10b1691382c48f97038c82d47c78d66410a3dac1ad2035005601480148f4f03f485747a5a10a34ea169c69f05a51dbe1d68fda8ecb14a45784763875e3ff231bc63718890fb631b83ec8ec318dc734474f8d422a0a39bc6351dcd12ee31a84ba803b005c6874015802a0072394c56f1dd51c7e35f88e08e3318dc729471386823d42379c4e9103509d613a873c8d131a6c3508afe8d03015c8cb46578d121ca22abc43718c1069629087771e321f5c0d285568c470c3c27e86668c3b17a402845ed9a3e3d622f4c64d169d13d634f843110311366326839d1cba3e520e2cb0f0d360714574863f10e62b7a0e2c6a709ea1a6c58288d511ae17a441f883d25fe447c20f907d0dd2298457e83b50a5215bc4868ca90aca124426c81c515960f0c55c88d10b3e089a0e2c1c51f3913d62ba86a709e917a670e8ade8bc74c1409141c38762070a2e7cddf073d172631f8fae89eb13d458745638b3e4b4c2f744f5960a1e6c56f42438502090a26ccb0912aa401a267c1810c5111666c986b888ab049c736444f8c823c72215c64d1949107e320876888131a8c7f6421b84363cfa1fbc6351b910fae09781b487bb15bc3248491087a13521edc33f024240aa1e9c5990b9d0e9e0ee81db22ed064e2c28192872b025c89482da872318f438980e686e3188c330436f810e4a7a1b6cdb3207e173a1b4c60115f5017602e837886cf0c8c5ee43638d3e32f21adc3cf067e337a184c6ab0d750bbe28388d885d3095412c429d8ade234213cc82b0fd61ac212cc6a10eda1b143d48793218616ca11ecfe710c221a48c792b10f724bd479f88571f4508ee77c8cba847346ec498422989ba31020e2c43f0c92097405581c50756067417f93430601089e35188d31f3d07e627f85792245075643081a7a5624c343f8838a834306840d381f70ac9072e0e581d51465077e015802f19d6333c22341d59462072c2188a2883970e5451841c589ae15bc9a284ce83870dfc6ff41a589421294411419f89c636220c2c05f05d1060e0c181851cca0a3c80b418585320a347304183a022397c149900c82ff18dc1ad41718d4244ea0b2cea911fa0f3c08e8ddf06f9057630a8de50646326a0a5c14b067e0f4a0adc3b3039905261b0828110ba3d3c6f5841e82871ed4331411f8bbe3462085c09109e236a2082c63f0c7a2fca064c6e10811000e0358002818704bc786853a817f192c2e140bda2c6250a05cc42908fa2bca013c1371a59009634f81ca8017193465f4007897e3dc2002c6d31f6900060008b891dc9000e118841e8003001476d854b000a3b6c00580011da2023c0028edb00da25bc06f800501863b6a000c0bf1dbe001c0028edb0002000c7678305226e382c149914f00be021c89c926d0b8e1c6400f8ed9083234d4772401f807611cc8b0400b8a863b1c0f38ee0800f3b940058ee10002000c7678305229e44dc7058293000e02e476b80051db601b400f8a6e8017001476d806d12de137c2718edf249a3b72003c0050a963b6a002cee5000a46fc76f400580063b3c89b8e0b00020a4c18284dd229e11b437985c71dca113408586568007000c05f8ede80070004187800322ca3b8a001d103004e3b6c000896f050a032447b4001a26e382c76980011dc6000c0028ecf0bbe02f2002c0051dbe3b4c001806d12de009400384db0285001e08f8025000e3b441848087226e382c76a80051dbe451c769800300da002c02f896f24da4a9c34083550662037c08283eb21a5050e66d8edc823f3b5476992ef2265009676980c30005001e89b8e0b000e0a3c0a440079da6)))) (q (q (ReplayFast.packedGroup 6 0x16422d6c429017d145e31a8f1c85e30eac2d683b312fe2b1c1d785170d36174c178850b157d174e1d583b3141d16b61d583b30b5a04bc4b586151e3a18d44d445ad87560ecc1d7851707560ecc4d18b7f0416284430a87711fd5145e4cf8abd025e2d7a280c429048a02fa17acacd05ea26aa27fc181218d0fb631a906c87d70c8c6cb43e5864625da1f0c181181e04bc57f43db8ee20f921ebc6351ebd0dce30483fe869718fc7c643498c6a3e32174c63d05d10cf678e863517610c363138bb085eb04bc5c14203a2f243f20cdc0e31331048678688ec81ab3d5c1f5409d813a1adc35283af07560ecc06a82c10242344c0cd86e10ee6213c3d89291040649f42ba8ca902f60dca0cdcd1303360bd474f820395662d0a0cdcab315b104861d5809d0d661adc0908b0716062b1c3cb8ab48243027435b83ab076603545468121134e43d45bf4121813a1adc1d58a8d07660354359812121ea276c4eb89970e2225ca090c09d0d6e1acc60b8c1316821c4451c409d813a066c37085290ace0ebc1d583b301aa15d41608d13040604841dd89568243344c3b491810241066e3708529013a159c2ba80d50d363a2a04ec09d01aa2aca04ec3ab076602742ba817b075e0354160819a84a70eec427927d252219c47d142039726456c4d58acd0416080a0cdcd130ee61da4427877710c24604948875703362e4c8ad89ab159a231c5c1419b82420eec48f8fa28243448497a8ad8813b1b841d983ab174a23340cd85290a9e0ebc090834b0139048629483b307562e942a786e10aca39ac0cd86db0d9a2334389842100da2c4473b81211ba6229c06880ab04a614a42a786e10aca13bc28d42f59566262a129c3af0dc21b7c26b8331206e0bda0cdc5290dc215941d983ab174a153c0cd8e6a83d73f1c7d685ad1f81066e1d583b30a520bd40cd81eb01a21b842b28ba50a9e1084277817b01aa1b6c366830d0bee174c1a48237067a094c6f683d701aa3c721ebcabb159a23a49304253875e0eac1d980d505821a84129433d87660ebc898838116d643f40bc430d8dc20ecc1d58ba5119a0ebc29482f5033615942a7842100da05ec06a8b110dbe0b041868ded067a094e37083d7156614a45c98253182d0f5e42786c525221ee41b9cab306e62c845a192ea86e749848ad8f3113550cf636f85290dc22c442b283b307562e942a7806d08420bd40cd88cd061a0ecc1d583af067a0eac1d783b307ae2e9406a85290db61b341c08cd915662aec5708a010c224262186cccf0b3e394481b85bc85eb14a4370856507660eac5d2854f075e1b6c3668e770d320bd446685dd0b3e1784186833d910a2b22186c30d070243aa186c609106d0bd629486e10aca0eac1d982f50db61b3473b86990b2611f406a86a1109e1e2c559862b18410bd635086db0d9a14a41d583b31cee1a643708ba502f60ebc06a82530ed24bfc466859f067a3674350812f1c8226aa129c6a1066e43d412982a9877623a49754253937223544c7423da0da200434f84310a0634442c881b31181089e1058f3e84071a843fd405d8d2a01720d0c25507d9060e0978e28823f18d45f640d58f42047c2a186e107560ecc46c8575030605dc72781170dc20ebc1d583b30c7e08f408f80d5034215d4361852916220b0449882270b26167c1018acd13162b64583830d1619080e10189db137226ac4f289e3138225dc44689cd066e1ab41dd8b1912aa1404375881d05520aac1298207041a149429184ff2425080e10182f525ea44840978c1f182e0c36356820b0a010bd65c9915b17323d6468f8d8684071e243c8911f0fb6080c7ac8d871785080e6c38c34834306844e28bef15d604bc18641a1913a080c1b98ac081ab08f429483b307561b8436d802f004600b400d85a103423e0c06a871e840715d447b4183823e1b841d583b311b216142ba823d0d6e18fc2948b11075e1b6c36686df07b2060c34a8e7706820d0c70280d50852106c87e90371f06089c2df804f0bee05e4100820305ea2dec4e280c317dd0bd617a821b06e72dcc75089a085eb0f845d140d58d2a047c2ba83ab076608f431f85290dc22c441d786db0d9a1b5436f85c3048a0bd412e8dd30b7a0f742fb80d504072b3c5608aeb077645da06ac3331cae2ffc5bd89c51752082c06a418398ee017208fc7a10bda14a43708565047a0ecc1d58ca9174a33c4210806d0d6e0d5431f8b11075e1b7c16088d1023e0dcc1be82630d2a374c73b83db044e09740688517066244fc0bb816f00aa080c0c18ba9113b2e8c56783e19d4226b2101c65d1e523efc7bb8c5f204d060e46b889d03060f844708f848307060c73790351f4a080c80e48e187c23cd462f8fca91af3ef47ba8f2720264092468c5290dc215941d983ab19522e94678842100da2c4436686df11a231dc8aa825d1ba5234637088d0911331ec7eb47a187661e8204ec6db0d9a02741be488596162c044c38ad510ff082c10d47a18c7a18d446b45ed87561b8465483af0695100665d9120867b32ec5cb423d87660eac1d782c1111223841dd82c1075e0eac1d98889047a0cf45a0898d182d0cf61d988e10bda08f416083af075622241058993131a273211ec5ed067a238416083af07560ecc44485290aa21b8443f820b0f424bac0bd85670aea08f4200899c8f430ecc47087a125fe) (q (ReplayFast.packedGroup 6 0x118c06b80c583be0a1a026c04f0802002420c8447088619248aa4041809e454c20c86b7009e428c03380cd01a6374c231837705021794171400980ce0134118854d22a60a0c06680d31b8e1ad400484010bca156c20c8dd30062051c0a485d722964462004c04d22a62e240b68041028a00240bb8f2e801301041049045018a010409f804d028a08c41418dc7099600241aa8f930bda404a062c041027e01348a9823105060d540818209028a3cf4820816d1f1e154c62f4041809a371c11882830996002409f8041041208c4026828306aa454c08181450aa61972020c13f1b8e08c414185c70412051402080c502461f248b4816d06aa00040be8f0a818b01040a281771e590106118804d050608248a980e11b8e171c062813f09ba132c2ea86b506aa1534041804102da05dc1738d231ec2043494b81e503ce40c41b5903a85cf13740ec9297021a3dea020c12300821f142d4928109f60b045b1413f809a454c6e382310506132c09f86190b8e040c0a282650b5216ec7ef8ef11fa20106256804108ca104c09190b108710b8e8a585d6827f058c0bb8fc2818b1d0c0628303009a454c6e3806704620a0c26585d50e3a0b9c1718c49028a15342e980cd067e175a062c71d018a01348a98dc704620a0c26585c706aa040c10481450582189c32e839902da09947b385bb021a40f42f1813e87330514104804d22a6040c118828306aa0b0432e8dc70b8e05b41aa82650b760e6462f817d1e76178e2f18748873300047c58399024519768258f4502da317c7cc462782c605dc7e446198462053c1414303a1960c0c85b45eda1fe12b47a045e187560e7a2eec4372141175e52d878c8ba72d9c17e45ad8d7e1a642bcc5310a5e00c22adc04d04ca167c82944cb8462132c132455993ea0c7c511455385821c7229cc5d721fa170a264c4c918d9149e02982648a1b1ed47f18074890f14c409244018a1a177c0178284873331ac5b141f583ea0e6473b43e188da1d1a1c7c3a9073d0dbe0ee81e71f4d01d601b80eb00e90c3640c8d49203d0bd666a8c5485e73d4c550863b18750bc6122874c855718fc427421d82f639c2102c7ed11d9069e34e884a83171a74790409d8316027410e8b0715fe15dc0c583ab043a2b34102809d15fe06041d78ad9160e082c15581a71ae90aae56683bb15b108760c583b3013a08141d782c10556456c5dc818122422ecc10e855885570aac0c5809d040a0eac1788b93171a2e0c10582f30f620fa41918a1885e71f9447642f1a5ea1e248c792910f623f5c0c08227184d0aae0c583b3013a08141d5812f182e082c17a83e1218d08ee1dd9004840b062c1d989db075e0ecc0c589b913161a844e0897707ca185c5c289e4831708ec155818b1c4e184c11d818b0556081497a87910eae0bc404e83b3061a22b4179430d831608ec1d98e1713750bce70b92f5231e1ec411389c6840b02741d783b305e208ec155818b1c2e4bd43c492910fde0cdc7c68bab135e060410242f1875e2e74155809d05e20bcc0c08bd685e70ecc4de42f18476062c15592f50f124a447eb42ab84760eac155818b1c2e2dfa155c23b03160bc41d983ab1c2e268c10582aa85e30eac11d818b075e385c5af42ab85560fa45cf87b10ce23caa155cd170cb6082c68b8c47108e1f6c2e9423b831602741d583af04760aac5638abd158a2b0c10588031a050aae04e818b05562bdc57782f10fc623b2178c6e1013a062c11d82ab05e62bdc57781810d361fbc2ae847d05e220fc3a98773036e024c2548b9115cd0bce57b8aef0a4210a429c87d3108e0bc67d08c46855708ec04e83af055621fc56942ab84760ebc0c581810556082c2bb855915a10aae8d187550eae1f9c3db88ed044e2b4211dc3b3013a260c4c283ab12fe0ebc155420981fe493a0c5c18b013a0ecc17883af04760bcc1048aee84772b4c11d8af685e7062c1d983af05e20bcc4c085ed13090bce0c582f10dc21b7c0c0830d15ba27ec30c8f1d188e20fc3f2930d027a157421484a5086a11f45738b0109aa0bcc725430d85e206040c589f7188e20fc986885a855717b44c0423b90fe260a104caed0bda2b42102c38f061a33320c5c2f1031602741d783b304762eb45d589af025a04a41b78205030215dc2ad87d710ce4212102c5270cde0ebc1d989af0302245448b83370d36154c5d8848718fe4bac1c7862705561fec37c8205041221e21b7c3af03160ecc11d82f1013a2eac4d78181175a0dbc41f83b3075e10021b7d30d1df90b4e2c985ac84770ebc04e83b3031604bc4d8852106de0bc419b86df0476091416985f7188e20fc3f2813d085202fc2cf89b70e0a26d2169c5c522aa16fc21489b50b261aa4169423b84760bc21b7c18b05e20ecc1d7836f025e23cc4b6860f04aa2a221b7c3af03162ebc31e8f6b1435086e35486050d71081e18180f106dd062e1788337013a0ecc2ee85e1025e04ac1dd821b11ee32ec2bc88890bda081c106883f109202140c5888325621ee43a8838920fe365a308c59f017d17862ee82f1013a0ecc2f089c70bdb15dc47b45e18bba21fc17845dd85e202741d985dd0bc2302c0c089c88bc30ecc859809d05e20cdc09789cf0a4217846238f1d107e1f9409e8e0f085209142d789d5017e27642cf870513ad178630c89728bbb222417845d38cba) (ReplayFast.packedGroup 6 0x1fb62b78850803b00b400e44878b42121a3f1c397112d050636686c902820bfa3e3c6a1163d175634e87688b5f1b042ea449b8aa2126a26ccb110b5d0e4e1c984d8830b03b40c24111822243ea3d6c6351b491e863068d828f2f11dc85d4791811240a22f6d0d10bd90ede1db8a728dab436c86f846521cd163632485be85171afc704828a80d30c7c6cb40238ae23d240348201014e16342ba80228c9f1b4436a82f88c4f306475089dc8b9f082c74d45c18c862fb21b5c68306d50a86290890280270a84009450f866a43d210ac2150a1e3acc2388eb8898f1a9c37442a1818a167c15085f713ee184c2638ea485430a843098615144d158e0bd809320cd127631a864114f90a8615082450006184c24e84c7038a18ec55944c7848a000c7338ada854303142fb85c122aa18cc21482a0893b29947338a58851714a41454487887a415208fc63f023d015e029805703a50d8601885e514b50b960a38137090d0a1e2bc8564831b0cfc6a541498c6a190455141258c6a18fc60240038006004a08bca851565004e30984c68007053c00980c50bee167c752825d0c9616f472882c10d6a1a8c1aa889b022e05dc0b7817500061a3c32c864f0d7a052462f8cf3093a117c17682e514d622cc09240038bee167c752825d0c9616f472886a31136334c001803106c21f1a08bc14f002603142fb859f1d4a097435a889b0c4e045c347869119de0524679818d0c0d05262a18562822f17dc062859f00263a9444d825d0c9616f472886a319a6000c01886970832045c6794013802618cc5594013818a167c2fb91550b7a016c0a4825f0b3e1ad4143801309ee3bca0a4c0c50bee45542cf85bd029246e453541499136031435185f70b3e16f48aa805b087a153472a814886fb1a541be452d8d2a14b21bec68706f914b657185be86fb0df41bc41258a9a00c42eb852d10de04921bec2870509000e2cf86b50d46226c2fb8cd3225a000c7794149829e1ad466f814906f90d8e097836286f70cfc2e7837a832714a40c9478da2f60a123b8c3b11bc1191e02a81d2858b02d4162452785f2149c17e451d8d4e15dc28e43958c8e0e523b7c74d1a72365a243c197090d1d961da82a30bc114ae295828a819f033c5e34749861e293a352c0c50d4a3c723a3c65b1b7507561e18ff90aee06040ea474387661c760568573039d1c4e09791c08e2338641be47058d3a3c12361c8090f162f3a352c63d0c6a2f8232ec2450cb9188e31188bc8d033aac3ce8245024e19766968ebf088903861d980e086930cd41a441df876a05c2008c01103bd16b600885ac8af300442bc45d78022175a171c01105c5195e008868089b3004426c410b8022042a0a4c01102910a2e008828a8c4f0044662461980224932307c011206d18160088db08bdb00447ce45e5802232ca2f1c0111cf517560088d6e8ba7004450545af802241222d5c0110edd085e00882168b2b00443b2455b80223e0a2abc0111f3d154e0088ad68a9b00446e9453d80223e52299c011199d0ade00882b682ab00440aa4451802229ba06fc01101bd00c600880308803121448442e98c1a0ba21ecc3e305460c3c45942a19be219bc4524043886e1004336866f0542010a190c5af0b56383a06cc0d922ad038632680ad05fd036e386863d0a7a198a06cc0e11025033e2838bd080db0eb448e88c280d70eb47884069875a33e2015c3210b91008e008886b19a20ad42bc401385021eb2008cd85126200ac036806b00d2004400988e706fe32ac32b919919e5004e4948c5b002200ac03680690046004c88e883f231e1f942a688cb019e3a844a18c5d116a0ec410f80d91c5a11442a7816f0a3e14a46968535124e110c1ec80bf048a1d3429988fe81b3232c7508c5d002215d4015821f01b603642c3894902de3d2447f454da23a21143df883f0fca316c2a685370a3e19cc2a981178aea045a2a9c01100da01a42a786b3125a1814358454d802200ac0938e31043e3eaa27dc6391de9132e1468c6888a301b403491c487330eb47fd423989ba114a10dc3b71fa6446a033c61506461142015c3990022244c035806912622264465821b005617dc0338239076a427c19f83bb11fd019e1cc893100222264465821b0c3e00ae00882551256093c45a864b048a244c035806900ce00ac75291550d2a1a1c496837d0c0a1aa47b1421b8732232c49880111132132c27d892d0c0a086c41f918f069a0ccc0358239076a0dea27dc0110d6a3bdc495892f0c1e2b92265c5f712260e6446589310022226430f83230d6a383c0358069066619c47dc4445876602b432683008803190c2ab439987020e6471881271262232c70b8c5a87330e6410089310022244c47388cb223a21243dc8e6707d20914187806b00ce2f221ecc923126a24921ccc06b1fb20f621bbc595111d0dce31a86608443088449d431180b20c42181c3031d8239d4883436b8d2a1a2c348869719b217ca181c44510ae3aea173c63f11290b8e35186c11e3e35ba143c5a3046216fa104ca4914bd07960c08c8483bf0234685417d818a36f209fcf33036640ba020c1770bd6002402084010b82031487540e18efe0b52062c37307f60ffc3068a2e809b30ac2bb8c32808305dc020804d009e1064200800900ce118c06b814f018901060278419080200240338041009a))) (q (ReplayFast.packedGroup 6 0x1dca0a0c165022e05043258e4b019e0ca45b5801302960dfc10f81788297049c78e811f115e26ca0a0c1170c960ebc120859f017e05941948c6d05fe2dac06786b50d46080c6759179057e0504754837f029605e40d1845916710d6e1bf835a8483033c08b864b075e0df430f82ff209e3a94120868706eb0f3c1bf837482cb033c0b2859f0d46045c32583af05f20c0405f8055076f33ac22182bf083a3562121c34104850aee7be808082cb033c0b283b70c3e0ec40a7821f11720aea1bec61f1c9601547f44165819e059408b864b075e0be430f8e51057d0aee1be85be82cb1adc1d482bb0c960c0447e82b50c9605941d48fb7079e0cfc35182850e2216b402a8e4a89571a6c8784179829e05e222cc33f09563aa21dbc37f019f033c45642918c6a232a067c0cf0d56004c51a86ba819f231c06780bf0b3e164c00986ab0d7221143df883f23c6192c45383b30522047c31682a31d321162148c0130d561ae441f869b10a20cd446380cf017e164c41a859f076e14843a48bf7106e2fd2067c3b7118e1aac00986b9107e1f6432588a7076615e408f80cf178e2fac285851c819f0a4444e80ce8af310a400986b9107e478c3f2864b114e0ecc29a813d0ce623245fb83f71c2a210a1dbc8510026229c4638571076e15e410f86ab0d7220fc9589149024e056c0bd92611e8e4324465c63f16f115e62b8864b10360ecc20490ed0332392c67583110af21362463ca851eb922d609788af919e28ac35c48a7914e22b655983f58c6a0fd2453c0130d56229c08f86ba914f004c35586b9107e463c4288f73115e229631a863f13852276282829090a31aac00988510389226628b81c4912f340441f47498c7e3d72148c74906020be40498145129612d45408290833743140cd488f8dc20c022d7c6b30b5d22366ef931a8c5b047c316888b968a30743588a3c8e231c446f348558c6a3a5213ac1e704e9156642a8558903318d440c45ad8bca16b242ac32310a91b0e3619156910710f442548798c1a28da42ac31b14f520de83b8eef06d1207661989df04162f02015c02b21f11d7632088fa8e2718d44f3465d91161da232cc30f1cfd190e00c80ae8c4710dc42a460f89fa31d22fcce8f205914765f5851d17d116565f38bcd090a2f6a2afd0ef0cc510d62fc80da81f703ec17c44338866306c2188435180510ce219843517dd1576889855e8a9f10842a74193832615742ca44038da6100c833448d891a109a2eacc1108622fea2e0c433086a2faa252c6cb0d7e1b240408f4f0949117e22f836a8907075c0ec848323b619622d9c573098a34a47d44097812e3ac2295cd6d0a5600c22afcbcd0a0e2f7a2aec49301bd11b6743908d08da4242164d0511e2e0b2483d44ab8abe1a62252c4d709310c0e151838e800300dc01a8000842b0854181447588ea129423b84711d4d1296757847321b511d68738ead08ea436213cc2790b91102635f85710811113e19f87ed0a9910be22288b3117a002c119808f00b6106c30785ab1c910fd631f8b3c87ab3f5c49c92f480470c8401183b7133607147508b44876f008c1908013076e113c53343b78642008c1db8b3d07aa19245a98b451656004c0e28c47106e385c4248677024e1ee432e8e0e87ab008c1908b53168a0edc59e8b5707ea0f5453343f5802619346238837107e2114339870d0b650ede011832116a62cac31f85070eb90c860098516843710a4460402386420edc01181c50d56004c35c883f231e21243dc883d0f2a4ac410d8a7912862882190c3b70046071435580130d7220fc8c78eab00a20e14457832112860b3c4ba8f731ad630521c2c9b71d422ec2190c9791d422a3a115c08f01163bea011c6ab0026008c35c883d0087447c71c4023876e071401183350d56004c4db87131761008e1db86ab0026188c35c883f1092463c3dc80230d020712011c3b70c461aac00986b9107e21243dc92b10766008c325888317da071454c8245210e22345bc887917ed008e1db86230d56004c35c883f231e20740118bed115e07143198bfd127e300435580130d7221243dc88470fb620fc95883b3066a2a64190824507ea421c4474023876e1aac00986b925fe008c61886430ba9008e31183b7115e1aac00986b9107e463c40e85c1038a190c4ac895b12ba18cc35580130d7221243dc88470fb620fc98692b1231e0ecc54c879d025604c41229087172a008c021852107ea32d421784ab094a08ac37e85910aba1d441c248958ae206646fc488f8086008c5bc48838c7e22ba311c3b700262ec45dd86ab0d7220fc422870d0b922e9c1d9864d015a32c433985b3177e14844418bb68b67202c31e8cfd0c4616ca446c52107ea32d421485930b852226047808b05fd22160a28e868c4710a431148838ae6027435f887f8dde102243cc64b0d4601aa435c14516de0c0242bc4291095214631a86ba9097192489f90728c4709143114837876602b471f481d9e6e07121dbc0130c6a0c22146cf730389086e755801304360a344a183b6843727cc10d8a16903318f452845c18b823062394c649087a1ca2409c69b0e1718d43b9428d8d563aac385828d1e1d2026621844480d71bbc03546238c461112021c0131852010c5fb48038c6a1da23fdc50b06e501ae360806a84430ebc110422981d608a2299c4870a65) (q (ReplayFast.packedGroup 6 0x29541918b0d048a077c151834b187a18d40b887730d8a213c1da87b10f261e2c1f48eab06a60d341008b5b024e19d41cc8d2d10da18c20efc2c7173201b4612806d161a0f6461e86351786077c1f143d980da0f645e143e3980e0b1c5cc8051069630f431a8c35075a0e7c1d18b0d0d2a0cfc0cc8fe50d8a2d6c61687d10f263aac24285010fed0f861638b9900da30921ecc32314a90cae242866a85e31a8441981710d8a080418787931a5a2f6422240c187661a8431f82ab10661b1494882010181087610e812725ea1e248c792910f620f64501421d8ae602b41d98d2d03a2080410e42c7961a0bc43a68793231e0b1a178c06d17860eec1788a030f464ac4163c7b1058e30d2178c24505e20c3c15182c3154a103c17b83b301c2024c17c8c07187a3ffc3258c390656165c60f83e10cbe1c12178c06d17860eec1f187b905e10d5e100845485e31a840368bc307760f8c3b787b1048a4ac450182a30d8a0b2c55282f101c2103a163c06d17861a846cb822713c61b141638aaf059e2a941d9835705e318fc60342c78c6601b45e18d97061e0a8c1638aa507660d5c17c82f1180e2c3435087930d8a18e461e455f8d4233ea207c06d17862c344f186471666082c61a43579e7e365c100830f0e3a11140bd896e855b1a7c74840c18f261152036cb0d00da278c0608b5b066a1164393406d97ca01b406e8c351a52142c32982ad081e2e642af8191219e030439a8c351bce1a5c5ad90a721ee0d5c7ef81fb19a2443c2bb8c2c80db30f45f2806d0abe103c5cc82ad12c630d440f8c2d0ae2402c0cc8697044233442c180de80db157c2078b99055a03045ad847d00da30f46168485180e002c27e8c350bce18de31a86af0aee45f22f3c61714a9157e1da8c3d0c6a03045ad86af161a1a848d743718dd2219438686370c7a426c2af837088b318d461e440f961a1a840608b5b187a18d484e43f38d5e0f0c7b2434b8d422c32156cb0d055a191c552864101821fa45ad42ad954a30f40288b99161a1a84060867916b5030620786d306b62e643a38b0d066e1a8410f83b114aa0fcc06083b5055a2a941a5817b25660e2c12287a3088a257c603434b839a073c09380ad0696301a156c337049e38dc18d864105590fce20783f306fe1162207c74706fe087c1d8840f14aa30d45f2861f0a16185c6df8dbd21ce179c8728512903330e41748a548f77093c52a4747961a30f431a835b1732278c19b8727a1ea307a364c6a1044619d47c644ab800628241de874709551aa640c8ab28d331a8c2e186c90d3112a631a863f17950a964ce812f168d092e51b8aeb049e2a1a051c7270952138c04480e511d61fe4107824b054a028c89545fb8f76026a1bbc6a906ee17ea12fc8e920e1015e02b825e84db34ac13648e991d236447a68a6291d3294c6c88aa088bf220c05040298052117c29548e78d363bb47a343618d460d82136c6490bca09b42d548e18d8a3c2435d48d9848a0cc2158c31b0561235e35a86a30d820cfc5a648d58c2a2a622c6c58d01410b5631a80131b910ac612782d505623a5a1eac7b90f261e8c1ea48d197420eec5b848cd84ba096c0184001800201da465c06501121384936400f88ca1c943e092690826048c21c85c7001d231e02d80551ff92166045809109a5197631e865c900f1a8431a866b0ee6213c43092910dda15547eb47838d4221621b4c3690f061e7237bc4db0942201a272d2372436139474083f0816702cc6f344f989f21bda45cd08d09ca424a457c6a11d3922b659188b284870ad41214027890e009c3b145b78c963ff20a8c6a3087a10fc2db8150914f33ac2d141518a9a00c42eb886f02a11d8e728803104ba14ca246c64b00320974055876288bb117424645a38c96168c12d85c286db18d42858be686871ab41b641518686054244ec64114c521462cc8222906f04bc66185808f5b190430087ac8c1f10a430748358c821eb66fb8a8a8f1f18d43208a788f1b15cc3248f968e93190431a89f28e2310f421f854c8dab226c2e4866312820c3c326862c865b0cb4062862120d11ade4f2812f1841191e60f812f13c5158e0978a3e87232a44097897a81730e4405c87ac855b1e3c3c482ad25220b6c2b192ea8b830ec410f85c0853b15d414e40c98da60322316c08f01160bf22fcc14522a6013c26b45dda31e4ac422a417582ea05bc69645d5832a04dc0e645c1827202a22d6c02f1aa1115697a845525d5169e13083308b03060442d457992f222d4547451d9a0e3c72120c0030481126e41f8849231e4ac43dc83d488b31e34647441d8b5217e20c9c02903250e4e14983928487169c12144098c7e3d0a1f0c69f0bb90ede24f849a872713741f0437d811a0e4a198c0130142090635385810d7508561518bce8283000c78e41258b82175208bcd531aee0a3c64440cf842a05dc36a40a1848204942cf8117017e192c0a080cf0d4602746758ffd00aa0edc07d82f901420cc2143c3b308110906092859f022e02fc06780130d820cfc63b851f0852311c41f87e50a6a047c78e41658ab60a1a092c14100260594377824107661024623883f0fca192c78e81250d520df42148e4a86fb047c09e90c90c7e2fda120ca851e39080e09c864682cb004c78e811f1366049445a86a90c7e43244e1405d8d261a3402e414b950a) (ReplayFast.packedGroup 6 0x1d4438a871724364a04229800d02163ecc2a39093037a3fcc0f181b11a2a026c2a8849f1ee106f6846813701d200ec7b6803d00ee137438a921b08a600340858fb303e60244069909709e6037a085c72b22d2034c11483f12032042c84941119a1a3c5c09b841b211a13740278443093e00ec7b6817302c640647d9827f03b204443904137883613f401d8f6d08da013c686817308863c5c80c8163093e09fc88b8fb280b3150c0699093026e2dac02c413789de034c09b914d0aa206f41f39090837b00ec7b680d309be152c7d982750b12140c0dd90191e2e06f4636413789de034c24f84b7097e3c5c0dd8fb316d604da0ddc03b1eda034c0f3873d0e820044940827f20310166743803b1eda00dc7f981bb093e12dc25f9091026e3c5c0748fb30362016404d41bb8836034c48284430882424402d80a10ab9028e0ec803b1eda043403081b3007a02240698d5f0eea1d04924916925021cec3af827f0266127c253908b009e110c6cf84112126028c37e419f82d21c9492481bb033e3fca0ddc84d0171067e01d8f6d033e151c0d7c7751f65067e01d8f6d01a6424c0ee873d1f6607cc30c418789ce034c28a416980763db424f84b904fe3c5a0b0d0211f6505662aa8d14829b226c06982fb212d04ee3b58dd90ded04de2a5846c82271f2c0718b168223486c91b8453001a4a6202ccc59109900ee02c908b02da3a1c01d8169203203ac0ac8fb3024e04dc03b87150e2e48dc3be88730ffe003408981110b523fdc21d849f0a6e144c3e99091108e44742ae413780b2422c0698161112604668a2909082231884062909480b30444846816d1d0e01640b4815920323ecc114851321210166088908d1d0e0464848805902d2406202cce87098a3c5c25b908f029a11bc84a84e1082e418c74380e3006a127c02c87c52502026c0d581af16c23fca08cc111211a05a480c822902b23eca088c0591ac2358c41c811121fa046c08c859f1ad9046642990968223016420c8443107215cc7bc813700b220e420c80310bca016441c84190886009c08c8ff31ac2358c0b681591d0e3ecc088813b046a44b209dc71b01a64144832832f2101046602c88390832110c32480d31ac2358c0468119006217940c390190a8605b48498e8703ba04ec0d58573037e070478b8b290dc600d429f854908c21b1c32b82c90a36246c2c49090830f04640dd853882c311cc0b68e8682ab0b340cd414d882e13847f787ca822b127c22041098f3e2d8a06cc5432119034e0698655212d035e06b8510819b033439240d78fc2033693488048173058c7d940b78a86424a05ac5471f6502962cb80ad117613f405c408f8636094430680d88103042c0aa800a805b07441518e4280130eec40340078d1a009c3258007090e3a942de80090cfa13140a287030e62197c20340098d9a00245b7922480131afc004934509e60aca004c081058a21740c340078d820024003825b057d001e360800916ce009c43788710d9a1afc348868d0d0a1a3c3258699087a21ac8308007060202d471282b2800f1b045b386e500c6023c35f849f000e029426282df01021cbc398870309b603d418282b304c611443968733082e067c0f18c4c80131a3446986cd0d7e009c325800905fe02dc133800716de020405a83b5022a373a004c6cd0d96192c2dd8ff1005a002417e8b9109ae139c08480de801300243838081237e181a004c0cd014a009c33e864b0d9616ec7f882c1099a00240a286bf22e6499c23e90610df61c0c398874524721b9415984dd045a13cc302840d070e07842e840cd819a05140a640cd804e19f4325802d014a0b0406680d70d7e1b2c2dd84cd22e611f40049267028a1c0c83086fb081a1cc423f87450dca0e1c26e8f128013486400482b281af1b2c2dd84cd01ae181a0a6c4830d79035e35f87f2805b192c36585bb0d7e037406b802d268a033426640d78c961b2c2dd8ff1004e233406b814d0d1a1a3c3838427089a46fc268414d8b76058436584cd08fa10840a6886f10e216ec33e920501ba034435f86ff03f6115c92787450e46103472787310d7a13747ad880482c307bc0f881ed0d1e1a142a7808081af16ec365864b09ae03368df873f0565009e35183b3015a009c0668d2d0e3a046406b85e921ca0a1c3c68f871bae037425282bf1159035e01386ee819b009c05685730766192c06b88bd10b210f406681d1101223340ca8e49188622ca066c64b01ae22f421e857310b204dc06640d78ae6009c05683b30c961a8c59188b302c20af2066c027119a2022013c21f015a035c0668d2d07661c7408c88cd07ba097412d80270b7616e43518af307661c746968119117a139c30f80791166077c28d8e21073a14aa0efc6c11c8e46aa06bc027019a1a8c05683b30c96038410f8d2d0e3a04642e085e50b8610f401882b5047e187c06b91a90b66391c43a40d78ae60a2a013c027019b024406680d70a36002a013c21f004d01b610587b90eb20fa432c8dc080d72c3422c806b0c8e278c60f869f00da0b1c5cc877321ea30f443083330ce21b243b286e880db2a9403589e3183e2c3461e863b0f76272a035cb0d103230d41f08c070a0e0f641638b9900a2077c151834b0c9630f431a86a300da0b4c0358c2c85a71ddc3e88485095e0b4c67643d980da2f0c1638b9900a2))))) (q (q (q (ReplayFast.packedGroup 6 0x182430a84aa806f09842ac825f0659004631a8641153500365118ad905d22f02000c00d2126000484580111d0e0114069805922d21c6c3b58118801b150c0224001808a000403d90968003011400690190002423c01d8f6d01a600dc84884e9007a3ecc0248f170a861bcc849849f03ce01640dd87411fe648ac0ac4049898a241201ec04509d2425444d800d2032034c13d4037a12a01140069019006e3ecc0f6814c806f0044743909508ee00ec7b6803701de01dc38a923700790116006901902be4234000908f082e13847d9804508b6325484b403d821a0fc442690ad21263fcc84480d30079011601d8f6d021a034c3e4916907e2213485690931fe6422401ec08d08a2425a008c00d02e64062006c011007a3c5c006805f110900360068011212216240798001211e138c0ee808900763db4024926d198e217c93a81ab035a3fcc0228075011501160088045211642440798001211e003427181dd011200ec7b6841900c2022e7918fb280c3034c008803d1e2e01148458055015e0b04045811d1c322e9401885ed07060e6c11282af20f501260248fb300c2152c03ac011211a01d40b1846c80eb0004847841724d2004411c909080c3004401e8f17008a422c02a808b001a42442c480f303ba15d4000803b1eda034c3af8211042606ac0d68317015e13247f9908105be0bb408e8e1902ca398c2b2404980220034848858901e60774069804921020184924875f0749018601d87751ed9012601d8f6d021a003400890910b1203cc0ee831704261d7c92483f0808b004401e8f17001a42442c48001211e04ec442401180ea422c0068001211e00ec7b680111e2e129c13f87252502492404a8059211900460228075001a0774000908f00763db4024908d0022232c0519249016e224a024c0450002423c00684e303ba02242a580591f6645a403080490ff1028e022800d03ba0004847801121ba232a04ac0450002423c00684e303ba02240328011198d01260758884808b02ec01d8f6d00ea422c0228001211e01247d980951d0e152c84688930199025605c80498002423c01d8f6d0eea025474380a3009102568b4871b017600ec7b6807521160114069806f00ee45144494075801a077401d8f6d016a02547d98775249245a43af871b01ae02ec10783df236a3a1c063807481af003404a8fb300763db40868001211e138c0ee80891ae609ac075908116de3a1a04ad1b5012a3fcc0f9808d01a6037c2769096812b3a1c075803b1eda017c05a8001211e003427181dd0112155428687b50ea202543fc875b041e0f7c063c3131646420205bc163035d02d601d8f6d035606cc3d38f16801b424c2a1800d016a00f4024846c816b424c06991588093051478b400d801a424a01ec03b1eda06cc01e401181ca03ac4428f16801b150c8468001211e00ec7b68547203e031c7d940018002012405b400180223c5c000901900763db40d9803d001a422c0228187093e067c743889302250126000901900223c5c01d8f6d036600f427380d300b21d0494081690a290046000901901ae424c0ee804909724244000901901ae424c2c480b501e6130c260800d211635846b180e30356084c1ef80110e2a1dac74392c5013a0af206bc0d701b1038e000901901e6424c05a85890421035e0009019009212e4848849f00763db4006908b1abe03a47f98085021e075c0d6810b0222035c071809101a6037c0fe908906160c1c84082df0c860ae2088c03b1eda000480c80e91fe606b40eb810f010a035c071804909724244260849f001a422c04880d31abe22f40e683ad0216037c0fe908923de0c2a085c46509ba104c03280f3008a1f5493692130e721ef493481330872048c126865c81d3035c071809101a607dc06f40d7809212e4848800d2116119426e8001203203cc24f90930b12035a071c04909724244006908b08ca1374000901901e6127c01d8f6d09e2123c84980b503ba16241088511035606b43ef8ff309ca38647d94049830e42440009019001a422c01d8f6d0092150c2a3908d1f6613742328a6d018f45ac3ba4049800240640c3909101e60034845909303ba162405a821103560124743876b00221c5205ac0110eb5000606980011e2e02d427384b90a3102d6848800d2116004438a876b02e63a1a008c00d2116486c91b8805026e4232000c173012600ec7b680d31d0e038c07481b11fe60004277801080033a1c006908b00763db4846889300021c5490d923714da031c45c873d016903a674380e300763db4006908b008a034c01e84e701d2224c3e6811281d300f401d8f6d001a422c02286f30a86127c849810b01350036686800d1e2d03361e38076807b4244074803b1eda00f40888e87019a423c2518d8b02261c942369249026f150c02c9092819b00340664111819a424401d8f6d02e640640b18fb3022203a401e8160819b424484588df1d0e033409b908c819b0334477416189461dd462c809a826f03a401d8f6d007a150c84980590e824a04477809b2116127c02788e282230034847410b8e4a492402cc03b1eda152c0b0400d883600ec7b6800d00b2150c2a590931f66079c39e874122d24a0438d87cb1d0e013c0b99019107609fa006c00d212212dc0c3400d801a0444743400d81d204dc84684dd00763db401e872b00ee) (ReplayFast.packedGroup 6 0x71a10ac11d0d42098c4e0815903422e843b687c30d8a1e4c3dc827916e20bc434083b5166e0cfc5f382150bc109e613189c103422e841dd821d04f229fa13ac82110c63ad45e7426b84d60472131c2630d4206845d0816506ce2f7a0d0cbe70342270457086a10c6a1b143c9827516e2400c5ea42758342270457086a10c6a1b143c9835b166e3dcc5ea41a183422dc413d811d17ce014413a80c5014509d60d08b7100a209d45f3427b97ce06845b88051004e06845b8805104eb09ec13a888084f72f7c5e68f1b17b506865ef8ae102ca09ec5f381a1004e03fc5e6427b83c229fa0d0c165066e047406281a084f33c0c0b241598c7a056408e427595c21a8435f85750a52160c2c2826304f227043b9827510c204746c3806b016a0ccc87a8bd484f306642b882210bc509d6570826b85d20592131c63517cd096631381c484a3004c75088988237044408d89d4849b044450180e28493190431a8a72848709143b9823f93661d3414842398c3e3a9209ecf07027a15120f1c1e3022106be00889b3029212740d78578841f26cc733885480631684728864b119a00c446385c480c3295c0308b5c826f04dc55641a3841e167c19f90d70d821a8c0d185d6845308a45d98003067904fe07a84df027d08a60118bb28137095c04d41e18c820782107c25b048507de4fc81c10389068e12e88d3014101ce0d180728107020c42f4185810606120f5c08306b1075604192128393020c81c41a381061bd209fc08325f9043e0418700821b020c2e541018106476207fc63f0d42141c11440af84de02ba072c64b000e0aea054c9df186607545cb4097849e025a04dc64504b101fe6138bdd177101964e88ea11819012e50e831d14ed005e320820b1a4d001621084250be900060b6800100fe03fc8178101028a3ccc7c0800511d61c9492481630eea3f1a002d0bd1e660b0416688771a6641ba000c1451e66454c927804b20de3e0400090e9021a1c943af816302e60dbc817813f01ca12f4475820f265e42f2000c09b028a2dac8a980170096043c0008dbd00ca439c0b98fdd000a07242b980a90c3a07dc36f91a90ac21352087cf8102e604fa000c0010137150c86f4001a2a62dac86d8033002e0514799841302e640bc0728001200207dc0d184890aa2438c27084a70bf6122a000c083028a3ccc8a9801916d6436c0258f8100ca439c0b9902f01ca104c927906f0066043c0b18fdd1f8e127c809809b06aa1c84378828300010436924816320423f1a032c08316d6436c209806522a6012c7c0924f20de00cc0a28f33095a23bc232872502ca1f0421c816303d6092408686f8846b283450089770a1e28fa116c563140108a644f8f251ebe20a414d8664831317dc05d414d86660532046c1270059022634f86c4810f1804558408585ae346c67b870d0311020e0448083230e1a9c0444083907e023404484b312b6021c41f808d038a20fc1168753010a020c31f8229110e32644a24229804e24f2043c83f010e02368f1880c810f0224259883f0ef6020c043895b117e190416c82450142251404292b10ea6020c0e2822919320234443422d912e0222114c1c51082242a044c8db0d4202240438c6312cd064e110819284274c1c180421196b230cc61583f3172d0836018853d20ad0816882910d08e63b120fdc6c51f1a1e4c19b83531432093c53a41f38e263ffc0138ee883e3332466586e283db154c1d040978636025a0f1c74d01c50786127889e83bf190401e41d98d4205c444f86c5061e09143d18fc505f1075e2bb895683830c8c16a41bf87861c3a0dec77310c238e20ddc2050f3906ce2d2845c83630eb42ea405d8d0e01720d7c5ff0ff506b6300827880bb19fc02e419f8c7212ba0c6c641193d061e16682cf096102ee360859f0d46192c72880bb0b5e14ac19f80288087010c3c441698d3623820b2ca2f002628bc62392ff0d36200c516416197420c7c53f41598c8218fc53f8027179905361d6839e826f047409b85f7029a2cbc59b8c4725fe157a0a6c11d02b226442fb8b37188e20fc8c787e5029a091442584291ce62cc20a6c991029a0d4a0acc161140904de5028159166204dc0b0c02714ca190412788e7166d04de4c88137025e272c1568245085241ca0accb2f140a18fc3cc8b36829b04bc598413b8d42107c1278d80826f18d459a41338006311a08ec6a517c5046e45a80448233166427d4111838a04640888b06823327ec5838ab50d5621ea089c6691c7904464d98140821726cc68040f392123d7c250870481df046c34a86d10a7103ae36e864d1bf103a6243876281c701140718b6d01d22e4c3098ac7116a269c3a7863f0c822ddc0138a7081d32b1c074824501c628541278a71004e02845c940e9934e2e4c0228013116a2b1a071cb8f158e0ba450a40e1991203666f484691bb5035e1748a4681a715dc41140cd87da0712063c3ab031902f609782ac817722442df40b9854a2aea05bc6ad1c7902d63518e5a815f361c81f83d2814b0eac180864f01560ad401840a38ae619340524095841a403c2c8408d804e0142045c17b00ef0ed46fa40758c6a0d92030c26f000100b62b983b3015a00b4070405984ba0d82022cc1700260112024c0030a2d011628b8c14807b1a8405e403b877a38f201bc0370a3a00dc30a8609143e)) (q (ReplayFast.packedGroup 6 0x4942c48d1c806736d4010803308ca36b2019c00f0db21a8c36b804f0882111c20d814509a500be0818e32803f008400786d90d461b6c36786d7003e36bc233846b1b5a36d40b6817302c611040f88d1d19c6127c13880d8803f008400786d90db61b3c36b84f7003e36b42388db502da05cc0b1810303e2347467185150eea127c3a0928104fe0514653401f801e1a8c852400f80be00bc03c86a30342171c0078033007e31bc6be8d5b1bde469c90a871500fa0fec00f403f8066003c0d085c700be00bc03c86a30db61b5c01f82610a4e089402d8def00de35c485a92150e2a01f41fd86211bf501be01086a30c421e5a02dc6a3005e0382019c05f0d4600cc02d8c6901da045202dc6a3053e0a4c037403380f21a8c02f8d5b01da007e3108da6801f00bc03c86a3020e09841198d790582313c02d800f1b4231bc65180331b35003e00f81070466313c02d86a304c20b046bc805f005e003c1498d71193a359c019c4ad08e6380a007c02f020e35e400f8233189e016c01986a304c20b040d0805f190631a46298c7901da003a00fc1071af200bc1198c4f00b600cc35182610582068402f8109003e320c6298c790cbe003e5b184ad1912323400785d918f9007e36b86d909ae1a8c00f81cb1ba9007e2e3865f003e376c6b38ddd072617646e8401f8b8e007c38a871724364a040918b63196e32e42ec8cac821301e46d08c6f1946366c084801e820f01e401f90c1042a369a01fc02f0d4600fc070cc830cbe045201fc05f005e1a8c01f8d710cbe01be3108d76807f068402f80e1020e00e42e3802f0d4642e43b3921525021c5470d83fb00de18846fd803f003e3a146ed41078b8e017c0178c651a6e35341c9865f1a8e354c2ec8d5481c303840838c65052634da083c2990995038603c8c6f1a7a0a3c6ad405f80f21a8c36d86d704d2017c30d85fd1bbe32246d3810701c2354c17c829904be27c41bb89ee81c301e435186db0dae08c407041078d460b0413080791b4e354c1618d8e80df00bc35186211ea9017e037805f0bbe045a037c05f005e01bc2ed8f55004101be351867f0cf618842f7405f80f2017c637802f1b4211dc010405f805e017c32f8dfd0bd6378c237802080bf00bc32f8c82805f0854017403f9aa601e46d386a30db61b5c1808cb704be169c24f803e805f008402f80790d46041c08686211b4e354c14c803902a601bc01790650b8e01e46d38715242a42e408b8d76805f13a403c8da70a86118c68c854b1c0200bc6f9836f050a138c0c28d7682a701e46d382990d461104262849f02aa32da08ac6211911041e0af8106821b43046444107820e1d2c28d84e906bd017e0a9805e81db01e414b829518dd0386293826080bf008486080e1022a430403c86a309d208546448da700be03b413085ad0582118c2e385430a96380467a81e71c0e17ac6bb8293021a138c90c8df2821b0c14086810106aa0f7c1c04115822a36b40a9c05b00f21a8c36d86d704c216b46278449098a084a08ac2450d46098463981150c4236f208ac0791b2a0b04351829f189627f438b865b250204540018a53147e10dc4e58a370ffa25dc0568ca6822b01e46ca865b0d4604544fe411b947e10dc51b41158026342450640d99b5a1314653406f80de045406c40e181c2045608a81a918f90456233846f18f101e68608079022a0dfc351817c80f304540a9811b25924ccc61f811b0d460984999811500f2008431080c503363d546a983fd0a862c74104411b8236045419481a10d46008431080c51b7a0ff40b3851b1bf615740de82571912150c3cb8b1d1aa6293408882551865095e36c86d70bf106f6010867f0cf6095c2f941678042068433f867b02cd046e08a832902a60684351867f0cf612cc0de833100260084310811b0ba6059e23085f302ce46fc12bc7f11ea9046e08a86a30c4236f41fe80210652037428d817702ea3d5408d8543163906f608a84b30d461a0c12282dd042a46ec0de83b5156e0e3c1e18ac8842b1a8c06241bd89661a8c34191bb15120ed41c78a991635066e6de8db508ee31ca08ac1a10d462c8c9808495022a008486080c51eaa045e2f58e06822b1a8c01b82c1004218840628dfb196e322423987971bb6045c08a819a83431a8c30d818d8d4606262fe86511c0d05961dd883282c31a7c2bb85210dd5056618f8ff481e7165c07941378d5a0dc43d08db2823b0eac0d1837a8043008408e849d156504760ac811d00421a6c09b8165166a04cc41f81610ee50596009830902c312a401389bf04a22f4a09bc0130d3618d438586bb107e1aac099813682b312cc010cae1004209aa0a6c6a10379008613189c102b206845d0814d0766192c0108b7111a20762010c6a104c627040ac81a117421db438687c3029a00844998be702c21654451806b02ca0c8c0c4866282c3098c4e0814d03421bbc143414d8342058453f818d04c627040ac81a117421a84362889f1b3244ac3c98b71076a0a8c0a6834c8043098c4e0815903422e84350893304f22dc436287b90efe08540138a7f02c2366413e83b5040200840938783031b093c0b24021875a15cc0e981cd1e92024c0ca818d05b60a8c122802104d908560d086a11742098c4e081590d8a1dfc3dc827916e20eb408e821514fe058412b827d0f060b6c10081270126) (q (ReplayFast.packedGroup 6 0xed41ef8d31077a2d6419f900902f60e640018115183607cc012407f961605ec0918633024a2e5c377807e824b2f04478821d25660b3c550412398662f045858ded02f6048c001819905522e5a091c5771eca213c33788f8822f1a8442741158aea2204026410d843a2c2a084c64b07560cfc12d82b51f2223f44464019803202ac2db410796ba0f0c5cd41058d4220b2046c6dd111d00a63a692f5048a0232007c00f0051040e00782bc81db003c49b40e1801e372a06cc00f0c39035e007842a819f003c7b740cb801e334a04dc00f16990266007871e810f003c2ab407f801e2d3a03ec00f194901ee00782b680e3003c66c4053800202840298573004e004c42b869b00a2311c41f80650fca14ec09392b100460ec478e89b3041e092410f81cd0bba05ec1e18c870c6a0b2c53340658a8a1dca02fc7e50d3604f43b9405380420004009845f014219247258429087e014c28b859f01420714353805f128e0114384850b0f36000c23c8575089a3714359852905c6262202fc0130d4e1ae441e8795108a1eac41f87e5116a266c4ba833513b214d429d850b11aa1494291813108f6091c14781ea80a70004009861f0d4e16342c98321038a1ae442287bf111622d44cd89750d622782027c56f0005000601183d1000200d62598cbb107e1a6c3b9863504b1000665d883f0fca00040078441043e0cc42598021018a144c310804f08ea033c203816f0a86152429f8205046e09940298771000615dc5fd8815008900060d582c107be02b410f8d2d0002031431081751d5e3ccc8178035074e09ca000c16b018a1884000404f802605dc000404b8bfe0082016c3bb03b100ae35087ac800700b401580030026012c02f8027009e2edc5fb8a450c7e0c8c6e4404f801e18d4025805f0056000c01380a104ba096c122802d0766192c1158023026620f488f88450e1a20fc8f1918f06aa004c35383f7210a1ba433083b500ca1d34038804f03821b0419f8d4b0b5639645214071860e07a448c806f879a032c09f4065805600b40fb8ad280bf00b401580230266019441f404b80be012c015802d004604cc41f918f0e9a204c015802d004604cc42487b9107e1dec0018bb7152a2e2c7c49115075a0cfc6a2404b80be00b4025802b05aa180c54a405f805600b456981c514ba0c7c16a404f805604cc41f918f0006009c0508245009e27e43a68a12809f00ac001802703ee00ac0508245026620fc8c7834d0e9a19c44648b74805b00ac259802d0056004c62392ff009e1a6c7838768809f00ac0098c47108a1c340018027009e2fc45fb8635118a1982027c02b0026311c422870d05ce0082016c02d170e013c1ad8b4b1526290401586a71bca20fc8c7894315f1013e6118a4100561a9c6f28615108a20f4386911f00561a9c0018c290c6a17241fb86e90cc22fcc18783b509fa10ba016caf9148200ac0168a93049e1854544402d948200ac30a802b0006311c7138a89107e049c12292b1005a0414792403f988e20f488f88450e1a1a9c37482d50c6a19842c783cb07920722015caff0056035c615403b8bee3c02015c04f000600fc5fc803b184e141c1ef81f30582291c02f8661105220ac41887d90fca1f3c3ed8c0f004210c4015882f08f612d429d857b00e20ee202fca47009e017c4a785f70c0202ec035403b977201ec5a886af00de00ea03dc07b009e000c02f8c2f177207cc344864b0ee6213c430878b018e01ac8aa8a470bee20b203dc00f009e000c02f8c2f177207cc3608aff0766253c122825b04ba27fc5238b5106460cfc043806b0b3e14aa02fcb8d148e2bfc01f8bf901fe309a027ca97009e0144001404f985e013c5c6403f807e30ac001802700a22e34001803f1856009c54b8c2f009f013c57f403f86a2000c02f803e80f30eb410c8e3480bf028c617405b88620082020c5050041000e020800315a626c45dc8ea10451010602f80411306016c562822707761ebc88f84c715fd010602d805f0082274c02d805f008226941dd809880df0c8c523404184161a84037804102c901be5c68ea116f9010631a83bb166601bc1ed804080df004c617405f8222000c02d80e3176a273c02f8b49093604cc613405f87aa21a202dc0030d12017c02d8023185e2d445dc8c270c6a173a02fc05b000626c44b883231b76265202dc05b13a6000c02d8bb900b6309c03c86a100b601bc001833f04162a5c02f83b507820efc6f385e102f60a8c4a68c2f0c6a1c2c11190f300fe2184336859b0b3a04b40948325209a075202fc05f1d3d01e602d8afe80df2bfc00186a11772005c61340658d36069c3858c2880b705044d98133107e1a6c3858064805f22943b94003805e016c0018133107e463c08889cf008a400c1ad80e280670dfc7a540038066016c01780030042142c03a8064806700cc02dcaff00b62e3419b89d3181e43d402fc635185d016e1ad802e809f0ac4523403f95fe026c54b402f805e274c57f803f008304bc607403f805e2d4457f8349185d00be017803393060944576402f80261a9c35d863500c9007e0518050801f007c0b1800e803f007c351802f21823bfc0c4402f8a861a8c310801f001e19fc33d835f031a01042f8401f801e05dc00786d90d461b5c010801f1b7a00bc6da80331b5e01ec2ec8dad1a32150c26681731b72) (ReplayFast.packedGroup 6 0x12402fc09300b62302024c02b075e39140e9402b80020714553802b00922e6a02ec0010d3e30dc00193090349015e02982e90099014e0008a56805700041d48aa700a60f3c1bf8ea30d6a01ac0e2802b14ad014e0e2800116ba295c00081df154d01260f08a56807f00040f9403780022e6c35081f31b3220cc08b86c5154e080494887930766076436e8454805f000461b800313ca071441b8c208047239400140138aee0112008c571003a38244664001802622640008011004600bc0298245002618d40b4402f80a6091400986a7038a1ae441f918f02d22a641a98b4507ea04bc013899a804700441908053038a0914009820f02d10046011835b0021008e0178001002204cc41f80230216463c34d80650ee6192c08f848d0e162e044a3874d25ea0914093837f006e1ad43089155029e1c440a8828106f100de0088057000100be01f8001002204cc41f80230216004c45a918f0d3600bc3248e170ee6283c3a68e97048a01241d7848d111200dc02bc2390bca0dfc0a3805c806f001c099883f0fca167c35a8611019610a4388813500f500be34d802e804700441bf802300ae00dc008800100a204241428d0480af000401b81a300a100de0108003026620fc8c78037048a1c240f14037826620fc00080a11096009c214805e80470044000803f217e008c2cf80990042019c1a085711c1200441d880010c92009c48687110a5a392c01b80571c220d12033c133108a1c3441f918f014209140f1823f1c75008e099883f0d36008c0a58133107e1a6c3b98149053a1e1a011d0bf026620fc8c7869b004e090c0504011804605040088001136601bc31a8067070901be4d98011004604cc42487b9000200fc31a8ce5076a019c03789d909360474071406f8c6a008c09988490f7200fc7f580010022019c67283b50416047408640678c7e18d43778287004e000c5fe85770d4e1e6c010404980261a6c385857880232acc2a289b31c2e04ac098878f004604cc42487b9108e1f6c008809510fa2a14422870d107e1f940008013007e00840248245049e212c2148711027a14d435f851f18ee187c0d782e50a650126009801103f21a9c3f2918f069a19dc19c853500ce10b41df83c103aa018c0ae40378b72055c8dc8086806b121489386730c55000601a8013007e12cc01b83df0d4e311c422883d0e1a447c000835500920e0c75490bf02f6000c03a8e1312a218d484282d50cc21ba42bf831500dd01d60098c47107e4c342598c3110b63062024c3d1002612cc02481c500ea2e52024c049000101d6623883f2562463c544802911b100de01b803f00ea12cc0e281c115a901d601f8121004604cc41f92b1231e00a403a81210c9a1b042b983b302050486120802280eb12cc5ca81c116c900fe01f80130242008428580751479048665d92ff0d36048451a8768824332ec41f81211d420332090c6a9024a009c65d883f0d360482092c0130e923c72090c70b12e900fe01f8133107e1a6c3858a4a807f0484160803e82431a6c4f68a070d560fe201fc02307be22845038013007e292a08dd0cd0005045644a8098821b25d44d483eb136d03562b2800281872d7478d8b3e81532e0c7148af480ff0914198804d1222095408d404d80fe2d6402680d50152000c29489df172e0f0c3578021161601345cb8c1b025e030c091856f086501fe03f804d172e2c2c19b815313be306c38990f480ff30cc585804d172e000c03f89df106e306a03fc07f17820dfc0a7802118662c2c0268b970762087c60d89e90242300c0938fcd038d03560268b9716b20f0c3578c3316160cdc350807f178204940018211183605847fc88612562280c3128c3a809b2c2c0868b59009a0352086c07f06b62f02026c07f178204fc026852900fe2f044b086af1bda04a42b7890d18761c4c3b687730f86218437386e90aea0ed46e28565033a11f424885d30c5e0df4181404d80fe2f041ad8b591bda1abc02687131049035608a8aa080ff2c2c08680d500fe277c1ef804d103a22c45ac8c1b025e1c4c0aa407f80fe04365cb80d500060f7c08689df103a13fa086cb9707be34c4086815b154104b609687c7096104fe1ad8b5881ab035409f41558d4220cc7ab83b5036a06e40bd87c71bea2a8206ac155077a2d641da815307be20744ef8b0b18361c4c06a89cb02f637d412f415582a630cc4ef8ded0e263a7a09fcb9716160f7c0a9813f103a2cca0a9c571024a2f046f68b0b02aa057c5cb8d3102a5057e092807f1781056e19b8fd514a505561798125021a2f020a9c3372276227c08b86c510664a443c982010712115416183b3154104960a980510249054e0a98155043e34b40938b0b172e1c4c71441558332087c3a141538ae22c2c601852902a62e5c0cc8cd11186064c47a415394a603fc619413f93be04bc60d412d85a237043aa875723021edc1a9818707d104a66f68c03186630ec7dd882907fe1722092cc3b172e2a8452982b11615048e67092f502f61e2418c8566822b077c529410d80fe2e5c09283df013a043408a8201161640cc71481d90246049c36e815a822b04346f6807f172e40cc0b2410d80fe2e5c092810c80ff0494028807f1bda07cc419407f961637b41008115024a0f7c094807f0e8504a661d8c03206649f459d866f024e44d47a48002824b)))) (q (q (ReplayFast.packedGroup 6 0x46424285211042241c6db88b6804b001c0b08141136604440128075047a0082012c025000e05844d981411a26044401a8575081100d666b847d09ea0082012c1411a26001c0b08003029226cc68d87770f861f5c4d98011065600d41c3912e800f044401280030022009c003849f136605cc6898099029614a406681490fda123484e8773109e051c40b88290f16113c0438c770b2601bc035862b1c7618041868900819b04440a080cd01d3142c01040cd804a000c2b789b302e6033440088290b1619842ba85f71d1203a205bc5f70c0202ec035409982220094001800707be1bbc04e8404811f0c6c0374085836a00440d981491a260504037831b011e021402681610c9244ac41a8851048a17dc8aa806a812f05641dd86690ce23732012c0110aee18d478d81611a2605042908025004e01d404b84cf029100960a08577009a148478d81611a2618d40128149099e01d44fe80a2812f0044012c1411a2615dc31a8025104a075c0bd86af076a37d40a3408b9d6a210a03fc09700c101ce305802080db0cdc19a810880bb1fa407e40538a42188a01bc04d0d8601fc38c401d832e000a008c01d02fa007402e8003002204fc0328177007e1bbc2b7803701ae0eec08b4037829e00dc1aa801d0c6604f4008813f026207548c087e70fd607140d2833b144a0d3c1a99083085219d43388245008e171430885f700d60d0c2e6835d016e0c142098072806f00740ef813c803b04f434f8037029e1b143c9801d051a04d200ec1c500a6047c09e869f002200dc362814f027e0f5408b83ab21ea0ccc00e8245034a0174001813305ea01b404c817b01d5014e01b81c5003a093c0294037827a1a7c01b811f022a022c08b4115806e0142045c011027e1dcc3d88fb100a500de04581c5002204fc08b83bb006d022e008813f038a022c0a68134811701740018399076a0cfc008813f038a0bc408a405d827a078c34f8011027e017408f884f2522022c02881c5022e0eec44f8fcf2275022e09681c480bb079c2a881850266148434f8011027e0b0402e814f030218a474f808b022d01760f38551030a004409f81c5004a05ec02e83b5077637d408b405d802204fc178805d02bd079e099869f002204fc09a83bd0d5e3d920f1c551030a04cc008813f007e053c029820b1fd61edc3ed8f58825b004409f8133029e0694105812c83bf04d4008813f077a00fc0ea814f23020a320eac011027e1ecc672805283030604008813f07761a7c098825320da213c2bf857d0f624a441c6838b045e44ec1038f3e8003000485540c38002030a054c0010151072e0008878809b000402640b9800202e20e4c00104690706000822c837b00040fd400d80020032035c00100d506ee000825e8373000412541b5800238aa0d9c001113906be00086d4835300041c841a580021ada0d1c0010ab90686000841c833700042ac419380020f920c6c0012241062600090e0830f0004717418580024c220bec0011dd105de000871282eb00044a04173800223720b7c001124105b60008b6882d700045de416980022fba0b3c001167d058e0008a8682c30004575415f800230220aec0011751056e0008bfe82af00044bb4155800227120a9c00113b50546000897a829f00044f2414b80022b620a4c0011599051e0008aba8283000457a413f80022f1209ec001184104d60008b5c8267000461b413180022592095c001168d04a60008a4c824b0004548412380022a72090c00114f5047e0008aa6823b00045aa411780022e6a086c00116f5042e0008a7482130004590410780022e0a081c001121d03f60008a6881df00044dc40cb800226aa05ac001143102860008a36812b0004531407b800227d203ac001131501be0008a0080c30004511405780022832024c001133900be0008a3e805700044e64011800201240158b9b002200ba024c001038a1a84010801103e630dc984850b104500ae0008011000630dc984802b181200844078c2080570004024802b004e01340089309186e00842da8c208093000400880031842015c0e281bb0091015e02b8001038a1adc030406580023ffa030c1c50fd2012202bc0011ffe00040e2802b00de1c4a024c00106b62d72008c1c50002004200ec0011842272c4f2401180ae0004024802b12d2019403085710332225400e8075017e064c00840758ae2066411083af06221364297820c80c3012403a859f00c20cfc04c4061800201840e28b5d0d6e1fa203ac001186e019452b8c090a0e018403586010cc21c3422581c480cb000401581c500de01843508769230201946e1406f8002009c35b4061800207cc4f281c500023ffc024871300ca2d7401583af0d7e10140d58a5700c20fbc037806b0ca20a24300826f0c3e42a2037c59f11a601ba030c07500c101be2f6852f0e5210f41ee81b300dd01d6000802b12d201243898fff0b3e234c1d786bf080a30dc294890d0d6e1acc05a836d01de0b8c7bf83dd00df03f428d4061800201ac144806080cb0d6c024c001005625a45cd8c210092071435b80651ffe1c4c3f6856f091a14a44678123076a041c033c54d0a8101960008049038a1adc7148b9a80930004610869f173607cc024802b038a00a63b4884f23024a440144049800230dc0f9857118421a7c5cd8c090a0e087c0e287692302) (q (ReplayFast.packedGroup 6 0x66c331804300420602021c6411f1a1e0c09d867702e60d8c0ab403d86b6014c01e807d02a2049407e812100863dca03ec053007a19043508769230201f405c803f06a501f632086a10ed246040a6818d0f3901d6024814d01dd00f601e8075002100f602981a90172190401e818080eb014c350870b10c218d4427878b075201d403cc675066601de338808a80eb3e34029405d80f6014c0d480110c6a01d4035805d00a604940a8833f0c6a1a844e580bd08961c2c87a8245011e10a43e188610cea19c42cf85c30dbe022a03ac0530352004431a83690c0203f4082812111fa0a8c36440738aea053a029c07300a626cc04a8d13109e447c088835b028e163c4d98d130eda1c342c4807480e704444d98d130eee1f6c074859080a7344c00b814a807f03f41278056807301ac4288010805b032c0978106804b15cc032802d01d6344c42787ef007200941508010804b00b46898039001603ac083822907760092016cd130d8a1ee44279291001615cc0b0810d02ba227c19b86e10dba32046cb802d0586058a012d27d0cde009201cc0eb0aee011434f857302b61b7400580e30c7e213c948816b07761b84088824d02e2076444f82c3024500d617480b4804b44d4008401f8d3e034a00ac0210082199a005c051000b0eb40058117000a193405680d90dde100c316803e800b002c075811700f2002c0758117075a0054377807d000a0e8c1d082eb0d2e073c09f800309e2085a002c005009a068400580eb022e0eb436083b5003e0ad41758397039e074401281ef0072066409f8087022a042401a4039802211f445b806b0d6a03b447a8497004600d609c9166803f03ac08b83ad22de1a5c01a80028017002c01c800b000a0134008801f0802056a00fc011000a01342cb869d075a15dc78d81690a42007c15187370ec201dc0b3401f8aee0e8c8b783b506660cfc37586af0185002e0058129000a0134306801f0146004200fc00502f6002c047804d02b601140298010801705ec039808101b21bbc1ef8005009a05ec0398011010215dc005801f0b1e183402b400b800a0134008859702ee15dc1c1886110ca219c405930d0e1a1f6c6668da308fa2bcc005842909fa039c455812b22be1994306873701e207fa040c0110aee030c78d858f10c24c346d1816880e70014026807301021a747b4408180e605ec040801080e705ec002804d075a02440088073003d024619f857702d2368c3fa87d70f86219c0088bcf1a8a1bb2040c485199a33fc02240798442016e0728059801e000a01fc573015a01e408b87430442020406f8135033100e606c8743043e1bba009c13f08fa315a002c013000a00540088027007e0eb4003864b007212143508769109e46043c5862b225e19d4151834d048a4c6a01cc15d014202dc0824035875a45bc1d181fd1a7d004e00283ad0d8203ac43f4005800a045c07580910442003e08c811f0bc5001601381a3000a009c008803f001e12141ad81670d5e05d2007c005004e05f42ba800f1d520644969815f09d6442a007c011001e004c78d80448027016c5938c8b033d003e0d180a1004206ba002c027000a1acc01a806a800b009c453801300d60eb4360800511fa3aa419f8fb7032a01641d680270022192c30888d7014e065c1804005804e068c289801300d6003c1ef80110c9600fc1d681ab0d82087c0d880050852080c2ad809b103645548a985f7035e12140d690752212411c75e81dd00720a641e240058346144c2cf80111f3617dc0d7815900b60a0c002409b8136238c2dd836a8027171c00988fd1bbe0dd2007c027001e171c01ac6510a26068c2e3861f00964442009c0070d420044013803f0026056c05081670aee18040574013890a00d40098810801f1b4c01386c100d606940d981a304ba096c2cf8011004e144c141800f1f3617dc0ac81af00b600120acc0450c6e04aa007c59f0b76003c5354005890a0edc880815909e600120d9c06b0022009c325803f075a1b0430891550852068c2fb821f035e06b418782f90602102c0538397013506be0ad863702cd06b62fb819f0fa220c433341a58da60f3c0e1419d82ba0c8c050409181d6045c1d681990046000c0488693084606720bac575014205d405b81a322f90676325820d119a0c442e1419785c20c3c1518635032e198c4148f25000d066608b80eb029d065e31a85f722aa01343068bcf039604a48f1850712a5062e00188f5027d06260bd814e830b0ba402641818382055a0bec4f102b105ce0a08125049e00ba047c04d04aa001c0dd4075811e26cc3324017822201d400380170129008630b802082bf15442c341598aa21262001c5670005053e2b48002827f15ac001413d8ada000a09ac48f000504ce0ce80028263124c001412d8922000a08fc583000504662c28002822f066400141158a5e000a084c531000503ae2b8800281cb14a400140cd875207b200cc25d003102ce31e8d2e81331afc07240879c0a161a037c189035d00961d580b2800f001c02680111bda26cc012816113fa03ca012c007009a00444d98ded0eda27f4326890908fa062c1eb860f01b5001e003802500de05cc05d8161136617dc01082e70e1a344c3b6406f804a0eac0038161002201bc088806b0c0216644d981ad0b92051c4148827067e27aa01ac5990d5a) (ReplayFast.packedGroup 6 0x36004821f0019009602e8f2510c200940df811c804b1a8402e83f30185007e0118127002e0024350805d005e04a410f8d2d0142141c012801f01d5009602e8009043e00bc1d8805f03a5008e00b800500ba008c71480b48047005c002801b80ba02a400487831f1a0ab4122808f066601b421486110b4600ca00bc03d002e0044350805d024e213c948801b0046042c010883480471a8402e80090ee6218409383b10562227c0df8123007e03fc10f837f0372071c0a28178803700241d886a100ba01ec05a8679054e22bc44f803f02f60ed410f837f0192073200bc6a100ba06f200ac1811c51004e02e8182801b00241bf817916d6392a005c5c3009900260098009001603bc0a5818d0d3e0174362879300c204ec8018121008605b2004c05d00160034009801b00121a7c005801680131a7c00886c50f461c2c43080090d3e1b143c9812f06a61db43e18759002a0eec1df810321ea02f419d90830d9219d4023862b082a1e4408787510ef235743388c99031e209200ac69f235e19c487a40098022032c0aa83bb1fae002433586ed02f6013c23e80728027006c009400d801a08a40098043024a0c7c005802b1a2605cc1ca4013845201740838187005e0c8c089823a801b004402e869f001a004c00d870b105202d419180148037010c01e4013801a0174005816d01de010c09080890efe01fc0a5400d80ba002c34f87690112346c8c087a30f860034077900302950036008870b10c20eec37484bb06561bb4338847d0aea3e8c0bd811a80170044689800d0036002c014802500ba004c0b0810d02c60ecc1dd86c502ca1e4c3d183568027004c0268d1300ba03140794013801a006c0058029004a004c0a0810702d204940c380c08027344c006801b001600a4012805d004605840868163009600247eb83bb02f6004c2fb819d0285004e32580130316388c09f4023804a0aac88f92910f1600c401183bb097646bc19586ed08fa19c42ba81891f45008e44d8d1b0e1a02243c987b9001606ac0a481030216008c122834d016a19d41918feb19ca18ac33281db077e120428385090105003600d800b005201740b78229024205740b6869f1a361dcc3e188610296227c1228011001a008c018c0411ebd008e32583b30bee3a948aa859300621e9477a802280370b0401e80350296006c0b64035801600d402e8029063e05c41dd810d0d42017418f817107761dcc4148015016900d60058149028201a43dc805d011100a6689803500ba014c014800680a7004468980350016017402980570476048202bc01105620212029c061012e01ea01ac00b020e05b401a810b00a6008405a40538d3e1d7201ac027009a002c01a8148804715d401140518e9a00b41a9404b82ba4ac43d8819d1b2d00de0a881e102ad006e0f080608027192c673400f8086003c09980dd01a2033434b80590086003c0998ea901a203740668007000a013c03281c900a20612007c00700860eac025801b00ae0194028800f00261b7402940138d820eac021800700960cfc00d80570d2a0144031853d0d161a5c0388037001e1b7404682f9013e0e7406f84f90279003e02180070096006c02b833f00a21b0434b80370756018c009800e80c7013403280110d161a5c19485d300e200dc00786dd00a6018c2fb80db0895018e34a868b0be213dc3c04053809a00440358435089500de026801108fa242200dc0370036012c34b8043000a01d4031801301be02c4098805305ed004e0218b8900221a543458697000a0eac360806500a20134009864f05ee03e420581f5027e000c23e8e6b0aea2044067806a80271a5c151839d002501d61d586dd0da6013c04680fb01621f8c07c8f14806f006c021804b00a2018c02680110d2e00141d583290ba604c400786dd01f60a8c0cb8277006d003e00780d480c7012c34b8043009e015c096813f01aa0e746ab800e80af013c06b864d068e1a5c1d5853d014a02ac2e982ff026a014e1ce813e80a31a54028888311a614f2028c0110d2a068c75285f7000e1a841eb404b800e004400286350096014402685970c6a010c35083ab08960ba43b9817f0f862184151808b11fa1abc02b40518d42192c8aa86110bee3d7c21480e902a602f4022404b8022010c1ef83ab058201ac2cc86ad00a2014c026804b0c96004431a86a10cc60c3c17c82a30071014e03585990d5a014431a838304ea09dc3ee87eb026e0f4c8ab83730cc616c44808063060a0c9c07a84dd0f0a040495383cb01ed0146414882723c6447c045404380ea014400881770756001c021805280eb01d402881a7009901d61d5833f00a20134008859702ee1a74002886100ee03bc114876d0f86022c338807480ef20a4028804d000a01dc059815680ef01440bb886100220144026869d0eda1f0c3d48597000e16c4003833f0756022c33890f5005d014600380050d420044028805d0ee6213c41488610f1601dc07780c700d602040c98a9e80ef0044028807d00ba1a843b98861109e1e2c19f83ab21ea19d403b408180a20eac7db80ba80fb004435082290c6a00bc010882c80a30044029805d00a101d687a800680bb18d40084053845204ac31a814c80a30274021c0050d3e213c3c5877310c2001c03a812f1f1a01e4008403d80a2014c35080110e1620a401e805d0c82))) (q (ReplayFast.packedGroup 4 0x6f2001c2c100790006350805d066e000c3628793069e001400040038016000c09281e1005d002e0018005002600da001c0050d4201743628793070601441228003001600340478014801b00241d780050d42192c00682f905fe03ec187805500760bba005c00500160552006c6a100ba213c94882a314060ed404c876d0f860034008912f01c9003615183830d42017401c86b301c1002e19b805d21ea05a2001c383000a1a8402e86c50f2601441228009075e213c948876d0f86193444480170546280c64283b502f600340f2804f01ca000c09f8119023e11f42e98011060218c462b84bf0b26002a006c3af048a193444483830019005e00286a1002e055c00880e900420f5a00bc383000a1a8402e86c50f2601441228009075e193417f809304ce0c3c6ab8017004222a200bc6a100ba00143bb8757109e1fbc0c0802f0b0206dc0bd8016801b055c0068019011d005e027805a801b09140ab9079011e01244418066800b003400b80050012008c093821f1a5a0434071801f0d4201743b9882900421722006c01f0046049c00b800900ba227c122808f0c96206c00680090046005c00f805d113e023c013821f0762091432588890d421b143c9884f2522049c01280eb039a074c22a801d0126029c1e185e5023a059c05f85070435) (q (ReplayFast.packedGroup 2 0x4004810b000a00b400d80b4801300241ad80050d4201743628793001601140a98f730239002e350805d0d8a1e4c3b687c30ee62184414800b001200f400883a900f201bc746800e80171a8402e877310c21db43e1884f0aee004400483a900ba075c7098d7b1a81000e1608001000a1a8402e8003005a) (ReplayFast.packedGroup 0 0x180050002021404a4005807a000e00380018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38710 : (runProg 6 (evenMask 217) (s38710,get4 s38710 0) p38710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h55 h56 h63 h64 h76 h84 h87 h90 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38710 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R Z7360 u28 28),(R u1 Z5 1)⟩,⟨Z758,(R (R (R Z5086 u84 84) u90 90) u124 124),Z758,Z758⟩,⟨Z1651,(R Z5739 u117 117),Z1651,Z1651⟩,⟨(R u56 Z2673 56),Z6702,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4082 u106 106),(R Z7578 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z958,(R Z5258 u106 106),Z958,Z958⟩,⟨Z1874,Z6008,Z1874,Z1874⟩,⟨(R u121 Z2952 121),Z6804,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4380,Z7803,(R u71 Z366 71)⟩,⟨Z1128,(R (R Z5397 u90 90) u112 112),Z1128,Z1128⟩,⟨(R u56 Z2036 56),Z6252,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3325,(R Z6931 u55 55),Z3325,Z3325⟩⟩,⟨⟨Z609,(R Z4939 u90 90),Z609,Z609⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5547 u106 106) u117 117),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2423 u43 43),(R Z6456 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3545,(R Z7135 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R Z7434 u28 28),(R u65 Z26 65)⟩,⟨Z798,(R (R Z5123 u84 84) u117 117),Z798,Z798⟩,⟨(R u65 Z1698 65),(R (R (R Z5784 u106 106) u117 117) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z6731,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z287,(R (R Z4161 u84 84) u112 112),Z7613,Z287⟩,⟨(R Z992 u28 28),(R Z5301 u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1925,Z6056,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6832,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4464 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1198 56),(R Z5429 u124 124),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u57 Z2089 57),Z6316,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R Z6982 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z646,Z4968,Z646,Z646⟩,⟨Z1496,(R (R Z5596 u100 100) u124 124),Z1496,Z1496⟩,⟨(R u121 Z2541 121),Z6514,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7183,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z7469,(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z5166 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5882,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6749,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4240 u117 117),Z7705,(R u7 Z311 7)⟩,⟨Z1076,(R Z5329 u90 90),Z1076,Z1076⟩,⟨Z1959,Z6112,Z1959,Z1959⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6876,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4548 u124 124),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1276 121),(R (R Z5466 u106 106) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6364 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3424,(R Z7021 u55 55),Z3424,Z3424⟩⟩,⟨⟨Z684,(R (R Z5000 u100 100) u124 124),Z684,Z684⟩,⟨(R u63 Z1563 63),(R Z5641 u124 124),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2610,(R (R Z6568 u28 28) u55 55),Z2610,Z2610⟩,⟨Z3635,(R Z7249 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5968,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z6780,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩⟩,⟨⟨Z334,Z4316,(R Z7754 u28 28),Z334⟩,⟨Z1106,(R (R (R Z5361 u90 90) u100 100) u124 124),Z1106,Z1106⟩,⟨(R u7 Z1990 7),Z6192,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),Z6898,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4688 u124 124),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1369,Z5513,Z1369,Z1369⟩,⟨Z2336,(R Z6410 u28 28),Z2336,Z2336⟩,⟨Z3472,Z7074,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R Z5047 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R (R Z5694 u100 100) u117 117),Z1614,Z1614⟩,⟨Z2651,Z6632,Z2651,Z2651⟩,⟨Z3691,Z7294,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7377,(R u1 Z13 1)⟩,⟨Z773,(R Z5096 u84 84),Z773,Z773⟩,⟨Z1655,(R (R Z5748 u117 117) u124 124),Z1655,Z1655⟩,⟨(R u56 Z2677 56),(R Z6712 u55 55),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4108 u117 117),(R Z7588 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5269 u106 106),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1888,Z6022,Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z6809,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4400,Z7834,(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2046 56),Z6268,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3331,Z6941,Z3331,Z3331⟩⟩,⟨⟨Z620,(R (R Z4948 u90 90) u117 117),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5561,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,Z6472,Z2463,Z2463⟩,⟨Z3563,Z7147,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R Z7444 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R Z5132 u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5824 u117 117),Z1712,Z1712⟩,⟨Z2738,Z6735,Z2738,Z2738⟩⟩,⟨⟨Z291,(R (R Z4176 u84 84) u117 117),(R Z7632 u55 55),Z291⟩,⟨Z1038,(R Z5313 u90 90),Z1038,Z1038⟩,⟨Z1934,(R Z6064 u28 28),Z1934,Z1934⟩,⟨(R u57 Z3020 57),(R Z6841 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z446,(R (R Z4486 u100 100) u112 112),Z446,Z446⟩,⟨Z1222,(R Z5436 u112 112),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6324,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3378,(R Z6991 u55 55),Z3378,Z3378⟩⟩,⟨⟨Z651,(R Z4975 u117 117),Z651,Z651⟩,⟨(R u126 Z1530 126),(R Z5606 u124 124),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,(R Z6532 u55 55),Z2560,Z2560⟩,⟨Z3610,(R Z7201 u55 55),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,Z7481,(R u65 Z62 65)⟩,⟨Z868,(R (R Z5172 u84 84) u112 112),Z868,Z868⟩,⟨(R Z1763 u106 106),Z5918,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2815 126),Z6753,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4260 u90 90),Z7716,(R u7 Z316 7)⟩,⟨Z1082,(R Z5334 u90 90),Z1082,Z1082⟩,⟨Z1968,(R Z6130 u28 28),Z1968,Z1968⟩,⟨(R u126 Z3197 126),Z6885,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z4584 u106 106) u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1282 u90 90),(R Z5481 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6376,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3430,Z7038,Z3430,Z3430⟩⟩,⟨⟨Z699,(R (R Z5014 u106 106) u112 112),Z699,Z699⟩,⟨(R u63 Z1571 63),(R Z5655 u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2623,Z6584,Z2623,Z2623⟩,⟨Z3647,(R (R Z7256 u28 28) u55 55),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,Z7520,(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z5220 u124 124),Z917,Z917⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨(R u57 Z2933 57),Z6785,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4328,(R Z7766 u28 28),(R u7 Z338 7)⟩,⟨Z1110,(R (R Z5369 u90 90) u117 117),Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z6202,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6902,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z4716 u117 117) u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1376,(R Z5519 u124 124),Z1376,Z1376⟩,⟨Z2345,Z6420,Z2345,Z2345⟩,⟨Z3501,Z7088,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5061 u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5709 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6646,Z2657,Z2657⟩,⟨Z3712,Z7300,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7400,(R u1 Z18 1)⟩,⟨(R Z780 u12 12),(R (R Z5105 u84 84) u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,(R (R Z5768 u106 106) u112 112),Z1659,Z1659⟩,⟨Z2682,Z6716,Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4121 u84 84),(R Z7592 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z974,(R (R Z5275 u106 106) u124 124),Z974,Z974⟩,⟨Z1902,Z6030,Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z6813,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4416 u124 124),(R Z7848 u55 55),(R u1 Z398 1)⟩,⟨Z1184,Z5418,Z1184,Z1184⟩,⟨Z2052,Z6288,Z2052,Z2052⟩,⟨Z3339,Z6950,Z3339,Z3339⟩⟩,⟨⟨Z628,(R Z4954 u100 100),Z628,Z628⟩,⟨Z1475,(R (R Z5568 u112 112) u117 117),Z1475,Z1475⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6488,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3569,Z7156,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,Z7453,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R Z5138 u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R (R Z5839 u112 112) u117 117),Z1723,Z1723⟩,⟨(R Z2744 u61 61),Z6740,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z295,Z4196,Z7654,Z295⟩,⟨Z1047,(R (R Z5317 u90 90) u106 106),Z1047,Z1047⟩,⟨(R Z1948 u46 46),Z6080,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3033 57),Z6851,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,(R (R Z4506 u100 100) u124 124),Z460,Z460⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5444 u100 100) u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2128 121),Z6342,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z6996 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z657,Z4983,Z657,Z657⟩,⟨(R u126 Z1542 126),(R (R Z5613 u106 106) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2581,(R Z6544 u28 28),Z2581,Z2581⟩,⟨Z3615,Z7210,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7491 u28 28),(R u65 Z66 65)⟩,⟨Z877,(R (R Z5179 u84 84) u117 117),Z877,Z877⟩,⟨Z1771,(R Z5950 u55 55),Z1771,Z1771⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6758,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4284 u90 90),(R Z7734 u28 28),(R u71 Z320 71)⟩,⟨Z1092,(R (R Z5342 u90 90) u106 106),Z1092,Z1092⟩,⟨Z1973,Z6152,Z1973,Z1973⟩,⟨(R u126 Z3201 126),Z6889,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4649 u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1312 u28 28),(R Z5486 u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,Z6392,Z2295,Z2295⟩,⟨Z3446,Z7056,Z3446,Z3446⟩⟩,⟨⟨Z703,(R Z5032 u117 117),Z703,Z703⟩,⟨Z1582,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1582,Z1582⟩,⟨Z2640,Z6602,Z2640,Z2640⟩,⟨Z3656,(R Z7271 u55 55),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z157,(R Z3947 u112 112),Z7532,Z157⟩,⟨Z928,(R Z5228 u112 112),Z928,Z928⟩,⟨Z1830,Z5988,Z1830,Z1830⟩,⟨(R u57 Z2941 57),Z6790,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4353 u117 117),Z7776,(R u7 Z342 7)⟩,⟨Z1118,(R (R Z5376 u90 90) u106 106),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6216,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,(R Z6916 u55 55),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z589 76),(R Z4913 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1387,(R (R Z5530 u100 100) u124 124),Z1387,Z1387⟩,⟨(R u126 Z2384 126),Z6430,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,Z7102,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z740 71),(R Z5068 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R Z5725 u112 112),Z1640,Z1640⟩,⟨Z2661,Z6664,Z2661,Z2661⟩,⟨Z3735,Z7309,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R Z7413 u28 28),(R u65 Z22 65)⟩,⟨Z787,(R (R Z5113 u84 84) u124 124),Z787,Z787⟩,⟨(R u65 Z1689 65),(R (R Z5775 u106 106) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2686,(R Z6721 u28 28),Z2686,Z2686⟩⟩,⟨⟨Z268,(R (R Z4142 u84 84) u100 100),Z7598,Z268⟩,⟨Z982,(R Z5292 u112 112),Z982,Z982⟩,⟨(R Z1921 u117 117),Z6044,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2964 121),Z6822,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4437,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1193,(R Z5424 u112 112),Z1193,Z1193⟩,⟨(R (R Z2080 u112 112) u120 120),Z6304,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3353,Z6964,Z3353,Z3353⟩⟩,⟨⟨Z635,Z4961,Z635,Z635⟩,⟨Z1485,(R Z5579 u124 124),Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z6500,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7166 u55 55),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,Z7463,(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5855 u124 124),Z1735,Z1735⟩,⟨(R u62 Z2780 62),Z6745,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4216 u106 106),(R Z7690 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5323 u90 90) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1954,(R Z6098 u55 55),Z1954,Z1954⟩,⟨(R (R Z3092 u44 44) u64 64),Z6864,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4524,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1244 57),Z5456,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2161 u46 46),Z6352,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3412,Z7011,Z3412,Z3412⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4989 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1555,(R Z5630 u124 124),Z1555,Z1555⟩,⟨Z2590,(R Z6558 u28 28),Z2590,Z2590⟩,⟨Z3619,Z7232,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,Z7501,(R u65 Z70 65)⟩,⟨Z887,(R (R Z5196 u90 90) u100 100),Z887,Z887⟩,⟨(R Z1790 u43 43),Z5960,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6766,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4306 u90 90) u124 124),(R Z7743 u28 28),(R u71 Z327 71)⟩,⟨(R Z1101 u30 30),(R (R Z5350 u90 90) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z6176,Z1977,Z1977⟩,⟨(R u126 Z3205 126),Z6893,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4677 u117 117),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1363 u28 28),(R Z5497 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6404,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,Z7063,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5038 u112 112) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5683 u100 100) u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2645,Z6620,Z2645,Z2645⟩,⟨Z3672,Z7278,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z164,Z4064,Z7567,Z164⟩,⟨Z940,(R Z5243 u117 117),Z940,Z940⟩,⟨(R Z1839 u44 44),Z5998,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6794,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4361 u124 124),Z7798,(R u71 Z362 71)⟩,⟨Z1124,(R Z5391 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z6236,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,Z6921,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z593 76),(R Z4933 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1391,(R Z5538 u117 117),Z1391,Z1391⟩,⟨(R u63 Z2409 63),Z6444,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3524,(R Z7128 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5080 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,(R Z5730 u124 124),Z1644,Z1644⟩,⟨(R u56 Z2667 56),Z6680,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3752,Z7346,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R (R Z7361 u28 28) u55 55),(R u1 Z6 1)⟩,⟨Z761,(R Z5088 u84 84),Z761,Z761⟩,⟨Z1652,(R Z5741 u124 124),Z1652,Z1652⟩,⟨Z2674,Z6704,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4089,Z7581,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5261 u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1876,Z6010,Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z6806,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4384 u106 106),Z7810,(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R (R Z5398 u90 90) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R Z6256 u28 28),Z2041,Z2041⟩,⟨Z3326,Z6934,Z3326,Z3326⟩⟩,⟨⟨Z612,(R Z4944 u90 90),Z612,Z612⟩,⟨Z1447,(R (R Z5549 u106 106) u124 124),Z1447,Z1447⟩,⟨(R u107 Z2438 107),Z6460,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3546,Z7138,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,Z7437,(R u65 Z27 65)⟩,⟨(R Z808 u112 112),(R (R Z5125 u84 84) u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1703 65),(R Z5817 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2725,Z6732,Z2725,Z2725⟩⟩,⟨⟨Z288,(R (R Z4162 u84 84) u112 112),Z7616,Z288⟩,⟨Z1023,(R Z5303 u117 117),Z1023,Z1023⟩,⟨Z1928,Z6058,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6834,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4470 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1200 56),Z5432,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2091 57),Z6320,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,Z6983,Z3373,Z3373⟩⟩,⟨⟨Z647,(R Z4969 u106 106),Z647,Z647⟩,⟨Z1497,(R Z5598 u106 106),Z1497,Z1497⟩,⟨(R u121 Z2542 121),Z6516,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z7195,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7472,(R u1 Z43 1)⟩,⟨Z859,(R Z5167 u84 84),Z859,Z859⟩,⟨(R (R Z1760 u100 100) u106 106),Z5890,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u62 Z2789 62),Z6750,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4246 u124 124),Z7707,(R u7 Z312 7)⟩,⟨Z1077,(R (R Z5330 u90 90) u106 106),Z1077,Z1077⟩,⟨Z1960,Z6116,Z1960,Z1960⟩,⟨(R u62 Z3188 62),(R Z6877 u55 55),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4566 u106 106),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1277 121),(R Z5467 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6368,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3425,Z7029,Z3425,Z3425⟩⟩,⟨⟨Z686,(R Z5008 u117 117),Z686,Z686⟩,⟨(R u63 Z1566 63),(R Z5645 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2611,Z6572,Z2611,Z2611⟩,⟨Z3642,(R Z7250 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z5206 u90 90) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1814 u100 100),Z5972,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z6781,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4319,(R Z7757 u28 28),(R u7 Z335 7)⟩,⟨Z1107,(R (R Z5363 u90 90) u106 106),Z1107,Z1107⟩,⟨(R u7 Z1992 7),(R Z6194 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3210 126),Z6899,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4704 u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1372,(R Z5514 u112 112),Z1372,Z1372⟩,⟨Z2339,(R Z6412 u28 28),Z2339,Z2339⟩,⟨Z3489,Z7075,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R Z5049 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5696 u100 100) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6634,Z2652,Z2652⟩,⟨Z3707,Z7295,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,Z7378,(R u1 Z15 1)⟩,⟨Z774,(R (R Z5098 u84 84) u117 117),Z774,Z774⟩,⟨Z1656,(R (R Z5761 u106 106) u112 112),Z1656,Z1656⟩,⟨(R u56 Z2678 56),Z6713,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4114 u124 124),(R Z7589 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z969 u87 87),(R (R Z5270 u106 106) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1893,Z6024,Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z6810,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4407 u117 117),(R Z7836 u55 55),Z387⟩,⟨(R u7 Z1143 7),(R (R Z5406 u90 90) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2047 56),Z6272,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3333,(R Z6945 u55 55),Z3333,Z3333⟩⟩,⟨⟨Z621,(R (R Z4950 u90 90) u124 124),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5562 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6476,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3564,(R Z7151 u55 55),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R Z7446 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z821 1),(R (R Z5133 u84 84) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1713,(R Z5826 u124 124),Z1713,Z1713⟩,⟨(R (R Z2740 u55 55) u61 61),Z6737,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨Z292,(R (R Z4182 u84 84) u124 124),Z7636,Z292⟩,⟨Z1041,(R Z5314 u90 90),Z1041,Z1041⟩,⟨Z1936,Z6068,Z1936,Z1936⟩,⟨(R u57 Z3022 57),(R Z6842 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z450,(R Z4490 u100 100),Z450,Z450⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5439 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6328,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3380,(R Z6992 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z652,(R Z4977 u124 124),Z652,Z652⟩,⟨(R u126 Z1535 126),(R Z5609 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2572,(R Z6536 u28 28),Z2572,Z2572⟩,⟨Z3611,Z7203,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R Z7482 u55 55),(R u65 Z63 65)⟩,⟨Z869,(R (R (R Z5174 u84 84) u112 112) u117 117),Z869,Z869⟩,⟨(R (R Z1764 u100 100) u106 106),Z5926,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u126 Z2816 126),(R Z6754 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4266 u90 90) u100 100),(R Z7717 u55 55),(R u7 Z317 7)⟩,⟨Z1083,(R (R Z5336 u90 90) u117 117),Z1083,Z1083⟩,⟨Z1969,(R Z6132 u28 28),Z1969,Z1969⟩,⟨(R u126 Z3198 126),Z6886,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4624 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1296,Z5482,Z1296,Z1296⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6380,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3441,Z7046,Z3441,Z3441⟩⟩,⟨⟨Z700,(R (R Z5017 u106 106) u117 117),Z700,Z700⟩,⟨(R u63 Z1572 63),(R (R Z5659 u100 100) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2629,Z6592,Z2629,Z2629⟩,⟨Z3649,Z7260,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3903 u84 84),(R Z7524 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z5222,Z919,Z919⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨(R u57 Z2935 57),Z6786,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4332 u106 106),(R (R Z7768 u28 28) u55 55),(R u7 Z339 7)⟩,⟨Z1112,(R (R Z5371 u90 90) u124 124),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6206,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6905,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4907 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1378,(R Z5524 u100 100),Z1378,Z1378⟩,⟨Z2346,Z6422,Z2346,Z2346⟩,⟨Z3503,Z7090,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z733 71),(R Z5065 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R (R Z5710 u106 106) u112 112),Z1637,Z1637⟩,⟨Z2658,Z6648,Z2658,Z2658⟩,⟨Z3713,(R Z7306 u55 55),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,Z7404,(R u65 Z19 65)⟩,⟨(R Z783 u12 12),(R Z5107 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),(R (R Z5769 u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2683 56),Z6718,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z247,(R (R Z4128 u84 84) u90 90),(R Z7594 u28 28),Z247⟩,⟨Z976,Z5286,Z976,Z976⟩,⟨Z1908,Z6032,Z1908,Z1908⟩,⟨(R u121 Z2961 121),Z6816,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4422 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6292 u55 55),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3341,Z6954,Z3341,Z3341⟩⟩,⟨⟨Z629,(R Z4956 u106 106),Z629,Z629⟩,⟨Z1479,(R (R Z5570 u112 112) u124 124),Z1479,Z1479⟩,⟨Z2507,(R Z6492 u55 55),Z2507,Z2507⟩,⟨Z3570,(R Z7157 u55 55),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z7454,Z35⟩,⟨(R u65 Z843 65),(R Z5142 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R (R Z5841 u112 112) u124 124),Z1724,Z1724⟩,⟨Z2772,Z6741,Z2772,Z2772⟩⟩,⟨⟨Z296,Z4200,Z7667,Z296⟩,⟨Z1049,(R Z5319 u90 90),Z1049,Z1049⟩,⟨(R Z1949 u46 46),Z6084,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6856,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4508 u100 100) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,(R (R Z5447 u100 100) u112 112),Z1235,Z1235⟩,⟨Z2145,Z6344,Z2145,Z2145⟩,⟨Z3386,(R Z6999 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨(R u126 Z1546 126),(R (R Z5615 u106 106) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2582,(R Z6548 u28 28),Z2582,Z2582⟩,⟨Z3616,(R Z7217 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7494,(R u65 Z67 65)⟩,⟨Z878,(R (R Z5181 u84 84) u124 124),Z878,Z878⟩,⟨(R Z1787 u43 43),Z5954,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6759,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4292 u90 90),(R Z7736 u28 28),(R u71 Z322 71)⟩,⟨Z1095,(R Z5344 u90 90),Z1095,Z1095⟩,⟨Z1974,Z6160,Z1974,Z1974⟩,⟨(R u126 Z3202 126),Z6890,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4665 u112 112) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5490 u112 112) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2306,Z6394,Z2306,Z2306⟩,⟨Z3452,(R Z7058 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z704,(R Z5034 u124 124),Z704,Z704⟩,⟨Z1591,(R (R (R Z5668 u100 100) u106 106) u117 117),Z1591,Z1591⟩,⟨Z2642,Z6604,Z2642,Z2642⟩,⟨Z3658,Z7272,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z160,(R Z4052 u84 84),Z7547,Z160⟩,⟨Z930,(R Z5231 u117 117),Z930,Z930⟩,⟨Z1831,(R Z5990 u28 28),Z1831,Z1831⟩,⟨(R u57 Z2945 57),Z6791,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4354 u117 117),Z7777,(R u7 Z343 7)⟩,⟨Z1119,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z6224,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,Z6918,Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z4914 u84 84) u112 112),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1388,(R Z5532 u106 106),Z1388,Z1388⟩,⟨(R u126 Z2394 126),Z6432,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,Z7121,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5069 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,Z5726,Z1641,Z1641⟩,⟨Z2663,Z6666,Z2663,Z2663⟩,⟨Z3737,(R Z7322 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,Z7416,(R u65 Z23 65)⟩,⟨(R u76 Z790 76),(R (R Z5117 u84 84) u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),(R (R Z5777 u106 106) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6723,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z269,(R (R Z4144 u84 84) u100 100),Z7605,Z269⟩,⟨Z983,(R (R Z5294 u112 112) u117 117),Z983,Z983⟩,⟨(R Z1922 u117 117),Z6048,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6824,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4442 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1195 56),Z5425,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6308,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3355,Z6966,Z3355,Z3355⟩⟩,⟨⟨Z638,(R Z4962 u117 117),Z638,Z638⟩,⟨Z1487,(R (R Z5582 u117 117) u124 124),Z1487,Z1487⟩,⟨(R u57 Z2524 57),Z6502,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,Z7173,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7465,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z5151 u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,(R (R Z5858 u117 117) u124 124),Z1736,Z1736⟩,⟨(R u62 Z2781 62),Z6746,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4224,(R Z7692 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5325 u90 90) u124 124),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1955,(R Z6100 u55 55),Z1955,Z1955⟩,⟨(R (R Z3093 u28 28) u64 64),Z6867,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4530,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u57 Z1245 57),(R Z5457 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6356,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3413,(R Z7015 u55 55),Z3413,Z3413⟩⟩,⟨⟨Z679,(R (R Z4992 u100 100) u106 106),Z679,Z679⟩,⟨(R u63 Z1557 63),(R (R Z5634 u112 112) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2602,(R Z6560 u28 28),Z2602,Z2602⟩,⟨Z3620,Z7241,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R Z7502 u28 28),(R u65 Z71 65)⟩,⟨Z897,(R Z5197 u90 90),Z897,Z897⟩,⟨(R Z1791 u43 43),Z5961,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2891 56),Z6772,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4307 u90 90) u124 124),(R Z7746 u28 28),(R u71 Z329 71)⟩,⟨(R Z1102 u30 30),(R (R Z5355 u90 90) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),Z6180,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3206 126),Z6894,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4679 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1364 u28 28),(R Z5501 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6406,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3469,(R Z7067 u55 55),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5040 u112 112) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5685 u100 100) u124 124),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2646,Z6622,Z2646,Z2646⟩,⟨Z3675,Z7284,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4068,(R Z7568 u28 28),(R Z165 u12 12)⟩,⟨Z941,(R Z5245 u124 124),Z941,Z941⟩,⟨(R Z1844 u44 44),Z6000,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2949 121),Z6795,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4363 u124 124),Z7800,(R u71 Z363 71)⟩,⟨Z1125,(R Z5392 u90 90),Z1125,Z1125⟩,⟨Z2024,Z6240,Z2024,Z2024⟩,⟨Z3322,(R Z6922 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4935 u124 124),Z599,Z599⟩,⟨Z1392,(R Z5540 u124 124),Z1392,Z1392⟩,⟨(R u63 Z2411 63),(R Z6448 u55 55),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3528,(R Z7129 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,(R Z5732 u112 112),Z1646,Z1646⟩,⟨Z2668,Z6682,Z2668,Z2668⟩,⟨Z3754,(R Z7353 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7370,(R u1 Z7 1)⟩,⟨Z762,(R (R Z5090 u84 84) u100 100),Z762,Z762⟩,⟨Z1653,(R Z5743 u117 117),Z1653,Z1653⟩,⟨Z2675,(R Z6708 u55 55),Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4094 u112 112),Z7583,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5264 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1879,Z6012,Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z6807,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4390,Z7815,(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5399 u90 90) u112 112) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2042 56),Z6260,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3327,Z6937,Z3327,Z3327⟩⟩,⟨⟨Z615,(R (R Z4945 u90 90) u112 112),Z615,Z615⟩,⟨Z1458,(R Z5559 u112 112),Z1458,Z1458⟩,⟨(R u107 Z2440 107),Z6464,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3547,Z7140,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7439,(R u65 Z28 65)⟩,⟨Z811,(R (R Z5127 u84 84) u100 100),Z811,Z811⟩,⟨(R u65 Z1704 65),(R (R Z5819 u112 112) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2726,Z6733,Z2726,Z2726⟩⟩,⟨⟨Z289,(R Z4168 u84 84),Z7625,Z289⟩,⟨Z1024,(R Z5305 u124 124),Z1024,Z1024⟩,⟨Z1930,Z6060,Z1930,Z1930⟩,⟨Z3018,Z6837,Z3018,Z3018⟩⟩,⟨⟨Z436,(R (R Z4474 u100 100) u106 106),Z436,Z436⟩,⟨(R u56 Z1202 56),(R Z5433 u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2093 57),Z6321,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩,⟨⟨Z649,Z4971,Z649,Z649⟩,⟨Z1498,(R Z5601 u112 112),Z1498,Z1498⟩,⟨(R u121 Z2547 121),Z6524,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,Z7197,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R Z7473 u55 55),(R u1 Z44 1)⟩,⟨Z864,(R (R Z5168 u84 84) u117 117),Z864,Z864⟩,⟨(R Z1761 u100 100),Z5894,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 Z2790 62),Z6751,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4248 u124 124),Z7712,(R u7 Z314 7)⟩,⟨Z1079,(R Z5332 u90 90),Z1079,Z1079⟩,⟨Z1963,Z6120,Z1963,Z1963⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z6881,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4575 u106 106) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1279 121),(R (R Z5469 u106 106) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6372,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3427,(R Z7030 u55 55),Z3427,Z3427⟩⟩,⟨⟨Z689,(R Z5010 u124 124),Z689,Z689⟩,⟨(R u63 Z1568 63),(R (R Z5648 u117 117) u124 124),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2612,Z6576,Z2612,Z2612⟩,⟨Z3644,(R Z7252 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,Z7515,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5210 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,Z5974,Z1819,Z1819⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z6782,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4320,(R Z7760 u28 28),(R u7 Z336 7)⟩,⟨Z1108,(R Z5365 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z6196 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z3230 63),(R Z6900 u55 55),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z4713 u117 117) u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1373,Z5515,Z1373,Z1373⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,⟨Z3498,Z7077,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5052 u117 117) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5700 u100 100) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6636,Z2655,Z2655⟩,⟨Z3708,(R Z7297 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,Z7398,(R u1 Z16 1)⟩,⟨Z778,(R (R Z5100 u84 84) u124 124),Z778,Z778⟩,⟨Z1657,(R (R Z5764 u106 106) u117 117),Z1657,Z1657⟩,⟨(R u56 Z2679 56),Z6714,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4115 u124 124),(R Z7590 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,(R Z5271 u106 106),Z971,Z971⟩,⟨Z1898,(R Z6026 u55 55),Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6811,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4408 u117 117),Z7846,(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R (R Z5410 u90 90) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z6276,Z2048,Z2048⟩,⟨Z3335,Z6947,Z3335,Z3335⟩⟩,⟨⟨Z623,Z4952,Z623,Z623⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5564 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6484,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3566,Z7152,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R Z7448 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1714,(R Z5830 u124 124),Z1714,Z1714⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6738 u28 28),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨Z293,(R (R Z4184 u84 84) u124 124),(R Z7646 u28 28),Z293⟩,⟨Z1044,(R (R Z5315 u90 90) u100 100),Z1044,Z1044⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6843 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z457,(R Z4494 u100 100),Z457,Z457⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5441 u124 124),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6332,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3382,(R Z6993 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z653,Z4980,Z653,Z653⟩,⟨(R u126 Z1536 126),(R (R Z5610 u106 106) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2576,(R Z6538 u28 28),Z2576,Z2576⟩,⟨Z3613,(R Z7205 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z7489,(R u65 Z64 65)⟩,⟨Z873,(R (R (R Z5176 u84 84) u112 112) u124 124),Z873,Z873⟩,⟨Z1765,Z5934,Z1765,Z1765⟩,⟨(R u126 Z2818 126),Z6756,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4272 u90 90),Z7725,(R u71 Z318 71)⟩,⟨Z1088,(R (R Z5338 u90 90) u124 124),Z1088,Z1088⟩,⟨Z1971,Z6136,Z1971,Z1971⟩,⟨(R u126 Z3199 126),Z6887,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4641 u124 124),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5483,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),Z6382,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3443,Z7048,Z3443,Z3443⟩⟩,⟨⟨Z701,(R (R Z5019 u106 106) u124 124),Z701,Z701⟩,⟨Z1574,(R (R Z5661 u100 100) u124 124),Z1574,Z1574⟩,⟨(R Z2634 u55 55),Z6596,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3651,Z7265,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3923,(R Z7526 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z922,Z5224,Z922,Z922⟩,⟨Z1825,Z5984,Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z6787,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4340,Z7769,(R u7 Z340 7)⟩,⟨Z1114,(R (R Z5374 u90 90) u106 106),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6208,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6910,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4908 u84 84),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1381,(R (R Z5525 u100 100) u112 112),Z1381,Z1381⟩,⟨Z2347,Z6424,Z2347,Z2347⟩,⟨Z3505,(R Z7097 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5066 u84 84) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,(R (R Z5713 u106 106) u117 117),Z1638,Z1638⟩,⟨Z2659,(R Z6652 u55 55),Z2659,Z2659⟩,⟨Z3715,Z7307,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,Z7406,(R u65 Z20 65)⟩,⟨(R Z784 u12 12),(R (R Z5108 u84 84) u112 112),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1666 1),(R (R (R Z5770 u106 106) u112 112) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2684 56),Z6719,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z259,(R Z4132 u84 84),(R Z7595 u28 28),Z259⟩,⟨Z977,(R Z5288 u117 117),Z977,Z977⟩,⟨Z1919,Z6036,Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6818,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4429 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u56 Z1189 56),(R Z5421 u106 106),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6296,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3351,Z6959,Z3351,Z3351⟩⟩,⟨⟨Z631,Z4958,Z631,Z631⟩,⟨Z1481,(R Z5573 u117 117),Z1481,Z1481⟩,⟨(R u57 Z2509 57),(R Z6494 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7158,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,Z7456,(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R Z5144 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R (R Z5845 u112 112) u124 124),Z1726,Z1726⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6742,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z297,(R Z4206 u100 100),Z7668,Z297⟩,⟨Z1054,(R (R Z5320 u90 90) u112 112),Z1054,Z1054⟩,⟨(R Z1950 u46 46),Z6092,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z3059 121),Z6858,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4514 u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5450 u100 100) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6348 u55 55),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3388,Z7004,Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4986,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R Z5625 u112 112),Z1553,Z1553⟩,⟨Z2585,(R Z6550 u28 28),Z2585,Z2585⟩,⟨Z3617,Z7220,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,Z7496,(R u65 Z68 65)⟩,⟨Z879,(R (R Z5185 u84 84) u124 124),Z879,Z879⟩,⟨Z1788,Z5956,Z1788,Z1788⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6762,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4298 u90 90) u117 117),(R Z7739 u28 28),(R u71 Z324 71)⟩,⟨(R Z1098 u30 30),(R Z5346 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,(R Z6168 u55 55),Z1975,Z1975⟩,⟨(R u126 Z3203 126),(R Z6891 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4666 u112 112) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1341,(R (R Z5492 u112 112) u124 124),Z1341,Z1341⟩,⟨Z2310,(R Z6398 u55 55),Z2310,Z2310⟩,⟨Z3454,Z7059,Z3454,Z3454⟩⟩,⟨⟨Z705,(R Z5036 u112 112),Z705,Z705⟩,⟨(R Z1600 u87 87),(R (R (R Z5670 u100 100) u106 106) u124 124),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2643,Z6610,Z2643,Z2643⟩,⟨Z3661,Z7273,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4056,Z7552,(R Z162 u12 12)⟩,⟨Z935,(R Z5233 u124 124),Z935,Z935⟩,⟨Z1834,(R Z5992 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2946 57),(R Z6792 u55 55),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4355 u117 117),Z7780,(R u7 Z344 7)⟩,⟨Z1121,(R (R (R Z5380 u90 90) u106 106) u124 124),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z6226,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z4917 u84 84) u117 117),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1389,Z5534,Z1389,Z1389⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨Z3521,Z7123,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5071 u84 84) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,Z5727,Z1642,Z1642⟩,⟨Z2665,Z6668,Z2665,Z2665⟩,⟨Z3738,Z7325,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,Z7418,(R u65 Z24 65)⟩,⟨(R u76 Z795 76),(R Z5119 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1694 65),(R (R Z5779 u106 106) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6724,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z270,(R Z4146 u84 84),Z7607,Z270⟩,⟨Z986,(R (R Z5296 u112 112) u124 124),Z986,Z986⟩,⟨(R Z1923 u117 117),Z6050,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4450,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1196,Z5426,Z1196,Z1196⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6310 u28 28),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3357,(R Z6972 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z641,(R Z4964 u124 124),Z641,Z641⟩,⟨Z1490,(R (R Z5591 u100 100) u112 112),Z1490,Z1490⟩,⟨(R u57 Z2525 57),Z6508,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3589,Z7174,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7467 u55 55),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R (R Z5864 u117 117) u124 124),Z1744,Z1744⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6747 u55 55),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4226 u112 112),(R Z7695 u28 28),(R u7 Z306 7)⟩,⟨(R Z1074 u117 117),(R Z5327 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1956,Z6104,Z1956,Z1956⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6869,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z493,(R Z4539 u117 117),Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5460 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6358,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3415,Z7017,Z3415,Z3415⟩⟩,⟨⟨Z680,(R (R Z4995 u100 100) u112 112),Z680,Z680⟩,⟨(R u63 Z1560 63),(R (R Z5636 u112 112) u124 124),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2607,(R Z6562 u28 28),Z2607,Z2607⟩,⟨Z3632,Z7243,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z7503,Z88⟩,⟨Z909,(R Z5200 u90 90),Z909,Z909⟩,⟨Z1803,Z5962,Z1803,Z1803⟩,⟨(R u56 Z2894 56),Z6774,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4308 u90 90) u124 124),(R Z7749 u28 28),(R u71 Z331 71)⟩,⟨Z1103,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z6184,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3207 126),Z6895,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4680 u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1365 u28 28),(R (R Z5504 u117 117) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6408,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3470,Z7070,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R Z5043 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R (R Z5689 u100 100) u112 112) u117 117),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2647,(R Z6626 u55 55),Z2647,Z2647⟩,⟨Z3677,Z7285,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4072,Z7571,(R Z166 u12 12)⟩,⟨Z942,(R (R Z5254 u100 100) u117 117),Z942,Z942⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z6796 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4364 u124 124),Z7801,(R u71 Z364 71)⟩,⟨Z1126,(R (R Z5393 u90 90) u117 117),Z1126,Z1126⟩,⟨Z2030,Z6244,Z2030,Z2030⟩,⟨Z3323,Z6923,Z3323,Z3323⟩⟩,⟨⟨Z602,(R Z4937 u90 90),Z602,Z602⟩,⟨Z1393,(R Z5543 u106 106),Z1393,Z1393⟩,⟨(R u63 Z2415 63),Z6450,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3531,(R Z7130 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5082 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R (R Z5734 u112 112) u117 117),Z1649,Z1649⟩,⟨(R u56 Z2671 56),(R Z6686 u55 55),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3756,(R Z7355 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7372,(R u1 Z12 1)⟩,⟨Z768,(R (R Z5095 u84 84) u112 112),Z768,Z768⟩,⟨Z1654,(R Z5745 u124 124),Z1654,Z1654⟩,⟨Z2676,(R Z6710 u55 55),Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4107 u117 117),Z7586,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),(R Z5266 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,Z6020,Z1885,Z1885⟩,⟨(R u121 Z2955 121),(R Z6808 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4392,Z7825,(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2044 56),Z6266,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3328,Z6939,Z3328,Z3328⟩⟩,⟨⟨Z618,(R Z4946 u90 90),Z618,Z618⟩,⟨Z1461,Z5560,Z1461,Z1461⟩,⟨(R (R Z2451 u112 112) u127 127),Z6468,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3550,Z7145,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R Z7443 u55 55),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R (R Z5821 u112 112) u124 124),Z1706,Z1706⟩,⟨Z2729,Z6734,Z2729,Z2729⟩⟩,⟨⟨Z290,(R Z4172 u84 84),(R Z7626 u55 55),Z290⟩,⟨Z1032,(R (R Z5308 u117 117) u124 124),Z1032,Z1032⟩,⟨Z1931,(R Z6062 u28 28),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6840 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z440,(R Z4482 u100 100),Z440,Z440⟩,⟨Z1203,Z5435,Z1203,Z1203⟩,⟨(R u57 Z2100 57),Z6322,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3376,Z6987,Z3376,Z3376⟩⟩,⟨⟨Z650,(R Z4972 u112 112),Z650,Z650⟩,⟨Z1499,(R Z5604 u117 117),Z1499,Z1499⟩,⟨(R u121 Z2548 121),Z6526,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7200,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7474,(R u1 Z45 1)⟩,⟨Z866,(R (R Z5170 u84 84) u124 124),Z866,Z866⟩,⟨(R (R Z1762 u100 100) u106 106),Z5898,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u62 Z2792 62),Z6752,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4256 u90 90),Z7713,(R u7 Z315 7)⟩,⟨Z1080,(R (R Z5333 u90 90) u112 112),Z1080,Z1080⟩,⟨Z1965,Z6124,Z1965,Z1965⟩,⟨(R u126 Z3195 126),Z6884,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4576 u106 106) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1280 121),(R (R Z5471 u106 106) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6374,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3428,Z7037,Z3428,Z3428⟩⟩,⟨⟨Z692,(R Z5013 u106 106),Z692,Z692⟩,⟨(R u63 Z1569 63),(R (R Z5653 u100 100) u106 106),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2613,Z6580,Z2613,Z2613⟩,⟨Z3645,(R Z7255 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,Z7517,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5218 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,Z5976,Z1821,Z1821⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6783 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4322 u100 100),(R Z7761 u28 28),(R u7 Z337 7)⟩,⟨Z1109,(R (R Z5366 u90 90) u112 112),Z1109,Z1109⟩,⟨(R u71 Z2007 71),Z6200,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6901,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4715 u117 117) u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1375,(R Z5517 u117 117),Z1375,Z1375⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,⟨Z3500,(R Z7081 u55 55),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R Z5059 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5703 u100 100) u117 117) u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2656,Z6644,Z2656,Z2656⟩,⟨Z3710,Z7298,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,Z7399,(R u1 Z17 1)⟩,⟨(R Z779 u12 12),(R Z5102 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1658,(R (R Z5766 u106 106) u124 124),Z1658,Z1658⟩,⟨Z2681,Z6715,Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4116 u124 124),(R Z7591 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,(R (R Z5273 u106 106) u117 117),Z973,Z973⟩,⟨Z1899,(R Z6028 u55 55),Z1899,Z1899⟩,⟨(R u121 Z2959 121),Z6812,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4413 u124 124),(R Z7847 u55 55),(R u1 Z392 1)⟩,⟨Z1182,(R (R (R Z5413 u90 90) u117 117) u124 124),Z1182,Z1182⟩,⟨(R u56 Z2049 56),Z6284,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3337,(R Z6949 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z625,Z4953,Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5566 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6486,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,Z7153,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7451 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z828 1),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1717,(R (R Z5833 u117 117) u124 124),Z1717,Z1717⟩,⟨(R (R Z2743 u55 55) u61 61),Z6739,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨Z294,(R Z4192 u90 90),(R Z7650 u28 28),Z294⟩,⟨Z1046,(R Z5316 u90 90),Z1046,Z1046⟩,⟨(R Z1945 u46 46),Z6076,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6846 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z459,(R (R Z4498 u100 100) u117 117),Z459,Z459⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5443 u100 100),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2126 121),Z6340,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R Z6994 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4981 u106 106),Z654,Z654⟩,⟨(R u126 Z1541 126),(R Z5611 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2579,(R Z6542 u28 28),Z2579,Z2579⟩,⟨Z3614,Z7208,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,Z7490,(R u65 Z65 65)⟩,⟨Z875,(R Z5178 u84 84),Z875,Z875⟩,⟨Z1768,Z5942,Z1768,Z1768⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6757,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4276 u90 90) u106 106),(R Z7732 u55 55),(R u71 Z319 71)⟩,⟨Z1089,(R Z5341 u90 90),Z1089,Z1089⟩,⟨Z1972,Z6148,Z1972,Z1972⟩,⟨(R u126 Z3200 126),Z6888,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4644 u124 124),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5484 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2241 107),Z6384,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3445,Z7055,Z3445,Z3445⟩⟩,⟨⟨Z702,(R Z5029 u112 112),Z702,Z702⟩,⟨Z1580,(R (R Z5664 u100 100) u106 106),Z1580,Z1580⟩,⟨(R Z2635 u55 55),(R Z6600 u55 55),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3654,Z7267,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z141,Z3931,(R Z7529 u28 28),Z141⟩,⟨Z926,Z5227,Z926,Z926⟩,⟨Z1828,Z5986,Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z6788,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4342 u112 112),Z7771,(R u7 Z341 7)⟩,⟨Z1115,(R (R (R Z5375 u90 90) u106 106) u112 112),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z6212,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),Z6912,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4910 u84 84),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1384,(R (R Z5528 u100 100) u117 117),Z1384,Z1384⟩,⟨(R u126 Z2382 126),Z6428,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,Z7100,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z739 71),(R Z5067 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1639,(R (R Z5715 u106 106) u124 124),Z1639,Z1639⟩,⟨Z2660,Z6656,Z2660,Z2660⟩,⟨Z3733,Z7308,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,Z7412,(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R (R Z5111 u84 84) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1672 1),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2685 56),Z6720,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z267,(R Z4136 u84 84),(R (R Z7596 u28 28) u55 55),Z267⟩,⟨Z980,(R Z5290 u124 124),Z980,Z980⟩,⟨(R Z1920 u117 117),Z6040,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z6820,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4431 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u56 Z1191 56),Z5423,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6300,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3352,(R Z6961 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z632,(R Z4959 u112 112),Z632,Z632⟩,⟨Z1484,(R Z5575 u124 124),Z1484,Z1484⟩,⟨(R u57 Z2512 57),(R Z6496 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z7165,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,Z7461,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z5146 u84 84) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R (R (R Z5848 u112 112) u117 117) u124 124),Z1729,Z1729⟩,⟨(R u62 Z2777 62),Z6743,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z298,Z4212,(R Z7672 u55 55),Z298⟩,⟨(R Z1070 u87 87),(R Z5321 u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1951,Z6094,Z1951,Z1951⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6861,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4516 u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1242 57),(R (R Z5452 u100 100) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6350,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3390,Z7009,Z3390,Z3390⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4987 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1554,(R Z5628 u117 117),Z1554,Z1554⟩,⟨Z2589,(R Z6552 u28 28),Z2589,Z2589⟩,⟨Z3618,Z7222,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,Z7499,(R u65 Z69 65)⟩,⟨Z882,(R (R (R Z5188 u84 84) u117 117) u124 124),Z882,Z882⟩,⟨(R Z1789 u43 43),Z5958,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6764,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4300 u90 90) u117 117),(R Z7741 u28 28),(R u71 Z326 71)⟩,⟨(R Z1100 u30 30),(R (R Z5348 u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1976,Z6172,Z1976,Z1976⟩,⟨(R u126 Z3204 126),Z6892,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4667 u112 112) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1358,(R Z5495 u117 117),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6400 u55 55),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,Z7061,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R Z5037 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5680 u100 100) u112 112),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2644,Z6612,Z2644,Z2644⟩,⟨Z3663,Z7276,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4060 u90 90),Z7559,(R Z163 u12 12)⟩,⟨Z938,Z5239,Z938,Z938⟩,⟨Z1837,Z5996,Z1837,Z1837⟩,⟨(R u57 Z2947 57),Z6793,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4356 u117 117),(R Z7790 u55 55),(R u71 Z361 71)⟩,⟨Z1123,(R (R Z5390 u90 90) u112 112),Z1123,Z1123⟩,⟨(R u71 Z2022 71),(R Z6232 u55 55),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z4919 u84 84) u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1390,(R Z5535 u112 112),Z1390,Z1390⟩,⟨(R u63 Z2404 63),Z6442,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3522,(R Z7127 u55 55),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R Z5728 u117 117),Z1643,Z1643⟩,⟨Z2666,(R Z6672 u55 55),Z2666,Z2666⟩,⟨Z3739,Z7332,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,Z7427,(R u65 Z25 65)⟩,⟨(R u76 Z796 76),(R Z5121 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1695 65),(R (R Z5781 u106 106) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z6726,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z285,(R Z4148 u84 84),Z7612,Z285⟩,⟨Z989,(R Z5299 u117 117),Z989,Z989⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6831,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4455 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1197 56),(R Z5427 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2083,(R Z6312 u28 28),Z2083,Z2083⟩,⟨Z3359,Z6973,Z3359,Z3359⟩⟩,⟨⟨Z644,Z4966,Z644,Z644⟩,⟨Z1495,(R (R Z5594 u100 100) u117 117),Z1495,Z1495⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z7181,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7468,(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,Z5874,Z1757,Z1757⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6748,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4239 u117 117),Z7698,(R u7 Z309 7)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5328 u90 90) u100 100),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1957,Z6108,Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6875,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4540 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5462 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6360,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3422,Z7020,Z3422,Z3422⟩⟩,⟨⟨Z683,(R (R Z4998 u100 100) u117 117),Z683,Z683⟩,⟨(R u63 Z1562 63),(R Z5639 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2608,(R Z6564 u28 28),Z2608,Z2608⟩,⟨Z3633,(R Z7247 u55 55),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5201 u90 90) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),Z5964,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2897 56),Z6779,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4313,(R Z7752 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1105,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6188,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),Z6896,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4686 u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1368,(R Z5511 u106 106),Z1368,Z1368⟩,⟨Z2328,(R Z6409 u28 28),Z2328,Z2328⟩,⟨Z3471,Z7073,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z5045 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1606,Z1606⟩,⟨Z2649,(R Z6628 u55 55),Z2649,Z2649⟩,⟨Z3689,(R Z7286 u55 55),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4074 u100 100),Z7572,(R u76 Z178 76)⟩,⟨Z943,(R (R Z5256 u100 100) u124 124),Z943,Z943⟩,⟨Z1873,Z6004,Z1873,Z1873⟩,⟨(R u121 Z2951 121),Z6801,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4374 u100 100),(R Z7802 u55 55),(R u71 Z365 71)⟩,⟨Z1127,(R (R Z5395 u90 90) u124 124),Z1127,Z1127⟩,⟨Z2035,Z6248,Z2035,Z2035⟩,⟨Z3324,Z6925,Z3324,Z3324⟩⟩,⟨⟨Z606,(R Z4938 u90 90),Z606,Z606⟩,⟨(R u76 Z1426 76),(R (R Z5544 u106 106) u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2417 63),Z6452,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3534,(R Z7132 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z754,(R (R (R Z5084 u84 84) u90 90) u117 117),Z754,Z754⟩,⟨Z1650,(R (R Z5736 u112 112) u124 124),Z1650,Z1650⟩,⟨(R u56 Z2672 56),(R Z6688 u55 55),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3757,(R Z7357 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38710 ok38710)
