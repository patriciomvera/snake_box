import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s30224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 8633941003393546321948) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 1053947873035288640) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962059) (lf 936849887898239002) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269899) (lf 85770967449628) (lf 1269899) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 1080976068271767592) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 1053962166686449754) (lf 129207314768067) (lf 129207314768067)) (node (lf 958515) (lf 936856486981271620) (lf 958515) (lf 958515))) (node (node (lf 14027071633) (lf 918836587625283642) (lf 14027071633) (lf 14027071633)) (node (lf 26941055115281) (lf 1080958476085887020) (lf 26941055115281) (lf 26941055115281)) (node (lf 16174948497) (lf 5460866824533992112136) (lf 16174948497) (lf 16174948497)) (lf 3227913)) (node (node (lf 102815008792731) (lf 131950455947350) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526455) (lf 8043699252721969889338) (lf 12953526455) (lf 12953526455)) (node (lf 6913024067) (lf 828744804203675660) (lf 6913024067) (lf 6913024067)) (lf 3522861))) (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 85769960816668) (lf 15235080355) (lf 15235080355)) (node (lf 13758931139) (lf 1053954470104973388) (lf 13758931139) (lf 13758931139)) (node (lf 15906676941) (lf 127555698163744) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 112159246352424) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 128649974775848) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 1080992560946430048) (lf 130306155323595) (lf 130306155323595)) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 105558753935367) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 864791189650931766) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641470487) (lf 828750301493461000) (lf 52232641470487) (lf 52232641470487)) (lf 3227925)) (node (node (lf 15944730714125) (lf 131950455947360) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454634) (lf 1053944574500323386) (lf 104466155454634) (lf 104466155454634)) (node (lf 1603345245796859940) (lf 7453277316283856453644) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3277119))) (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1026915279751708712) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 125351037157460) (lf 15503843527) (lf 15503843527)) (node (lf 132507192090799) (lf 891813892429758502) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302673) (lf 864785695515344940) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 7084387488397454164012) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 792716006044074006) (lf 5436465223) (lf 5436465223)) (lf 206716307161204)) (node (node (lf 10256632915856606773254) (lf 105562176946240) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 1080963973643927606) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 8191147077034557440008) (lf 121510733373595) (lf 121510733373595)) (lf 3391773)) (node (node (lf 2214846491) (lf 1053968765970890854) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 8634112156672061128762) (lf 12953575607) (lf 12953575607)) (node (lf 13208400238163494748198) (lf 7305703368091958116372) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293511))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 1080966172666970152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476048404616) (lf 126451891093588) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 202317723467824) (lf 855785096081817648) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3288473613) (lf 100064618512438) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 918828890037256236) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 127554489901094) (lf 14966972615) (lf 14966972615)) (lf 15973728446)) (node (node (lf 10805747849) (lf 6443139079) (lf 10805747849) (lf 10805747849)) (node (lf 101717107957927) (lf 100063611977782) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001999) (lf 5682263784414951669772) (lf 53332690001999) (lf 53332690001999)) (lf 3309863)) (node (node (lf 12819095707) (lf 7084324429206577840156) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 1026926274868314176) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076843046387410583718) (lf 7305703369191469744150) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473749)))) (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 918820093944234012) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8634103152771341254720) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458690250) (lf 828752502127362080) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 42334217707533) (lf 1053928083772227612) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431523) (lf 128649974677544) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 8634103167064992415834) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 936859785516154954) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 102263641866298) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446953) (lf 1026915281094344748) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107603027) (lf 1044916486537379848) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 120409073885339) (lf 119855827910746) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 8855355991966666555450) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 6272586616372495335436) (lf 15369789635) (lf 15369789635)) (lf 3359031))) (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 24741763391523) (lf 8634112140179386712092) (lf 24741763391523) (lf 24741763391523)) (node (lf 13758931077) (lf 1053954470105055308) (lf 13758931077) (lf 13758931077)) (node (lf 1957999) (lf 828759099465662500) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 125353386082344) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 1053967664244621352) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1035953266674679908) (lf 121510062301381) (lf 121510062301381)) (lf 958549)) (node (node (lf 1243008891726479364) (lf 981890280943468608) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1466419) (lf 8486367065097252634678) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 1044925282630533128) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211543)) (node (node (lf 1279038238836817932) (lf 9329115232) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 8486484160886587736122) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108474179749) (lf 127555697999884) (lf 128108474179749) (lf 128108474179749)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546787) (lf 1035927976698888232) (lf 30239321546787) (lf 30239321546787)) (node (lf 1630405) (lf 1026940568519524436) (lf 1630405) (lf 1630405)) (node (lf 16175194287) (lf 127555698212902) (lf 16175194287) (lf 16175194287))) (node (node (lf 1433739) (lf 94567060471852) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 837764096744439852) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 909811795379175450) (lf 6375989323) (lf 6375989323)) (lf 1007707)) (node (node (lf 10671546515) (lf 112156629106695) (lf 10671546515) (lf 10671546515)) (node (lf 12349489316) (lf 1026920777310191670) (lf 12349489316) (lf 12349489316)) (node (lf 120410684874907) (lf 909828288926007304) (lf 120410684874907) (lf 120410684874907)) (lf 3522845)) (node (node (lf 2080595991) (lf 126451891093515) (lf 2080595991) (lf 2080595991)) (node (lf 12819325111) (lf 1080966173204283450) (lf 12819325111) (lf 12819325111)) (node (lf 135805726957799) (lf 7674755343157132083220) (lf 135805726957799) (lf 135805726957799)) (lf 3342667))) (node (node (node (lf 1122313) (lf 9060024331) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 105558888153128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 119853210615894) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507191877809) (lf 127555698294832) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957257) (lf 1026920779659116598) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 1080958476085788716) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 101166881923120) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 1515669) (lf 126452897726548) (lf 1515669) (lf 1515669)) (node (lf 105015642841255) (lf 1026920778652483638) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913148743045081579550) (lf 6272559594774731063308) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457321)) (node (node (lf 14966841503) (lf 8412535038512355262492) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 981890277923536960) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638257893) (lf 909828289865531414) (lf 15638257893) (lf 15638257893)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 1026906483659030556) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 1035933475465379904) (lf 15235375299) (lf 15235375299)) (node (lf 1071985919098699946) (lf 7674593220167616217120) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81000834017446539126980612) (lf 94567060045864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361715875) (lf 131948912230440) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 8855491117547673960538) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 130857454469230) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1053944574500093959) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 1080958476622889004) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 828744803935240200) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 6862900449933387776138) (lf 1035947767908483083) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11585104751532957909018) (lf 102261024522298) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007331) (lf 7010483400919983849484) (lf 15504007331) (lf 15504007331)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 55528088969221) (lf 1080949680529866780) (lf 55528088969221) (lf 55528088969221)) (node (lf 1630279) (lf 1026932873280389196) (lf 1630279) (lf 1630279)) (node (lf 62129856897103) (lf 999900283352629284) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 385035) (lf 128651921014824) (lf 385035) (lf 385035)) (node (lf 1351106279510458380) (lf 126451891093544) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898132676) (lf 1080990362460094566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147447)) (node (node (lf 10537312403) (lf 1026926274868150283) (lf 10537312403) (lf 10537312403)) (node (lf 1499315) (lf 8486421108292781178934) (lf 1499315) (lf 1499315)) (node (lf 12765696389844703002698) (lf 8191102041038283653128) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326231)) (node (node (lf 121506572230805) (lf 1053967666459263076) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356211759) (lf 1026922976333529146) (lf 35738356211759) (lf 35738356211759)) (node (lf 1044961022799544484) (lf 6125012668180596998164) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137507) (lf 918836583665713192) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027382921) (lf 128649974775892) (lf 14027382921) (lf 14027382921)) (node (lf 16040911055) (lf 1044946175365038118) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 1053936879865249836) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8043645201829859950636) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 882793496149786656) (lf 7449862223) (lf 7449862223)) (lf 1933532)) (node (node (lf 10805764245) (lf 1035940071326973963) (lf 10805764245) (lf 10805764245)) (node (lf 1499191) (lf 100063611895862) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 1071957875511640072) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244321)) (node (node (lf 6375596055) (lf 131950456012912) (lf 6375596055) (lf 6375596055)) (node (lf 12819292319) (lf 918839883542921280) (lf 12819292319) (lf 12819292319)) (node (lf 135805324288167) (lf 6493974572352735019030) (lf 135805324288167) (lf 135805324288167)) (lf 3539277))) (node (node (node (lf 1188972292932182022) (lf 9060483083) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 26940786647049) (lf 1035933474257109032) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 8053850198) (lf 113813212455107) (lf 113813212455107)) (node (lf 132506789224625) (lf 1044943977012838448) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731940489) (lf 1035927979182309430) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 981879283209945132) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540220432) (lf 999895882554654768) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3350935)) (node (node (lf 828750302433935496) (lf 131950455947348) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505322663) (lf 1080963974181027894) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801)) (lf 3244331)) (node (node (lf 53328528777233) (lf 7084387479601361141788) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115624206496) (lf 105561170034752) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925227) (lf 8191246163922941165590) (lf 1925227) (lf 1925227)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 8634058096983858167836) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 112156629172300) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906726061) (lf 8191147090228696973344) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049477) (lf 102263909990440) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 1053962166686400552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 1053967664244621408) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023635) (lf 1071984269562069086) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1080966174479351866) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 8412553067204515938358) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531287650685304852) (lf 828747002958528520) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3293455)) (node (node (lf 8043618172539877081226) (lf 125353386082400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 1080966172667183162) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 94563637493800) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511622) (lf 8855491109851092566092) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13503521126143398363182) (lf 7305703377987562766374) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 9060679720) (lf 647215) (lf 647215)) (node (lf 130304007577771) (lf 819749695819005996) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 666609718516678668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023655)) (node (node (lf 10537312389) (lf 1053947873035026439) (lf 10537312389) (lf 10537312389)) (node (lf 12550856883) (lf 981884780365381686) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825607806998102042) (lf 1044928581165465608) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277083)) (node (node (lf 990879889489084564) (lf 125352379449355) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11732417495893667069982) (lf 8486529196882861523002) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808365639) (lf 6272613642368306118676) (lf 61029808365639) (lf 61029808365639)) (lf 3162439))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 102261024309288) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1908933) (lf 1053967664244621396) (lf 1908933) (lf 1908933)) (node (lf 62129856716849) (lf 936849888971980842) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581133446) (lf 94567329103916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 864785694508711980) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 792724801734443046) (lf 16040730831) (lf 16040730831)) (lf 16040845503)) (node (node (lf 12416458903) (lf 112159246712908) (lf 12416458903) (lf 12416458903)) (node (lf 11437512784544503578662) (lf 981884782378696758) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832738461) (lf 1044946173351772168) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 10805829783) (lf 1026906483658653724) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 918839885153534016) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 6494001593950499291158) (lf 131407143297191) (lf 131407143297191)) (lf 3342673))) (node (node (node (lf 221195) (lf 837755301658050588) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 112155823800360) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 125352379449430) (lf 129207314784459) (lf 129207314784459)) (node (lf 1085498367650955440) (lf 1071984266475061296) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715081) (lf 1080963975456096310) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 8855419034664868462636) (lf 35737416622121) (lf 35737416622121)) (node (lf 16174948559) (lf 114361558278224) (lf 16174948559) (lf 16174948559)) (lf 3547567)) (node (node (lf 50031738740763) (lf 9060483158) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 8412580091001303466042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (lf 3375405)) (node (node (lf 10625756950164884652048) (lf 8412553052910864777244) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 8855419045659984740416) (lf 5033730115) (lf 5033730115)) (node (lf 13355992209000575549482) (lf 6125039693076896153626) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 8855301932278463594524) (lf 12953329809) (lf 12953329809)) (node (lf 13624713411) (lf 1080969471202164800) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 127555698114586) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1400971) (lf 1026906486007955484) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 112158239719464) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 1080983764853325914) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007735) (lf 127556503666756) (lf 1007735) (lf 1007735))) (node (node (lf 14027202705) (lf 102263641767994) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672361) (lf 94566053838892) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823360118928) (lf 828739306377019400) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260681)) (node (node (lf 120407194837147) (lf 9060679766) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515703) (lf 918836585008037946) (lf 1515703) (lf 1515703)) (node (lf 6913024035) (lf 7305586270103599759372) (lf 6913024035) (lf 6913024035)) (lf 3178801))) (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 8486529180390187106332) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 112158239801420) (lf 15369543875) (lf 15369543875)) (node (lf 15906676909) (lf 828753601907441700) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 9060384808) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 131948912312360) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 128650914381920) (lf 121509793849541) (lf 121509793849541)) (lf 135255098540210)) (node (node (lf 1220629) (lf 105562176651328) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 864791189785149494) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 47834326425623) (lf 7674566185375712411656) (lf 47834326425623) (lf 47834326425623)) (lf 3277077)) (node (node (lf 18143888187405) (lf 8053850119) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454618) (lf 102262635151418) (lf 104466155454618) (lf 104466155454618)) (node (lf 128108474425509) (lf 1044931879968833548) (lf 128108474425509) (lf 128108474425509)) (lf 3309887))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 1053936877918584872) (lf 15369281669) (lf 15369281669)) (node (lf 127007486173379) (lf 128649974693972) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175194343) (lf 909828290939273254) (lf 16175194343) (lf 16175194343))) (node (node (lf 1433745) (lf 864785690750451723) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 8043618180232095678508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 101165137092630) (lf 6376005711) (lf 6376005711)) (lf 206716307161204)) (node (node (lf 10256777031044682629126) (lf 112159246417996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416606373) (lf 100063611879478) (lf 12416606373) (lf 12416606373)) (node (lf 122610245066955) (lf 1044931879700398088) (lf 122610245066955) (lf 122610245066955)) (lf 3440925)) (node (node (lf 2214846487) (lf 1080990361923141643) (lf 2214846487) (lf 2214846487)) (node (lf 12953575599) (lf 1035930176930496570) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 1044931880505704468) (lf 131407277777123) (lf 131407277777123)) (lf 3342663))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 102262634922024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1080992560946430036) (lf 1663051) (lf 1663051)) (node (lf 132507192107241) (lf 891813893100847152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957261) (lf 100064618528822) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 94563772039212) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 101166479269930) (lf 16040714439) (lf 16040714439)) (lf 135255903944894)) (node (node (lf 1319061) (lf 9060483156) (lf 1319061) (lf 1319061)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690001951) (lf 5903624713299868942348) (lf 53332690001951) (lf 53332690001951)) (lf 3326247)) (node (node (lf 14966579355) (lf 8633850931400998748188) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 1053947873035190336) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266164902) (lf 7674638250666331865110) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3539301) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 1026906483659014172) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 8855464081656258527296) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458690218) (lf 6494001599448057430048) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 42334217805837) (lf 1080949681536499740) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 131948912214056) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 1026940569861783642) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007715) (lf 127556906319946) (lf 1007715) (lf 1007715))) (node (node (lf 1812111379) (lf 1026922978682372154) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 1035922480349102124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 5903633718300100444168) (lf 6107619411) (lf 6107619411)) (lf 3244301)) (node (node (lf 102815008776339) (lf 119853210615819) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576115755) (lf 918836586618650682) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 7010456379322219577356) (lf 15369789603) (lf 15369789603)) (lf 3408183))) (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 55528088969251) (lf 8855473069064303984668) (lf 55528088969251) (lf 55528088969251)) (node (lf 15369543813) (lf 1080976068271931468) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 1044931881579446308) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 125353654517800) (lf 385041) (lf 385041)) (node (lf 11068262641749675245580) (lf 1080989262411497512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 1053967665184194660) (lf 121510062301325) (lf 121510062301325)) (lf 2023543)) (node (node (lf 1243039678521843716) (lf 105562176749632) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 3959873587) (lf 8633941017687197483062) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672278) (lf 6494001586253917896712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227927)) (node (node (lf 1279039888305586188) (lf 1035953267681312868) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564735) (lf 8634058113476532584506) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 1044949472155140108) (lf 130307497435301) (lf 130307497435301)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 1053942375476805672) (lf 30239724216359) (lf 30239724216359)) (node (lf 15637995717) (lf 1053962166686400596) (lf 15637995717) (lf 15637995717)) (node (lf 16040943847) (lf 1071957877524906022) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695883) (lf 1035922481355735084) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 7527136367765052981292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 747685507328426016) (lf 7449731147) (lf 7449731147)) (lf 1007675)) (node (node (lf 12282224791) (lf 112159246516300) (lf 12282224791) (lf 12282224791)) (node (lf 12349489300) (lf 1035927976699150390) (lf 12349489300) (lf 12349489300)) (node (lf 999920078253867210) (lf 936849886690279432) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522847)) (node (node (lf 4228112411) (lf 126453166309478) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 918839882737614912) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 5903651740395191353366) (lf 131407277777095) (lf 131407277777095)) (lf 3391821))) (node (node (node (lf 9740061023700435124228) (lf 100064618266635) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 981890277923356712) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 1026940568519524438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057856721) (lf 1071957878195994672) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288604689) (lf 1026920779927552054) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 94566053740588) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 882802292242808880) (lf 62128917192783) (lf 62128917192783)) (lf 3227907)) (node (node (lf 1319049) (lf 126450682986507) (lf 1319049) (lf 1319049)) (node (lf 105015642841239) (lf 1035927977907241014) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070927) (lf 6493920523659648335884) (lf 14967070927) (lf 14967070927)) (lf 3522857)) (node (node (lf 1318945) (lf 8633895967397272535068) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 1026926274868330560) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175145191) (lf 936849887629803542) (lf 16175145191) (lf 16175145191)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 1053928081825906716) (lf 6644129827) (lf 6644129827)) (node (lf 8338874188302428700867) (lf 8855491103254022799424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177963) (lf 8191102054232423186464) (lf 16175177963) (lf 16175177963))) (node (node (lf 95118293082253) (lf 100064618266664) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167055019) (lf 8053768232) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 1053962167626055770) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1044946177512521798) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 1053944576446644282) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 7527109351664846848054) (lf 132503030849709) (lf 132503030849709)) (node (lf 119860928987282) (lf 7305586267904576503816) (lf 119860928987282) (lf 119860928987282)) (lf 3211535)) (node (node (lf 8043492070650799079562) (lf 1053962168632688730) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104751532957843482) (lf 1026922976333430842) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15772442819) (lf 1044923083875680268) (lf 15772442819) (lf 15772442819)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 837764092583575592) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687948871) (lf 8634112166567665778764) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 127555698196516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385031) (lf 128652189450280) (lf 385031) (lf 385031)) (node (lf 1351104630041640972) (lf 1080992560946429992) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8117504253868195217548) (lf 1080992561483350122) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986798679)) (node (node (lf 10537312389) (lf 1026926277485690944) (lf 10537312389) (lf 10537312389)) (node (lf 1532083) (lf 8633995060882726027318) (lf 1532083) (lf 1532083)) (node (lf 12765696389844703002650) (lf 1044926382142177288) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162395)) (node (node (lf 121506572230797) (lf 1080989263955099748) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356211743) (lf 1035930175722487866) (lf 35738356211743) (lf 35738356211743)) (node (lf 1062975421309026468) (lf 6272586620770541846548) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 102260219002920) (lf 56628540203047) (lf 56628540203047)) (node (lf 1908935) (lf 131948912312404) (lf 1908935) (lf 1908935)) (node (lf 16040911023) (lf 1071984265803972646) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 1080958477629521964) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 864785692898099244) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 936836691678330912) (lf 14027448523) (lf 14027448523)) (lf 16577847519)) (node (node (lf 12416376981) (lf 1053954472051294284) (lf 12416376981) (lf 12416376981)) (node (lf 34638307680279) (lf 8412697182392592056374) (lf 34638307680279) (lf 34638307680279)) (node (lf 999919527894007962) (lf 1044939576281907208) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089)) (node (node (lf 6375858207) (lf 131950724448368) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 8412634137495366893632) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108608413863) (lf 828750302432985110) (lf 128108608413863) (lf 128108608413863)) (lf 3178833))) (node (node (node (lf 1122437) (lf 9060679691) (lf 1122437) (lf 1122437)) (node (lf 1333091880732508196) (lf 1053947873035026472) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129206509478091) (lf 1035953265466703958) (lf 129206509478091) (lf 129206509478091)) (node (lf 1085498367919587536) (lf 8781541988576371720240) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805715085) (lf 1053942375476805639) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 8412697176895033917484) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078771728) (lf 127555160940592) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3449251)) (node (node (lf 1269787) (lf 8053751815) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 7527136375461634375738) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818512) (lf 7305577262904345001996) (lf 193520556818512) (lf 193520556818512)) (lf 3260715)) (node (node (lf 53330676293661) (lf 7527109337371195686940) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115221553312) (lf 981890278326222912) (lf 106115221553312) (lf 106115221553312)) (node (lf 61030076604459) (lf 8191264178321450680342) (lf 61030076604459) (lf 61030076604459)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 981870488727535644) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1053954470104957004) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177957) (lf 1044931881311010848) (lf 16175177957) (lf 16175177957))) (node (node (lf 112710479093893) (lf 105557411561479) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695816810634) (lf 1080983764853276712) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 125352379449440) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023603)) (node (node (lf 14161207443) (lf 102263642062906) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 8486340043499488362550) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308434414017740820) (lf 6051252706886319079432) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326223)) (node (node (lf 1286173) (lf 126452897726560) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 102262635135034) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603345245797105732) (lf 1044926382410612748) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 94563771711528) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 1053954471044661324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 8191147093527231856678) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 9329115176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 8043600165833586163756) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 666609718919331852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023607)) (node (node (lf 47830836371475) (lf 1053947874981527616) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388643) (lf 1026920777310175286) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350227) (lf 828759097586614280) (lf 122610379350227) (lf 122610379350227)) (lf 3293467)) (node (node (lf 990878240020267148) (lf 125353654681700) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732412989545260630046) (lf 8634103149472806371386) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029808136231) (lf 7010483405318030360596) (lf 61029808136231) (lf 61029808136231)) (lf 3211591))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1026922976333217832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1908945) (lf 1080989262411497556) (lf 1908945) (lf 1908945)) (node (lf 202317723713616) (lf 127555698245674) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187857) (lf 837769595309211702) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 918828887755554860) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 792724802137096230) (lf 13893198023) (lf 13893198023)) (lf 16510730462)) (node (node (lf 1319063) (lf 112159515148364) (lf 1319063) (lf 1319063)) (node (lf 11437512784544503578646) (lf 1026920777310273590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510666272924) (lf 1044957168468213768) (lf 121510666272924) (lf 121510666272924)) (lf 3211559)) (node (node (lf 12819112095) (lf 1053928081825529884) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 105558888316992) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394310) (lf 828753600967917590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375445))) (node (node (node (lf 352267) (lf 918820094950866972) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 112156629106728) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 126451891093590) (lf 120410416439491) (lf 120410416439491)) (node (lf 1085497268139327664) (lf 891817192172601406) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456905) (lf 100064618807350) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688745) (lf 981879284820557868) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948557) (lf 114361558327376) (lf 16174948557) (lf 16174948557)) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 125353386082390) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 8486367067296275890234) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 1044916486805815308) (lf 6913040483) (lf 6913040483)) (lf 3391789)) (node (node (lf 10805829789) (lf 8633913981795782049820) (lf 10805829789) (lf 10805829789)) (node (lf 5570601027) (lf 981890279936835648) (lf 5570601027) (lf 5570601027)) (node (lf 13355992209000575352874) (lf 6272613645666841002010) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 864779649745649808) (lf 864776898415689756) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161584323) (lf 105561170116672) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 6125057710773940551712) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1663115) (lf 1035913685262712860) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 6443139112) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 119854821277786) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974947) (lf 936857586492899398) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252833928) (lf 102263641784378) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 8634103141776224976940) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1044912088490803208) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 102814874558611) (lf 9329115222) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 8486421110491804434490) (lf 12953526455) (lf 12953526455)) (node (lf 15504023779) (lf 1044917586317459468) (lf 15504023779) (lf 15504023779)) (lf 3244337))) (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 8634103132980131954716) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 8634058123372137234508) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 7305658340891777351716) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 9060401192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 8053850152) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 131949449314400) (lf 130305886871749) (lf 130305886871749)) (lf 991349)) (node (node (lf 46731190509587) (lf 105558753935371) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080969475564880016) (lf 8043645207327418089526) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 65427317907527) (lf 1044923083607244808) (lf 65427317907527) (lf 65427317907527)) (lf 3326229)) (node (node (lf 1279039888305635348) (lf 9060679776) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155389082) (lf 981886979791339578) (lf 104466155389082) (lf 104466155389082)) (node (lf 125909316706469) (lf 936849886958714892) (lf 125909316706469) (lf 125909316706469)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 94566053412904) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 8053768276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192058063) (lf 936849888703545382) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695889) (lf 94567060373548) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 8633913990591875072044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 101165405528090) (lf 7449747535) (lf 7449747535)) (lf 25233924212)) (node (node (lf 10256777044239291965446) (lf 112159246434380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12013838485) (lf 981884780365398070) (lf 12013838485) (lf 12013838485)) (node (lf 122610245066907) (lf 882806691161735176) (lf 122610245066907) (lf 122610245066907)) (lf 3473693)) (node (node (lf 4228128799) (lf 1080990363735162982) (lf 4228128799) (lf 4228128799)) (node (lf 12953575583) (lf 8855491099955487916090) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643271) (lf 936849887495585812) (lf 128108608643271) (lf 128108608643271)) (lf 3162443))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 918839882200645672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829174317131) (lf 128650914381908) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192074449) (lf 909828291610361904) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214731785) (lf 981884783385329718) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 94564443127852) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 909820591069544490) (lf 16040845519) (lf 16040845519)) (lf 3162371)) (node (node (lf 12416360585) (lf 6443139083) (lf 12416360585) (lf 12416360585)) (node (lf 101717107859607) (lf 8634103147273783115830) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 6051198665889813790732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408169)) (node (node (lf 12819095703) (lf 8855211860285916020764) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 1080969471202066496) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870067985174806694) (lf 1044931880639922198) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359063)))) (node (node (node (node (lf 548875) (lf 3359079) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1053928081825890332) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1026926276210622528) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458493610) (lf 828753601639006240) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 80999653353768227677749252) (lf 85770967646236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 8053751848) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 8855473103149164445786) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 127557308973136) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 1035930177937129530) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 8855491092258906521644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839151123) (lf 6124994647185017716744) (lf 5839151123) (lf 5839151123)) (lf 3260685)) (node (node (lf 120409073901723) (lf 1026940570868416602) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 102260353433658) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 6125039685380314759180) (lf 15772475619) (lf 15772475619)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 1035913684256079900) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311429) (lf 112158239883340) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929871) (lf 882806693040783396) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647185) (lf 126450682626059) (lf 647185) (lf 647185)) (node (lf 1351106279510458404) (lf 125352379449384) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323533) (lf 1080989262948466788) (lf 130306155323533) (lf 130306155323533)) (lf 8121147495)) (node (node (lf 10537312403) (lf 1026926274868150279) (lf 10537312403) (lf 10537312403)) (node (lf 3691405347) (lf 864791192066850870) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 88521223397525) (lf 1035953265466703883) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 8855419042361449857082) (lf 35738356244535) (lf 35738356244535)) (node (lf 1062977070778040516) (lf 5682272796012252938260) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 56628003282983) (lf 100063611633704) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712327) (lf 119854821228628) (lf 1712327) (lf 1712327)) (node (lf 16040943823) (lf 1044939578295173158) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302663) (lf 1035922479140667403) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 864785692092792876) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 792721503602212896) (lf 6375989319) (lf 6375989319)) (lf 25502367860)) (node (node (lf 100615985488019) (lf 112156629106699) (lf 100615985488019) (lf 100615985488019)) (node (lf 11946721428) (lf 1053942375477067830) (lf 11946721428) (lf 11946721428)) (node (lf 999920078253867162) (lf 999900281473581064) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178785)) (node (node (lf 6375596059) (lf 128651921129578) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 918839882871832640) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 828747003898052630) (lf 131407277777063) (lf 131407277777063)) (lf 3457357))) (node (node (node (lf 1188959098322862084) (lf 105562176487435) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 22542605918217) (lf 105559559241768) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 119854821228630) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507057856689) (lf 7305793455477668479024) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 1053936877918928940) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 936845487368699952) (lf 62128917192781) (lf 62128917192781)) (lf 3260675)) (node (node (lf 1515681) (lf 128651921014868) (lf 1515681) (lf 1515681)) (node (lf 100617327796375) (lf 8855491097756464660534) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070879) (lf 828743704692031500) (lf 14967070879) (lf 14967070879)) (lf 3162411)) (node (node (lf 53328528793629) (lf 8855256896282189807644) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624272048) (lf 1053947873035206720) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175145189) (lf 127555698081814) (lf 16175145189) (lf 16175145189)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 85769960734748) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1053947873974894656) (lf 1613893) (lf 1613893)) (node (lf 15906726117) (lf 1044926383752790048) (lf 15906726117) (lf 15906726117))) (node (node (lf 112710479126669) (lf 100059182333963) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167022243) (lf 119853210615848) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 1080983765390327898) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 1071984267951456326) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 1053944576715079738) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 837769591886659638) (lf 132504104607919) (lf 132504104607919)) (node (lf 46734814781461) (lf 1044917586049024008) (lf 46734814781461) (lf 46734814781461)) (lf 3244303)) (node (node (lf 8043618172539944263818) (lf 119855828107354) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11585104749883086422042) (lf 1035930175722389562) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15772442787) (lf 6272640659568023879692) (lf 15772442787) (lf 15772442787)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 864785690750451752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 8855473095452583051340) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076833839) (lf 828755801064947750) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 131950455947304) (lf 385055) (lf 385055)) (node (lf 1351106279510409228) (lf 128650914381864) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707800064226900869260) (lf 792708309462679560) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986798647)) (node (node (lf 1286293) (lf 1035933476472012864) (lf 1286293) (lf 1286293)) (node (lf 1466531) (lf 918834387595395126) (lf 1466531) (lf 1466531)) (node (lf 12765696389844702937114) (lf 6494019600652427411464) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195163)) (node (node (lf 88521223348365) (lf 125352379449351) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576148527) (lf 1053944574500405306) (lf 34638576148527) (lf 34638576148527)) (node (lf 1062977070777794724) (lf 7010456383720266088468) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88858040197222780681601030) (lf 102260353220648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712325) (lf 8053850196) (lf 1712325) (lf 1712325)) (node (lf 8855513644349823500462) (lf 828759099868315690) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695903) (lf 94566053412871) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 8633941012189639344172) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 127554087247904) (lf 14027448519) (lf 14027448519)) (lf 16577847487)) (node (node (lf 1237141) (lf 1053954472319729740) (lf 1237141) (lf 1237141)) (node (lf 34638307581975) (lf 8634058111277509328950) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 1044943974328483848) (lf 14832853197) (lf 14832853197)) (lf 3195173)) (node (node (lf 86441664369572614550798358) (lf 774704900767809564) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1581121) (lf 8633995066380284166208) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 8191075027137100775446) (lf 131407143526567) (lf 131407143526567)) (lf 3244369))) (node (node (node (lf 1187977) (lf 85770966990876) (lf 1187977) (lf 1187977)) (node (lf 1333088032240467976) (lf 1080969471201902632) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410282221763) (lf 1053967664244621398) (lf 120410282221763) (lf 120410282221763)) (node (lf 1085498367919587504) (lf 1044946176036126768) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 1053942375476805643) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 8486484153190006341676) (lf 16040583343) (lf 16040583343)) (node (lf 14027448525) (lf 127555160989744) (lf 14027448525) (lf 14027448525)) (lf 3482023)) (node (node (lf 32437539397651) (lf 9060679764) (lf 32437539397651) (lf 32437539397651)) (node (lf 7010591510958326464662) (lf 864793388674187322) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818464) (lf 7453151215494289850380) (lf 193520556818464) (lf 193520556818464)) (lf 3309867)) (node (node (lf 53330676293649) (lf 837755298235498524) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 8412697187890150195264) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 8781587010278994346006) (lf 58830516477995) (lf 58830516477995)) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 1026906483659112476) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128261) (lf 112158239785036) (lf 46734412128261) (lf 46734412128261)) (node (lf 16175177933) (lf 891813892027105312) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552966797) (lf 105562176487464) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 119854821228584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 1053968763756265568) (lf 114912724082885) (lf 114912724082885)) (lf 1859795)) (node (node (lf 12013756563) (lf 102263910498362) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 8633913996089433210934) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531287650685190164) (lf 6125039683181291503624) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3178773)) (node (node (lf 18143888236565) (lf 126450683084811) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 102261024538682) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603345245797105700) (lf 7231889365801174908940) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3162431))) (node (node (node (lf 4630585349) (lf 3473779) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 981879282806915112) (lf 11611185285) (lf 11611185285)) (node (lf 13893165251) (lf 1080976068808933452) (lf 13893165251) (lf 13893165251)) (node (lf 132507192090855) (lf 1044931881713664038) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187979) (lf 837764097751072812) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 8633895976193365557292) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 127552745070604) (lf 1695823) (lf 1695823)) (lf 16577781943)) (node (node (lf 47832446984211) (lf 1053947873035026443) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388627) (lf 1035927976699134006) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 7305703361494888349704) (lf 122610379350219) (lf 122610379350219)) (lf 3326235)) (node (node (lf 990879889489035404) (lf 1053968765702455398) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691405495) (lf 8855464078357723643962) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400242012121219142) (lf 6494001592850987663380) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227975))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 1035930175722176552) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077577) (lf 125352379449428) (lf 15638077577) (lf 15638077577)) (node (lf 202317723713584) (lf 1044943976610185258) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1140957193) (lf 837769595577647158) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 918828888426643500) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 101166210834470) (lf 14966972619) (lf 14966972619)) (lf 16510730430)) (node (node (lf 1237129) (lf 9060401236) (lf 1237129) (lf 1237129)) (node (lf 11437512780695877238806) (lf 1053942375477149750) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1071984263790706696) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 14966595743) (lf 1080949679992406044) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 981890277923520576) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870068535266394278) (lf 828759098526138390) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391829))) (node (node (node (lf 614411) (lf 85770967351324) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1026932871938015272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 128650914381910) (lf 129206509461699) (lf 129206509461699)) (node (lf 958563) (lf 909831590682116158) (lf 958563) (lf 958563))) (node (node (lf 14026940553) (lf 100064887242806) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 1035922479141093420) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432081) (lf 15570763899) (lf 14027432081) (lf 14027432081)) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 126452897726550) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 8633941019886220738618) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 8781316788803793485836) (lf 7181475939) (lf 7181475939)) (lf 3440941)) (node (node (lf 10805813393) (lf 837755300651417628) (lf 10805813393) (lf 10805813393)) (node (lf 6644342851) (lf 1026926274868412480) (lf 6644342851) (lf 6644342851)) (node (lf 13355992207350703931434) (lf 7010483408616565243930) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 8633995046589074866204) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 8486529200181396406336) (lf 15235326147) (lf 15235326147)) (node (lf 129207851638955) (lf 6493992592248802672672) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155085) (lf 1035913683047514123) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 125351037141032) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 8486529214475047567450) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974931) (lf 127556637884486) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 981886982408585274) (lf 1204243) (lf 1204243)) (node (lf 35737416572945) (lf 8855464070661142249516) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839167571) (lf 828743704423596040) (lf 5839167571) (lf 5839167571)) (lf 3326217)) (node (node (lf 120407060603027) (lf 119853210615815) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581241) (lf 8633995063081749282874) (lf 1581241) (lf 1581241)) (node (lf 15772459235) (lf 6125012663782550487052) (lf 15772459235) (lf 15772459235)) (lf 3309873))) (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1026906485001322524) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 981896877006602316) (lf 15369609413) (lf 15369609413)) (node (lf 8855504637150434525356) (lf 1044926384021225508) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 139275) (lf 9060483112) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 1035953265466703912) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8855473108646722584676) (lf 112713566560397) (lf 112713566560397)) (lf 958565)) (node (node (lf 46731190509573) (lf 105562176667712) (lf 46731190509573) (lf 46731190509573)) (node (lf 1080969475564863632) (lf 8412580088802280210486) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232641372183) (lf 828752500516749320) (lf 52232641372183) (lf 52232641372183)) (lf 3162391)) (node (node (lf 1279039888305635340) (lf 8053850123) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 102816283967642) (lf 8412697184591615311930) (lf 102816283967642) (lf 102816283967642)) (node (lf 130307766132901) (lf 999900281742016524) (lf 130307766132901) (lf 130307766132901)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 100061329932328) (lf 1368103) (lf 1368103)) (node (lf 14027382981) (lf 119853210615892) (lf 14027382981) (lf 14027382981)) (node (lf 16175194319) (lf 999900283486847014) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302667) (lf 94567060389932) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 8855274919476792344620) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 909811794976522266) (lf 5302214727) (lf 5302214727)) (lf 1007723)) (node (node (lf 84023517546408279781031942) (lf 981896878013235276) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416491669) (lf 100062001283126) (lf 12416491669) (lf 12416491669)) (node (lf 122610245001371) (lf 891813890416492552) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 6375612447) (lf 126452897874022) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309471) (lf 1053944575440011322) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608643239) (lf 1044939577087213588) (lf 128108608643239) (lf 128108608643239)) (lf 3195211))) (node (node (node (lf 1630343) (lf 85770966892555) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 105558753935400) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829040083011) (lf 131949449314388) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192074417) (lf 936849889374634032) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473609) (lf 100064618610742) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 1053936877918912556) (lf 12819243183) (lf 12819243183)) (node (lf 8781650092566125297862) (lf 101166881873968) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3187075)) (node (node (lf 1220745) (lf 125353386082388) (lf 1220745) (lf 1220745)) (node (lf 135802102669479) (lf 8855464076158700388406) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913153249393488019486) (lf 6124985642184786214924) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424553)) (node (node (lf 14966579351) (lf 774704905868115996) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 105561170018368) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789404901) (lf 855785094336987158) (lf 132506789404901) (lf 132506789404901)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 85769960718364) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 8634112159970596012096) (lf 14161633475) (lf 14161633475)) (node (lf 1062978719843958954) (lf 7305658338692754096160) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 81000833945388945089052676) (lf 85771236081692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 125351037157416) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 1035947769116541018) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007667) (lf 1071971072872398928) (lf 1007667) (lf 1007667))) (node (node (lf 5570224147) (lf 1035930175722176523) (lf 5570224147) (lf 5570224147)) (node (lf 91882494649641645491159056) (lf 1053936878858616876) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569923) (lf 6493929528659879837704) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 120409073868947) (lf 1026940568519524363) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104751532957909034) (lf 981886979388637242) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007363) (lf 6272613637970259607564) (lf 15504007363) (lf 15504007363)) (lf 3522871))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 1053928082765594652) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878448541828) (lf 8634103159368411021388) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929839) (lf 936849888569327652) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253963) (lf 126453166161960) (lf 253963) (lf 253963)) (node (lf 11068262641749675245580) (lf 1080990361923141672) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1053968764695822438) (lf 121509793800333) (lf 121509793800333)) (lf 8121147479)) (node (node (lf 1220755) (lf 1026926277217255488) (lf 1220755) (lf 1220755)) (node (lf 3691405331) (lf 918834385313693750) (lf 3691405331) (lf 3691405331)) (node (lf 52232909840411) (lf 7305658325498614562824) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 88521223397517) (lf 1035953267949748324) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244511) (lf 981886981401952314) (lf 35738356244511) (lf 35738356244511)) (node (lf 1062977070778040484) (lf 6493929535256949604372) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 56628540153895) (lf 864793387331960872) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638077639) (lf 125351037239380) (lf 15638077639) (lf 15638077639)) (node (lf 16040943791) (lf 8191264187117543702566) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433735) (lf 1053936877918584839) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 864785692227010604) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 101165808181280) (lf 7449731143) (lf 7449731143)) (lf 1941725)) (node (node (lf 819742003734659206) (lf 1026932874287022156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12349374612) (lf 1080963973643943990) (lf 12349374612) (lf 12349374612)) (node (lf 999920078253801626) (lf 127555697967112) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211553)) (node (node (lf 4228112407) (lf 128652189565034) (lf 4228112407) (lf 4228112407)) (node (lf 12819292335) (lf 8043699256020504772672) (lf 12819292335) (lf 12819292335)) (node (lf 135805324288199) (lf 6125039690877872898070) (lf 135805324288199) (lf 135805324288199)) (lf 3490125))) (node (node (node (lf 9740061023700435124228) (lf 9060401163) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 1026926274868150312) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 128649974775894) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057660081) (lf 7674737344151785357360) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 1035927976698888203) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 94566053756972) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 999895882152001584) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3318163)) (node (node (lf 1515657) (lf 128652189450324) (lf 1515657) (lf 1515657)) (node (lf 105015642742935) (lf 1053942376416755766) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177917086) (lf 7010429357724455305228) (lf 122610177917086) (lf 122610177917086)) (lf 3195179)) (node (node (lf 53330676293663) (lf 819740902141902876) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624272032) (lf 1080969471202082880) (lf 106115624272032) (lf 106115624272032)) (node (lf 131957033582820) (lf 7453376400973216923670) (lf 131957033582820) (lf 131957033582820)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 8412697168098940895260) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 1080969471739166784) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906726093) (lf 7305703374689027883040) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552868493) (lf 102263641554984) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 1026940568519524392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104516) (lf 1035953265466703968) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023651) (lf 1044957172897398858) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1080966174210916410) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 8043618185729653817398) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287650685304900) (lf 6493947543058389352456) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3260687)) (node (node (lf 8043618171440365453450) (lf 119856096542810) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124557991190806554) (lf 1053944574500307002) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8634112179769926238370) (lf 6494001588452941152268) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473723))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 918828887084204072) (lf 11611185315) (lf 11611185315)) (node (lf 12027736546106338197510) (lf 1035940072535146572) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 828759099599880230) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647199) (lf 131950724382760) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 131949449314344) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 127552476635144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986667575)) (node (node (lf 1220741) (lf 1035933474257109003) (lf 1220741) (lf 1220741)) (node (lf 1466515) (lf 100061330178102) (lf 1466515) (lf 1466515)) (node (lf 12765696388194831515674) (lf 828755799051681800) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244315)) (node (node (lf 720662262378037388) (lf 125353386246244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96111964126363120197550110) (lf 102262635233338) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 6125039689778361270292) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 981886979388424232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077637) (lf 1035953265466703956) (lf 15638077637) (lf 15638077637)) (node (lf 1974385) (lf 7231916403891613597738) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 94567060668460) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 8855301941074556616748) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1071944680499691552) (lf 14966989007) (lf 14966989007)) (lf 16577716415)) (node (node (lf 10805764233) (lf 1080976069815566412) (lf 10805764233) (lf 10805764233)) (node (lf 11437260579116744491030) (lf 8855419040162426601526) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832853149) (lf 8191264170624869285896) (lf 14832853149) (lf 14832853149)) (lf 3309861)) (node (node (lf 10805829787) (lf 837755296490520604) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 8855355995265201438784) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 8781370837496880168982) (lf 135805726941351) (lf 135805726941351)) (lf 3293521))) (node (node (node (lf 106507) (lf 819740903148535836) (lf 106507) (lf 106507)) (node (lf 1333091880732491784) (lf 105561169854504) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129206375243971) (lf 1080989262411497558) (lf 129206375243971) (lf 129206375243971)) (node (lf 1085498367919390896) (lf 8191291214212866113584) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 1053942377691824182) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 8634058105779951190060) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 108864000188486) (lf 132505178595533) (lf 132505178595533)) (lf 3514795)) (node (node (lf 50031738724379) (lf 9329115220) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 8043645209526441345082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556703776) (lf 7674512144379207122956) (lf 193520556703776) (lf 193520556703776)) (lf 3326251)) (node (node (lf 10625612834976808796176) (lf 8043618171436002656284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 8634058116775067467840) (lf 4765294659) (lf 4765294659)) (node (lf 13355992209000575549514) (lf 1071984264730230806) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 1053928081825988636) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512599404548) (lf 112156629188684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177901) (lf 936849888300892192) (lf 16175177901) (lf 16175177901))) (node (node (lf 6346382602072256233604) (lf 105557411561483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 125351037239336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301387) (lf 126451891093600) (lf 121510062301387) (lf 121510062301387)) (lf 1859763)) (node (node (lf 14161240211) (lf 918839886160166976) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 837769594302578742) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470535) (lf 6493974564656153624584) (lf 52232641470535) (lf 52232641470535)) (lf 3195157)) (node (node (lf 18143888236557) (lf 128651921014880) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 1026922976333447226) (lf 102816351084699) (lf 102816351084699)) (node (lf 13134604253569890156580) (lf 828759097855049740) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244351))) (node (node (node (lf 1409392645) (lf 3506547) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 94564442800168) (lf 15369347237) (lf 15369347237)) (node (lf 15503777987) (lf 6443155540) (lf 15503777987) (lf 15503777987)) (node (lf 16175194347) (lf 8781442903887011250214) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187975) (lf 837764098019508268) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 819749698234925100) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 792714906532446228) (lf 5436465227) (lf 5436465227)) (lf 206716307161204)) (node (node (lf 47832447049751) (lf 1080969472745799744) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 1053942375477051446) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 7453277314084833198088) (lf 122610379350171) (lf 122610379350171)) (lf 3375389)) (node (node (lf 1302559) (lf 1053968763756265483) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 1026922977675739194) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219110) (lf 1044926382947483668) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260743))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 1053944574500093992) (lf 127005875298467) (lf 127005875298467)) (node (lf 1908873) (lf 1053968763756265556) (lf 1908873) (lf 1908873)) (node (lf 1657386792661942320) (lf 1044957170749915178) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731789) (lf 864791193073483830) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 8633995055385167888428) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 936839989810561062) (lf 16040714443) (lf 16040714443)) (lf 16510599358)) (node (node (lf 1515671) (lf 9328836692) (lf 1515671) (lf 1515671)) (node (lf 11437512784544503480342) (lf 1080963973644025910) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 5534689831825006821388) (lf 53332690034775) (lf 53332690034775)) (lf 3260711)) (node (node (lf 10671579287) (lf 85769960357916) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 105559559405632) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8781695141208057757862) (lf 7231916392896497319958) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424597))) (node (node (node (lf 1155211) (lf 85770967367708) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 1053954470104891432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 131949449314390) (lf 129207314800843) (lf 129207314800843)) (node (lf 958547) (lf 936853188446388286) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 864793392096739386) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605737) (lf 1053936877919010860) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 130854232744046) (lf 132505178579089) (lf 132505178579089)) (lf 3211529)) (node (node (lf 85232590957989897410068490) (lf 126450683002891) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 864793391090106426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 5682272791614206427148) (lf 7181492323) (lf 7181492323)) (lf 3457325)) (node (node (lf 12953329821) (lf 8412580074508629049372) (lf 12953329821) (lf 12953329821)) (node (lf 5033746499) (lf 1035933474257371200) (lf 5033746499) (lf 5033746499)) (node (lf 131407546245323) (lf 6494019610548032061466) (lf 131407546245323) (lf 131407546245323)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p30224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac1eb830a9f2f072c02e83551f2d1ce603c87389f4f3e9c1dd444580ce11127f5cf5f0f3d1ce60bf873905053fa630c82c68ee718fc37047398ee61ce23d1c7f30f453f9e34c86de9bd3390c1aa8de88f931e943e44fe58e121cce42987329fc704240a04fe18102078c7db4ebf842a09123b7c76f05051c5e0418ebe81771c5c05d44d58206135406c4fdf8a0e3b027dbc1030e57135c06c46f18de20242391c8250e451c5602c80bb00b21c54421872b1f6e05027eec65909e13f6e03d8f709fb31ee437e46e780b201f43738fc09faf20d43d987b107c13f5639a87ba9f730ffc7dc4f3785ae3cda7e9c1031f9d3f463dd87c790aa1f1a7e7c08305c60362243c085090d3f3618d80d89ebb02ec7ae8142891702142454fcb80ca0b9406c4fc7839601e47e34fc986aa1d827e3c10d1f8b0d547b84fc3806e02427e0c4bf00b20ffc21b4fbf80b210da7dec7d309e11c6e38d80ba9f7701640a14fb98be611ba7dbc35104c13b562b88ed49f6b1c043ea4fb3884a16ca388c71101753cee79d82569f4f3e9c05d483990b620e434a4fb18ce20c927d7c05904da00ec03547858e021e127d6c0e504de0b443b04fab87060de27d4c57109e53d1e0df80c101a618e41dc865707aa0c923b0c0591ec61fcc3b08255001e00147a34f6380b21c143978f629f4f1c5c3d0c8250f413e96150831e9e97005405d8f4b0dd11dd63f987748f871e943e146f18de202ea389c71301753b5605d84f31daa1c427d1c03900b203940ce806d0e3e04a27d0cf8907c13e7e2118ecc9f3b3dcc0fb4f53842a3d4a7cdc05901ba02340368f998e021c2a7cbc10d028109f61c6827c9f2b142c2af85329e5f01947974f9380f609f27c8c2730ed221327c7c2ff07c11e4e42d87928ee720943b94f8d8eea1fcc3874f8b81ea0af418f4f6b80fe03d415e8f6a9f1321243d54f87844e0d327c2c2e504c11b063608f838d9a211c42d88588ed320c43b44f3581763cd403646c38d4a142436146f78dee1f8a797c2e51e5d3e0677f85748fd3216c3f44f7f86120f623d3cf5f0ee11e463c888650f4d212642588488e331c6405d47dd90b61f727bec13506953dee1ec86fb8df61e420dac3f301e606d238fc71f10aa1bfa7bcc4d901b11bbe07886ee9e6703040638f329eef09fc3b7c0bb1e961dba3b6c8530ed93dd610685bb04b51d76421875c9ee71d44380c8430e013db602e826f1ed93dc602d80bb1eba051a7b7c8650f213db601c806a9d831a543668ec1106d3cfe34a8f3f10013dae026809e9ecf21543b7475980ba3d9a378c71110a61c22377c07f008e027a373c7c301761bc438d406f8eb21d8437386ef0dfa1f040374f598e2a02ea037cf5900dd3da605d84370e2a1ef642187bc9ecf083412b4f6587fe149c21d4f6380d6000c0a04f619eba02ea7adcf5b01753d7e421872a9ebb1cac42187149eb71c5c2e781408f0f1bbc3c34f59800e10da0dac07f036a3cca393c8530e4d3d5e02d803b01ca3d5603580bb1e6b3cd437e4f5385e201941b182609ea3209439c4f439e861d627a7c1c902813d3642987588e6b215439a47b990a61ee27a5c8550e2507e63a681f89e9303ac0fb80bb1e6a1d320cac08103291d7e060831e8e5b1cb4412875e9e8f05040358f458e4e3d0e42986fc8e9f07dc094874f1e83215438f4f3f90ca20da79cc0831e713cf637787609033216c40c4f3b8ec202ec37787189e730bb414d4f37841a09523c1c30b01761e0c79ac8530e213cce025809e9e6301941788f2f842a0982796c06505e20854131482f8cba1bd637a882e9e5703ec1914199810206623c7c6430db91be637c878e9e53087c11086a28d8714643f186c30def1bdc42747a78f4e0f6a793c6ad0d7d1bce42486f30f560f62792c33106953c8e77380328df71bec3d34f21842e01341224f1f87b60d6c78ec7a70f1321943c44f1b8aaa1b4241dc83b0d293c6627f86769e2f1d0c3efc84b0fbd1f9e3f388650e7d3c5608083f29e271fbc3ff87989e231f6c787c8650fcd3c3607f831e9e1714cc34a87eb109620ea3f2c8650fc90c761d183a5067e0a6218ac31d062a0362784c22505de0a62783c2ed052d3c1617582989e07185c2aa847909613c0635f85731dff212442587fa9dfb1aa428385169df7086410b83a69df30e8c1d38ef78106085c17682989deb0efc1d14ed188123b42779c08509b61024245479d90a61e72778c7bf0b9f209439645c58b8a173c3514eef86660d22776c0cb01a200ca775c6a70b423ba6366880510962172773c21904361a8a772c4e501b13b8e08a85129dc307742b74edf817e03341024edd8c4a1b4276dc3251db3034c1024ed781fe0fa41924ed590a61f4a769c12f046e00ca768c08509b6120a24ec0850806127426984829d9f1b341ec885910b61ea2766c243047600ca765c6251d9315643684ec78d9211a4762c5311d871b343f38ec190ca215a75fc2ef05353af610e82969d771b2423485fa9d731a94360859d1d6f211c401c85b10053ad63648eb3855a3ac6366877f1062217a757c6c908d214da756c6a50d5e1b0a755c11f03253aa634e86990bc2176c17982608d8b1a943624ea78d4a1ac43614ea5860a1982751c6cb06560eb41c74ea1843a0bac1344e9f8d92157c28585309d3b0c141564e9b849e09ca35fc6a50d7d) (ReplayFast.packedGroup 6 0x243c36586c0872f2724355839720de1d0a1cbc3970d9e25fc4e486ab0d3601e403e807711de24dc1df8ef520e626440c488870d7e211c3bd87cb103241b44e19079119a189483ec95120f713b424c507980f201dc03d82b1034e0bdc0f583f091df25fc4e486bb11de1a6c34c807d1d4e211c3f48e9f132241d444381890a9a41de36b83a2a0eb01e403b8de8872f25fc4e486bb11de01e403e8077072e24dc75388470e821fa474f89910da2155c4438de983e6069a1cbc97f13921aec355869b00f20e5c6f4899120e73e54838d06f0fd537a6477807d20e2243c77a83a10da215040c6818f1d42053c1c38de8a0e30cac03c807b20e20e521cbc9c90d7623bc355807900f60eac1df890f06560e5c838c79520df212435f506d80fa01ec30d8613135a26fc835c57d0bf941a62848536a0cf01743e087bd1e7a3d640058256a0cb01f42658710a0c715542a8474b8b7e204c3a543bb871a0eea7ecc4371fb201aa830c1dd02021caa778c05b0a4e21547788146a0bf068c04643b785a60f5c1db505d8b1a182282dc2d307ae1c643d183b6a0b300f421b90579fb201b282ac2e707c63ec2829c047014141460ef81170321413e31284b88a8b1514755504d8a7e15ba825c11d06660642824c3d7038a3e72823c1cf06aa0502822c245066a0d2a821c0e300821254048500d8c2a4032820c191032a047c2a54fef8b2a3fba2cbc5970d4540fe03f81baa07b11142304f438d761b6a206c40d08161a8a3b7c07b05b20e343b74e7d9e86095a6f4cde91cf940ee32386daa0730b9c07f83e7063d40de1048faf1e86095281ac33106913ec60818fb0a067018c0f280d8a06300dc24a806d1f32023a817c6170c1d40b630b8ec8a057193436d5029898a1c4a813c5870b59409630990238c7e1832810c2e90cce0c8a80fc7711ebe3e5a80ec2bf0da1406e0f483d2a03318743685017871a072c0bd4f6582f63d9439b5015863e0c9430f82c8a0270b9c0f48fb6a02318747644ee583d23b92807c61905913b9617a8ee4a01b161c307500b82823ff67fe8128a013125404750079e1e1fdc2b9500582861cb412d466b8cd61b42801c2c10da13ffe388871b0dfa1f0c7ff50019dce09127ffc06b000e10d27fec7270e393fee293814683f31c440fc4fbd8e223ef27e1cfc307a53fe620084449fef0ccc1d34ff587120f4a7f1c3f307a53f1e380806a9f870bd436d4fbf87ee10da7ddc7b10d993ee627d867a9f5b185c3684fa98c423b227d1cf0f0a613e6e1c483d507a53dd6046870b1ecb1c840944f578df21a527a3c6cd0f620f6a203c407080a1a8a79dc06b1e8a3d3a76dc8590ffa15ca1bec7cf10b10dd61ba869b06f91c5603287149da713447a346f180ee1bc2432c05d1e751b9e26386e680df017c037486383863d5a430c1371da509f603d827c90bf130c7d4485d80fa3ee242dc2dd1f8d215e02f8f7490ab13247b2485382163e8a425c0771f35210e07f8eda9077070c7f144d580ce1352418c1c31f7520a60e18fac904f13047df482580ee3f0a035c05900d501b602c806c80e3016403845fb8d8e17ea2fec6c70bf917e636385f88bef1b1c2fb45398d9214e229ac6c90a6914c636485308b3f1a9c2cf417b80f205ea12ac05d04a9024603b809084ff01ec13f417d80f205f20bfc07902fd10de02f8436811b01dc046446b80fa11aa21ac05f086910ee02f843a8873017c21c425b80ba096a12bc05d04ad096602e8258828f016c0a3414380b6050a0a2c05b0289050602d814088db01f4236408f80ee023a28ec6a90a39146e354851a8a331aa428c428380f60a0a237c07d08dd0e3e365838e8a6f1b2429b45338d9214ca1cbc6cb072d0e56365839487271b2c1c943918d960e4228bc6a90a2d0a0603d82808b431a9c2d0459b8d4e166a2cec6a70b392086425883a9023212c408478d90961e323b3c84b0ecd201642588048fff216c42b47cb90b61f2a3bdc85b0ef51d0642d87408dd7210c375472190861c82388c8530e211b9642986e48f8b214c41047b390a61f120eac7b303a91ec63d987b08f371ecc3cd47818f661e023b5c7b30ed51d263d987488ffb1ffc3fe47ef8ffe1fba3f1c7ff0fc51f3e3ff87ce8e8f1ffc3a3481d90622072409c83110251f3641887cc900f20c440346ed90ca1bb240bc865102d2036432880c8f4b1e9441447f58f4a1fd23ecc7a50fb11fce3f988268eaf1fcc3ab4753904a1d4a374c8550dd11d5642a87548d9b218c366485990c21b3242bc8590d99210642b86cc907f217c366483d90ba1b3234ac8410d2920de41f86948e9720f434a46ed906e1a520eac74b03a9005637680148dd71bac00a46e98dd20052372c6e500293e7607280591f393fce1c681cb05b20eda79bc05d1e6d3d3e086805b1e9d3e160328f849f2b1b247ca4f0981063c22782c0831e093c1e0418f068907021424140a580fe0292051c07f014509860328260890b02142424489810a1222134c06504d10996032826484c70194131426780ca099a14fc083053d0a5e04182968533020c14c429b81060a6a75ec0831d790a76041829c829f018c0a740a180fe028204fc07f013d3aae0408eaa832702040c94191810206420cbc081032d3a860328ea09fe31d440fb4f9d9f3a01aa7f7c59300651dfe418877e9edb039c7b64fed85a6)) (q (ReplayFast.packedGroup 6 0x274e13d86cb070e18a433491390566022c44783ed07561b641c7912f0f2e265c40e8eba855344641549023139d0aa688c895b12ee23641c3807f00560064041827b13a6186c33789bb085e106c72b82a91b39274e1138e2d0b5e1a7c1a449a9870e446446c89a9010a020c89b89d31c5a40342f690ff139d44e63548eb09c5b22ec4ad897711b200ac00c8029137610bc122841b045e38b289bc95b12ee02140158019010613b489b89cf201a26ec217841b1d0144de13d8e58a26b08bc2d051338af61a9c76051318caa1b6a897c0850102155c2a7512d80520982895c4ed1db544a688c88fca24f42d42ba50238c26408a892c41b0b35448e20d8837906e44863f18516a23f1f8c41b511d8c361b4225bc559096d446e20d8516a2331b2c88bc6a5222b1ffc889c8470d8944462c6864b0c2143fe13d8e5a9b171b2c6c74d8980fe020c31190fe9aff36246c5838d1afd443e03f808306324412886c6cf058d36e63668749035135fe03f80811afe362a478c6b10d5a23c269ac26d04d634d26c7c6a50d8136260418d891b1e067c0d08db89b1f362403f80831ad206746c748878d4a216441e87e3110d442e23485309b97142428c4dad8afa09ec23485fc9aff442c1aa8dad1b96068c6bf45c38b861a8a885c07f010237e46d881a31b0d442641f86f50cb5441e30c86d0a20b187c1634dfb903a1e5a417c82f107d36ce41f88070b35362603f8083010236246fd81a31b65440e40e85f8a20301fc16380bd064943fe11f82c8a11f17a484750fd907e1bd432f5023810a020c811415182a20fba87dc57d0b39439e36590e6a1db0f643d588490d8936463ff878a9b1701fc0408d911b1536ee35890fa9b2343b46dd81a11b2137f63c9878a9b17362c6fe50fb86b61afc87cc6f910a143de10686e49f33213c7534825806e01b47cc8824a1eb1bdc28c50f3804e031c0a7490f921e20f2878d0810a2d43be35286bf108e36d640187ff0d1616726c5cdb50346362a876c19d033e35ba875c2eb043a098a7a2cf45028143a617290e2a1cf09ec4208f6f071d088e11182250d45439603d82cf0e31438e10a82629fa3131c1ff843b1fa211ba870c1030a05132e26583ff0b7610ea86fc5bb087143760868f5ca1b701f42648710a1b30b740e98f58846709b41048232a1af07841ce8190a1ab03fc869c1db01b1434607f81dd01b1433e17182b7219b085c14b50b983b642e2865c57d1d713ade75b86bea19315f42cf50c7a166036404083a6a18b12442478d70a1871a947c1cf831d4d43061828ecea17f197485ec6f51099415e82b84348e3f184430b84828d1304a438f806c86bf04040798d7686af0d5c344835e9f1b0a947c647778f4a1dda7c6c08d1f1a3e4a85dc1c9021a05ea85cc2e707a542de173831e9f6b01b47da84f0a16b1ff442c50b381060bb406c50b18c2e182a857c557037542b6084810d1ac112b625680a30c3e140a855c6e90dfd3d7602d8f5ca153014c01950a78b1e429635e86a2a1470b3c10582a304fd0c3e32c830ea143077c08b814e9ec3070c7b08144a13f07841ce82ed07a542761ce8f06864f03d40514321864e030c190509b877a0ce41d050998ab202740de50978af6167284ac5070a31424e1c3834aa12304440c8508f884e16b2846c6130da1422e402881aa11320fc843c6f50cc1421607b80a2a1071a7c2d950818fc6216283fc7dd1006166c3488516a0db08fc1a64fcd8bda16b277fc23f19930ccc1a64cc7870e0d3a4e4c1890375270e41f881d0bf926fe14683a6935b161c304499d8aaa11e42a549918aae06242a6496b9dfe1afa4a8c58b006524de3f1884f0d7d243e3ef8518915b211c35f48879092146434386be8fa3162c2c480328f9b146428b8123082a06f425d81eb09d215da3a2c3131f9917ee32480d8872f3e241ed4393860a0ac203bc07713390df6146860a80ef01dc4df86c7072e01e403e807b0e8a41b44e486cd10b221043a487ef102e17ec2fe86290d221b7429b837d132224dc2ab83928e8b1f44368474382d206e2340c7430e92212436686830d7d0e4e83a888680ef1f4403b86d086fb01e403d83ab07260efc48740778fa201e403e807706fa221c2ab855920fe25ac4c88951138641a431f87ed0f9a126424d84e908361a021bec37d126e01e403e90750e8a1cfc3a487cd1e1e22b44c886c90a6e19fc36648ad8fa201f403b855512d6254445684990936270c274841b0c7e1a0633985ed13590df61cb807900fa1a0448783bf0dbe1b742ae863f138642044c885550a7e14f44a88cc9198e0df4456508180f201f436485350fde272442c507f80f201f42ab855912d626444a89069115a41f63e687eca0f70ccc1d05079863219da340c6cb072e01e403e807b20da0e4c1ca83ab0d021b7c36e883f1082157431f87cd1e1e14d44e18991115a15544a8506d8f361b344e4c6a912d51f463e889c320da186c3098817135a26fc35386c710812336177881f842e0a623e8c81f0fa222b44a886170c4226fc4bf89ac915b01f403b907a8fa301f403d87cd0fa226b430a89bf0d8e17f433e883e8fa31f443c0807700f625fc4df8619115a23324bfc07d00f641aa40fc07d00ee207c40e87cf20fa185c31089bf135a1b1c353883e915b0acc11788ac91df1afc424881a872f272435286ab072e) (ReplayFast.packedGroup 6 0x73472b48f18aaa23c2256c0f7095908ce01d8232a1ab133c86f505f85ce4352818c03f20bd3ee630e8fb881c7038c818427d85b209f242fc0ed10bd2176263885c90af0b6c42b485580be2152425c037109546fe10f91bea34b014c8d2519f85ca467a8a9c55922a520ee02d883a935b18544d651978b8e465a8eac135132d256e365895a8a8b078c2a24f098c063c2275ec2eb1d793f1e2dd8fc6a3a71a4429b51d18312153435083a6a39f13b42b951cd842a09828e5ceb105610dde19c8376a3930bdc1f95071a0e23a7a8e3c3c11c954716415865ca38708bc84b51c185ca099a8dfc36104c946f610a8264a377161c30a85ae8e3f1c7c30551b98cc242f436251b786660e8a7f6c2a31fd946d626f82ef0c0a19527e3cfd91f8d37761068ddca367106c86451b1a12e16742be8c32a35f1af42c285daa35b03ec19251ab874e0adc77c51a998c2106c61b51a78e5a0512829c0f120a5469615b85a92347085c12251a18b2200ca782c21d1e09467e2e682669e873d0c1e9519d8c2e164c23b8608a3370c7c30f8324a3330a3416251978d2e1a74794919585ca098a8c9c079021a07247a549cb8d5a15ec4e586be9f1b16ec7c651918ab206f28c7c5090a2d44be35c912ea16b42d42bb518d8a5a15ba8c5cf930eea43928c4c351213d461e06780bf0645461628986a2a3070f842bb91818ffa1eba8bfcf5f028545f633686d0a2f70c141f051798da219b419151778a0e1abc37b86bea2eb01ec10686e89cc3010c73051738c9617928b8c355105145be2d4834ca2db018c03081c703a2342a8b4d1690e3545ae13d8ea2a2d31fd42b346f78dee145a437c4cd00ae0744293886f01ce09bc16887111eba1bf4001806aa2cf0834432475985ae1d6281bc26d206d459645a83051139458e491830512e1458606780bf064944ee35d913a8423187c368420f8422083c376515f8f7e1ef42e78f590012050a8aec7f30c71456e2c285aea287450c6995159911a07cc4a04fc98f8e1d6a2f1c2dd1f91177e2f186970bbd455e3938140a2ab11e430451538c4a027425d4e158d7238528a8c0d1004a454286ec1c921b9454630e86130909453e855806c9fb3004c0028fd8a29b07ac0b851498d9620f282cd1491145094e7d786fd04a61c42712c3f720b134be033806500c234bc71282711c7123a6474824f1355452e3c2830ca29325a412788e0a28f239c4cd824f114d45164be88e3049e22928a1c26b1a8545062ab81890371385603380650c86178a692ce151a4944fe15b831ea27b155c368513b80ca018c1e4833906fd44e603280611a5a38dc1388e229c5309bc1368e28a107188c11f9083069144de032806306620dea897c06700ca44a62c285e0a1ff019403183c106e9423e38187bf086a4026003806c876f07141db4fe585a221927e3c06f04ad3c7e0e481cb1e3d398607181cd034214bc8048fe51cc13e3616f82569e173f1c3ea4e1b8ba6438a70ace1b04de3852745c2eb043a0ae47828613064539f620184829cc3042c0d0817c9c971aec36e470d9e5209820bdc38d054a1c340bd8003001e392a386c73b1ea21dd4386827d000a023272dc09f1d92028a72bc52f02fd392e1678f8c9c87072408681469c6b10443514e2d8a8e3b426eec2d704b536761cb86c499c71f7c3d54cc5907e20742fb47998f321fbc2994cc3903a1fb24e9c06504c600a406c49cb908e200c2cd49c58d920cac0bb8f0a8fcf1f9c0d349c18c8626be35c86da935315f42cd499787063c9248cc6bb07821b7a47cc6910a2a167a478c479097123ae2c289d291bb1f3c40448bb8c5615fc2fb48b78c4a027416348b3884610ac01948af845e0bfc15a47398552443c39c8d890bdd22ae71a8e430be6392a39cc0c900520984154910f070e1ce447c88b7117e271239cc2a9221e0e1c042807f010622ec39c88af201a186430788ab058e0b24306857905ee089c314865d11ba1672457c8af0196032445986550c563a4239cc8f10552443c1c380cb0192021404187391cb63a2c35f8847100623ac32a89c10be63a42475c08500fe020c80686190c1e26bc1648579044e167239cc0c900520984154910f070e032c45f873911d6195239cc0c90052098445f87391d2123ae39c808500fe020c806861911d60b1c16482f7044e197484b88dd900a20b239cc085010618a4315873911ed22ee064802904c20e1c4e588fd117622fe1278e488e73186430642a9855224741c388dd0d6243cc45f83ab0d7e1ac435280830102211c42287890ffe1b2434786c719c6330c662835905ae08340e4810d0e7122fe154899712320e1c46e88bf21e6032405e8029135222624e7ce7d00d526a618182610646377471b83551cc1265e154891d0d4a237475388470ffe256e36390231229236672d8da9054a39a2154d11911b244a419586cb12ee1aa4154895b107e20744cb89cf04f6439c1d589a913961ae436e86290bf215e42be89bb0c42423a4e9c5e90b5926a635a857f1d81265e04280830c2e183c2bc858d1d821ad44e5478f8d721e3a4adc085010214142849063132d0aa688c8387019602f44d48503055217b471642a9a232236489489a9019602f42819023139e09ec4ad89770d520cac36583870552274c6ce82f71d65367633a861b07da26ec1d5841b0afa0e3c2cf88050f29))) (q (q (ReplayFast.packedGroup 6 0x401e9598ca51606315460286a9060a1ffc42087a91e1e4a8c0b99223236d3b1e7638c9306663f9c80352878ade1b82803c6c71d8e309c57d8c4d192a2fec27686a925a53b1e7639287063a05cc6598c3b09da401c63e52d9906615ca943c6c9066631945878c150d524a1c09a834d044e4b5676792d91d693b1e1998fe71d8d421e35c86dc9d8f421c57590871d8e1b241998be7183a0c1409a8469069a3be40b985fd04f241ec1d583d91d9e1ea433f87e91d5d421e763833325aa2b6457084ed026a0d345228ef90612421a96ac6a91d8e1b2419992d517b20c1409a86cd069a1e041138ecf1d3a4b661d592d784f241ea96ac33309da4b5409a834d14ee3be4181908782e63c1484387eca5ab13b435486c925a70c148444ec798ce4a5476350bda17a1982361c1230d8543f618290fca5a30c141818a6aa59f21047678f0f07564b2478252cd8bda3e7a7f3c3871ef93b1e28486a91d8e30f27cfc333253e4afc94b861b1fce3f342d781851f3d4b2e276830323714b260b991b6a58f3d043dd52c5989a1a947c191d516714b0e182882ea5833c3c29952bf8272090c1a648338ffa20ca32fc4ed0cbd4af6182865c8b6310ac2d8474382da1d0a958c305060629b218ec3bf063949fe26e8484a47b18a436d4fcd8c363f327f3c5ed0c364a9c91e833f068222ca3dac64709f219ca372c6e50f6a107a248c6c924ea05cc42c87ef256e15747f3927e870b2bfc284927524e605cc0c092b104f241a42998385194215746008305240a0ac431484910cbd4aee2ae86daa57305cc0db52b78a1214ca951cc2d254632147578ca2a56b06e40dd80f301453c162848eae870b426c78286bb07094ace36486c719014ac61e4921b1c96191c2b752af8d0e43c2953d2a71df216ba852c58521494a5e2c58589252d1bde37b86c4a55b1b243638c4a967b1ac43568b3ca5570c0c84452a986060ab2953c69f0b16499a952c2ff07b14a8e642850918a94a8628390f0a4f300b42899278a53f02040149266a00f3e542af9006a53b15fc31585f8a537018403380bf01a2140c230529983b606e294bd28f0066061493352958abe31fa949cafb1f2a2bba948cc930abe31f2947c33f068200ca81fc081207d0e9635f86b10d5e2c8a18ec3a50746020c34d831ca51b035c0628322a5170efc1f752899d5e3e54611528799660c1458752858d921b1c64952838d921b1c5fb4b558d921b1c5aa520fa41e12e218ec3bf063a0e9417786dc968f1abc3588b46a503035c2b7527f867248141e486bb24fb0e8478486a29fcf0f247f3527b877e1b7a93cc33f0b161a8a1c2c3bd070a0dda91ec5ad247a16d2475c62111d549de182877d0f563a7415a8279010e0e840de83ab03d60f7293ac33907920e8a939c33907920e82938c7ff0f520f82937c4ed01161262936c69d0d42103c77c84890c4216ca935c6bd24d316443515267874e0e8c1768298a4cb2b4c5688e9f159d498e0458de8a4c3186c2c285e70b59497e17f8ece95c7142c57150798c3e41e292ec6f30d7d496e31482f70ced496619c83a89d6f3adc4d451219352448440452578a12487e2838c6ca3eb106c7884487a43e121a3f8d1f50fe1495620d90f0a4a720143d55251883641fa927c22f1d714936079809ea49735cc2938d78a49309e483552478a4e357a922c5070dd9489e9138808a487203442252418af61ab475c49518b6a16bc2168950a47f07cc1f0523d8d3e3be291dc6bd06f515262a486a2a1e31aa4878522189f617ac33951998d4e1b0224dc04d01490a9e20d86a910b220f48cc87cf100a126c15391b2a3a3155c8e84e35881e38d28d7c5e72442177c33c91af1e5d487e06b80c5243d48e604582b2a43f0c7c90f52379d620aca91ac8590f9e126a919c5ed0b5d48c602680a0a45f07cc7a3522d85ee0b12915c26b07b148a63a487b103e60e9c1d08173075637a41ee808705ee0b1a913c7e30a3948962f585dea4470eac1ec52218b0a179c2d7521f89a6137c33b48f98d7e211c40187dd11f2145a90ec4d30909486e1e486bb0dbd4206840851ca433102426d8484a42f14242838c6aa42b1b1c909c57d24233ba42ce4cc58d8e15f46624f179e2e4252907c48b09a612ea4b5c96b0ae93c4e7898394a41b1abc360520b884e454a27ec4fd01b13e867d086bea41307ec06c5205879248123e6c559108e213c3ee87fd0f99481e274865aa40b1aec37151d38d7216142f249c38fc620222fec9c30cfa19fc2fe8cc30a6d270e42089c31e1e474a901c6b90bc923be35688ef117523ae21388eaa4030de408bc1df022e064a8ffc2270b6547f620a85b29b6715ec6d951fb8afe270a8fcc103064947de0f98a2e9e2314248348f110a2d47d63d883d8a3e703bc7de47f79e1e1fda8f8c023019e0a7a8f7cfbb07b9206e410881b0bf947b621385b299c7338c84a51eb83e60e5e1cb8ea6a3d310b412085b2a3cf13ec2f6842708c13d8602d8f6093871b1c4e151e585c60c928f1c1f303494786357906ea3bb116c8ee51df843a0bac14f51dd889a177a8edc44f0bca17ba8ecc1f3182d475e0eb8204a3331b1c2be89c282f70b4c0bd46818d4a1a023b7c1cb0edd423e074908e861f03bc18750d980ba4362826c1e320993bc60e88ef087770b641dd46e781d21b9a8bac6192331437e02e91749caf) (ReplayFast.packedGroup 6 0xe9495986a709221a4480882a723aa2d1c36042a79946321458182a718591a4633f83a525661a448ea8b472331221e40187dd21f6314c28c46918cfe0e9495986a71606401c6028ca50ffe20fc3d4877f22f607ac09a8aa52322126604388ae89230e9462a8c3f0d5e31442be8ae5249e2a121d2c67f06661a9c1d290110922475409a834d044e3be40b98691250a221c24c86a71d863e52443cc930fe2309a348c69116aa221c18e8b4d14f22cba24ccc2314f231f2248c67f074a404419986a7255a475409a834d1df205cc2488a951f0631345758c6509323072248cbe717b62f745f18bcb0d5e11a483843a58cfe0ccc1d291d5026a0d341138ef902e6124447c928516462c94284928925224ada47ccaed0d231a9c358869102460d3411388f908362ae43648f82957330944b0c6c71f050e9633f83330ab212448ea8135069a089c77c817312c20e9455c8aed96aa2c8255cc333069a3be40b982270d4e3a9c423880315ee2ae418e8aec95ef3a9c4248f8324ee2f4255cd0fb15ed0e961d28ab892c34a144b08b23164a4a4c95b90691f2a4a445af8c7e964b1a9c7614b238d4e4854649496197f62fc44b08c1496431a9c88a4887a41a2d121d2c6b1074a1a44423812310060d34113888695732c9418e8b22910f221c18e90fb17d9221e87d8bf68d231afc42387dd0a321a3444344918cfe0ccc8ea8135069a089c77c817303021a441d5907b042e1242348d2ad0d4e3b1c55c86b1115a200c3f48eb921f61a446258c430abe14ca54acb39166e2a5459f4ab996822c848608ab89d8f2bac5f390c118cd39d64a690c89923270c8d94c83a0fa125a640cfa310010a9e36382a698d3026c8c842a788d20a9a629c1231f0d311e27690b498570c2432e4b5f88c60c1435386cd0f020ad40438e9d107e201c86485f3082a2d7c87e4c1f8246425260dc57d0bf130663638ee9135104ce099809b03752ffe7eb866097e70c14752838507b12bb687d8aec97a31b243638c90979b1b243638c8896bf13a42594afd907e15f48814af186122c3256ec57f0d6a18ac56dc24f0b7d2a567ca87ef07e1054e0a98159037125961278cd889fb13742b744f589ea13f228dc9650a3529e6234841b231e3c443f08173103a49241d3499388364a824c5c50b130f1adc76049658fc2201c4d449618afa16747ca894d9e1e20024a4c40d088923be353921491a3106c8c789c30b411fc636386a91dd246ca3f6c41b22411f3e01892788def0bcc38641ad835a19fe0c483331df217f609a834c87e31b1c42c41ad9f5206b21c2c6f50f590c763579072835b06b488e8333063a06040d8834d044e08ec37b83f125660e146408c5115fe300455086a90cfd0e160d68333063a060488e81b1069a08ec37b83f1256605cc1c28ae5188e30645ef8a8508d20bfc62a85fd0d4a09e476783ab20f50e160d68333063a060488e81b1069a08ec37b83f125661aa41c28c85241a31a21c2c333063a05cc3548385185a483460f46f7877e41ec248cc6305310fc619981ad223a0c740d8834d044e0fc424892ad18962f8c5738a8905fe319435292d489230fc40d6849113264b32248c3f1092214240d68b0f0bda0ccc94f92bf11a21bda248c1ad07e212442f6893b1f3d124636486a9066606b488e831d03620d341138491156a19fe17f92d487e306b436383f1258a19fc2f688c51f3d19fe3638333223a0c740d8834d044e19fc60e8bcb14f21a9417f86cd1d9e1e041d592d7055919fe199831d02e6126475d8be6893311a436385fd04f241ec1d584990d4a19fc5468eaf05fe1fc224cc7ff1082216476787a91e1e1f3c15283db0a6a15c424c43f18d8e0fc40d685ed0d523e7c4ca913b1f0623921f8c6c7066606b488e831d03620d34113817307e223bc3f68ae10d8a211c3f48f9515b523be19981ad063a05cc5ec86c5108e1fa47ca8bcc8def4a5c0d6861b0b5a105437b47ed8d521ffc4208765108e3c3c95b855d1382486c3628a83186e2cd4361c2ff1d350fc619981ad063a05cc36383858d523b0c782431d8c3617b495341ad866606b418e92b30fda1a941f88c8118a230a46c787ff10821b34358882b1e1e1e041c28b5c87e30c7495987ed07120fc4572896112ca314c5ef88ef15090fc618e92b30fda0e241f88af11316261c6418bf311de2a521f8c31d25661fb41c483f10d8625344a48add17a229ec477c6a50ffe20ac3d483051b1e3e3c844865d1d9e1ac40e284c501da18bc7d346c388d21fb418e92b307e20ccc95f929f06421b0c4648ad3147e4a5c1848b5f11de2bf25afc6b90bd21a8c73a840f09111b0e95986a506664afc94f92b1259e24ac94b833308d21b14477884717fe1f743f486b90bd2463c78286a31cea10540b9926c87e31a941998c2b10823c3c782817324ea3be45af834d0d621b0a18ec333183606b618e83bf030241ec63182990062085c1a681ad07e20c8c06292870caa1ae493c4c6381ae0bbc9434c1b8fda1a947638c6320de4ab45738c1b25462f8a837c491184a2fdc27690871531124636486a51f0620f4248906f0d5e2d32631c6a51922318c3648f8309222db2951c30509da4222843c30923713b1e3f68ebb8d8e445a3f6cec725a60c741df817320f632946518c85185a4a8c13c84690fda207475d88bb0c52421c64f52d39d8e)) (q (ReplayFast.packedGroup 6 0x21443d8892b0cea19cc17b89a111ce1b441ec83ab075a1b74484869b0746413437049a1a446392a4bcc61f063219d2318c3530b7317ac70a43fb8d7a44da1a9c9a506a6239c2dc89a086a726841fd83530c52019403183310d7a26941bd838123d224aa2dcc5b913320d4c31486b10d7e213437a865d061224ac1c386308d270bdc113826b1a5d18c64d083530c521afc42686f50cba0bdc423880307f601940308115044e43ec325899e8b730fec2f4912f07f726944d0899b06a618a435686bf109a1bd41fd8c2b12550fee4d0899b0d5a0d4c35f88450f12213437a88130c5243fc47391470b7e1a4c1ac83ab070e0fb417b865c86a7269431889a101a2033403286a507f6266c35686bf108e213442288130f12471c47391471a6a18ac4cf835306b20ca41958909077e3bd49438e4d0dc2151c4d685ee86a72684315899f0c62471c47380d1019a0eac36e92870dc21a5c4bc83530c321b44291c53d0c110d4e4d080cf017e019c0328063064623241818e391bb2336c2dc852306a620e269ad1c7228e239c4cd80d1019a019472985bf0bde1a4c2bf8359133e0eac4d68615250e1b8429e86d086fb18641be43fb9342019403385df0bd22664352863110e2018402b92030d72471c2bc869f0b1a239c36e899f0d620eac1df86c70d7e3ae475b890923e2211c4268845044e08c419586f50f120d241ac88391b760f941f1826b049609b469a83fb021e347c8dc865d21be070c07690288c630194033863123a626644d089a524f249b44734631934224ac05f80cf064a21c44cd8e3f134a1ab435f884d0dea18c271fc9a51336268405f80cf064a019449583091c7e18ac4cf89a11256266c35686bf109a1bd43b480bf019e0c941848e7110e2421c4cc85870c2a18c4139845923fd18c61848e7100ce018c0308057049a39e47318d3d1bc239cc22d816d08b218c47378e171cda03a40e1803d1e6939e62dd865c9ce3019c0328e791ce216ec71e508780ce01842cc89cb0bde421c20a84e908c149e64d0892b061202fc06783250b3201941a89279133e4a248a385ef1c794a2603380650b1a480a93cc6b1125647a4033806500c2432c315822713360454901869f24ef05a41a6526d80ce019403186bd24da179434f837f07561b1442891c70f623dfc495526d8c5247a449590ff870243fa8f4c6c5061242fa8afc5d903f50c3e16a830ea09b135c82643bb83960eea839c61320e52d7e2ab8b5ea06318948f448f18c2e23c206fc0df206108e6311823884a701741294ed385c23b4a847c6a7224d3d6e02d8f5a9e3f070478f505b838a416a25ac05b22bd12ce25a86cf0965415e01e806c9063423c2e788310022000c82b4f2380923c8a840c6cb0d5242026dac6a71b6949ae35c86530db942f685e86bea493421c525524586123b3a7bcc9c10c861e3c2f390130ce904060808f78a47b3e3c5255233860a0f722fdc6470bf5487e17490d0a4370f141e180d8a42b07cc2ba431185960b24188829ea4133f5c19151b380fe021425c51a1875a0f628ccc6990d3604828c5c0f1014505ee070817aa22b1cd437f45d78bae1a8a11cc58b047216ba881c46923f543f62c590709c47090c71150a78662429a86ec6411fae19da85ac27b055941f615183d8a0e718f430550718c3648ca201c085080541be0f483a2a093061409881baa00f02f4064831e9fbf02fc067831e9f47035c7d14fd785c60ba43054fa785c60a5a3afc0d30ebd3e8e062831e9f3f085c14e4f9986660d2a6fac1e103312d166368b4518f9100e20180329baf37d42b88dd69f0717cc13f4f3f881e120a788c1e50236053a75ac2ff0d523ad2776c52721b93b1e23a84b09d87155c28881871d8649fc2a84ec38aae2fdc2a68485030e3bb2714caf7243e3132711cecd0676388a0dcc6bd03721a8a711c1310695349e40b85f8822b04546938e291c453abe3078641052d39d62d7869f0b12162c1a68d55826200ca19dc335066e00ca0dcc33b1aa904560dc81149aab0cf40194d3b9c72149c6ec4d159a7a149c6874cc39a2a149c6aa4c6b9bca149c73841fb85e6098a0dcc27104d634b20c1c18303f606e2629cd4f1cd209bc7244c4b837a06ec0fd8198896f027425b4c3f826a0d3a60fcbaf1d462d6208ace371c5234ea089c113022a1a8a0fec1fd24112fde2ab854a97d30ba41924bd18a122ce25afc1890aa12d5673a8eae968f15f42fb4b4588d2308a5a0c6bd0bb92cee284850717d12ce69608840966f3cfc84b4181879a06041d14b2fa12e3042592d285189a31b44c98c2695c714245714b238d6e3f7a57bc5090a16311233fc62b0cfd2bb66618eae95cb0bfc54b4ab98d4a483254ac31507e529e62c791a092c349ac01948f98aba48f2360d24510010fc63bd87a8854f146484a850918d506b61f881ad054e23e435281ad12c21b045e68f8323aa2d92360c1890d8249d43f18f9916c91b0619981891df21b0463a4961835a475435286c7107a3e0c8f08b4891f3316445791d5167522be352896087e30a9c0d68c5d035a32ac64d86a907e21f8c3f788af191631e419990951f2a048c0b98ef9069922be19981891df231e4360cc1f06991a4632189c10cea404c339467f8d4e1ffc42092151056205c32e82a318351246167918a854f0a9c1998fe6874b09bc82442a78cfe) (ReplayFast.packedGroup 6 0x1b1c2494bab81ca07da249c6c90d962eaa247c48f1b92124c6bb448f892a123c6ba4f0b81d23c2c736515f89c6457c2ec8031088946a68d48ca8a5ab01ec96a513b80a610ba412c0dd104939b62478e6c829305240904e47a1d643a4164418d831a46da720cf5d096a38ce00884349bb738cc724826d1a9d34b67228e0d1c8e376c7208d2d09860cba6dfc3a703c20e82682cda322763412684cdc31a1209bc6df4fd7823a0642320c6131fae190433a52df894614f473e44478b0a190c35c84470bb536860458da0a5bb0cac1d690e6a5b71b2c3638914a15f01fc04090aea4c313b42bb4447a4c2186c2238672a443187491052d585b23d6a840c41b210133163538cc4a3f709ec8fd52d38d361a7c2ed4d27a16a09ec6938778a59f3dbc751510580fe020c88252cd8d9607cc93851b38c42109c8d94d8d834236327fbc0c9018e0aa41e94fd5810602047fb485590aa3f5472b49518c422542962c69b06914b0631085aca4d31b1c3ff50638d7249a27b9c02f0a1e418c7b9854aa567020c042900ca2eb0a348ba82c901ea0282953c6c71b1d20be352882ea5473bbc7cc804f25254a8620d89a8a53f443c154529b8a8e3b8240ac6f910293e267c48f26a52f03a482b5293851a0a541224adb8d6a2b6a93ece73238219d21cfc39f0a8a49f2916c3ad1d460f6413c922ca52307a42b75289875a4a1e3658ecea4f30bdc2fb527785e23cc4130821f069149b620785430915493e83f88ac9e531a8c2f28f2905e20da413052238096029290fc3350691456e311823f22b53de632185e70c363de4339514389ca487a837c4e509ba4172715c1e320dd389e35c864b0bb918c612786309a53389c8a18d289c4f389c137826d1c55389e71382711c7937560e481c1039a3752689c0591a2547fe51c830915d1344e02d805f1a2534ce1358d328f0b40a41388784a3171abc2af8f00808f011c8c55085809a4212640c5090afa106c2cd84691901471e195838ea217142c88545498a920e9a839c58d20e545b631085b49b0f068c0ce8d86a2d311d42094fc7899e3f1a8a8c2ef053d453e35a824f13113dee75183ad1ef539a67198e6904d639228a3c6a90ffd36c66b38db1033e36da896d12d01b144ee1378d9aa05300ec814512f807601b287ac26704c60d9c79450878bc21bdc2ed507784460a5a73ec4dd1cf90d4e0e18352a0d7088c78347858f0a0c2a745ce8b0da140a6138806a9ff700dc0364fdd86560e427b9c1e30321136e10e82eb04c1102626d840908893cd675f83310702013c1a54013801a004c4324ef589a213142b949998c2a2662743c05b00ba0d7273cc47920c539ce17982669ce3157c2ba4e6d897e13c2729c33b006604bc1a5415187061aec1988e4d078205441bc46858d4e43bc34286832421394626e84829c9b0e047924e3f870240d22fbc57d100e20742fb859c8e7f0cac6f483ad0e7e3dbc1c84e1980a6100a57ec6a715f936ee2dd8e869ab70a4c14281ac9a6b075c0c84d2f81de3f72615c0591ea9272e7948264934b3e6478349a1a37e11144a4803106ce0992395c0fd00c207a4395429b898e0ffc21a422585360a5c1128608933f07447fd499b9c32385c2938dd09333161c30549638c7e19d2495c63f0c15244e2c6837c92130c9408a48e78d361a640c4907713212326084850d0a55229e302848491031b2c363891290e305dc7ca410f821e042428c463581d215da318c32b06b10d4e07281f71ee601b2196d15100ce018423084a1253506a645381a91349093687a86be835318c44cd86ad06a60934464892b0d7e213442287690f1206a417b8667065a239c8a38e9b1312089c484837f86660d5e93b8eee865b1ab435f88510f6226820d4c1a922762424365832c865f149c418432d8c62266c118c6ad1b1d06a64b18353049a0dfc318899b0d5a232435f88450f1224ac30f88e7228e262448481a907561b7437086770d3619ac82683a2835318c44cd86ad119224ac35f88450f12239c8a38989121221344098353049a17b44cc857b0b8216fc267837f108e21443d8876910321d04401861f10e2015c1ac835706520cbc19689cb044e08c416282cb22ea0d3413c8087133e048c835813507b218d41ff8881060e464c0d449cb8b3e09d413983f7007a0c1c8a7498986560eb41ac496386a609342f6899906fe18c44cd86ad0d7e211c314861f129618fc4cf48c986a60934464862906fe0c6430f8631133617b44cc86ad0c7e267c456894b9006206484b85f78bee306a464c37f06a641e427d8353049a17b44cc894b0c62266c4e5841b12c517de113827905890dfe318899b06a609342f689990af61ab492788c8849b18c44cd86ad115a18c44cd8353017e005c40c824d06fe187c18c89791f7218a431f894b133e15fc2fc85f704f211a416282c71312400c2ab80a086ff09341a988030c62266c06880bf00ce01940308025002e23248e189990c36479c4a580a321fe451c6cd808b11021b442ab898909063944234899f0c7e26b2126c6a5019e02fc495824d063e232417f8cf50ffd0936318899b0d5a1afc42887b1109a204c495835310e2019c032806300c2015c61586290c7e267c2bf85bf0b7a451c12686bb06620dfc1d586d907b20f6c183826f03d6356c8b68cc3099a45a2615c3530c3e18c44cd86ad0d7e)))) (q (q (q (ReplayFast.packedGroup 6 0x87c10e8d6907520e340fe89d703561d24366413b9a020514072813b1afa4d0c10a821d1aca35a401d806b0dfa1c143938787029a3fb46b7414d837e078499c90ad028504ee68080e5037e4cfc99b814d0002000c01d8f5b1aca0b5416d86bd1ad604ec6b4414d828a4cdc07281bf029a01ac0048f44829b01640a281bf01ca4cdc79d8f551ac20b840f08d6e828b4ba40df80d31a0235ec0a290e321d6099c6b293411ad20d4413893031afa01ec16d8d6b1abe35b49a283631f6226846bb8d63262e03a40eb90ad1eb505166bd8d0100b206fc06080d30b6e17342e985d11afa35cc26781451abe07940ef81d91ade35846b182e100f2039471287130e3235c47b387f30c72195c0a6826109b6081c6b4827d05420c0c1918d6a829b0334063825f26060db40a690a91ac905166bd85cd1afa174c6b984cf202a05146bc81e903ba10e280acd010182034c13084db042a35941388d6b202a4d166808d6d04e235ac1f483e3087326846b141459ae6149c2db81bf06a2051439887c308714d0e069900fa622098a7f6cfed201d4d066b28271201f35ec8078d6aa67f133c2628d73267b11346bb4ed39da635aa21cc52708710eee1dd8d68a66f0d4497dc0d325f609824d0cd7b1a0203946b781bf01a601644d08351239a136c1338d651ad2174c2e68d731afa133c897d3050e0244ba4d0cd7b1a0203946b780d50d7a35941388d6b1ada403c6be93371ae6174c4d0500f81aa030406986670b9a408432a90eb201d4cde0df82e1099e4cdc2938d7903c63584856933b80f23d6a99bc4b51ec201ec936c00d1ad210ec2db90ea8d7b35ec68080e51ade034c10a91cd1c36438c6b986bd0b9a35f417084cf0dd235840f186e2a05340a46b2506389b601ec6b44715856e0c8a374c10d00f206fc0698714878f0d44130413b9e5e0f1c8674029843a35a403d82151aca357c99b82f10a4e35e40f482070b6e4ce46be84cf00521ba46ba813b1aee0d7c0818d631ad609c443146e9818a087410f85910062418c2a1871f24d900a66b28d5f0a4e35e410380290046036426b84dd1aee35d4975813b87fe017c01d8fc10dce1eec09d86e8a6734c440189335263a35ca99bc21d1ad208546b280310052008c16d8d7d262a3b946bc85271ae6176499ac4e308894c5616d8d7d059e35ac9889314a66707940a7533185a60b846b58d7d020613647e5532f89b635a2996c141038605b46b1532b89ba35e2994c2e521d2099c9818d64a64f00240a0425b8b6e0bac6b4805b260a1ef46bd85d3087235ca007c1cf00b60d548028f591ee21d74007825aa00b00240059004a64b0bc49768d669c87096c3968e42a6470f5c388874d0e321e8c1a88365076e3fcc6af83891ac23d6c5d58107260d4c860e181c51abe4c7e1b78d6ea63b149c98dc6d91af14c560818d77262e036c07d8d01020635dc07f8d63262a359c061931d1ae64c6c131531d81fe358c07d8d01038601ec02c81031aee036c4188527225e35e437e87010e224c1416d92e11add4c6e0189319818a111298bc4bf098235d42048d72a62b01ec0e182d704da218c2f184c3098a35bc9708d789f370b3c15187851f363e4a989c52725f90a6e0e881c71abe358c0ab829b1a014c462e68d7a9dab130c76a530f9ada3d4c6b2530d80c203ec06c530b8cae0c82984c389260f066c0c8530580f60b647ac4fd385a20b5c6b58fd31ad14c0e1368d6d06ca359a854c40721514bfe032902900d6359401a8215007a00cc2038d70a1b7073c6b683651abd34be32c92e082bb05746af429b80be35ac0778271007601ac37e8f4d0536359c168820925ce09546be835109ca137c6bc8d7521b607440e68d5f2142358214dcd6b01de09c401d806b0e0e1f6438287870dfa1ee469785b7243a35f427284df1af235d414d852702b6357a90ecd6b04e203bc16a865921d60c348cfc2a31ad134be25e80ef1f8235d426f8d7d0cb213ce69784f281f303e41af8d0104e200ec872425d84ba087c10e821505860b241d0919f01fe0f9c8cd519f843a085416486190c4a1b3c10f83a7058635a412e825f0b6e00c4016802900ca06f40c9852d233e35dc0818fb7243a44b46bc8d7509b2053c6be8d5f0be6149c7e8519f843a00b46b182a11ad2097c1c48207098203b48cf8d7d05b64bfa8cfc21d042a0b0c12f919f1af54c061f18d6ca5ff017c03d8f931ece1c4c0e192fd829e357a97dc215043e0d32395c4cd0e5635e297cced71ad94bde1f48d6ca1cb03a4035482382d634023e2d2ed1ace085407787c50fa6208c3de87f3099e017c2798d2f0b6e43ac8718d6905e243946b781cf1abe09947dec3651ad934be26788271f8210e47de8d750ac634bc6bc477785b609fc3bb86368297052c1bc52f586c635b28b3c07b22cd4bce1a892f19ad2427c6b0445d88ba35ea977c26f1af63404976845d1aed4bb697392eb9a024ba60b78d6ca5cf03bc16f826f1f8d1cae26384c11aea35dc042872a9cfb151c77949cf8002002c4e74d2f89824b9c41187c50f7a1f4c21b8d2f07ee123473e8d70a5cf0b5432c84c10c7139f673e85471ac2072491ad2e31abd3ef600682d50cb203bc260805f246a3ef2972d0eb1ad148d61ff83f7197232ec91a52e382be35b2970c6d91af917262dd83f7099e10ea2e1c5c90b85372604981bc8927) (ReplayFast.packedGroup 6 0x4b8c6af81c900f2016c05587191e7a18ec6b592ef08ba3e342378d008c774b8c6af81011ace171c6b683551ade05746b984cf039202ac03c805b0e361f0c38c87f30e261cd42b285bb020e00bc09d83e307a60e2431c863b02fe195c2f8852d235a340419291f9018a35dc2458e579f8235d22e3c15d1cae35ca2b2c15d1ae6133c0808d670b764b8c6af81c900f202ac08383511eb60cf60ae8d7325c6357c0838021004e04ec06d814d01b235dc26b84d31af23bc46ba4101805a0cf4080821f232a35aa080c33d020200b42b28e2c820305746b992e31abe0084013802d027612f426784cd098235f46bc8d7705e604047db826901b203f40348d00867b00b419e82f1077b4bd4130433da5c605cc8cc802d1af60ef40a6821f1aee35ac7c282e525d23ec419e83791a020fa40728d62877b16dc6b78d7b0b8e17341de815d1ae635f472bc4cf1c5b4b8c6af807903921cf608380ab1eb50ef60ae8d731afa133c9718d5f039201e402d80ab020e00bc01683510b8635ac10f826109b61c4c38c80d71ad21cd43f9838d02fe14b438f848b077a35d239dc6fd00e11cde17382ed1ad635a410f826f22cd1cb61aa83ba8da74b8c6af8021004e04ec80981031ade3f2c1aa8d668c0300f40a68f0b09e235d42468e2c8baf01ac00282548bab1cb46ee45c385ca00b41e3456586a20992271c73b0f461dd439b875d041a0d5413e825505fe3fca22ed2ed08ba35da237c0051ea911b67e38d00865f13746ba43179ada41546bd41dd8c021b4c35141458042009c09d80db029a036426c8d768167171c6bd40ab81560b340168261015602cc6be82e1028902ce05582cd005a403a058c5d50bad02ae05582cd020e00bc00d8021004e00b409d8d6705be0b7416882d71afa35bc6b58d6901624c3468080b307124a3c1ce8d6103ba0a648d587451aca1b6432a8d79062e14442458d751f5e445472b43178b8635ea0eecd6705ba35bc16f8d7d2636359c16b8d6905be35f43028d750be20b746b780b3073a35841c480211fa635dc05c81070a5e395c39e87c908de11b41ff90c5023711246b940b39ace0b446b5813b004e0b34058930d1a020b746b7802120be358c06c8fd31aee0b5c6b482df1afa02e4055802f005a0a7c783831707a60cf436c86030c9635e408d93351abe0cbc6b940b19ace0b7c6be84df1aea138c6b983ff09ca35e40108fd31aee0b5c6b482d11ad60b746b780b9016a02cc05882cd020e00b43268299053e0adc1c4839d1aca3584104852f1cae1cdc39e86eb0fea00ec2b28d010ae207727e9c2df1afa04ec26c8fd28c071b5430186a2a02b1b6c34b8608a01312347684fed8be635a2721c5ef1af5246616f85270b76390a1dcc2e90bf6036419284e5123101a66b181c306a2036c05e8d6b05e604ec03481051ada0d8c6b7933107ae0ee46bd879f0b9a1c0487190289f3b070c0838003215a4c1c7ce4fbd839e1c0402d814d260a35a437e80090e220b746b3931121d500460e7805b029a17647c186fd0e021ee439381410012004476a8d7d22be35cc2608827260a16dc9724f83829a01b22ecc1cf00b605340008007000600ec0a08d650e623d7c87487c30b6e209c6b985d91afa3b5626282e11eb13b4e02e8d6900f61bf43888d6d1c6735bc0e7815f1abd268697c8d628fa71f4c411c1d1038e357c0ad8d628fa70534267805f05b601ec05d87110e36173c37e87c310461f4c2dd8d6721d247046b28351007601ac9948d5f0a4e38cc4cf47d380f60b6c267805f029a1c6c3e187110dfa1f4a411c05f029a1c6c3e187110dfa16dc3e9d009104d0c461728323064a130426e876f1aea3f043e087f3062235a416d83bd8be618ea188c2e5054213746ba8fc10f763d9c3e987c30e0e053415b84db043a0ae46b2906f062200ec1de806b1ade4c0c1708d5f039e1b9a3e9d0eb04c635a410387a185b63e0a3b7c5b70ede359c17283231c8e188c2f7476f8b6e13040a6805f027616ec6be84e505d2195436c85f11ade13bc7e780d91ad20204106876f1ac113be16e80631abe073c1aa916107aa0ee43cf87a11ebe4c9c05d44b5896a10d21ddc6d91add079e79e8ddc83bf114c6b9414d81d203b40a641dd82d6358a09dc13b037f35cc0aec4531af504ee35e8d770276359c02e81bf098207746af81e503be079c0ec8d6f1ac235e46b182dd00f215c40768f5901761c443de87a10fa605746808ed509de195c4118d7d134216dc6bd84591ae200f42478c2b236a093c1dd49a1886e0fdc6bd885b88b235c2411c6bd1aee0574680813b1ace01740ee8d5f03b2358c07684c103be358403c81bf03ca35bc16e8f590e021ef42dd874980da001c21b415d82ba077635e8d77098204ec6b381bf03ba358c07687490a4e35e40f481e31ade358485682dd06aa4cea3a4c6bd1aee07746b184c101da20c497541dd8d7a35dc260813b1ace05ac0eb81dd03b634046b08d791ade03a4293885a8dd3113c6b946bd88b635ea21cc44d1ae50ea6111829e86db163430285dc843f03ac073814d9046358a09dc13b1f7a4bea09dd2e90275051697a8d6e8277357c680813b1ac6076c6b781dd1af2075c6b080d3028a098c13093430b6e0d446be8f4f09a20b8439786e90f461fcc0738ed2828b358c0ed8d6f03ae35840a280d501a603340638cb91976)) (q (ReplayFast.packedGroup 6 0x73c7e24269828a03f46b080a71af2151c6ba852d00ee02cc6b3815d1ae64b8c6af80ab0b76003c7e88d6f0be60bb46b4414581ae01dc0538d7925c6357c08380a9029a087c6bb8d6b0da60ba417181471afa35a439487c704d101de0598d67014e35e40ae8d73027601dc0a6821f020235dc6b580d70da60ba4171856f1afa35a42dd8ddd1f9209a203bc15d1ae64b8c6af80b31ace029c6bc80fd1ac2041c010802700ee070c0e7813f1ac635bc0b586d91a0205146be8d750b760ffc14190611aee209c3df85cf265a35b2141c0c301ae3b841e1818723ad01de0598d6702ba35cc18b8d6f00ee0b9c17682f51ad635a46be807b041a16ec9778fe480ef0a0c22e80771af90a0e9718d5f0166359c19e8d6d06a20c5c6b7815d1ae6029c6bc80fd1ac2016c055813b0e361c4c3d28f6706f20f1c12482831ad61b641f18d7d213e0f4c6b483891f2618e4150930a850709bc14143c78166359c07e8d6125c6357c02d80ab005a459c4328d6904120e7484e909f1aca433c15083d50f0635aa1bcc5bb25c10cf618b8d6f014e35e419e92e0862f4b8c6af80b31ace02ac0838355062e0cf46be845d1eb50cf69718d5f0156041c7ad807782ba35cc0598d670b7618a40538d7901fa3584017807b00fa01dc6b48d7509ba151c245860724050c5e0598d67014e35e407e8d6102ba35cc01780d7062e01ec03e8d691aea0bbc2a3848b1afa181c2dd920300ed0c5e971873d1abd02ce0538d7901660bac6b482f31afa01ec05582e51ad6087c9718d5f00b60bc46b781cf0e361f2413480d7027615ba134c0fd1ac205746b9852d0a8e21746ba41b9839e0eea059c0fd1ac2047c017801b0042009c016826104c602cc0dc414589ba4a6a080c021004e04ec06d814d01b2135c6bb40a7805a029c6b3810105e20f1c0538d6702020bc49718d5f03a205746b9852701fa358408f811d0156041c016899f0e621f0c0a28f7100f601f40068d691aea10ec1ce85b723be09a430383710d45051601683168203029c6b3802d1ade04040a2821f1ad60b9418bc33d04b716dc13141459ade05140ae8d73020e4b8c6af8101133e1cc43e18f5f014e359c0e8852701fa358408e805b015600b47b89305001a35a421d82eb0b6e09a435d8378828b05746b9810725c6357c080899f0e621f0c7af80a71ace0744293805b015605147b8930524d9051607e8d61023e087c6b582e521ea16dc19e4101814e359c2e18d6b043e0d449718d5f03a205746b98527005a099412d8260814f11bc6b5815d1ae605146be85bb062e4b8c6af81d10a4e03f46b080ab0276040403d80a7200a35a400783511ade35b41f1839d07a504062378d6b02ba35cc0a28d7d0b76040418bc15d1ae64b8c6af810705c60b9c6b48d6f06aa17544cf4101a5c6357c080814d067a35dc1aa83171add05162378d6b25c6357c0e8815d1ae6149c055810705d205147ae845d81fa3584017802d00f601f46b4845d1ae911be9718d5f03a205746b985270156041c10f846f1a0205ac6b1852f1afa3d74016807b00fa35a46ba84e30c0a4542297c21f25c6357c0e8815d1ae6149c05585bb25de004a271c0fd1ac205746b992e31abe041c1c4839d1ade0d544cf8feb076d11be10f92e31abe07440ae8d730a4e03f46b080ab005e00b413780130b7635f4080807b00fa35a46ba82ef08bb137c302829f031e122a080d2e31abe02ac0e8815d1ae6149c0838f5c8027419c009843a81fb040407e428382de3402080c45d1afa04046b392e31abe072403c815d1ae602ac0838021004e04ec1748145050603640818d7709823bb47ad872d1af10a0e22e8d7d25c6357c0e4807902ba35cc02d80ab097a137c272871b1aea35e43e1828281fb11746be92e31abe072403c815d1ae6016c0558d6b043e138c38d87c301fa137c2728d751af20a0e1ff8527086903f66b5821f25c6357c0e480ab00f2016c271871b0fea1c4c7b381011ace03f46b683551ade0d44237845d1afa1b646bc85651ad204046b3820d02ba35cc9718d5f0a4e11746be81c9015600bc09d85690ace14b42978d750916120c2f885ff05060e241e983e51ac61b442b8849f1aed15960ae8d7325c6357c22e8d7d1ad603f40808d6706aa35bc36c8d790a4e087c0e480ab00f2016c271871b0fea00bc2b4852d0a5e35d4302848a89c74b8c6af81011ace03f41aa8d6f08ba35f40ae8d73099a4c6a07ecd6b08de04046b3815d1ae64b8c6af8021004e04ec07e8d6f09c612f4260872b01b20d7c68088291ac5138e6b580fd1ade087c22e8d7d25c6357c0e4807902ba35cc0558107263a3dc207ec46f043e04046b38e2d02ba35cc9718d5f0042009c09d84bd098203646bb80fd06be34048b88d6288df087c22e8d7d0202359c9718d5f039205746b980ab020e00bc06b82f505de35bc6b48355071a138c716817f098e14b46ba864f091511760808d6725c6357c0e4815d1ae602ac2dd84cf08de15946b5821f08ba171c68083550e6e35ba2b2c46f01ae05746b981011ace4b8c6af81c9020e04ec17182e71ad235bc106838d06aa246442b8d790eb61cd48c6817e88df05746b981011ace16ec9718d5f020e0084013813b0aca11bc06d814d043e0cf406c8d771ad60d5426b84d31ade35b46bc8d7507c63fd442a446f82ba35cc26781011ace) (ReplayFast.packedGroup 6 0xb8c89f40119ae6077c6bd80d700de1b3c0088077046a3ec41928d7d1aee195c0dc8d670bd6391a0dcc2a1097a4ba468082df057209b46b282b71ad21f4c106829a80ef004425e81df25d2340403b8d6725ee358c07286bd1aee07746be84e509be06e46bc8d750f7a01f486c82d9a60235ba0eed2e91a020b7c15c826d1aca35b415b83e31ad238cc3e986e703b90ae69748d01029a3f1a0dcd2e91a021af426f8e571aed01de00883190d9e077c25e80d71af6391c2e68d7d00ee35dc0dc89a084bb136c79782c883734ba468080e51c4a115c6b840779af64ba468083111af21f4c6b480fd09b500460ef80d71af640841918d7d25d234043388d77029a195c7d184bd00b206e46b380771aca35b41f483e31ac635bc00881c509b644bc6b441b9a5d2340425e82df1ada0fa41f18d631ade07143738d7509ba35e442f915d0fad01de8748f2f0bce3cd2037cd7301ae35ec0379179097a035c6bd92e91a020164007813b05421b44336919b05720afc6b48d6500f6082c1368d671ada3b5c1f18d63037a35bc07281c500ee0b6438c91c11f0a1dd412e827d03710a6e3bb8d790be60cba037c1df1ae635ec9748d010d7a35dc037902109be35d47e087c30e0e0a6c872406f897a35cc9748d0103be1af46bb814d00de3f646be8f8d1ace0c5c6ba84dd1af21f4c7458d68862f12f46b981df25d2340435e8d77029a3f640378d7d1f1a359c6bd846309ce45f4188429b807640746b2428389d2123c78583f921ca18ac37e87b308d509a61348d6e83bf0a0c6b38d7b03be0a6c11ac66717d1077e1418d671af608d43338d7d0b76077a11ac2831ace35ec11a9021053735f42dd81be846b35ec0ef82831ace1af46bb85b71af61dbc6bc8e431aee13040a682a11af64ba46808599046a35942d482b71ae235a41fb807b260235bc86c87bd1ada10d40af9246846b09b4104803b21ca08d43ab8704850735ec141845b1aed0a0e2db8d7b21d635a409d82831afa0b944e9815d1ae64ba468087d31af21dbc336829b1c8e3e8a14dd0e91c7e4702141c2e513a6032c8e08065077109a61f38d62848f0a8c18641e785aa3d620eed32b1ae906e60c88d60828f13047df41459ae6359c168805f029a12f4007813b25da35f426f84e51aea35e403e83ff10461c643888f591e7a1bf43de8d7b086a4c4c1a885d708be3402083c2f71afa137c6ba84e51af20ffc03e820700be053425e800f027632e465d8247042a08746b28d69059e0a8c14d87191eb212443ba87bd214610d421b85f52626149428f85270e96357c1c5931e8203053417882eb05e635bc6b48d7d039e01ec76a40779ada04046b582e505b201ec99080e506a2019409d83650022357c6bb80771ec24b5485680811fc213549254077820604ec25e80771f95040616c827900f64c84072835100b204ec17b810104e235b46bd8d6526460854083806d00ca003c01a803d1ae2100c2258d75098e35ca083c3d70dfa041c3ce8389076d041e007813b0dfa1c0c3ce87531fe62eac9838d6082034c841a88d6b043e003c09d92f51ade0f5c08381011ada0d941b383611abe4bfc7ce8f44820f35bc6b480811ac249641c6889882034c841a8821f001e0e2419c83b70f3e1e8c3808f6325fe0dcc6af40fd9ada00461a8836506c6357c0088d6e816709bc168821f00b216dc4e78711098a35ec2e58d7c815b161c2d940aba1ae3582054c2f30b9a274a053c2e5077901a630c82ca8027358c680801300d235ac33483bb00ce35cc2638d75015a02e40328d67019e02fc25e8355206e359419182bf0da2127c281401380ee04ec00982e91f6d01de0428d751af6131c374406980ca01dc6b340139ac634046b58013097a04ec06c80771ace1b640348d6f07ae340400980ad017247346bd8d650b9a1e14750919e80ef45c41dd401385e60bd46b391711add003e017815d1ae603f46b0811d023e003c25e84cf099a131c6be8d791aea151c0ee848a801f003c0098d62801f05746b9800f1afa029c6bc80b302d634049718d5f0156016c03b80a9020211740dc8ffe8167003c6be80b31ace029c6bc8021004e004c6b1816b228634041378d6a802702a40078d7d08ba029c6bc810100ee4b8c6af80ab020e070c7ae400f814e35e4054810100ee03f46b0815d1ae64b8c6af80ab020e0084013813b028a35ac7f08d77001e358c0e188311a024c3426e8d7500fa3d72007c0130152029c6bc8021028a35ac03b92e31abe02cc6b38101015605746b985bb001e35bc013816b21a20f9c07f8d0109ba3e8c19290d504da35d432b87c11aca1fcc15b8fed0c6d004e05480a71af205746b980b31ace16ec080807725c6357c05580130386358c0b5846c828b05746b980b31ace16ec0538d790152040403b92e31abe02ac010802725de004c0e18d6302d6418468092e71aed02a603b80b31ace05746b992e31abe02ac0a280a904d235f42dd800f1ade0b9c1768d6b1ad24bbc99287591aee1d8c3e184cb0b9235d424e8d708153035c03b80b31ace029c6bc815d1ae64b8c6af81070152053410f8d771ad61b4c17482e3028e35f46b4872f0b76079a134c0770166359c9718d5f0156041c17a82ef1ade35a40e783551fb5051603b80b31ace029c6bc80fd1ac24b8c6af80ab020e151c6ba807d028a09a46be82f51ade))) (q (q (ReplayFast.packedGroup 6 0x1406d92e91a0201646b781cf000235ac01e8d6706aa40dc6bd80351ac900f60008d6b007a35bc03bd2e91a023cbc6b2803b000a4b8c6af81031aee073c06d805909b635a498287011f05000601e92e91a020004138826f016e359410a8d668003001406d92e91a024b8c6af8d6f039e00042f18d66800300f49748d01000200ec6b2800b842a0014061826080034b8c6af8d6f039e4ba46808059000a036c7aa803d1ade4b8c6af8005018601ec000800b1ad201dc6b28217016e02cc37e8f4d01f247346b340f986aa095205bc00501864ba4680826f04c2359a059c00501b64ba40358d0080ef00f49718d5f1ade4ba4680827100ee359c1aa889480ef418c01ecd6f007a359c03b800900020d449718d5f039e001406d92e91a023d14036407786a24b8c6af81cf000a036c06192e91a0201643888f590dfa1d343de8f5f016e01dc0598d6b1ae2041c1388d7b1aca386c8718d730b6e051a05bd2e31abe073c00280db25d2340402c800f027635dc1af81031ac635ac7a783d720b635849848baa81674b8c6af81cf25d2340402c800501b61c4437e80bf017a003c27480771ad604146b6836106ce020407c8d64810308548544077a5d203f4680403d86a24b8c6af8d6f039e001406d92e91a0201642f1903704de35946bd8d6b006b00443888f5b0dfa000c0364011800a4b8c6af80db25d2340403d80091ad205048d285cf1ae21c0c82b400580ee35cc01e800509c2208c6bc400580ee35cc9748d01002200d46b3826f007a00146af81cf1ade04ec0e48d610102019c0e88d791dca35f405b8d77216635a40e1811b0dfa1c147a687871e6e1d64187813f0b6e10247fc83971aea12cc8628c22800b02dc6bb80b300ee35cc0338011006a359c16892e91a0209bc007813b029e0d4408d86fd1e9a3cdc12a82591ad200142db808308123fe406c8d751ae20bbc1418d7c82374ba46808011006a359c137821f00e100f605980771ae6004401a8d6705a24ba4680826f043e046c6b8803d1856273c03e85b7081235d208dc0770235041e01e90e48203070c6b140b780ee10e2059c0771ae611246b8933d25d2340401e80b700ee35cc00880351ace09bc25f90e51aea1bf4059840880ef041c2188011006a359c16892e91a0209bc10f813b25ce05142608d7d00ee35a404182ef01b2018c6af810110d202a2080c1cf02f235ba03bc0351ace4ba4680801104de4b9c6be8431028a01dc6b782f5020205e46af9033010235840e6931a82f3074498d414d8a7e064a080c0351ace01ec26092e91a020044168826f043e02a602c80a880ef00d46b3807b09824ba4680801105a209bc10f805900ee02a6388873a80ef073c91a403580ee0bcc6be80110d7a35dc1758d6900f60bc46b782cd043e4ba468081df1aca04040df84c5043e4ba46808d7b006a16dc8de817925d2340401e885a806b35ec32c80a9006904069748d010022087c03b82cd05e635f41758d6905e235bc0ef8d65042a0324032800f1af635b42298d73020207742e8814c820335c49748d01002235b410f8077059a0bcc6be82eb1ad20bc46b781df1aca1af46bb83f7020246f41b386dc82034ba468080590b6e209c0af87bd0202357a0efc07b00b200ec13882a3041601ac37e87050eda1e1c8518f9300de0c2c1d7862d0e21077603292e91a02003c1388d651ada08548de8367029906e60b68d6c82f3436c615414d868642a203bc077020f1af46bb40779af600449748d0102ba35cc26080770b6e17346be82d50cb202a401a82711aca1f1431c4035843e4ba468090e5006a001c01e803b104e35c46b287c10b5208543c3824505420c32054c65909824ba4680821f0dfa1c1c3dc87d909e501de0ae8d7300220bdc9748d010276438c6b2803b04e243943828787243a098c08389d280df0b3c12340119ad605746bd845b002235cc0ef8d7b25d2340409d8d77029a13040378d751f821ef43ea80771ad2020c7e78fcb1ace02a40ee86570cce13c46be90c505be0ae48d2826d1ac902a60318d5f25d2340405486e705ba0b62054c1c3039e09a203bcd7303be35dc03b80a91ace06e491a40a980ee09e46b981df25d234046bb806f1aea3f043dd87c7002235ec09d8065232e0b9489680a91f96184484d8d7d01020b6c2f9885d1ac21b9c0bc891480ef01bc6ba8d731aee00446bd813b00ee359c17289d30bd60c9203bc1df25d234047e087bb1ece35ec10682d70dce08d46b68d7d1c661e841738fa480df35cc6bb84c125d234040a680111af60164007813b010a3f2c6b3806f00ee07746b48325046a35b41738d7d1ade38cc982875d10ae0d441aa92fc83bb04ec8b08fce80ef004409d80851f96359c6b984c1029a077c9748d0100b201dc6be82e901b2008c0318d5f037235a4302829f077e13bc6b741b989824ba4680814d00b235b41f18d6f1c660d54982875d1bb901de26092e91a0205340ef805905be0ae41368d651ada0fa41f18d631ade071403b8d691da64c143de874880ef0b8c38a406f802204ec0428fcb1ace35dc6b981df1af64ba468086670cda35f416f82b904da35946b6806f06320c541f18023002e018c6b782451abe0d548d7838111d901be6bd86671afa35dc33686d125d2340416f82b904da35940378d690fa635e4260814d03be4b7c7128d7080df) (ReplayFast.packedGroup 6 0x1aa448743398d7649d419c83c924010e060bb8b3886f342fc35f43738af62b6a1b8c3831ca604dc79243678ada0d9c2a7854b03c21a64371436981b215ac326836586ca0d9e367901486cb153c2a590410d321a7493d92050dc6427c30843638ad640aa1b0c08b1d620ad21afc64b20ba184430c8ebc86a3109c7e6407b80f63dda19ec6cb121d0cbe0bb8fdc85730ae436f43179e3a0d62188c3ab1fb90c3e0f98bfe85eb1d9413940ad8c2a02b2178c6cb065620e2175c82d10222b6a174c0690d3a39e2171c45b02090b7e260883085b715ec3598694807b161c0348621015a23c410b804d057600f216cc5cd1ce50b36213916c85730fbc1f691430db90a8e0c8819703c6152a14fc2f120350a6e36587fe850712ec2aa848b096509f62f691ba84d30e1c1a442678d721b7a131cfc30dbd096e0f282f107a50966269848284af013c02681ba818f083480f827c817b02f4063820484ab09ec94e4253907a1a2c2cd42478c62205456d42338bf237ec1c7421f8662429c4b0421d8fa208fc053420b8222064a104c24f1b29081e1948f86840314442878ecc83cf0eb475186fb07b9077e30b915483bb00c414b829d05de46720e9c479204907460e881d31a3e09b470541d384e209ac68e41d19c0e346c1378e04837f00b400d82448373186414682c882f313b432d415d90261da41278adb24b609ca0a2c243199103de09c80f6828318fc36e413b8d7e0c247c8413186760d3208dc68b1d71041e2c285e90b6104062c6801f003a179413084db01ae1c7a07ec383206903de11e8cc881730c1491983850cb902de5888b0309da2b8205ac1e309f902ce18c83ec815f11a4641910a81570cdc098906c8153022c91b40a78c4616ca040c185074e0aec0db407d8c2a0a54459902680ef141c88d406f803604c495a406b8c320a34307406988f240ba01ec09f018603dc7818298807712c425c80f7013d00d636486a917a100a631284b6802718ac2bf8d268023130c0e98710801f0bd4869400781ea01340518ec91ed5001607581e680070b947978e4d063d00060018351000e359c9718d5f000200140078f2f1aca4c54997400fa5d206e4007800480074ba40dc80050006003e35e81048007001c6b3800125c6357c00280111ade000c6b493151aca08540534003802235bc0038d6700064b8c6af92e91a0206e400280db001e04ec10e800b1ac23cec01d8d651ea60adc4d24011800a040c6bb80071ace000c9718d5f25d2340400080b9016a036c17085d91afa01ac37e8fbd22ad002e1ce90d7213a06642ab8dc8800f35b400592e91a02001406d80071aca3ebc37f875500020b746b782d11ad60f8c19082a10465002e00082df1afa0b446b586671af5001e00082dd1ade0b446b583e305ae35a416f8d7d000a030c15b8217064218fc14c400380024ba468080031ace0b4416f82dd05ae09b46b58d7d1ade35a46bd8d651ada0f8c33382b70641000e00080b9000a02f49748d010276000c6b782d3266235ac6bb80fd00ed000e00080b90015000600081bf25c6357c00292e90982133c2668d7706be35f40098d78800300040038d670006002e97a92e31abe001406d80c325d2340413082671e6235941388d6b1af6040c07f85d31aee358c6b980291061000e9718d5f0006040400180af0e0a1e1c37e87b925c6357c0e88d790392358400080071ace004401a8d6b000a0d7c005836906e205746b9803d1aca01bc6b4821d073a427403491de80df001406d8d2f00dd00f6002835f018602fc05e800f042a02046b8825b028d002e0028003015e1bf43b692e31abe07246b08001000e359c00880351ad6036c06192e91a02003c09d803d1ad2002c987403da1ae080484f400b84163e6a001c001000e359c00892e31abe001406d92e91a0201647aa800300763d6c6b2835100150046007813b00f601f403c8d691aea358410e839d213a477c0cc86190a821b42003c00125c6357c00280db01864ba4680800f0276001c0088d65041202dc37e87030eda3d343a9825506a235b401e8d6b1f3635a405483d507ca358c0e18bab10c6066c03c80aa81534ba4680813b00223594104800501b6030c0008007016e1bf47a6825506a21db401e8d6b1f3635a412b92e31abe02a484f825303923582008c00125c6357c00280db25d2340402c8cb9197600441ea80b70dfa1c0c05987531ac6070c5d5871100f236e205bc007015d02ce1f28d6c802300f46b5800700024b8c6af800525d23404054801103a2070c6bc8d6306be02bc37e87071e9a1f640598d7325ce4b82059c00525c6357c0e18d6306be07446bc81c91ac2001c00080c5017e02f49748d01001e02cc6b88d2f0c0102ce02984010066081c12b85b71ff102be00280db25d201c46804011800e004400240a9a5c6357c00280db25d2340403d8079015e35a46b091890ec100f6003800125c6357c00280db25d2340407f8d6303861d846b6835107c600d403d807925e100d69718d5f000a03fc6b181c30023036c97480a91a01001e00092e31abe001406d92e91a020164137826d1ad635ec6b28d6d020603fc1f18d771ac6070c00887111eb21bf43de9057006a35c400380031eb6093c413844b1ae500469718d5f000a03fc6b181c300f601e49798010806b001406d92e900da3402000d2e31abe)) (q (ReplayFast.packedGroup 6 0x23e0e78355234e03e2046c1e107363f5a007c3ed07e6080c007407f825a06da03cc6990d2e1534367860a802b3a446dd8e48800f11fc1b440039b8a001c7cc800320a2380408580791e4a0d3c1a590f3066e00547338f6b219e3cbc6d28e591c8a0684106805d00fe053c0f281d907de1d7a03fc03f00c60a8411e833b07ea1bac385808d01be0374078401586960d3c10c80031f323c94879800720a238040318dc500fe39fc047823d1e620cec72283f5018e005407380eb01e303cc6a540c7800e371401f80431b4a3a0407884212461005602e82a1021601e40638da50576396410690df002a1bfc3918f6d0252352c2d880f382ae387a063c10b03423dd2047c34b000601fc73f869b0d420d3c6e280071f324144700810b038241ac6d28e59007e068407082a51ee901fe1a78dc5000e3e6400190511c02042c03c82d3039601fc0e08da5007e0684070817b1cb23af48668e4505de017474781290e3a1c84399871120ca1c2c0be84cf1d12023c29690091d0901fe1a780071f32000c6e290511c02072c1d582f7021601fc6a581571c3e0fac0ce80eb07ae27c43a7838d007e396415d8da480ff214c1204003800e3e646e28deb021203d40f5800300fe03cc08e8e671e4a0d3c1a5804d038248c434f8219066e0a8415d82c107d2396470082cf0392170c6a5803901ce075c063838d1c8a01948de82610b6e0bcc747860b03b61bfc03641db9ece1cd4140817f0be614b47448ef31c323a1474084cf1c49075e07382cf19f233ec73f8f311c8a3db413787050f0e3d1c185411d8006001c7b5834e80070d3c6e28da5007e03d46f58109000e3e6400182a106960cdc69a8e010342047473380e11ee9047607a80071f32000c1a583371a6a380479282a11bd60afc15b825d1cb239140ed80c71cfd000e6e28da5007e03d46f58109000e3e6408e8e6701fe000c72281db1cfe411c3948f410252068470081d704b5076e0ed83e705ce0f4c19886bb06f504766e28da5007e37ac7cc811d042e3af48668f071c8a034c73f8355074a38040d081091ffa3d3a1d2c00704b7412c1a5411d9b4a371407a80071f32396412d81a11c0234d408e834a84b70a940708dc5007e37ac0848f748383001c02680f1013d03d62e18170800f170c1a780f51c3e3c940cd8dc51a9600e407280071cfe07046f590a10b3507060e2810902521d3c38e83d70e4e399c8238f2f1c89001e07a834b066e3e64003815b836e06f42ab8df4800f3c941a78f311c8a37146a58039033603c40038e671eda1bfc7a081290212042c6f590a11c0103d60b5815a800f013415e90450146188400340f19f32371406180c101ea03cc0788e671c3e352c01c81c103363c941a586a10d361c3472283a51fc639fa0e0c0f31c3e37140788d4b007203d473380db1f32171c6f590511c02042c0ce81c102521d3c39183d507ae1c0c73f8f6d04b639122e3c0f31c3e37140788d4b007203d473380db0182030c0e18dc502123e64792834b209638040ce874f07aa0f5c1e98e7e87d33f5c1f480cd0aaa132c19d45c388be3a322d8c06102463e64026807f0336067437790531c020b041a58e5307d212e6210845682b7056c6e28d4b00720d3c792819b1f3237ac08484b903fe04a4700871d0e461c9c39987030b6239147cb8f6d1cfe42e473345b19e62136c73f90171cb112e66e280390336042409487230e0606bc25c8da48b373c947cc90f300c63714700810b00f200e402c834b066e0d3c10c819b02521c742cd80db01ba039c6d28e67009a0af400190cf0066391472c83f521ed166e6e280390336380408586888483056c70f42398c4617b412082391165166620d9227224915a604e8625241d0c5e18b83da8acf05dc27145658d4e0a6a2a7c4e31bfa453a2a3c6a718310cf6284833c8a5f0eb43c884e288d717ac23545258c96417228fd2b70fee4852074c0e9060e0ffa27ec3ad09dd0b4616880ef252e09bc8a544f393be0c245184241848216b2278c41b177d09063e882410b6913be0bb85090f323f72272c12114f1138e1d68fdc89c307cc89344d5994a476451843a98d361a841d4411982324cca111c69f0d361a8411191df22a21772269c64b0e3d0a8e151855087d304740cb40af8abe13b4057435f8b1a0d7a16ed02d07d103e616e80f8888f179c22344cb88ea3dca25fc2711a6511be016846e88d711ac3c7445d81a611720bdc1cb02f50dbe3128f1a84b70dbc12d44bd85763c8225dc58d1c4d12e606e8ffa896f184c49544b18c2a409a24ec0611e451246354920c891f1aa441b448b8c263aba02dc05b232511be00d8ec288db1b1c33f446b9c2a1a4222ec3c318c5115e2aa8ec68877184c86e41838aae060a099c559026502d62a380b483630af4003414d83c604440d8814c88730bbc302881e886f1a9c96644358d9647ba218c41b249d10069578d8e85fb0bf4319865c87ff07cc8c143f98af601dc4e1912487d33b2c0d643e58d4e0f761849270878f15ec2c186e484a3070c1fb80430ea21d343de8f5f0dd61c440a3883b04a2160c31985be877b1ad431843bb83d60ee67c08eac876f15ac81d43af8efe0ad21c7c5070d5e1afc4b58847108a213c3ee87e50ffa425477e852b119215cc02181c3025203b43908ff0871701d404981048713470c9298f8e870b) (ReplayFast.packedGroup 6 0x93c071801500ce0194030816902da06a44c181f31b6e34747078e11024e03a42198fb482bb22340338061035e21ec8f3888301c63c9c423884d0af6187427d80f10d6a1aa40b4887f0a0e0bc443c887502ba089c66441af83521aa407881af040a09c4168c5b9110909c600a8ea7109e1ff442381f324d248541cb855d075616e43b989bc84d718f491242058b72271a0d7c6a901e2038c00a816d035208147538847109e1ff40d7887503e649a490a839711621574128c3ab0ee506be00a86b500ca093c00681f3035e21fc2f68ce11571003600a8ea7109e1ff4033806500c60e5c4b58fa10aee373c70783b3076213340778527001908160d4806700ca018c4c191591172093c6e78ccb1c1e149c89341af802a07cc8ac8431110503c60718015035203ac471816911f6238475686af0a0e03c44238845109e1f743f287fd1dfa010c0d782510a56485446481ef201506be0d48ead108e1f7477e88510f62213c3fe88490d5e1a942b0855f0ac623940d788772282452446d41af802a21ac032806300c207cc0928fa10aee0f6c07782d311263d6c7c783091a160b446e740f191c642543f1884f1d5a23ea075c16d01c7038c00a80eb035225743578ead109e1ff4078887d03e6081490a40f180c6018408a895d1d5a21443d881eb02c647547cc88e104d6240a075c97501c7005407180eb019e0334033806300c206a40d791d5026a05c47cc81eb07a6260c6f38e7b07b6149c07841af8352005407180eb00c6018476f915902e20f6c4c1812319c503ae032806307560dd447d83ad12363e648db8123026a05cc446898303523c5c8f140e3835203ac00a80e3035e0ea447182510d7e21443d88205026a3e64482826b875a0f6a102c01500ce019403180611dbe374c70e8e0d1a4221bc7d041af81c600540f581f300c6018443f8115826a05c2071c06300c23ab428388470fba1464091914d0a0e3ab442387dd0a323bf40218123109e1ff406680bf00c601841288577022a4a5c37f8f4102e208140cd80e3025204240858d81035e3732128c3a912d50456033806300c234442938d46821f089c4b488c5248208fc4b340f1a30215d2075c6bb226d0056078893512821ab400a810f0bde24fc44e80cf017e0c94075806700ca018408a823f11820c0c7318e370b760de2078c0f1021f005407580cf017e0194030889d064a314a078c0f101d617a44a0892f07f6237c3588eb90afa043c49d4235a52641ea0fbc06500c20452078c01501d6033c05f806500c2089c484889c802b00542dc8934802b005407880eb019e0334777903506920f4c34d86dc838713ec33b4015844e00542f6892f2482250200ac0eb01e2019c032801481e303c446f80eb00c601941ba86d5226d03c631f893b0afe18a407580bf00ca005c011889d117e093c56d85ed046a198c89c880f125e252c12240eb835203ac49f85b9126a25044938ead109e1ff442387dd100603ac49f80d1019a0194030889d01e217b449791c31182070c48f89230a0e14641c1836f11be24a42b7824f0abe0c7473888531a61070e49781f7124d03c64938ead108e1f740e1892f01e212c475d893a838722744938ead108e1f7440180eb127e019c03091c31182187c0e1846109f6247c0fbc0771245070e49386af01d624fc20a84551d6e19cc31f893a81e310541f340eb81d6250449381a90d5e1afc42287e5109a204c42387e90fba21b402b892301e2141c4b590951252462c2998efd0a5614a40e180ed119213ac0ce825103ed03c60d48941124e1abc35f884f0ffa473c48f88470fba248c77e8f01082a13a478192a7127503ae4a0855d01d624d4087893b01e218a44d7410f80ce01942c6864b240503c6075893501e217a4497889d0afa249c032806300c21abc75c837904e209ac34985271a1903c607589350d72019c032806300c2177c89485e10c5224bc2bc89270d5e330c75c837904e22272075c1a9021e18ac49d863309a218a4356855d124e157c2b1892901d6077c34e899c81d71afc42787fd108e1f2c352886d019a02fc02b8017123e498427690bd01d60bdc388874d03ee066c14d80a106ca23fc078846324de2302087c9270b6e043c35686bf109a1bd442387dd0352195c06780d10caa05e42af891f1252248c77e8415240e3c0a087c6ad0d7e213437a8813108e1f74436806300ae249c0d481791246425477e804302da043c6fb845b1bad043e77e8527021e16f41e3c581078d0f9e77e892287af1a9c6d943a98d5e1ac447143a58d9e0bca1cdd21b05710e3634f869b0d42178437b92d28617014c82242f38c12183c177907685af0bb41d442cf8b1608542d742c1875a18c487c8f26854b26a48458b46851717cc73242818f0242d20ccc1b7035a0662130c4b1252509765fc8c030abe2fba006ce41001a12d212dc54309ba3cfa120c46923e9086617f83091621083635386a918b9017e1fb805f099e3da20f2c1e51bde13246f841e5899a131c6f941db86623eaa0ecc50b17b9072604281c906e1075e35181cf8a22143c01941cb96e2305c1d68bc88393103c85341c18d3a13920becab7148a0c1453b417b9d561a8a08ec0d5090503e610682d704fd03d673b85271cdd03ce30c85950516182a078c28d1fd1039e540808b13b9037e26f88a681bb063c063c5110241))))) (q (q (q (q (ReplayFast.packedGroup 6 0x502006c009002a228c1848970801303c4006805f00e2002402b813519921ac435f884701d2494442887b1108e1e4c00a80f506120bfc48b895701d6234a07ac8510f62211c3c9801522ca225c450889101d7189491640e990a21ec44238793002a03ac8b28897115203a444840eb90a21ec44238793002a0c2417f89171366234c074c6232459015e00480f100e21ac402f82f7001a005406780cd026a33241a683d30d3e41c402b85eb01d222a44d582c1121503a635880150d7e21443d888470f2610c407482ff01d6232c486861f245903ae35882c1117a3b2c48040e98d62362c44b40578d62005435f88470f2601940308d29112e0eb427183971aa6214c6e34009801a04d407180e900be0bdc06680bf00ce018401080170046002412291e70bda186c0b680a3037a19ec2ab845509620662004c23f01d2187c03880f10d6206a435f800d044e017c17b80eb001202743e6850712f5002600a805f01c608fc078800d05ee01c411380e901d622a418382f90c3e1ac40d486bf108a1f944268769108e1f74428819b01a20334031805702da253c4bd90951dfa10742dc88e90da209d42ab80090ade0ecc0f7813f0ac637540ea40eb8c3e1ac435f884721964944075895312c618fc22d867681d7187c76440e981e201c400a805f001a038c7538847026a03a445a82ff11a608fc4d9925112ae05b484c40e9844e00541828309112208fc34288a880e3017c03881ae811f027431282ca80e3017c00680eb00e2005417b806500c204d445c82ff097e34a446b823f0c3e42644db89590fe2258c4e64071801a03ac02f80f1002a17ac45c89c7026a0bfc12788d7028e260a02fc05f001a03c409a807101d203ac0d488b90336005406780bf00ca018c03085b9138e093c07a81f5028e0c7c6ec8d2b1b7a04f40474147835203440668065004a187c84c821112b2155c2b789950906157c7278469139a18fc80a40f581a20334033806500c6382c6e78e0f1fbe149c1088e130aae15ba074c05f01e200344c1807181c605b43588015026a1afc42688510ed21ec41ec83ad00e222944828cc90b72089c74d897c80e31ac435f88470fba06a432b80cf017e141c77e909500e23f7c8cd909901d2157c07a8077028e155c1084147920e3bfc4c640f5920245044a340e98086005435f884f0ffa21143f281a9033603440668061004a0ee42b988c903ea04a439287230da21f6438185571cda01b42b784831aad01c602180150d7e213c3fe88450fca06a40cd806100e20ee42b988c90a5607d4094871d0e4a1c8c39987d90e0642ec736806d1a2e34fc05a8d4080e3019c03180f508b631aa02fc00d01e2038c06780bf00be141c038813511720c94756884702da1f7484a8517008600540d48ead10a21ec40ae88450fca1adc0cd80d1019a019c031806100ae3e841ec81f5075a0ec444b8009228234542b78d4080e3017c00680f1019e02fc192819b01c60054032806300c204d4038824f1bb234ac6de813d007204a4391816d0e0606a470581f500d901c606780bf064a141c35b819b01c6005402b80711d4e05b44238845109e21440d487dd0fca1ff43d890950a2e010c074824b028e057400481f50c690026004806c82bb0ecc0f783de828f010c35b806700c6018469e8d0f1a2a04f47808129258e051a004c6fd0dfe3d0409480091192158438840e980ce019403180611c7234ac69d8e0b01ca38942608f0080e304d407180cf017e0c940cd806500c601840b680711bb234ac7058dbd027a00e4072868880e3033c05f832500ce018c03080711a1e36bc6e88de1007203940368de50dfa116c22c87b91bc6051c6ef4071849609240d480cf017e0c940cd801500ce018409f813d06aa01c470b8dc11a7a07d4047c0390d1101c60d4801513a221cc02b852700e207d41ec85070f521ebc3ee87fd0a2e42542b9804307ee13ac7a540718aea46041ef405f9306003407880e3002a019403186b102d205b475381a91302211c426885110061bd43d8805f12fa42f427484ed128a01c484c897b230e231c84b91c31b1e08b41ec8cdb011e3302038c0f100ca482c8c390c3228a336a02fc06700ca017c4bd85e911d6177c4a286290cbd017e3bd801524a2251484c9191114a1264463400d81e20574006805f10fe005435882051f41017e006801502ba03a40788ea710a21ec40d4923f1dbe005475388470fba06a484a8efd0086105442787fd108a1f9442686f50a0e1ac435480d1019a219c445916100e2116c07a896b1e02232429481f503de0fdc107856f00be473c4448f0310f5017e32e862b0c5e017a107c06500c2015c6788d411c76083c855929681eb019c031855d133615c407a8de280e306a4033806300c211842748c6b0ae500360ae80e901e2005413880150d62038c031806100ae05b475381a9108e213c3a087fd03e641d490a83970aee130c1d983b101de1c4400686fd06aa342c137807084e321d4184888a840b07cc0d441af93a2005418488b882bb03a435480e3002a45844e888b9061205b40d4915907c233347dd40e981d2081407881af01d21ac432b827105a103a60d780f102ba03a432b86b504e3005402b8ea70352211c427885103e625ac3a087fd0f620f6c1f090750aee0ecc1d884c323e503a60ae81af0cae03c44ac84fb1172) (ReplayFast.packedGroup 6 0xc7225ac7e70a6d06665768dac81d7066407544b19002205c60d44ad8d72100c351449983d24a041e943eb81863b621e0c3c11fee0faa23fc6550dc1115604e8c4a886709ec7bd430b86860c2a207c1e125310e6e0c9820b037e3322001c0030735075e00181d6839f000c0e741c1800607020e4c0030391003e001800e8473000c11c437180060dc215cc003057101f6001807c8263000c09842018006080210ec0030439100e0018a78843f000c10f43fb800642a21fbc0030fa10fd60018f7887d7000c90d43e98006394a1f3c0030bf507f600181fc87bf000c73a43bb8006100a1dcc0031c450cee001833a876b000c27a43a980062a521bec00312a10dd600188b286d3000c863436780061d1218ac00306290d96001886086af000c76640d980060362019c00300650cb60018ea8864b18fc1be828d0d3e1a5c81283a7016a1b6a191c1f31ce10c7e2a09024860f203c56d42f99032203a168c1f322f50b2e1138356859304f41be42bf83e60ad673891e10ff50a960f98c4683a70bfc85a40078006187431f902308f2074c003822506ce0a1c3a28f1906d1089630e863f08f2074c0ef82250d2e0a061768140800f000c06b80c501aa001a138c57b0d662cda119c32b0afa09ec119426d8a0e1fb2135c61d1e35096e2af851e849b093c18b424b8d361a7c19a81411e0e12da0eac003221e0c6430e863f0cee1b4427f84f7093e486c0ea8608849315fc88f422d875a48ba107c3ad24890816312809d059107de37a92790cb907d68e1822f05fe0a04405419985da08940cc906a81d7409407584b683df11a415241d58d2e05020e8c507224106be234841b190223e415241a9a4a2444a0ccc6991e7e096c81541918d72192c36e4147883636ca05fc1f3017d04fe00482270246332209ec0031fdd04563258912821f05043b9869b0d2e0e8c05a8608819f07cc06740f18c9e1b72067c0cf22f503ae2c98e5081c7184c4b140df8c2e3c6a068c83302f1033e3d686f5257903363fc9214817f15dc4198ea480ff061403f4089800647444c88289039d018e32589ae80c31b247624025800604e46aa402181fe479200bc25f16810026341868d0499000e00b8009070e1a9400188a3114a1abc35f88470fba42540918f990536225a00bc8b90007038c0048023002e00241c380eb000606a406880cd00c601840128021032202fc48188db120a3a9c423884f0fba1ff484a812302e20d2c04481eb0d421a6c2ae855f120e15542a986db1202121431f9261122d02fe00b83a91b15028628383848113005c00483870352018c03083bb02e1005e00483870352018c03088fb12ea260c354802312361b2c0338123002e05c42ae81eb224d019e28380658d960e12011c3871f32058c945401780120e1c4ba86a9130603ac00181a901a2018c0308025024605c47cc834b03d6246c35083290d361a7c36586db0dbe18a41d580170abe26542aa808912b2121406f84b713a213b48844017911a02fc00b857509de1fe44ca87930aaa0e4405081a11b4d000e004838700ce02fc09e80d100ca018400b8023019e1b440788c530b4e091415090030422189430c850302c63e6444081a900ca000c0878d9f04de3662087c825222e13b44e840f182c604fa067c06702c60d3a033c009070e04f408780670012033c05f8017004603c43684067801207dc945806100ca376c0d480d1019e033405f802106921b44350866d0646116c08a82a30ade019c032806300c2051c1368e0d01ca34b20a3ce091c6215c4717413d80120e1c0a3813d021e06a406880cf019a02fc0328061004207dc6ed845b1dde0d2436881910d4219b419181150aa215bc6908d4d0ae2352a0a3c13d0012033c05f801700461b441c380f187e60afc0788322827b043c004806500c207ac0b1816d027a331c09f8c5308b20d2c35080cd00423e640c880d100c2005c01186d10b4e091480181150aa215bc0a3415d8abe0e020a3cd071a32340c6a28d491cc2353209fc0cf017e005c36882bf06464474822413d827e05b403280610da2352c22d813d18a504fe03280611a46116c69286d1027b034406780bf002e116c22a866f095a0cb4191904f0a05045606880250c321894242410f80120e1c07540f58656092c1da835881e3447412240eb8012018c03081ff022903a604582b481c743fc004408980120334010855317ee49ec0c840718ab61b4202fcd250346341202bc62b257900561d6907d1d450026071838300110036364883c8013038c0788009001a089c038805f0d4a1ac41a3823f011200540338065114625c402b813b06f2416431491d2811302fc067831f002a019c032806300c2005c8f385ed1286028c45188c51a0a342417f803f0112022c09587230e0601b46878cb51a560d547674071801225d400b8023001a09141508227001203c4358807112ce1afc423880321f625b4087806700ca09aa038c0f10d62005400b8023001a091415082270012019c0328967114625c4184810f06f23ae431485792405017e0048974801b0054006800910fa03c44ba86b100ca018445181a91dbe07cc0e882f71f4100360048975001a00240788015026a33244818ea7075a1bca02bd163118900360068009002a228c17f88c4801b0bdc06780cd001a187c1628135199247c41a683d30d36)) (q (ReplayFast.packedGroup 6 0x211c861868b0d4a0a6c4018253172e44945dd4253915e022410286b10d7e211c42482532186213c3fe87dd0e820b5466482270236326462c81f30aee0e5c200849507564b246f442d582d23bbc113811b0c01094e4018a07144a283420d8252840b081445786b117c61afc42387dd0cde166c3314205915e2f5460488af0d6210c45f140899d960b54044866b115e029e31186b10d7e21443d888470fba1e4c11f866f014e48b45d0408985aa19ac45786ef18421ac435f88470fba30a484a8123185e141c4aa884f0ffa21343b4834118661bc461c8205061202246c58b868113048c0448cc90782089c18e868905691bc630f846a868330bc35886bf108e1a942bd924105e2089c1a046ef8d621afc42387dd05aa22bc3778c6f00ee3262377c6b10d7e213c3fe88470fba10c44d88c75212a048c55c84eb01122f3216ac6b10d7e213c3fe88af12de3144621813505aa02246c58b9685ab4ab455c41c789da05e493091cf0cc23bd416a81c71e9119ae4578bed180222bc3358c13127a24e40cd86b10d7e213442786f50ffa1bc45ea86250ddd1bc693084ed239e05e40e386610ac20b547a4466b915e2fb430f88af0d62300435f866b17aa1bbe04e8be30dd3141c3e6466b8d6222bc35f88470fba2f8c0d480a7181116a6093809088af063c1be83570b5219ac22b46e7847e18941a686e70d3e3eca336c123026e19b2373c23f1b120d34098869f20611b961278d9a8a630eb49158988839b08fc1bf410b8a12372c8c78f0508d214c4021810b039a3d921c5c4f907151b4e5e5918f179d19fe33f834c8ce3130c07083b30ce11af67ea8cc9024604dc097851d07ee47f2053c23f014d1a4e11f8d890bfe3324097821d084a00cc1b782888d230c7474f918b02e6118c27483a7057612ca344c85304ed13662c284d8885b18842fe869f066e0cd42d98425085a00ca343c8cd0dc119fe0b4834885af1a6c8a882d70db910460e086b9088219442f243998732073c5af88e703ae1044019467187621bc2214cd491aa217cc69b417f82fe37a202ac42900a919a611f8d8921060d24211842b0675029e77e9095082a048c33480a683b32cec0ec466f847e17fc66481230cdb04bc28e8415043919a634f906c8cc71a943ff42399b1208e2165c33305950cfe0b48eee85130cfc144865f874e36fc105437d86d60d5c1be40ab9b1208fc055906d0d3e0cd41ba80a683df106c0f740159486005452f4657a54a2bc41ec45af94862acc52f830523410816544925114fd023e11d85fc8043023c01082048b233ca437145898ab24472265cf3109b641ea014d153077600a2237c59b1b1d0f7e5dd8431170d0f0664481a918490efe6c486230b5e1a7c95f83de868333245c3414986820522164cfd505910b7e1df83c085831ab4160411b8d06046a072c0e505bd0df61b5837c802f164400b4405880a3b8a1e8c55509950e66017846e86d716241e8420d8d4a083216bc39905ad04661b5811887031b2c1c042538d4e094a123c6b5048d002e0f0800a80fb020c03e40818682020232ac6c715f90b6e35382da8c8b18648ba421d9b1208721dcc3b9027118f65069095142510be028842e8c77124c88b46398ca2000a1cfc6b920f646dc133839f0db90da61e683cb06d118de1e68e2b04cd07660ec8bda8113155c8a089c903d602642ba855d0111143e2c7843f0842143c8b444d98d72075a193c6b909b10af615e8326865b00c4205832c8c6b0eac96b82b08c671ac452341078486041a300cb651932302435881f31b1e333c30084ea8c630e3421f833a89b3194c2ee44d789ae136436d462f8d5e1ac45a7436786660d9a316c34106cd18060b18f9886cf0d9c15b8dbe847308e411f85d7025e0d322ffc23d026e332226fc33309be3e622fdc9db011629fa2facdb11b0e36346fc45e78d961b1c52f42cd8c3613ec166842706a23ee47b58589050517662ec8d8e8bc7173c6c745e1887a139a2ecc6870d621ab459e8b3124aa2d8a2e7c6ad0b9d175e34f8335066e17561ba8fcc81bb0d0406e452b811a0784848834a886b106c247413986920d3c09c833a804b009419d834a87c707cc21a4315878613e433c83e3062a49dc29544c78656131a2e9c1f31f1d174636586c71781173e35786b1169515c62b882c48293062c0a445cd8c423c6a200c4010d1a145a260c32b0981172e20185dc8753080c1d445c982c605a41f745c78d961b1c56243d1884a4b020a5c3d10295170e4cc900d0b7b193424145b9809a013c0de45b183fa06f22cdc6cb0d8e2df21e7c3cf0c92392a096c12d0a5115ce1da857308c1165698c84608a07030c06b85028b17438478a85028b034cd42304573881212ca2b8d231058d13fe27f84f701b115b62b686de8aa300c400f82448a0331cc84a8c5689d71b2c2754111854604442a844f989f2140406c438b83fa03641b3838a8a8704dc122452d8d9e19d2295c6450882177a0cbc111032d14a60c380c68a3f194c32880d88a23073c10f44f58d8e48ba275c6c7177513960bb825a89bf0d941a442c9866603dc4df8185059113460ce9094899f120430444c184f61302266c55f138903ae31f861301d6050224cc9c109321e3a087c63f0c26043a264c55f0a162712263c27b103506660bb850b03311306234850b02ee3c4c29b44bf82ee) (ReplayFast.packedGroup 6 0x69455a405f80be342216cc4db05b226620dacf6b03690ece34c84128763468c042435b8d520d8207fc0ff24110d061778296810b182c306808502790c3612785f485d7192c4cc42d5870e00e41f742d388f6154a072c52701c90a2e145826f08510a2e72a828b1cd50a0e04f8282859728bc6328bc709de324a13ac15506f5094e7978f3107d90926315865c848f1aa46234039869604640b84037807200dc000405180a2014c1a742059ab234e42f98d5c839b3a6472f85f31d2d06ae74a8e930be639720d3c69f082506965418469153905fe13d8aea82eb289c5df8b6909de322a0a1c5e51e523cbc3508348827f425428386a90d6e0cac12441278afe18ac123410da5b2198207ccc650a0e01940118bc681df46f41a440a785d605e2048c57b0b3100564ff817717e9004600a8ebb165601744f58b5d03e604340088b3f0d8a211c42887dd0f62024491e8abc812319b43734011802a004475d80a716c9004600a8ebb16ba2cac02e89eb021a2d9459f848d054207cc47988f50d8a3674423884f10a20eac3a087fd0f6215dc2ba83e105a603bc0088709012205cc8db80f8821b005475d8b2b00ba27ac5ae81f3166604340938abd03e61a046ce911724c60eac3658173236e2c72093c6c5167e23dc423884f0fba1ff4336926120da175c5b6410d802a038675d8b65166606a459f405d802a3aec02e8b4c814f2af4342822f1495017600a8ebb16ba1abc35f884900ba2ccc35280e1014e06b48a48b1c814f188405340e1802a3aec5ae86af0d7e211c02e8b3316ca03840d680f98aca2c72070c625014f02743748b3e80bb005475d805d16da2d7459584ed2491017675d8015169a005475d8b3f0d5e005475d86bf108e1f7477e841500ba13ec8a981ad163a15942c48b6480bb005475d86af0d7e211c3ee8efd082a2ccc0d48b650c3617b42da80151d762ccc0d48b650d5e2cac35f884d0dea08fc02e8490812307cc8f185a9034d022658a8b1903522c4a02cc3ad0cad00fe1278cda802b00fc4578089002a024402c80e10d621afc42887b1109a1da442387dd0ef6029c57f8aa118a24a941d5907b04f203e411386c31d3a32742238ca081f3188435e40a786661ac435f88510f62211c3ee8621091a03e435e8ef902e6049c11d8243044e0ccc7ea86b10d7e21443d8884d0ed2430c36480a703e645ec7c78ab3021a2a62093c6b10d7e21443d8884f0ffa211c3a088cf13c607cc8f192151bd20f841cb8577024e19c207cca0d15ce174c5444059802a024401f88af00b203e456a410d8c42155422b40f98d6229cc35f884d0ed2211c3ee86211b1e4a0c2aa911d18260c0c4758c0f17c6093c35e80bb844e09ca048c03f115e022404880bb01c3430c35886bf10a21ec436585c713f62ed40f98f8f14bd02ee00a86b1115e024435f88510f62211c3bd803f0112430c07080bb143e2a8461492a505fe022c31a40bb8d920ccc7ea86b10d7e21443d8884d0ed2211c3a080f902460514664822704763be40538173017503e607c8009141903e60f98f8f0bf606aa070c6b10d7e213c3fe88470fba2bfc4f18adf15ce07cc1cb896b080249841d5855d082a2c3483d86e11e123f3205dc1f31bd23e3c2fd40a793b6286436184d914510246358846f011222bc500803f15aa2f540458c01002a1ac45398d8f17c600249658123182605142f680a51979022601f88af035a005435880890d7e213442887690f6202442c485590b5e46cc1908657085a0eb4113824304762b1436182ff1b1e1744674849306861362048c6b10d7e213437a90c300bb06b436584930b8e2ed45c38557223a01745e24089807e06b402c405d89da3a9200ac6b1039a1afc42887b1007e22bc02e8015144a2c1464c81f31f1e2aa200ac0890d621afc42887b1108e1e4c6da8d8f0b8e08bc00a40898d621afc4238db5011208bc09f8a88811304fc573405d8d6200fc0d6805d09d6363a02ec8af007e06b435886bf108e36d46c786cb0b8e08bc52f40598b36430a01fc8af0d6202240538625007e08fc3738693024604bc09b821d082a016435f884710a21e4c3ee87b1245a14745cb405997c624dc336403f81120a8445781cd007e016435886bf10a21ec44228789108e1f743c9805d18a22ed419583ad09c63a8c4c4835b07b63c7c0ba80f9033a1dc484a917e80bb1ac435f88510f62213c3fe88470fba1d040f9907507c20e5c1d983b1075a2e5c488857712d603bc00884c30e1202ec7a88ba103e615dc8bb90951ce2410c092817e80b31ac435f88450f12211c3c989fb0d960cac1d684e31d46262455c835b1e3e043407c87a7028500fe0e688af014e022410286b10d7e211c01f82cb193100fe35886bf10a21ec4423874103e641d41f0839707560ec48db8173034a37a4091803f1992089c02c8309151204fc5544059891a0a8407080910e1e1e1c38486bf109e1ff44268769061a15dc4b5801100ba016413a4205944a283450f83330bfe3f5435886bf108e1fa43ee907f082a18f40918cc9044e08dc9208eb9145215e435c81d714321a4450941cd8d6211bc4578c090d621afc4238be3027f363c09f8db4814f22bc10282530d621afc42387930c4621443d8823f245a07340538b9684a722bc35886bf108e1a9414d8253185e2e1c165c2cb1b69094e45786b10d7e))) (q (q (ReplayFast.packedGroup 6 0x1ad43ccc32b22651bbe5ac8c8f014e309a068c0d124c113de36486cb14ad117622e90cc887718fc11d8587133210ec0dc86ee89170c247d0443b891613dc25b843b21991e4662a841b185906361e6818c8f0f192c30c84ce8f0b2d847ca8b508c032c243ad86008f07319c200832b0eef1adc283857d091d1dc635684ba8edf1b241c241e783e6079a340c681176111fe19991b704160354715847e8ec720f426188050b321d8a3b6c2f306991d8e5df8ca9161232ac18280128ec30cac7ab45fb97362d0c5f38aeb18ce05fc2fd472f97922c440e590e719651ca660687291bf61cba16dc6f905b5185e2bb852a85e7185c2ac86a10d361a7c19b857505e6026c23c8c4a82971aec0a5475d841a1c2c5cd8b4317ce05fc390475b8e62303219ec577107a0cf442c474d991631e43a6855f1935159e2bb883f0d9a201c3cd85668eb3261405089768eaf101c2d9474f945a31ec6478871193d0f8e5138c8b18f221c464d42e9841a20fc403874f041a20fc40387570d9a1e6c17483e3212e32c21f1d097145a2dac5858c9f075a0c141f142e996d20ba439647579786425c5df433d8fbe1fbc38b833d0eab283c84a8a14867b1d4419e8753a12a31b23a8cc45189a21c462a4717973642545d1432f8aee32c463f8bc918ce32b45b8832f0a0e1c5a2b3c5670e9f2cbc606432f94622f240e58b71065e32522b3c7330ace425c513474d981a1cc40ba45678e66425c5df8b690ace322a2a6c70b0d52210440b80a118f62e8c12a8c7c890b18ac96142818e0e0a0437e41118222121493f80d5212215323a5c41b16691d2638588410b5e3dbc2c787f10c4d1d165e18a2d18f6323c5b58c3709822c2a37ec63f0dfa050239fcb79176207cc4fc473d97862e8c5c58bbf07f22e6a39dc0a118451cde63d8c6100ee30da39acc79212a3172399cbc3145a323c2b38b6a8803100461e4271865609c2398cbbf075a2da2397ccab195a32a42fa929c8e5b30346558bbf16d24b7458445f58bea32aa394c72916d11cae6188cab177e289c5b48c8b1612130463c472999562efc8b58b088e4f1b243658b768e4b30346088bd917e20fe45f345b598622efc5138b691936322c584808b0b691c8e30786090c9e4332390d2cf108116f604285bd0c1d1c767a3847d03951c6e354922e8e332c7c5b48abf16b236b45b7471786561e6c16d471596863194575916b17351c4e2cf90c90af632ba21ac57b0a0e10d2388c41b16a91c3e365922e8e1b2b645028b2d17b22fc45bf8bfb0982305232accb3187a2dc463f8b11146232542608bc888df0f0423786550c5646a232cc6c719ae334c6668659196511be1eb846e8e171b2c3638bc688db305c606846d18211c26659854719591c1e38b8f390db91c165db83ad16c102465708b0b15d60244584470389da0ffa322d109258602da078c2971e0e03c2248cf090db90e4e36687810f360e4c5648ea3157d11f63668f470f6245ec56483ad157d078e0e5849083c306540f081e30dbd047678382ed07a600c408e41b988fa1934304404b8c8a012c0dc47018dba1bf680d86da880f101c8c246fb8926363a37bd2430d7d133e0428083027a133c019448b8c2618fc24580eb0cee1a5c7d384b689ef18fc27b86ef096e1a5c0a092910db51bbe8668f0701a61ba62b78772891703ac12c848a892b3ba424a46c58ade44c2341c13d0d061a8c0188ee28d7b20344204683827a00cc71a86090c1e193c14b466b8d061b2c3358bbc8d5b192c35c8063053e1b72348d1170d921b2c1688f8917511a2600885cf0d12363a271cb5310e22d22174c4e305d23a8a344c6bf19fa21443d882d108b6116478142d18d961b2428e8ac316ee27dc1688ba48d0b1b2436586830aa62e3c2188b80817f1b24365851d15862e044fb8b77174a13b405f4681875a2d6a338cd8f21861ab458d466f976227e490a8b788cdb1b2c2ec40eb8c7e03ac36d466b971210c45cc42318d9208c2174c27902e60ba232bd267041618f606982991b7d11b660a846d15b118d63ff86cd0f521e6c916462798ca2bac5cd8b4322d62f9a308c08b239518161c287ff238a319a300ccad218230322fdc3051ef517d65df827b1611163e2c78b8a8bb7319c0508c7e8b1f2f6459a8ae122d630ea237c547195d05fe632817f17350ece2c783b30bb5077634c86970825069e35081a682d7164c0ee846e808f011c0b581bc8ba3181414e45c798aa319c2768c1c8b6b05dc39f448b8d2e122a2d7cc651876264c63e45a9977e2da4655832b0b510d0630b902f068218221d2c3a5054516a65df90e716110eee056861507760bca2d0c57b0b3515d6199833b03ba15d22cdc6a72421122e309848b0c11166687d9097195d14ae92b838489af168484b841b186911c600184d708e212ca169c2b9000614ac16945898c4e01c2169c56b05a505d60ba8c5c8aef1b243658bae8aeb1a7c237833a8aa71b243658ba68a3b1b243658bac89d7106c61d40f9a1f603e463e44c3996623bc656449591de3bac8d890970836317a248cc6716e228c464a84ef179111be23b902e87830f0461d445798aa30b464d8091193d10b636480a8885330f46568cb10122319a200c41b18cd0f066328caf012232aa09cc69f0d36193436d84dd0c21009609c8237047a0092145c28b11550b96172870c834b) (ReplayFast.packedGroup 6 0x1a5656486cb00f11a2664d8a2703e63032320c41b1845174e11785d30e25182655f8b0b15920bc44078adc8ba7470c8d44567957e2c2c58187a715c1139632a87450afe18ac12a8abf1606029c5704255860618ac32e882b105a2064408825515ba2c7a26bc169003b00741a5405b80221c2c219805b00f106660cc8ad885d3083411385ef09821a242b38cfd05d113062f7820d237a089c24d84670e4a1cf4365883f100e123c1168c6709ae32b2247ca8d15062ac455683f91525119e2e7846599fa363a05fc5cf017e363a1f0c4e516b10e261c48bc916e2319c19586a90e5d0e261c48ad918222dfc3cf8c1487130c84184833d19ce13ca116c32106120ebc19e4229861233a2081ca8b22ee2a42063c4c11489004e0098ab6803b040c063826b003906665968c1117e22dfc19586b50af61b048e1405b85fe06640f992cd07122f0a00ec05b018e0e1c1068229003a0044385872d00f208bc3a44199976e06646514079957e2b244f38ad9045a2c0a00ec3870206031c02d805f069a18fc30983b1211a00742a0853d0ee61b6c78380788443099426d8221096d08a6331822906032ab45498a6315062a3428386cb24a908a62e782290d7e211c42788510ffa1ec4180825114ca29bc2188a6684a348540f9855d04a20f6a180c9d90aca275a114ca9f14f610c4542405f8c7e184c81286090d2e0a0202dc0c70206186c78d80c70c820e1c2e982970e1a031c32085d3052e0e1c02f870b17ce2b645968c1117e22dfc5ec8c150d5209ec19586b5049e15fc283808b098e1a54247846708ca1e0437c879b083a0acc15880f506ba0e54114830100b5017e08180c70c82174c14b870b0c360e1c0b6816f02be17b493e834d0476090c24d805f05ee401c10085d5024205cc38281f307c21ea43c991470e2917561fb85d48e1b2814219c9e705fe10ca382cb61193e153c5db466b85fe3dea331c0110bce29dc3908a448c830e1c2e98aa514ee277c5268a630d960eb491786a91519174e1c38011052f18fc2c38999052e17b43204297a19a43f414b40c78206031c21bc5d30bde0e1c1908663086e19ac6068be7165a30445f88b7f0a0e0cac35a86cb226519ae10687050c021c7417484d5045e0c2456489e7259a2c0a331c3870cd6173c35f8847100617bc3318d8b16f22dec8e18ac08cc70c8433187058d9633d418486e985fe2b1a335c5cf0bde0c846c786cb19ea298452783051465174e1c385d3086e0834392873d0d961ffc41e86010f1620143ef8737229e470c55f4437954a2ab453b89df14c605f421b45d38bde173c35f88470ba61a941c383210ffe0a6c3358cf506120c0c56045d38b9e1afc42386a50536294452d8a5314ba0fe452a40c7818e16d61c3801107ff1c2c2fd81f50d521ffc40784fd09e60ffa27ec011165a304460b8add182913ce008870b0e3a13540f98705248900f6213803c87ff13cc19e43af875e319c0e58bc9194a1aa438743af86120ebc0f983ff07c2171c27687a90d520a6c5c543af96062d8464f87c1185907d63e58a76818f040c30a92b30b0e07d42d691bb08461c8c1ab86d10a82031a0fac6152566161c8b780ad0e461b44240854106ae031e0af80c682070e1c1d787b501d703ac0818011041a1d343ae925703ea2fec5028b2d18222fc45bf8c050d6a13862bd84cc83eb004439984fd05fe08bc19e88ef0f79066664f81f51935047654e8aa5155a277c54986a709c1040e30e863f09f619dc7d1875f0ade1dcc1738f4281c718fc07186731f461d7c08190b70dd103ae069801109261c342da87330d4e066426082ff0d9a10cc3d885d281a7184c31f80eb0d2e12dc304811d0ee61374728856f0062034c14b47b5875e1f343e982cd8c3617b43da82cc886727f44f78433145d1f565d78ba3176e13862af84e08f7b1ef45e344fd953a2a94549855f09f91f4e1d787d18ab64472260ca9d156a277c5498a4d14c6130454147bd8f7a2dba3e6c61b087609f227eca9d151a277c52684fd14c51e8e2bb8a1b141228544fe8a2d13de28bc57b84690d661e8a3decc930f7a32ba399c7cd14891c8655a8a8d149a298c13d86a90e4109c62bb8bfb181a29dc56c8b2d18222fc45bf850b0d4e09c21b0c5770e66303453b8ad9140a2f64353822f06c20c0c60b47338aee16d435386cd0e3a1be43cd81f30e66277c4fe914f13dd09c611782708aa714746c7447d8d7e363c42386c90d161b2c2a98803171e44945c043af870e0d3411381a385a2068c0f1cc9503c64a5465241a38f8a1f2c18487cd03460cf650789fd13de1aa494441a38aee1efc354833d107e11f40d183ae8f9b2afc5858ac913ce1ef457d47cb954a2a344ef8a6302fa1aa496647c996ae2be43618c8c80272ad45588a4514c605f400947c782da05bc02f47c58aee2fec5f38a0517e22dfc60281d90d520572168c5cf0d7e21443d882d11b1d1f0e18187c1849e022c6cb47bf989a2d0c6308a8d17361ef60bb854e8f7727b451589e50d8627723dcd1f719450ec60df83b08f670c0c1bc47af8a7a1b6a3d3c62b0afe029a1f1c7db177e3c3c1f140e9961e28bc0748c3a8f4b32bc5b78a2f061a2ad23d1c57f098d1e8655d824f15e906665818c71176e32146518a21033230b23cfc303002516f609e85bc8f3b15dc6388c850a162d8464f8bb71936)) (q (ReplayFast.packedGroup 6 0xc00980510df5016e2af84ee80a30cd434f824b06823eb42ba85ef0812127c251804180e61182001c03d0552004c00e86a10d36272c19a804100b6014414e83870572000c1e185ef091e019c7348f2b1bb5019e106870b044e126c24a80f880b70104009803d05520074350869b13960cdc19a805b053a1cac06386a7070e0ae408c808d0ba61e8c117880b0f02067c92b88090fc61624116812300ce13ac28b408d811a2bea033c38705720f141a78551093a12240b8820320720f9c145405b808200f41548013003a1a8434d89cb066a092c07885ef0272123c1c3805a808300f41548013003a1a8434d89cb066e173c05e8051070e0ae400185ef0082089c1a28551093a00e481c8c5300cd000e15c83c5076e0ea40014051807a0aa4009801d066e0cd434f869b0d42092c1b183a50bde10242408033070e01cc2c5805108c102f62e7801308f9016e2c5800300b60d146ed80fb1cd1027e55f8b0b0d6a1822046caeb15c206bc587405b866e1a6c350834f0616154424e903c807b004c02d803d0026007419a869f0d36092c0b5834108f211cc078871f041a18a4348857704e20cbc9618732807b004c01e805b8022198c106805b033100f6009801d0d421a6c4e5824b064217bc01e8437011a1304734848e811b10dc2f78466807b00741258013017e0d843ce4013803a0cdc19a869b00260aa42eb8375007a0d0c121835705720f0c1e2808d0b9a15d436280c5013e11c2048c56f0db5023604880eb007a126c00e8343068a004c34d82a90572023419b83570bae1a844e580ff0e16195405e8ca318ca30ec3d286a903d6311a048c013003a0aa419b803d06860d1434d80eb06ae1a8404880ff85a601d410182d481d700f400e801305520cdc1ab869f0c2a1c8c36884810ab500f600e833700260cd415483750bae1a7c01e85b30c420104663812303e902f627280c68083173c663812301fd004e00e804100be089c1a18243017a00441668012817b4acc2ba405f8c421a7c8f64041803a1a8434d89cb066e0104113834300be0044075911d0ab602f40a793330ad902f61a285d71fee23f4447891d017a35fa075c01100270e24009405f8082089c00e83370d3e092c95986150e460d5c24081a28083007434f803d20e2198c0088041024603bc09f40418b6a0d3a01ec337066a1a7c34d86a1015a10ac1dd401d803a048c26b803d0692089c027804100be09ac22e80eb041a06fc2a882450a26086c77384b70d56124c07f822124260892116c80110123c3c3f187550e2e1d446e58752844b31f45b78ca318ca28bc6578bc71926141c270422187c61cd2104caa5156229345318a93151a277c55a8a9d0afe141c26640eb8c3a10ec166405f808200f426b801d0692013c11382a90246017c8d18245043612dc110870b01d506d62838c22833f2bac0bf9239183903e62fa8c31144e32a45b48b0901160822075c20d10b220fc3f188070e6a01a684b873680bf013c09781e68083007426b803d0692010402f81b5009e091410d91a30aa206fc113812301d601a4385820d107a20143ef80f90e6903ae10d81230a26067c07541b5809e091410d91a30aa206fc09181b500d208862e780fe836b086c2898091033f3b9c85886d50b91017e020801d09ae00f41a481230b9a117402f809101d706d4249852b0bb62bac630825518c902462e786fa80bf17341a4804f0b0e1a0c02f81128083135c01e8349044e094c00e8123008203ac247873d0d96083422b842901220c0c84485c709da1cea075c5ef0b9e019c2e786bf108e1f7487785d90a021b2c45f8088808300f426b801d0692013c0918041033e03ac0fac1b50e1607d463e80a118c907d638585db0ace09542a68c60836b2adc522854d1519067e2ad86d10c2a031c272861718c9010600e84d7007a0d2402781230b9e010407580fe832f179c6c740ff9b1e002636586c700122e5a075c34904760aa42c3861503ae1b44391805f0a7a174478386e0808300f426b801d069206d41ea81970ab61b442d385ab1b523a0c701804102aa058c0b38ded1c42353c0cf835280cf363c87786cb14b5017e30a89990daa0fb407f83ee807b135c00e812301d600f4106806700be06640fa822500b6198a0fac03d003a048c26b80eb00ce017c0cc820d03ea088402dc05b0e5906661068c0d14ee2dfc5f386cb03310886309863f026e0ec41a441f59506298c55690811519017e00882250022017c20482210c7e17643368cff19ba33dc2dd80091729019e01e84d705d20d2201ec0eb09ae0074091803d052e019c09fc0110e162cb46088bf116fe2f9c09f8c1480cf00443318123086601e417f806683cf08ec2ea407980221c2c57586a900f1019e38580670d5202847678b51075a2e8a033cc5517362d0c0bf81e6807b048c1688067007a0ffa077c5fb08661aa4279406782460b440778bf116fe019c5f340ef8246488c16880ef03ea0c841d7822d14610b3e30a826505b20b3a168c5cf05a2363c365800916e90b4619082d11b1e1b2c67482290dd10b4635f8d8f108e1b2c34687dd0a32294a075c2d101d60b4400e81230e260d44008870c86a3161c1a847138fa20b42341c621256605ac341835725890b4600e812305a21c3630b86f98f8a1efc507435b951a2a0c0be8a4506b6277a360c5e7222d) (ReplayFast.packedGroup 6 0x2d44283870b04722cd492a8b6881f3000c003812500221c2c07d836f0df203e40f6804303e20cac07f41f18d5227f43ea8b7e83db000c0038125059a03ee008823903aa03ec1d6875b17ce2f645f8826d182907565d18bc7177e2e6c1368b8a824b001c00880c50e16000c0b581d5041a02f43ff880f105613f40928b6b16de2dc41848248824b0044385812702490756008816b0e16188c11f81a303aa2d0c5b089ef16e22cb459a86a905490756008870b024a07543548be7141e319c62a85c706120c3a0eac7ff10821ea44078f6f245a13f20dacc1518ca30ec6518cb30f72091a0d1c6e7026e04bc213821c824b2e6c354812482d703143858ab5156229345318a93151a15fc19585070d523b020a0ccab195a326c6548b690f4e30c2093c6a70ffe20f43c587a9101e201427e85310b3104963858bc3178e2f2435e8adc817b02f45df40f584ca46f490f40f3849e0d549228c10817b32ac6568ca916d21d6c09340138afa252c18340078006186400980bd0422408c31f800701e604941d5801d041a03d40a086cb01f62da40aecb4316d6051c59a40fb818a0834195815d0d960314195816b034606d46168a09186e2f6412780fa836b106c92a8db30a0e31ea0d1cc55141e067e9178be682d72ac45498a8d086a2a0a0aecaad19521a241268c0c828327f45df8bb717362e2c5bf92510f521fe412840f58b9e362c07a41258c7e05043b986970a4503d600180bd0026001c092815d035227cc09285cf0c7e1afc218884f10a22e0c3fe87b101ea09445b9415d800602f44fa8b91171a3ab442887b1109e1ff431f825101ea2dd2092c0f30c7e2ec45cf89f91d5a213c42887fd0f6203d41288b7881eb41e422d897881e708fc13e40bd81ea1b2c07980c50006004c05e820d024a2da45a18b5116d6141c2bd80650b363b040918206824b0dbc08c40eb955a03ac654411986561b2c106848f0232049441f883d100e1f7c39b857b226644940da41258d96326c4da8a27195231e44dc8cad1862141c27690f1188e44ac0508ec12112105c20e81ed03e21584092858305f63d2a08cc32b0d9608346308c55188a171c62e857b049e0a6c76d8ec10f1614841ae40f58006004c07980bd06de1cf2079c0bf0006004c05e80f306de0222079c0030026173c05e86bf01e603d442389f924a20dbc4f940f58006004c05e80f30b9e1afc4268813108e1f7440180f506de173c2f784650b9e1afc42385ef070e05ac2ec925102da2dcc0f98cd481eb29645d98b9d1762093c2bd909500ee425c2df81231706089c314834d0d3e077a079c5cf0d7e213440985ef1726294c5ca824f0af616fc31480f304ca338459040bd847e02b422c91ba8027000c0cf801300cf010c028c20d002a38a4062857700a228b43cc89ee80a315dc028878b101e019c5a88b5902ba2d82033c0c50aee0cac03380bd01ea44cc63d40f58aee0314195815d00cd02f61958aa5193e31c4127857b0b820d7429389c480cf44cc6474051818a1fa43a7857b05e22d445ac887116c1010e11089bb0e9a02f4091838707560d2c34d82b8802b15dc4fe8baf17462efc5db8b9b0abe185c847819d0069004e0018119033e019c00a80130b9e1afc2b2884680271864368855b091a0f542f882a10b9e1a9435f8013108e21143ee87e90f1201441538043142e28741048a1080871f7490b851700861fa409280f509c62d6a07ac32b01ea3a1c19587dd0f26145c17883fd083e1edc3ba81a302ee0e54109827e8347321c4c783c680a3313c6248a0b10e2310200ac0510029067e30c81a300e104660018619042218fc2ad81d5027213ec08c40678b9e000c0cf81a30bde019c046c08d03ea0e1c67e42098abe0e3a0fac6bf228e211a046c08d171d019e001819f0346173c00a86bf109e21443fe87b116421b245d2806714ad068e11f84270159067e001861900e105d65ec820f150504fe5458a9107f22aba09cc69f0d361bf414384b6823319dc18986fd0d2e12dc15b867e81ff04e406280ff027e031408c4139818a293409c8a9c81f303e45db416b977a2de452d873f09150576285815c827f281450a8a2d0a160b6c8a741198d4e05dc09f8c1102322fc209fc1f30a5d04e63538ab11526277c08cc57b099103fe1958c8f14362fec54e824f075a03ee0f9831681f330146428aa5144205dc38240eb8a9e3032063c6c91b1d02fe2e78d8a811b1b2488b406796ee27dc0f9825109162eb202dc6c90ffd01463658b20807b0c74534401d87860f1427c9078802b173c0098015007a00741958b790e7e0e5a01ecb27007a2d6a00ec01d00831afc422878906b2093c60391eb144500765fe8c9705822ec200ac5cf003a0054593803d93d22d4c15f8b48802b1afc4228789007a00545f583ad173d005642787fd108e1fa42af8f950cde0eb400a403d990e2e9c8a78bf4803b1a045fe4013952e276452d8a8f097e2a7a001c01d0d420ca434d8335066e004c01e82a900060144020820d00ce0e1c15c83ab011a02f406280bf15d62bec55f8ac913ce2bbc02d8b02818b03145a886b316d5031635a86b718f502fe7148493044a15f441086ed0fd620048e1874f178502f664d8c791916157c0ba408d9562293435a8208808315541e8826b1e360a8c01985ef094a1024250804080cf173c00e803d0552)))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc12e838e818f173c00881750aa6173c35f88470ef60c2409d83790c5242c413c8e9d018e1e820bbc011000604d40bb86b90b1a192c35685e51da244440c8852505da0f4c367840e82ef00140bb417994ca06a4533403f909e1ff442686f5125a00fc60541778d0a445a01fcbd317fa24c40e34005800604d400880ab06420b3c00291170d921b2c28e8ac325a22ea401f8b1682eb13dc6c7416196de453c657414396d2453c65440ff982a29dc0038ad881c331a482240a197364a245a1406395622a0c0a38a8c80c300440cf4051a29e1e340064045885e44ec1a6404388d2023201cc70b156229345318ab5151a2a740d28a450d6a15fc3548509098d00763858ecf0d5217ea00acab1156a2ab431586a703ee20fa004c7270d4a20f44248ea71e4e2ca2002c0050d961a9441e884921863c9c524400594ae1b2433840038006002400289c10f1e190c10881e9002a0f4c94f801c802b187c061831305da15c416384ab0ced001602880150012000c35c803900ca0dbc021870b02ae07540308005195a2dc43c18c7e800b018410680630afa20fc2cd8547103a0114115897f01420014283841b02862cd2002c0a10f222d0c60e832b01c2106400240a18c823112002c7ff1056141c2868973183a171c375912b188e05e484485630ac20012031c20d193631745138b6918f226ec6188387188e1b3405082b9033a1e6c18840618b5e32aa021c6b90c32192c0cb852480730144004800300c6083401c870b02ae010c36687b100c2305c0e584d507b50186385820d034201845f38c0d165a03fc5f84061841a0c2419e92cd00c100e635c803882332f9c6068bd913262fc2031c00900ca000a030caa516c2301462a86a9041d010e53189fd176e2f245df8b7f03e60f9200ac0030012014400a8e2902ea0194106804300c604642be8061192a2dc45188c7f194a1adc26640619c52018c08c857d0aee1ae40b0862502ee1b3441f879b03ee18a436d86dd0aba0eac1c0806113de17cc8e3417798da2d641958986823328bc63e8c930232328a0b0ce290aee2c942d7816103822d1423481191859018e35c86190c96149403186dd09ba0f142b741758006002402880151c5215dc0f18065041a21043e281751e1e0c2419e81af041e05dc3c2401580ca00520e0c57702ee1a9c4208cc51e1e18a495d85348343068460a41af953a083c5ac41a1956a083c5b74161941e06bc50441438656038641e85af100a15f476086b7188a4494611405180060024032814302c20dbc07086b11b1e1b2c3638050832f1ebc36841618c76050e00186b900720022077c6b108f901962f4915a8073163430c864b0c16136c05f400980060194154800913821e3c32185eb03d20c52004c0650552000c35c80ef001200e40b0820d05521ae41c38143057218a41d585a9032e2c445b88bc9046632ca0cbc70b0ffe20ac0cb4157841a1c2c55a8a4d14c62a4c5468aad01ff15f41958b22807300240778e2901fe083400a817500ca1c2c15480030d720e1c15c927702ae18a431c8075040600e41f9812305ee38a430241578d720aa415c83ab03c21c1c36d81570aba0b2c5b741978d7218a431c865d040647220bacaa51526277c08c8a9c81ff019400186b9055216142f481250d460cb477190928013019407780030d720aa407f8387028618e410182b900ea00e4091800902e9050e1c386b9057249dc36d856b05be01d4101803907e604dc09784030b96114c0a141618b0a0494351820104d1049608385e90c6103fe07780ff00ca0e1c00186b905520ae493b849303c21c1c092817502af1ae415c83c50db615bc946844109ba0a2c1f9920300e6055c0b0869f038105d635c83870c5218e410183f305ee20bc3178d8e824b363c35786b1169903fe0cb80f98d5e18ca077c06500061ae432586dd0b1a0e1c93b80bf817e12ea03cc999135a17a426d836c80cb000c35c806513821e3c32182811fee07a414f907307ea0f4c17384990cc617ac910852d0cf217742ef921908a21a7469481bf0545019600180f901fe198c03280ef182d0196331870b00f217ec07783030d5228145968b7f17e23054366832b04f6141c3c0879b072a0ac40d080648233157c1c040ff800603e435c858d0c961ab43b885e50bd210fc2258441041a03ec0ef830101fe2f2451881cb182e1c3c65240ff841a0c8434a830301fe1b2c6758b9b09e22e2a07fc20d0d2a0c0c41f86012112201c2e3913508362e2c0ba8b3481f7163435c84d301e20a4483b802d0a2503e635c801101eb163432586ad0ee202fe22985e4801f2c445e48a311966305c64a827b02ee0bfc6ff40078afa08bc2cd4003800603e439c800706320074323800e81672a0c54e8aad156a07bc546401d803a0e1c059400f870e003a033c57d0afe2a9a028c3df172d001e001800701ea019c5a18b5116d62da41fc805106de2cd2033c003000e03d405f80fb0c4a3c6c03340fb818a046205fc73d06de0052046c8bb05f22b72003c00701f6000c07c80bf011903d607c8125000502362e781250bde03fc07a86251e36023207ac089070e03d445f8bb903522e1207fc0ff172d04961c3866881ff1bdc5cc8b1515ba2e5207dc00702d6001c36040f9800e000c008812501f22d0c5a88b1f16c227bc59680fb06de0f8207dc0111686) (ReplayFast.packedGroup 6 0x5fc2fc40659622159c587405d97922f0c12a8bc680a3171c6338c6100a20c0c1278cd919be4a3487040518b8e4aac633404d89da0c0c2af810c80733f9c09a81ff070e331c19b83f307de056c02682bc80372aac09f8a80800f290451b84311471001600180052022001c00d861f0072017424c8493041a01446088bfb16fe2cb45ec8c0d17ce15ec28486b50656448a028c493041a01940ea809f00a230dc59a87ff0f16453a028c051028e2dac6578635044e1fc2028cb43189a01446304039800a006c0018007202204d40638139069a089c01c808917f62f6460688d117cd02260628e290aee08340328089014202ec61b8b350af61d848a740bb818a38a42bb80bb083615dc77540bb96861e6463040a1841a027e6c8814281132e2c5cd8baf11a22efa032c577041a2ac45268a63151a2a74556857b0d6a0cac2848ec080c705e45374039800600148088007223203bc044401b800a12640018005202200e402e8007003630445fd8b7f17b2303456c8c1508d2018a00dc06500361a9c5df8b690bea19ac584401b89261cb43ff883d107e21043c58805103a3dbc0b0858f0e32027c8b5801a813f2f0c8e18ac880cb2ac45318aad148a069455a80638d4e47ea01cc003000a40440694007800a000c09a861b000e41b411f869b066a04e416b83bf058a0c4c3338700800f000c00284472022034c02e8493000e30445fd8b7f165a2f645f38ad9182a15fc28484690d6a1aa42634007800a186c001901101a6121c223805d0072066c031828100ca124c3ff88410f163dbc0b086270b1e001c00d916b04f62dac8818b5880c7001430d80032022034c243844700ba00e409a819b0d360d341138f9f00c601963548c4d183a31940bf846919c9018e24987ff107e21043c5877f1ede189c2c78161000e074c00dcb0b229e2afa003c49310823c3c41e87df017500160018135000a006c35c806301421564003809d213211540dd81eb005e0cdc08f81730d4616342b484151c5203c4032809f181a2f9c8908c14813f08342bb83dc80cb027c53b400780c600142bb820d00ca1cb43ff88410f523dbc0758059003a2b640038c1480b32f245b8832b0e5d007618480ed00b2001c55f83ad0039016602c8b6e81db2b240038bc681d729345318a77148a45ac55a40a18006006c031800501d60c0406380a1182e2fec5ec8c0d180a2f9c60a84ed08d2106c24b88dd254102860508cad08021c22050c309041a15dc0cd80ed041a15dc42c87e310823c3c05080fb01762e2a07dc20d01424a1c39883ad0e95031e2c68619018d03c62bb8bc916e232546568cb318fe0cac353857d131503b618480ed0eb63b3a076c547211230ec2768ca2815f2adc5418aa5153a2a4c0578ab481d700140318577041a019439680ff000a018c2bb8003041a20fc40e806510823dbc2c787190c4e21643f18f0f0ffe1ea40cd830101760cac1d68f7f0e5d019600d86b90b1a192c35685e5087e110407d4063803623ac00d800500c6305c53b8c0517ce1aa40328bd909da15dc9558ad880c7006c0328062818f1ae432586ad0a4a3b442f24063800a15dc0318ab70396319c58886a924bd018e00280030aee04d4063830900c502ee5d7810b178d018e2bb819b01e205dc354801d0c8a2104844871d038a0b847b780ed098a163c27689a7134607e200dc0050aee000c03180bb003630445fd8b7f165a303419586b517ce1424899401b803608345e48b71156e32546588c67195a453c35a85090af60bc43c5401b841a04d42ac903f0aee01ec04e909908aa06ec0f5801b005e05cc0988227013e0c2407585a117864a245b540eb977e03ac5b4409f949a14bc531407b841a17bc1908601018e00b438e883f061215ec1eb81eb100e1bd46e180a11d9e42242cd91912386197417e8515038a03b4115808711aa027c262807b072502ee001813500c6156481f80050aee068c0cb8c1718222cb453b8ad917ce093c18182550d52305441f876d0ed202ea0cbc1a3026a0c840c880c7005a0c240cb86a919e62d0c2fd82d912c9065e184871d108220fc0f587890dea464432e80870c5218ac1c9827913320582031c0050aee065c0318c1117f62dfc5968bd9181a15ec35a832b0d4e2f9c284912280c7065c002857700c6068461e8c67195a106c0cf41a1861208340508ecf0e6205741d68b8b028e2f0a031c20d00c62ab20cfccb107ae32b2053c6450d5219f45a18a8d18aa31840538c1c832f0014001813501560c842bb8197182e30446028b2d14ee2f6456c824f09da0c0c12a9089182a0b3c66c4197800604d405580050aee0644063802d02ee03c435488410c8a1e24315816182c22f1a016cbc316d631840168b0a83232f245b88ab7039632c458892a51e3a0ef20bbc6150b0e15dc07886a90e3a210432281eb1e1e3dbc31489ad0c16118c13c8393183e021c28492b90a6d03c65cd8b4315d6171c1d68bf2818f29345318a8d148a00b61d686a9218100265e48b710a9e32c2002c003026a00440bb802d069a001435c858d0c961ab425d85e52162085c47591db01e2112c8a94005800a0022016c1350ab240fc19b845505e500160018177026a156481f800521321154016801b005e05b41f44005800600440bb8005026a156481f876d044e06fc625809b027a031a0bacbe51806)) (q (ReplayFast.packedGroup 6 0xc0028cc90ab6017e199911d211a023477c821700ab18f41cd40219616093c55f401ba54a0f6c4f381f31605003617b83d8800b000c19983210042197c911827909b6003400d805b000a089c1a3805480b728145ec8c11182e2cb43e18ad880ab08646738ce90d9a3acc3b58b0b1d362afa002c00300420ccc32f8279001a006c26d832100aa195c002828f0432010c35492851d9e0eac23f4043989a010c60e4055826e04bc7ea829500aa00ca00dca45151a277c54e8a8302fa1aa43648610801b0ccc32f84db04f204dc097812306423f5400882950066006c02a83470019015e0b38c52801b089c2e7832100ae1a9435f884710921dec0068bf917ae280c2168ad6801b1a9400640578b9e1a9435f8847109a21243b4805700b61f2202bc6a5045220f202acfd5025e04dc09e8eef02ca34a42f78615084616ca00dcfd500220a5401985cf04f2015c02f801b044e098420a805480370c848dd801b000e01bc6c7405f8b9e00442f78423015a089c456877b0fba017c74e80e70565017e51d90951471008619080030666332411391bd0936008403d823b00be18f477c8011022e064c942802f0912022400280998432017413c809587420eac047ccf31d9d00160088c11000a305a044c321034a29144ef8a8302fa368203dc0210006332424d91bd044e0c8419981bf00f60224046827900ba428499983a2811b0ccc1d38dbf073502261908a4513be2a0c0be808b1b4501ee11383210b9e363c3648cf502362bcc5728bf480e7338467a826f196d01c6768825908c101be1828cf480bf1854038405d80b228145ec8c11165a2b6404586e480b301645888b7119620bfc1278e3c80b30c246f28cf51c7a33cc75980f3157d0036954800d15a1015602a805794d608c453840558d7e040c423877b0fba3a7451d8efd1471011e5028c11061a2cb201cc5cf0d7e21443d8884d0ed2211c3ee92a507b20f6c8ff83090a3206743dd40358abe00d2016c02d18ce2c4475a8c94805b029c364868b0dde3212012d0a11e220e8a010c5ef000633242d38070803b1de43c08f0f106a14dc3308c8509da309a004c13b1d3a1e845718536800b3054596808d17b230542348bfa8007000c0049011000a00b409a90af007200740129099004208dc11e850f006500e609a90af1fce07fc2878c690675007600e8003000a04d48578183005a00242ab8039008e015c02a813502da3df4822830b071a04cc04d8441089a12cc2d88e7d0ca626ba02ac1bf18d2464402a84031d7e0254220832701b1015e35c845308b2116c02a816d208a04cc04d84b3016a098a02ac1bf0d7231a48c884031d7e025428f85e4808f00b447580088073000c0048005005a17f409a90af0a1e0cec04d807300a900b6004800506de00240028003026a00b40ff8387198e1734070402d800600740049011005a089c01c80110e521a9c3858763033100e60018005026a42bc0048557011e00e41be836b066e061c2948153077100e61218003001200143108135215e116c25c83b9067600cc0af812c805b0074008870b000604d400490110bfa017c0cc807b0321007e7738596803b002406f80048013000c01c8005026a42bc2ab800904220074012802d003e1ae40238057046e08f40e78033080610fc8434057808e000c01c80050aae0024108801d005a007c35c8135215e17f4350869f071a088c21f8441026202642d882c305ca0c9a023c003007200142ab800904220074016801f0d7204d40c18025029e42bc22c845308be011c11b823d039e00cc201841301d611ec0b881fd0ca63ca49354047800600e400285570012084400e802d003e1ae40128135215e060c2fe8c3f0d421a7c19a816d0e8637240de80990066104c23d80b501b2194c2c8401f8022007c0ea870b041a031405e812702b9009609a90af0aae0092016c0030072034c0044025805e061c3a18024803b000c01c8009026a02aa004c005000604d40c1809f00120074016878f1382190c14f83d305ce47742f58678805b004400f820d0e5a1c2c0cc81d510b221040ae87e30f12453c39b401f8e1603b4531401d80220834396870b02ae046436687b1003a0162004c003011e001409a90af0012049408384d88013000c0028557026a011c88e8321011e027c008826502d6002405d8c528013027c0088003000a155c88e816b00ba04d4857808f00de0dd4385845300ca02ec1dc8f7d003e069c194869b256a02d40b980890c521b8c1d583910f2a1e5c3c688110dea13f40b0800900ae00b2044c0110e16022440784fd014e002205dc01100ca1c2c3a185fb02e61aa402c884106063dbc40690890b1e13f42768704813f027c00180050aae423405d86b901e902ee19081350bde02ec06391bd0aa244ec05190450092314a051c16d02de06f42dc90850b2a028a063c5fd187e46fc0b78d288177123c06380ba81e3154489d8580813f000c04f800480df155c0c3806e81df193c32680d8811f0cd404740ed949a2a0c5568a93151a2ad4195841b0eed03ae11b823d0686075a069c003000a186489e40c781f2362a05dca5314b606a452840a198aa326c6518c710f22074204fc6152279001600180051fce04d40ff8cc700720cd463490991f52091202ec05d1591010e5a18c6718c2010c632408990321ffc354867d18ca) (ReplayFast.packedGroup 6 0x1ea43d5877b0ece09cc156802080df2a745588aad0d92168201ac6bf108e1dec3f4925d055a4992012c003000a002434982cd002b1874006c5ed01c500260018cc90996089c7cc800506663f5400481a30c4a17bc0068011250a00541d383a11b7e05cc08b83ab0796064c7558039005e007c36b86d51dba01bc01a8f8b004a00f4047406f802217bc31282a1044e123420a84a9094612bc05681cd058e210c8d68205089220940d58d851b5603946c94015802217bc31282a1044e0aec15b801500de00966088c17004a3052037c03d1b4605bc3e3884b1a8500f618484c2806b05bc2b94015a50a005455b4025965a30343158012801b000c00280090c4a068c2f78cc9047a3e641998fd5051a26fc11a8dbf017605cc1d583cb0af2164c01a8025007200f43128227082a01bc3b287a9012a0b1c00682f718223a6c59640958c4a025c25380ef0c19003600682c6807300e453b406f90061fa42cf8c9b18f23e546454043953a2a4c2af8aa4804b189401a83ab0bde089c0128415007b0ed40b78460806b102403740258b9e1afc42387dd1006167c0128035007a076428b8be0807b0c24379403598ee3bf462d4025950e463c54b40098006332426582271f3200141998fd50642002404685ef0aa209e410b84bd234601540298049052615cc0af816d01aa0f347158445236e11840b984e9004a031402c8034804b0c842e786bf109e1ff401280731b1d009606380ab007a46e2004c3210006332400283330c4208ec004801124ce4a140b98427006a00942d680390432025434b839d092100e654689df153a2a4c12d8aa4804b332411d833324ce05cc01a9285084e18f40c9802f008618840a283210b46116c01286a300720a641d083ab0dae086476786a919de3134622855f18a900e606180d70505009655a8ab7156218ac01c4009800a000c1908cc9044e3e641998fd50b0e029c96080091c5200940b9811708b602ec13c8293018246744d6835708c611cc204816d016a062c06280d900ea041404380cf1606279c56c8afb03e612d2067ce29006a086415587790efe3c3c3d685371f1e286c0f98c848183161c9608621028a0c8466486290c9a030401c40bb9b7e02ec0bd40c18c52089c13c84390966021c72d924d018215bc22980cf01a600d65f88bfb17ce00d460240d384320aac3c0877f106a1eb495e84d51f1d00e601c8a44804b000c0028f99014e00241908cc90996089c1998fd5074e0e8c13c829307560f341da8025135a11cc204856f06d201d40af816d020a021c0628091019f2c4458189e715b2034c57740c58642277c53b8a93154a05f40674025800a029c0018333074e0a4c7ea83a3079a0ed41d58279001233240a283210996089c314864d0872180c36a86d9129212cc0128087249a03145888b0313ce2b645778a4501a70c24067c1f3133503161908039012302446088c17165a2fc45fd8c05049e0c0c2af8e3a8123086495283f1055500e655b89df14ee033c55240098b0e332419980090d4600e47558545079a1b7a01ccfd50666161c3518505074e0e8c14983ab079a0ed401c89ad08e6024201cc2790b9e1afc42787fd108e1f741138439007102be13c85870d4614142e786bf109e1ff442387dd044e0d5c8ce8477007312cc04380af018a031c01c8ad315a227845678acd09a20ad2063ca3f147628d451e832313a90316423877b05650026199858701761a649608f9919923f540af816d02de116c0638173001202bc0a480c4818f1a6466483331faa0e8c09086d5018b46741ab40bb87421b5485840098b9e1afc4268769108e1fa43bd87410642089c13c8293015e26b4231847301b2041404380c70176031400487c920d22ba2063c0c701a20aac17f81d917f2097429c40d186060aba063c0ab007a0aba057c2790b9e1afc4268769108e1dec3a082270c5210e42598087015e02ec06280c70f7637a458040c7a3d203165698ad1063a2b3a05dca3f146a37a44ea40af815e1ecc15582ff17f22fbc18e8c02815f02ac1bc803da5620c1401e92d081572a6c548831d1545029e21380058156029c05d80c5009e089c001800501560ccc35c80bd0cbe136c08a80111faa04bc1b28403081a179431480ae818b000c19f80ba817b188c11f858502261d5a05dc003000a02ac7ea86f100060014055811500220ccc8368cc9044e4a140da88ef041a30346188cad144e0a9464d40afa50a06d447780af193502ce25890fa815f30c4656868901a102b67758caa81570014055803180060ccc32f84db0d723f54097813708061a8c7718031081a45cc32b40898d72000c199858501121a8c20287cf015a195a055c0050137000c66480030996022404682172346015404d84ba80ab0ccc02a926681371ae432584530201022600186b90666161411d86a3008601e632580788087499c31e8eaa800b0014053809b000a000c199865f051a00447149285051217fc7ea812f006609e409180ab0112010c0a083c10a3611bc20040ab8846087204dc0050136029e2ad8210813f187c33a87c70c52289c4f78a2d002628ba04dc0031992089c199800520da156c883805f80224a1402f848f235216840a04089956a02cc55b862b156101be99a860c80bf004494280af1dd60502002c003000a01bc2ad805f067d01ee10b833e80df))) (q (q (ReplayFast.packedGroup 6 0x8600880a11c5200840178b2511a214dc59a8029186d00be63c8c8b16d232a474f80299d361d9c3f5402198ca317462690fb129a14da005cd5b056e187c27c838b0c8e19da000c00500060ccc2fe8013046e03dc0c08fd50002156404e90490052002c6ad83b480170e8445b83cb23f100060028135000a000c19985fd0012004c00e8011046e03dc15084cb044e06040cd8fd51f3238a402f85b70d72002c1d383a102e6061485083cb001a00cc201843f1c6a179431486510db207f406c80db0126372488682f70042000432e4021987a32b46598c950482319a000c82b105a1f743b38277109600dc03680010dfe3d04094812b0212145c0f28e251b05002e0c08d5b097a002c040818503fa0564208400b8d7200cc201843f0bca19440fe856f01b206dc0058266803b08dc00180f706663f544df82c9046a061436a8033027a38d403540138012000c19980050bfa154400e8135002500760d6833303023f5480886130c7e043c1e584f90cee3e8c2b784832029004e0018005002640b40d640138642000c7cc8333000a00242fe81bf035a1544265819b0a26011401785ef00260e9c1d08173075605b400e80490b721b3c01080150e4a01cc10c808e8043154411385cf0d7e21343b486f500e21834307862901e215e42748eb90cb6329c5b3803f160e1b0c055401d80060ccc265802f1f3215440df8fd50b7a1b3c05140138bde0c84113819b04f2468c0248013002a1c940398219004a0082009c01d002500be2c6864b09761714901401d864217bc03985d8802703e4009400d956a2a0c5568a8d0e222a72004c003066600142fe823f0012186c00681ac801300147d48005026a000c19980050bfa08fc0d6801d00120e844cc85c3201a1b5471a401d8d7201e2004c003000a0ccc2fe823f0012005400e8bd9182e2b645f88bfb009a3012016c2ad07e24a9200ec003066600142fe823f0012005413c81ad0642132c11382191c520084156802d0efa1dfc31487670f5a00944d682771f1e1b2465f846310a6007464a402584323acc3548051168500865818aef15f602dc2af810d1621007e35485c719d900565418a8d156e2a7455280430d521b248954009800a066c00183330bfa089c11f82790b9e004c35f8847109a1dec3b480090bc61b243e4813b1d3a1e82004c0030b9e1afc42787fd109a1bd442387dd0ef600140cd83330bfa089c11f81ad0c2a161c13c8013064207640ba80090b5a10543698517124a24840e38bde80133e646ad8279047e06b4113819b02be05b40b7845b08a60024689808701a22b2c56988c3038d004e35f884f0ffa213437a88470ef6004c6c786c9147a3a7454d40139136299453a8a6d113e071a004c5870c2a0ccc0c08fd500fe04141ab81b901b1001600481230006001400980150666197c00f8011004209e47ea833f044e12f415b83651c521874368833309f6108433b84b30c5238d403386d50a3202543f08c150bee3032010c0050006004c00483330cbe005400f807b00a9007e0018fd50c7e0a548ce812f026e00ca00ac00500061a4c0098005059a004c00a80048027000c19980090cbe00147ea8013003e1ae40108289050a009425e812f06ca0fec71a84b30c6e0ed2012c003067e0022010c01f0062002200fc01300060ccc004865f09b617bc00f828d00224a1419f8227068e0adc02b8052803f004c2f780030666002432f84db0642007c008928500aa085c7778165041a34a455a8ab1148a2adc2428a76803f000c0b492a280270024001833300261ae405e80888027002409180251c52004c5fd876f17cd004e00281a3004a000c19980090cbe004c10b865705260d1c02782270642188426d82791faa04bc1f4837d084a467423b86d1003e0eac1e6860326661b641da840b0966021c92680c5043202440108e36804b000c004800503460ccc32f8013042e195c1498347009e18847ea812f07d20df4212919d08ee1b4400f83ab079a1b541da80ae803f46dc105814d1e661b7c259844f03b9004e3108fd5025e04dc1fb91ec8013001400480130c864882009c0090006001404d8115002233243498227066604540098c1511de3032009c115250a047401e820d250a1ae431b801f00261b7200fd2850ca215bc133801387563b3a004c0031992089c002848d06663f54004861d0da2009401a82a1064a00447148013074e0e846df817307560f2c0c98eab09fe00e4017801f0dae1b54339867705ee06c431680970966118c0308c11182a2cb45f38c0d110e093c17a4061802200e47149285041a0234030806f21f6221c40088090eca3c3c3a382770a6e209450d8de9190901860088a0f00c23152046cc9b144e31e40468c5c812f112c25184e68027000c6648035056e0aec1428279000a00241928011250a009430e82271f32014c04b8c11182a2cb460680130c52070a04bc61d0da20ccc7ea8095079a13fc33b83e700ea05b40824095864a0e8c0b980950c521b848268676812b019c03780b31936289c63c808d84b6322a037ca2f192631f412d8ca280cf31940598c5c80a72ad4033859b155900d600280030012009430e8cc90996089c1998fd5011a06fc2a88279042e12f48d1851300aa014c31f810f05260eac1e6839d09fe12cc33b84630c0e0bdc78686a30d5600d4037804707b2) (ReplayFast.packedGroup 6 0x21045078b9b1e1e1d42007c3830662055491d400780020cc41c1814b032a002c00881510d76003412f8ebd003a0024091812f026e3afc00d81c905d6004c00385051dc6188420683b30c5219442b786df0756124c1c2800f0c76283c5f381f318a9003e190863b002a1f1400780b915d50076005800d000200444cb81370bd23afa00dc331214a4002009c585000e16b2002c759070a363c357895e8007032c002856f00061b6a008c00107061aec198800d00163cb40ed81550695003600083830d760cc41bd81550011002e07e80008013265c00040078b4a101a002c0270056144a001c0b103f50006001802300060ccc7ea8001000a17f40c4855711ce0e9c77d825703ae073c5af860705ba0e62002c00100360dbc0018fd50036007c378801b003e08440058009000e000c000818d06663f5426f800506260c6c8d5836707ce14fc2a0800c800b006c00580031faa137c00f861f04223e640028007001208f40008237039e063419980130c5219241f384f90cf601d40088227003a08340b1845308b2028408284bd074e0e842a083ab082615e40128020803f000c0058f99024600140038009044e3f5400d823d000208dc0e78333003e04bc256401f802200740a088ef0781002e0018fd50036007c378800a801b13e42f0400b800a001c008820d001a0eac01080030796006c00f861f042200241a38227003a08f411b8001031a0ccc7ea815f0142037427c803300160e9c29f8541005219cc36d845308b20772014c22706663f5431486d5004a15e4075400b82de05b430f83470006132c0c68fd505760adc04f800b002500962ce88011012202c40687e30e6e0dcc4f792291659003600d801f0422000c0048001031a3f5483d800d050a0aec15b83e702da05bc27c8104803f00241a380031faa006c11e8001046e073c199801f095a063c0af8120803f00240028007044e004400e814111de30ec6578c7d07f2319200dc007002200140048227003e0eac10680210036009200fc003003e00042aa9019000e00140048011031a06fc0a784cb044e083483d827900520e7c19080110bde01642364029956a29140be86c71d6500860108c9a803f000c0028009000e00441998227003a083400f83a101420eac00d8021944e303427a8caa803723bc6da8c150f52006a00fc20d044e09e4010855d0142007c4778db5145e033460a401f944e2c246188cab0d8e02a200ecab515062ab45468a93192201da009c18d1faa1b4433b84f9079600368db853f0dc1002e332810507cd001e002800100060ccc00389bf0c32063c06f800d047a002a006c04b1991001e00080df000a000c000818d0666002411384cb037e126c0a7800d0c26001c00f83210bde1c94009848e800f002400184cb003e000c00484cb000a00343098321093617bc003816f0039004e10c8cf50131001e7cc92a300ae173c2f7832111b2001a006c003000206340028009037e126c2a884cb044e0ccc7ea80450016013c006908d021e0eac1e5846b00260bdc7868029005e00b418f83a6805b0eac13c839d008e0f6401687a91b6a2c22017c20d15062ab454689df14ee2a9420d81f319a248ba014c01305ee173c014925d21de17645fe8b270d1e0102014c6bf10a21ec400982f707b2018a009c63f09f219da006c0030012000400281bf0016012426583330052004c017827907420eac018858d001900c6190820d0bde1c9403982191d9d00be0008003000a00240df8029031a053c24d84cb044e007c19085ef00ba123a014c0050002000c00481bf00160124265801d003f1ae42c6864b017d0076190849b044e17bc2e78d8f21de32f403989d91482022c53e400b80060ccc7ea9293027a002a006c6b90a924442005c3a10c1e021436a8548800b000400183331faa002411f8243000a3be40c78357001615543108475084a00ea005c00306663f5400080090402090c11f80051df2063c1fb86a3002208ec26c84cb044e029400f86cf0b4e186c190800b00b600741d083ab0dae152c006846306420044113800b00b60d1c00d87a90f8e20645178a31117628b200fc00306663f540008009048608fc0028ef9031e079c00f4025956a2a344ef8a77154a1b1c38d40219dee1a1a00fc009047e001400882270002000c1998ef91faa063c1ab800b0642090c11d84d9014a132c02d821904020fdc1ba85ad003a0e841d5801b0da21ea42a0877b082603a422786c7003e1ffa00ec2270022002c032832104f2207c012850307d60bbc36387b90cb1003662981671f31002e55a86c706b5001600080df00060ccc7ea8001001208042c386a3001a090c11d86150016043c002839d025e3e640af91988017000c0048243047600047ea8615066608042c386a3047e0294006818d0642002c09784cf01de059c0b182e300f9004e5418ab713be29dc552817d0e0500361d086d51331002e7cc823b1faa057c06e835700fa0dd4240845303b900261bf8002800b18fc267400180060ccc7ea8005030217f400980010016001400980010c3e08440019011066617f4004801d046e03dc265822703023f541d383a102e606140d983cb00660b1c17b831b06ce0f9c00684030886480a006c0111c52003427c843d004238a423184e70aba00a459285330fd620143ef8068805330c464584691955)) (q (ReplayFast.packedGroup 3 0x2429d85110d4644144ad857905ee1d64876859b126500260018005000e084432192210ab5001e00180050002002c2f58643088e0e0c19880170a860d2a002c0030016002400083310d760e0c1e790e304e9000e008800102a2002c0018007132e08dc11e8123025e14443c380830056032488092db0d9e189408885050009001e00580110002003412f80070aa23afc00c8370800f002c0068ebd0002004412f80030662429412184d905d6141496d899702460012001c0010022002c003800f06621aec11b823d132e04bc0e4835f024608fc1c1814b0006087c2828012801f000400789968027124c10683850c76) (q (ReplayFast.packedGroup 1 0x49d47778f99067249cc1bb818f042a04dc28890ea8007000400183310706054435d80050f1e270422383ab000e265c1088123025e04dc1a48227046e) (ReplayFast.packedGroup 0 0x48ea80010d760e0c0018fd50792)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30224 : (runProg 6 (evenMask 217) (s30224,get4 s30224 0) p30224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h64 h76 h84 h90 h94 h100 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,Z4987,Z798,Z798⟩,⟨(R u65 Z1689 65),(R Z5634 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2757,(R Z7357 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4094 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R Z5145 u84 84),Z1047,Z1047⟩,⟨Z1914,(R Z5819 u112 112),Z1914,Z1914⟩,⟨(R u57 Z2937 57),(R Z7743 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4378,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1194,(R Z5295 u112 112),Z1194,Z1194⟩,⟨(R u100 Z2075 100),Z6713,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3353⟩,⟨⟨Z628,(R Z4610 u107 107),Z628,Z628⟩,⟨(R u90 Z1421 90),Z5534,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u57 Z2521 57),(R Z6907 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z5040 u112 112) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1739 100),(R Z5721 u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2815 126),(R (R Z7451 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,(R Z4146 u84 84),Z295,Z295⟩,⟨Z1076,(R (R Z5174 u84 84) u112 112),Z1076,Z1076⟩,⟨Z1953,(R Z5847 u112 112),Z1953,Z1953⟩,(R u121 Z2963 121)⟩,⟨⟨Z436,(R Z4429 u106 106),Z436,Z436⟩,⟨(R Z1230 u84 84),(R Z5433 u106 106),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2202,(R Z6783 u28 28),Z2202,Z2202⟩,Z3415⟩,⟨⟨Z657,(R Z4662 u112 112),Z657,Z657⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5555 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6986,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z5067 u84 84),Z909,Z909⟩,⟨(R u100 Z1797 100),(R (R Z5755 u106 106) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2855,(R Z7590 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z320 71),Z4202,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,Z5222,Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z6191,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R Z514 u12 12),(R Z4462 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5470 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2330,Z6836,Z2330,Z2330⟩,Z3452⟩,⟨⟨(R u7 Z707 7),Z4696,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1586 127),Z5577,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2637 u52 52),Z7121,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),(R Z5112 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1867 100),(R (R Z5781 u106 106) u124 124),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7688 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4330 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5266 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z6443 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z583 76),(R (R Z4561 u106 106) u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1369,(R (R Z5492 u112 112) u124 124),Z1369,Z1369⟩,⟨Z2406,Z6885,Z2406,Z2406⟩,Z3505⟩,⟨⟨(R u71 Z745 71),Z4924,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5611 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2663,Z7241,Z2663,Z2663⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z5010 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5639,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2766 u125 125),(R Z7401 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z263,Z4106,Z263,Z263⟩,⟨Z1054,(R (R Z5153 u84 84) u106 106),Z1054,Z1054⟩,⟨Z1922,Z5824,Z1922,Z1922⟩,⟨(R u57 Z2941 57),(R Z7754 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4394 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1200,(R Z5301 u124 124),Z1200,Z1200⟩,⟨(R u57 Z2089 57),(R Z6746 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨Z635,(R Z4622 u112 112),Z635,Z635⟩,⟨Z1447,Z5539,Z1447,Z1447⟩,⟨(R u121 Z2541 121),Z6920,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z865,Z5047,Z865,Z865⟩,⟨(R u100 Z1751 100),(R Z5734 u112 112),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2825,(R Z7512 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R Z4166 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5179 u84 84),Z1088,Z1088⟩,⟨Z1961,(R Z5855 u124 124),Z1961,Z1961⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4438,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1235,Z5438,Z1235,Z1235⟩,⟨(R Z2210 u44 44),(R Z6804 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3424⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4668 u112 112) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5561,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2602,(R (R Z6999 u28 28) u52 52),Z2602,Z2602⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z919,(R Z5097 u84 84),Z919,Z919⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5762 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2860 127),(R (R Z7595 u28 28) u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4226 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),(R Z5233 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z6271,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 Z520 76),(R Z4525 u112 112),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5475 u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2339,(R Z6842 u28 28),Z2339,Z2339⟩,Z3458⟩,⟨⟨(R u7 Z716 7),(R Z4703 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1592 127),(R Z5584 u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2644,Z7158,Z2644,Z2644⟩,Z3670⟩⟩,⟨⟨⟨Z141,(R Z3903 u84 84),Z141,Z141⟩,⟨Z969,(R (R Z5118 u84 84) u107 107),Z969,Z969⟩,⟨Z1879,(R (R Z5789 u107 107) u112 112),Z1879,Z1879⟩,⟨Z2914,(R (R Z7695 u28 28) u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z341 7),Z4346,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5274 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R Z6495 u28 28),Z2030,Z2030⟩,Z3319⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4570 u106 106),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1378,(R Z5497 u124 124),Z1378,Z1378⟩,⟨(R Z2427 u63 63),Z6889,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3512⟩,⟨⟨(R u71 Z751 71),Z4960,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R Z5617 u107 107),Z1649,Z1649⟩,⟨(R u100 Z2695 100),(R Z7251 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z5023 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),(R Z5645 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2771 u125 125),Z7418,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z270,(R Z4122 u84 84),Z270,Z270⟩,⟨Z1062,(R (R Z5162 u84 84) u107 107),Z1062,Z1062⟩,⟨Z1928,Z5832,Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R (R Z7768 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4405,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R Z5310 u124 124),Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z6754 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨Z646,Z4631,Z646,Z646⟩,⟨(R Z1470 u30 30),(R (R Z5544 u106 106) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2548 121),Z6937,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,(R Z5054 u124 124),Z880,Z880⟩,⟨Z1765,(R Z5741 u124 124),Z1765,Z1765⟩,⟨Z2831,(R Z7528 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z309 7),(R Z4174 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5185 u84 84) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1971,(R Z5866 u124 124),Z1971,Z1971⟩,(R u57 Z3022 57)⟩,⟨⟨(R u90 Z472 90),Z4447,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5459,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2316 u46 46),Z6815,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3430⟩,⟨⟨Z685,Z4680,Z685,Z685⟩,⟨Z1558,(R Z5566 u112 112),Z1558,Z1558⟩,⟨(R Z2610 u122 122),Z7055,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R Z5104 u84 84),Z932,Z932⟩,⟨(R u100 Z1851 100),(R (R Z5770 u106 106) u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2868 127),(R Z7621 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4238,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5239,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6319,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z573 76),Z4535,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1341,(R (R Z5479 u107 107) u124 124),Z1341,Z1341⟩,⟨(R Z2346 u125 125),(R Z6847 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3471⟩,⟨⟨(R u7 Z723 7),(R Z4722 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1598 127),(R Z5601 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2648,Z7191,Z2648,Z2648⟩,Z3679⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z3947 u112 112),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z982,(R Z5122 u84 84),Z982,Z982⟩,⟨Z1898,(R (R (R Z5800 u107 107) u112 112) u124 124),Z1898,Z1898⟩,⟨Z2923,(R Z7716 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z361 71),Z4352,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5285 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u36 36),Z6523,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3328⟩,⟨⟨(R u76 Z593 76),(R Z4578 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1385,(R Z5506 u124 124),Z1385,Z1385⟩,⟨Z2463,Z6893,Z2463,Z2463⟩,Z3521⟩,⟨⟨Z773,Z4966,Z773,Z773⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5623 u107 107) u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2719,Z7275,Z2719,Z2719⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z5032,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,(R (R Z5710 u106 106) u112 112),Z1718,Z1718⟩,⟨(R u126 Z2807 126),Z7441,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z290,(R Z4136 u84 84),Z290,Z290⟩,⟨Z1072,(R Z5168 u84 84),Z1072,Z1072⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5839 u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z7852 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4412,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,Z5425,Z1223,Z1223⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6769 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3388⟩,⟨⟨Z651,(R Z4650 u112 112),Z651,Z651⟩,⟨Z1484,(R Z5548 u106 106),Z1484,Z1484⟩,⟨Z2560,(R Z6961 u28 28),Z2560,Z2560⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R (R Z5063 u84 84) u106 106),Z897,Z897⟩,⟨(R Z1790 u36 36),Z5747,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2850 u63 63),Z7581,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4182 u84 84) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1106,(R Z5212 u106 106),Z1106,Z1106⟩,⟨Z1975,Z6029,Z1975,Z1975⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u90 Z483 90),Z4453,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u121 Z1274 121),(R Z5465 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2321,(R Z6827 u52 52),Z2321,Z2321⟩,Z3446⟩,⟨⟨(R Z701 u94 94),(R Z4687 u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1578 u63 63),Z5572,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2625,Z7070,Z2625,Z2625⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R (R Z5108 u84 84) u112 112),Z942,Z942⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5775 u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2888,(R Z7647 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z333 71),(R Z4248 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z5245 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6405,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z578 76),(R Z4546 u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1363 u28 28),(R Z5486 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2394 126),(R Z6872 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3498⟩,⟨⟨(R u71 Z736 71),(R Z4915 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5606 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z7216,Z2658,Z2658⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4066,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5138 u84 84) u106 106),Z1023,Z1023⟩,⟨Z1905,(R (R Z5805 u107 107) u124 124),Z1905,Z1905⟩,⟨(R Z2929 u128 128),(R Z7732 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4360,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1187,Z5289,Z1187,Z1187⟩,⟨(R u100 Z2062 100),(R Z6549 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3339⟩,⟨⟨Z615,(R (R Z4594 u107 107) u112 112),Z615,Z615⟩,⟨Z1390,Z5515,Z1390,Z1390⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,Z3527⟩,⟨⟨(R Z780 u12 12),Z4973,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),Z5629,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2741 u54 54),Z7294,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),Z4988,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1692 65),(R Z5635 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,(R (R Z7360 u28 28) u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4098,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R (R Z5146 u84 84) u124 124),Z1049,Z1049⟩,⟨Z1919,(R Z5820 u112 112),Z1919,Z1919⟩,⟨(R u57 Z2938 57),(R (R Z7746 u28 28) u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4382 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1195,(R (R Z5296 u112 112) u124 124),Z1195,Z1195⟩,⟨(R Z2080 u112 112),(R Z6721 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3355⟩,⟨⟨Z629,(R (R Z4614 u107 107) u124 124),Z629,Z629⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5535 u112 112),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u57 Z2522 57),Z6910,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z5042,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1741 100),(R (R Z5723 u107 107) u124 124),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u126 Z2816 126),(R Z7491 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,(R (R Z4150 u84 84) u106 106),Z296,Z296⟩,⟨Z1077,(R (R Z5175 u84 84) u112 112),Z1077,Z1077⟩,⟨Z1955,(R (R Z5848 u112 112) u124 124),Z1955,Z1955⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z440,(R Z4430 u106 106),Z440,Z440⟩,⟨(R Z1231 u84 84),(R Z5434 u107 107),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2204,Z6788,Z2204,Z2204⟩,Z3417⟩,⟨⟨Z663,(R (R Z4665 u112 112) u124 124),Z663,Z663⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5557 u107 107) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2590,(R Z6990 u52 52),Z2590,Z2590⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z910 90),(R Z5069 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1803,(R (R Z5757 u106 106) u107 107),Z1803,Z1803⟩,⟨(R u127 Z2856 127),(R Z7591 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),Z5227,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),(R Z6195 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R Z515 u12 12),(R Z4514 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u90 Z1316 90),(R (R Z5471 u106 106) u124 124),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2332,(R Z6837 u52 52),Z2332,Z2332⟩,Z3454⟩,⟨⟨(R u7 Z710 7),Z4699,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1588 127),(R Z5579 u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2640,(R Z7126 u52 52),Z2640,Z2640⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5113 u84 84) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z5783 u106 106),Z1871,Z1871⟩,⟨Z2905,(R Z7690 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u7 Z338 7),(R Z4334 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R (R Z5268 u106 106) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z6455 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z4562 u106 106) u112 112),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨Z2408,Z6886,Z2408,Z2408⟩,Z3506⟩,⟨⟨(R u71 Z746 71),Z4933,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R Z5613 u106 106),Z1637,Z1637⟩,⟨Z2664,Z7243,Z2664,Z2664⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5015 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5640,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2767 u125 125),Z7412,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z267,Z4110,Z267,Z267⟩,⟨Z1056,(R (R Z5154 u84 84) u106 106),Z1056,Z1056⟩,⟨Z1923,(R Z5826 u124 124),Z1923,Z1923⟩,⟨(R u57 Z2942 57),(R (R Z7757 u28 28) u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4398,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1203,(R Z5305 u124 124),Z1203,Z1203⟩,⟨(R u57 Z2095 57),Z6749,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375⟩,⟨⟨Z637,(R Z4623 u112 112),Z637,Z637⟩,⟨Z1458,(R Z5540 u124 124),Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z6923,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z868,Z5048,Z868,Z868⟩,⟨(R u100 Z1754 100),(R Z5735 u112 112),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2826,(R Z7520 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),(R Z4168 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1097 u30 30),(R Z5180 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,(R Z5858 u124 124),Z1965,Z1965⟩,Z3018⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4442 u112 112),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u57 Z1248 57),Z5439,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u44 44),Z6807,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3425⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4674,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,Z5562,Z1553,Z1553⟩,⟨Z2605,(R Z7029 u52 52),Z2605,Z2605⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,(R Z5098 u84 84),Z922,Z922⟩,⟨(R u100 Z1847 100),(R Z5764 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2862 127),(R Z7596 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4234,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),Z5236,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z6299,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 Z525 76),(R Z4526 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5476 u107 107),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2342 u125 125),(R Z6843 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3467⟩,⟨⟨(R u7 Z719 7),(R Z4704 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1594 127),(R Z5598 u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2645,Z7173,Z2645,Z2645⟩,Z3672⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3915,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z971,(R Z5119 u84 84),Z971,Z971⟩,⟨Z1894,(R Z5790 u107 107),Z1894,Z1894⟩,⟨Z2916,(R Z7696 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u7 Z342 7),Z4348,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z5275 u106 106) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,Z6503,Z2038,Z2038⟩,Z3321⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4571 u106 106),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1379,(R Z5501 u124 124),Z1379,Z1379⟩,⟨(R u127 Z2441 127),Z6890,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3515⟩,⟨⟨Z758,Z4962,Z758,Z758⟩,⟨(R Z1653 u94 94),(R Z5619 u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u100 Z2698 100),(R Z7252 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z830 1),(R Z5025 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1706,Z5647,Z1706,Z1706⟩,⟨(R u126 Z2800 126),Z7420,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z287,(R Z4130 u84 84),Z287,Z287⟩,⟨Z1064,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1064,Z1064⟩,⟨Z1931,(R Z5833 u124 124),Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z7821 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4406,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,Z5420,Z1212,Z1212⟩,⟨(R (R Z2131 u106 106) u107 107),Z6757,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3384⟩,⟨⟨Z647,Z4634,Z647,Z647⟩,⟨(R Z1471 u30 30),(R Z5545 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2550 121),(R Z6944 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u26 26),(R Z5059 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1782,Z5743,Z1782,Z1782⟩,⟨Z2832,(R (R Z7529 u28 28) u52 52),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z312 7),(R Z4176 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5187 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1972,(R Z5869 u124 124),Z1972,Z1972⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z477 76),Z4448,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5460,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2318 u46 46),(R Z6816 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3441⟩,⟨⟨Z687,Z4682,Z687,Z687⟩,⟨Z1559,(R Z5567 u112 112),Z1559,Z1559⟩,⟨(R Z2611 u122 122),Z7056,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,(R (R Z5105 u84 84) u106 106),Z935,Z935⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5771 u106 106) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2869 127),(R Z7632 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4242,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z5240 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6331,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z575 76),Z4538,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1353,Z5482,Z1353,Z1353⟩,⟨(R Z2347 u125 125),(R Z6854 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩,⟨⟨(R u7 Z725 7),(R Z4724 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,Z5602,Z1600,Z1600⟩,⟨Z2649,(R Z7192 u28 28),Z2649,Z2649⟩,Z3689⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z3967 u124 124),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5123 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1900,(R Z5802 u107 107),Z1900,Z1900⟩,⟨(R Z2925 u128 128),Z7717,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4353,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5286,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u36 36),(R Z6525 u52 52),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3333⟩,⟨⟨Z599,(R (R Z4581 u106 106) u124 124),Z599,Z599⟩,⟨Z1387,Z5510,Z1387,Z1387⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6894,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3522⟩,⟨⟨Z774,Z4968,Z774,Z774⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5625 u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2735,Z7280,Z2735,Z2735⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z5034 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5713 u106 106),Z1729,Z1729⟩,⟨(R u126 Z2809 126),(R Z7442 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z291,(R Z4137 u84 84),Z291,Z291⟩,⟨Z1073,(R Z5169 u84 84),Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5841 u112 112) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z428 65),(R Z4414 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,Z5426,Z1224,Z1224⟩,⟨(R Z2161 u46 46),Z6779,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3390⟩,⟨⟨Z652,(R Z4654 u112 112),Z652,Z652⟩,⟨Z1485,(R (R Z5549 u106 106) u124 124),Z1485,Z1485⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6969 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z899 90),(R (R Z5064 u84 84) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1791,(R Z5748 u124 124),Z1791,Z1791⟩,⟨(R Z2851 u63 63),Z7585,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4184 u84 84) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z5214,Z1108,Z1108⟩,⟨Z1976,Z6031,Z1976,Z1976⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z506,Z4454,Z506,Z506⟩,⟨(R u121 Z1276 121),(R Z5467 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2322,(R Z6829 u28 28),Z2322,Z2322⟩,Z3447⟩,⟨⟨(R Z703 u94 94),(R Z4688 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1579 u63 63),Z5573,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2632,Z7073,Z2632,Z2632⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z5109 u84 84),Z943,Z943⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5776 u106 106),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7650 u28 28) u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4314,Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5259 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6407,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4548 u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1364 u28 28),(R Z5488 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6881 u52 52),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3500⟩,⟨⟨(R u71 Z739 71),(R Z4917 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5608 u106 106) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2660,(R Z7217 u28 28),Z2660,Z2660⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4078,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z5141 u84 84) u112 112),Z1032,Z1032⟩,⟨Z1908,(R (R Z5809 u107 107) u124 124),Z1908,Z1908⟩,⟨(R Z2930 u128 128),(R Z7734 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4362 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1189,(R Z5290 u124 124),Z1189,Z1189⟩,⟨(R u100 Z2068 100),(R Z6551 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3341⟩,⟨⟨Z620,(R Z4598 u107 107),Z620,Z620⟩,⟨Z1391,Z5516,Z1391,Z1391⟩,⟨(R u57 Z2509 57),(R Z6899 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3528⟩,⟨⟨(R u76 Z785 76),Z4975,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1668 1),(R Z5630 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2743 u54 54),Z7295,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z808 u112 112),(R Z4989 u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1694 65),(R (R Z5636 u112 112) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,Z7398,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4102,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R (R (R Z5150 u84 84) u106 106) u112 112),Z1051,Z1051⟩,⟨Z1920,(R (R Z5821 u112 112) u124 124),Z1920,Z1920⟩,⟨(R u57 Z2939 57),(R Z7749 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z386,(R Z4386 u107 107),Z386,Z386⟩,⟨Z1197,Z5299,Z1197,Z1197⟩,⟨Z2083,(R Z6729 u52 52),Z2083,Z2083⟩,Z3357⟩,⟨⟨Z631,(R (R Z4616 u107 107) u124 124),Z631,Z631⟩,⟨(R u76 Z1426 76),Z5537,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2535 121),(R Z6915 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z5043,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z5728,Z1744,Z1744⟩,⟨(R u126 Z2818 126),Z7494,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,(R (R Z4154 u84 84) u107 107),Z298,Z298⟩,⟨Z1079,(R (R (R Z5176 u84 84) u112 112) u124 124),Z1079,Z1079⟩,⟨Z1956,(R (R Z5850 u112 112) u124 124),Z1956,Z1956⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z447,(R Z4431 u106 106),Z447,Z447⟩,⟨(R Z1233 u84 84),Z5435,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2206,(R Z6791 u52 52),Z2206,Z2206⟩,Z3420⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4666 u112 112) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5559 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2596,(R Z6996 u28 28),Z2596,Z2596⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R (R Z5071 u84 84) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1817 u107 107),(R (R (R Z5759 u106 106) u107 107) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2857,(R Z7592 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z322 71),(R Z4214 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),Z5231,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),(R Z6255 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R Z518 u12 12),(R Z4518 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 Z1322 90),(R Z5473 u107 107),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2334,(R Z6840 u28 28),Z2334,Z2334⟩,Z3455⟩,⟨⟨(R u7 Z713 7),Z4700,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1589 127),Z5581,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2642,(R Z7132 u28 28),Z2642,Z2642⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),(R Z5116 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1874,(R (R Z5784 u106 106) u124 124),Z1874,Z1874⟩,⟨Z2910,(R Z7691 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z339 7),Z4338,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R Z5270 u106 106) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6469,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3317⟩,⟨⟨(R u76 Z586 76),(R (R Z4563 u106 106) u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1375,Z5495,Z1375,Z1375⟩,⟨(R Z2425 u63 63),Z6887,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3509⟩,⟨⟨(R u71 Z748 71),Z4934,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,(R Z5614 u106 106),Z1638,Z1638⟩,⟨Z2665,(R Z7246 u52 52),Z2665,Z2665⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5017 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5641 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2769 u125 125),(R Z7413 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z268,(R Z4114 u124 124),Z268,Z268⟩,⟨Z1058,(R (R (R Z5155 u84 84) u106 106) u124 124),Z1058,Z1058⟩,⟨Z1924,Z5829,Z1924,Z1924⟩,⟨(R u57 Z2943 57),(R (R Z7761 u28 28) u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4402,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,Z5307,Z1205,Z1205⟩,⟨(R u57 Z2099 57),Z6751,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3376⟩,⟨⟨Z641,Z4626,Z641,Z641⟩,⟨Z1461,(R (R Z5542 u106 106) u107 107),Z1461,Z1461⟩,⟨(R u121 Z2544 121),Z6933,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,(R Z5049 u124 124),Z871,Z871⟩,⟨Z1757,(R (R Z5736 u112 112) u124 124),Z1757,Z1757⟩,⟨Z2828,(R Z7523 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z306 7),(R Z4171 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5181 u84 84) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1966,(R Z5860 u124 124),Z1966,Z1966⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z467 76),Z4445,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1250 57),(R Z5441 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,Z3427⟩,⟨⟨Z679,Z4675,Z679,Z679⟩,⟨Z1554,Z5563,Z1554,Z1554⟩,⟨(R Z2607 u122 122),Z7037,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R (R Z5100 u84 84) u124 124),Z924,Z924⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5766 u106 106) u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2865 127),(R Z7603 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4235,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5237 u106 106),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6307,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z531,(R Z4527 u112 112),Z531,Z531⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5477 u107 107),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2344 u125 125),(R Z6845 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3469⟩,⟨⟨(R u7 Z720 7),(R Z4714 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1595 127),(R Z5599 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2646,(R Z7178 u28 28),Z2646,Z2646⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3923,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z973,(R (R Z5120 u84 84) u112 112),Z973,Z973⟩,⟨Z1895,(R (R Z5794 u107 107) u124 124),Z1895,Z1895⟩,⟨Z2917,Z7705,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z343 7),Z4350,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5281 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z6513,Z2044,Z2044⟩,Z3323⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4574 u106 106),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1381,Z5503,Z1381,Z1381⟩,⟨(R u127 Z2443 127),(R Z6891 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3517⟩,⟨⟨Z762,Z4963,Z762,Z762⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5621 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u100 Z2704 100),(R (R Z7255 u28 28) u52 52),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z5027 u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5648 u124 124),Z1712,Z1712⟩,⟨(R u126 Z2803 126),(R Z7421 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z288,(R Z4131 u84 84),Z288,Z288⟩,⟨Z1067,(R (R Z5165 u84 84) u112 112),Z1067,Z1067⟩,⟨Z1937,(R Z5835 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2948 57),(R Z7832 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4408,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,(R Z5421 u106 106),Z1217,Z1217⟩,⟨Z2145,(R Z6762 u52 52),Z2145,Z2145⟩,Z3385⟩,⟨⟨Z649,(R Z4642 u124 124),Z649,Z649⟩,⟨(R Z1472 u30 30),(R Z5546 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2551 121),Z6959,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨Z887,(R Z5060 u84 84),Z887,Z887⟩,⟨(R Z1787 u36 36),Z5744,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2838,(R Z7568 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),(R Z4178 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5188 u84 84) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1973,Z5987,Z1973,Z1973⟩,(R u57 Z3033 57)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4450,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5462 u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2319 u46 46),Z6818,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3443⟩,⟨⟨Z689,(R Z4685 u124 124),Z689,Z689⟩,⟨Z1564,(R Z5568 u112 112),Z1564,Z1564⟩,⟨(R Z2612 u122 122),Z7059,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3632⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z938,(R (R Z5106 u84 84) u107 107),Z938,Z938⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2874,(R Z7633 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z331 71),(R Z4245 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5243,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z6343 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4540,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1358,Z5484,Z1358,Z1358⟩,⟨(R u126 Z2382 126),(R Z6867 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3489⟩,⟨⟨Z728,(R Z4904 u84 84),Z728,Z728⟩,⟨Z1606,Z5604,Z1606,Z1606⟩,⟨Z2652,Z7199,Z2652,Z2652⟩,Z3691⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4050 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5124 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1902,(R Z5803 u107 107),Z1902,Z1902⟩,⟨(R Z2926 u128 128),(R Z7721 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4355,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5287,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2057 100),(R Z6527 u52 52),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3335⟩,⟨⟨Z605,(R (R Z4582 u106 106) u124 124),Z605,Z605⟩,⟨Z1388,(R Z5511 u106 106),Z1388,Z1388⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6895,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3524⟩,⟨⟨Z778,(R Z4969 u106 106),Z778,Z778⟩,⟨Z1659,Z5626,Z1659,Z1659⟩,⟨Z2738,Z7286,Z2738,Z2738⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z5036 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1730,(R (R Z5715 u106 106) u124 124),Z1730,Z1730⟩,⟨(R u126 Z2812 126),(R Z7446 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z293,(R Z4138 u84 84),Z293,Z293⟩,⟨Z1074,(R (R Z5170 u84 84) u124 124),Z1074,Z1074⟩,⟨Z1951,(R Z5843 u112 112),Z1951,Z1951⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z430 65),(R Z4416 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,Z5427,Z1228,Z1228⟩,⟨(R (R Z2162 u44 44) u46 46),Z6780,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3412⟩,⟨⟨Z653,(R Z4655 u112 112),Z653,Z653⟩,⟨Z1487,(R (R Z5552 u107 107) u112 112),Z1487,Z1487⟩,⟨(R (R Z2582 u52 52) u54 54),Z6974,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3839,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z907 90),(R Z5065 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u100 Z1792 100),(R Z5750 u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2852,(R Z7586 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z318 71),Z4198,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,Z5218,Z1114,Z1114⟩,⟨Z1977,(R Z6095 u52 52),Z1977,Z1977⟩,(R u121 Z3059 121)⟩,⟨⟨Z509,Z4455,Z509,Z509⟩,⟨(R u121 Z1277 121),(R Z5468 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,Z6832,Z2323,Z2323⟩,Z3449⟩,⟨⟨(R Z704 u94 94),Z4694,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1580,Z5574,Z1580,Z1580⟩,⟨(R Z2634 u52 52),Z7096,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,(R Z5110 u84 84),Z956,Z956⟩,⟨(R u100 Z1863 100),(R (R Z5777 u106 106) u124 124),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7671 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4316,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5261 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z6411 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z4554 u106 106) u107 107),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1365 u28 28),(R Z5490 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R Z6883 u52 52),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u71 Z740 71),(R Z4918 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5609 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2661,(R Z7238 u28 28),Z2661,Z2661⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4082 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5142 u84 84),Z1044,Z1044⟩,⟨Z1909,(R (R Z5812 u107 107) u124 124),Z1909,Z1909⟩,⟨(R u57 Z2935 57),(R Z7735 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4364 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,(R Z5293 u112 112),Z1191,Z1191⟩,⟨(R u100 Z2069 100),(R (R Z6563 u28 28) u52 52),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3351⟩,⟨⟨Z621,(R Z4602 u107 107),Z621,Z621⟩,⟨Z1392,Z5517,Z1392,Z1392⟩,⟨(R u57 Z2512 57),Z6900,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3530⟩,⟨⟨(R u76 Z795 76),(R Z4977 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1669 1),(R Z5632 u112 112),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2744 u54 54),Z7298,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5008,Z811,Z811⟩,⟨(R u65 Z1695 65),Z5638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2764,Z7400,Z2764,Z2764⟩⟩,⟨⟨Z247,Z4103,Z247,Z247⟩,⟨Z1053,(R (R Z5151 u84 84) u106 106),Z1053,Z1053⟩,⟨Z1921,Z5823,Z1921,Z1921⟩,⟨(R u57 Z2940 57),(R (R Z7752 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4390,Z387,Z387⟩,⟨Z1199,Z5300,Z1199,Z1199⟩,⟨(R u57 Z2086 57),(R Z6738 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3359⟩,⟨⟨Z632,(R Z4621 u112 112),Z632,Z632⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5538,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u121 Z2538 121),Z6919,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5045 u124 124),Z864,Z864⟩,⟨(R u100 Z1750 100),(R Z5730 u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2821,(R Z7499 u52 52),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4162 u84 84) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,(R Z5178 u84 84),Z1082,Z1082⟩,⟨Z1957,Z5854,Z1957,Z1957⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z458,(R Z4434 u107 107),Z458,Z458⟩,⟨(R Z1234 u84 84),Z5437,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2207,(R Z6796 u28 28),Z2207,Z2207⟩,Z3422⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4667 u112 112) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5560,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2599,(R Z6998 u28 28),Z2599,Z2599⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R Z5093 u84 84) u107 107),Z917,Z917⟩,⟨(R u100 Z1845 100),(R (R Z5761 u106 106) u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2859 127),(R Z7594 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4218 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),Z5232,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z6269,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z519,Z4522,Z519,Z519⟩,⟨(R u90 Z1328 90),(R (R Z5474 u107 107) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2336,(R Z6841 u28 28),Z2336,Z2336⟩,Z3456⟩,⟨⟨(R u7 Z714 7),(R Z4702 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1591,(R Z5582 u124 124),Z1591,Z1591⟩,⟨Z2643,(R Z7143 u52 52),Z2643,Z2643⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5117 u84 84) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1877,(R (R Z5786 u106 106) u124 124),Z1877,Z1877⟩,⟨Z2911,(R Z7692 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z340 7),(R Z4342 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5273 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2024,(R Z6493 u28 28),Z2024,Z2024⟩,Z3318⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4566 u106 106),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1376,Z5496,Z1376,Z1376⟩,⟨(R Z2426 u63 63),Z6888,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3510⟩,⟨⟨(R u71 Z749 71),(R Z4935 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,(R (R Z5615 u106 106) u124 124),Z1640,Z1640⟩,⟨Z2693,(R Z7248 u28 28),Z2693,Z2693⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R (R Z5019 u106 106) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5643,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2770 u125 125),Z7416,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z269,(R Z4116 u124 124),Z269,Z269⟩,⟨Z1060,(R (R Z5159 u84 84) u107 107),Z1060,Z1060⟩,⟨Z1925,(R Z5830 u124 124),Z1925,Z1925⟩,⟨(R u57 Z2944 57),(R Z7762 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4403,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1207,(R Z5308 u124 124),Z1207,Z1207⟩,⟨(R u121 Z2126 121),Z6753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨Z644,Z4627,Z644,Z644⟩,⟨(R Z1469 u30 30),(R Z5543 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2547 121),Z6934,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,(R Z5052 u124 124),Z877,Z877⟩,⟨(R Z1763 u106 106),Z5739,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2829,(R Z7526 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z308 7),(R Z4172 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1099 u54 54),(R Z5184 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1968,(R Z5864 u124 124),Z1968,Z1968⟩,(R u57 Z3021 57)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4446,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u57 Z1251 57),(R Z5455 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2310,Z6811,Z2310,Z2310⟩,Z3428⟩,⟨⟨Z680,Z4676,Z680,Z680⟩,⟨Z1556,(R Z5564 u124 124),Z1556,Z1556⟩,⟨(R Z2608 u122 122),Z7042,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R Z5102 u84 84),Z926,Z926⟩,⟨(R u100 Z1850 100),(R (R Z5768 u106 106) u112 112),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2866 127),Z7620,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4237,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5238 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z6311 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z545 u107 107),Z4530,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5478 u107 107),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2345 u125 125),(R (R Z6846 u28 28) u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3470⟩,⟨⟨(R u7 Z722 7),(R Z4716 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1597 127),Z5600,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2647,Z7189,Z2647,Z2647⟩,Z3677⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3939 u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z976,(R Z5121 u84 84),Z976,Z976⟩,⟨Z1897,(R (R Z5798 u107 107) u112 112),Z1897,Z1897⟩,⟨Z2920,Z7713,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z344 7),Z4351,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R (R Z5283 u107 107) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u36 36),Z6521,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3326⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4576 u106 106),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1384,(R Z5504 u124 124),Z1384,Z1384⟩,⟨(R (R Z2449 u107 107) u112 112),Z6892,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3519⟩,⟨⟨Z768,(R Z4964 u124 124),Z768,Z768⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5622 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2714 u84 84) u124 124),Z7272,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z5030,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,(R Z5650 u124 124),Z1717,Z1717⟩,⟨(R u126 Z2806 126),Z7437,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z289,(R Z4134 u84 84),Z289,Z289⟩,⟨Z1070,(R Z5166 u84 84),Z1070,Z1070⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5838 u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z7840 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4410,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z5423,Z1222,Z1222⟩,⟨(R (R Z2157 u44 44) u46 46),Z6768,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3386⟩,⟨⟨Z650,(R Z4644 u124 124),Z650,Z650⟩,⟨Z1473,(R Z5547 u106 106),Z1473,Z1473⟩,⟨Z2556,Z6960,Z2556,Z2556⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z895 90),(R Z5062 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1788 u36 36),(R Z5745 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2848,(R Z7578 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z315 7),(R Z4180 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R (R Z5190 u84 84) u124 124),Z1103,Z1103⟩,⟨Z1974,(R Z6023 u52 52),Z1974,Z1974⟩,(R u57 Z3034 57)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4451,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5464 u106 106) u107 107),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2320 u46 46),(R Z6819 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3445⟩,⟨⟨(R Z699 u94 94),(R Z4686 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1574,(R (R Z5570 u112 112) u124 124),Z1574,Z1574⟩,⟨Z2613,Z7069,Z2613,Z2613⟩,Z3639⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z940,(R Z5107 u84 84),Z940,Z940⟩,⟨(R u100 Z1856 100),(R Z5774 u106 106),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2878,Z7635,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),(R Z4246 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5244,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6347,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z577 76),Z4542,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1362 u28 28),Z5485,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2384 126),Z6871,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3495⟩,⟨⟨(R u71 Z733 71),(R Z4907 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5605,Z1614,Z1614⟩,⟨Z2657,Z7201,Z2657,Z2657⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4062,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5125 u84 84) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1903,(R Z5804 u107 107),Z1903,Z1903⟩,⟨(R Z2928 u128 128),Z7724,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4356,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5288,Z1182,Z1182⟩,⟨Z2059,(R Z6543 u28 28),Z2059,Z2059⟩,Z3337⟩,⟨⟨Z609,(R (R Z4584 u106 106) u124 124),Z609,Z609⟩,⟨Z1389,Z5513,Z1389,Z1389⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6896,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3525⟩,⟨⟨(R Z779 u12 12),Z4971,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),Z5628,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2740 u54 54),(R Z7292 u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5038 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1735 u36 36),(R (R Z5718 u107 107) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2813 126),(R Z7448 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z294,(R Z4139 u84 84),Z294,Z294⟩,⟨Z1075,(R (R Z5172 u84 84) u112 112),Z1075,Z1075⟩,⟨Z1952,(R (R Z5845 u112 112) u124 124),Z1952,Z1952⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z431 65),Z4426,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R Z5429 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2200,Z6782,Z2200,Z2200⟩,Z3413⟩,⟨⟨Z654,(R Z4658 u112 112),Z654,Z654⟩,⟨Z1490,(R Z5553 u107 107),Z1490,Z1490⟩,⟨(R Z2585 u54 54),(R Z6982 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z908 90),(R (R Z5066 u84 84) u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u100 Z1794 100),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u127 Z2853 127),Z7587,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4200,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1115,(R Z5220 u124 124),Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z6127,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨Z512,Z4458,Z512,Z512⟩,⟨(R u121 Z1279 121),(R Z5469 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,Z6833,Z2325,Z2325⟩,Z3451⟩,⟨⟨Z705,Z4695,Z705,Z705⟩,⟨(R u127 Z1583 127),(R Z5575 u124 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2635 u52 52),(R Z7105 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z5111 u84 84),Z958,Z958⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5779 u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7685 u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4318,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5264,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6429,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z4556 u106 106) u107 107),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1366 u28 28),(R Z5491 u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,Z6884,Z2402,Z2402⟩,Z3503⟩,⟨⟨(R u71 Z742 71),(R (R Z4919 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5610 u106 106) u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2662,Z7240,Z2662,Z2662⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5144 u84 84),Z1046,Z1046⟩,⟨Z1911,(R (R Z5814 u107 107) u124 124),Z1911,Z1911⟩,⟨(R u57 Z2936 57),(R Z7736 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4370,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1193,(R Z5294 u112 112),Z1193,Z1193⟩,⟨Z2072,(R Z6567 u28 28),Z2072,Z2072⟩,Z3352⟩,⟨⟨Z625,(R Z4603 u107 107),Z625,Z625⟩,⟨Z1393,(R Z5519 u124 124),Z1393,Z1393⟩,⟨(R u57 Z2518 57),Z6901,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3531⟩,⟨⟨(R u76 Z796 76),Z4985,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1672 1),(R Z5633 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2748,Z7332,Z2748,Z2748⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30224 ok30224)
