import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s15705 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 8781587004781436207116) (lf 1204357) (lf 1204357)) (lf 132503030800529) (lf 15772442787) (lf 1144019866924613656)) (node (lf 10805715085) (lf 1441187619047604256) (lf 1071986469458690250) (lf 116559775957036)) (node (lf 2214846487) (lf 5436465223) (lf 1108019663920054450) (lf 117660629778496)) (node (lf 57727112241161) (lf 53332287348761) (lf 3391851) (lf 954875279242330188))) (node (node (node (lf 10000343173) (lf 8560262110191096102934) (lf 10000343173) (lf 10000343173)) (lf 134152566751396) (lf 9003074085041038983332) (lf 125352379449368)) (node (lf 29139004497941) (lf 1613893) (lf 62129856929895) (lf 8633941016587685855284)) (node (lf 123708011454623) (lf 132506252353743) (lf 139654554501334) (lf 1053947873974894656)) (node (lf 1044931881915957384) (lf 14094516378) (lf 3473785) (lf 8412724221582542372950))) (node (node (node (lf 79174032212100) (lf 8781695105466144456742) (lf 79174032212100) (lf 79174032212100)) (lf 991257) (lf 8781695141208057757862) (lf 10469965852)) (node (lf 117658348609670) (lf 127008023044291) (lf 9372026984762366017742) (lf 918833288083767348)) (node (lf 12013854883) (lf 1761491) (lf 1148553160883421374) (lf 128657088397396)) (node (lf 97318390292621) (lf 140202833862863) (lf 128651921129578) (lf 5534689829625983565832))) (node (node (lf 918828892453732493) (lf 4362592315) (lf 132506789404901) (lf 112161460944936)) (node (lf 12550643867) (lf 44535388921869) (lf 1085498367919587504) (lf 1080962874669400116)) (node (lf 125906229436549) (lf 122610110882003) (lf 3391803) (lf 131956697071716)) (node (lf 16040452267) (lf 123709958062288) (lf 12080021528) (lf 8560081958509419560968)))) (node (node (node (node (lf 1335431) (lf 5903633724897170210836) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 1603338648727339044) (lf 15033171992)) (node (lf 11879456905) (lf 106115624206496) (lf 16175177963) (lf 918828890037256236)) (node (lf 14966595743) (lf 16040730831) (lf 2023543) (lf 131954281152576)) (node (lf 7046832169) (lf 66526426865689) (lf 3408241) (lf 1144026463994839116))) (node (node (node (lf 11074117765) (lf 8560036935707285307424) (lf 11074117765) (lf 11074117765)) (lf 417815) (lf 131407277777095) (lf 102265050841116)) (node (lf 99516339626117) (lf 125908377182403) (lf 140203907735787) (lf 112162266251316)) (node (lf 123708011454609) (lf 132506252353681) (lf 1999084) (lf 117661435084876)) (node (lf 90068884478223274941366282) (lf 696397) (lf 3383707) (lf 1053967665184194660))) (node (node (node (lf 352267) (lf 8560262135479863541828) (lf 352267) (lf 352267)) (lf 8120705049) (lf 1908841) (lf 8633995046589074866204)) (node (lf 1677910025) (lf 1035945575395639430) (lf 9372026984762097385646) (lf 8634031088580233429044)) (node (lf 8338730055520019054755) (lf 1728659) (lf 3244301) (lf 123159664394326)) (node (lf 130303739076749) (lf 14967038111) (lf 864776894657298456) (lf 7969669054559328321544))) (node (node (lf 1433735) (lf 106115691405471) (lf 131957033582820) (lf 125355600674856)) (node (lf 18143888236565) (lf 114912724082829) (lf 811059) (lf 112162668904506)) (node (lf 8412526040113556504708) (lf 135804250415303) (lf 3350935) (lf 131956831289446)) (node (lf 1450033) (lf 1859683) (lf 1080962874132037656) (lf 8560199052099731406856)))) (node (node (node (node (lf 1597603) (lf 8559982887014198624278) (lf 1597603) (lf 1597603)) (lf 12550840499) (lf 130307766132933) (lf 16107044888)) (node (lf 7674638256168252833928) (lf 14161584323) (lf 16175177957) (lf 1008900882584829996)) (node (lf 12819095703) (lf 14966972615) (lf 991351) (lf 8265096213702441074752)) (node (lf 128104447402149) (lf 14564376788) (lf 3359091) (lf 8486529211176512684116))) (node (node (node (lf 13221798021) (lf 8560262117887677497380) (lf 13221798021) (lf 13221798021)) (lf 434217) (lf 131407143526567) (lf 112160655638556)) (node (lf 810733704834072708) (lf 125908377182341) (lf 132507192058063) (lf 126455917625396)) (node (lf 1008911880453079184) (lf 1080987069898670224) (lf 1720444884563509310) (lf 128656551526476)) (node (lf 1053937981860438178) (lf 69825498701911) (lf 3539327) (lf 1080992561483350122))) (node (node (node (lf 81000833945388945089052676) (lf 8781695123058330501190) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 105015911276715) (lf 66528037642343) (lf 954848890963263516)) (node (lf 5972893717) (lf 13758980291) (lf 1657386792661942320) (lf 963869284357554228)) (node (lf 99517413499043) (lf 117112149942421) (lf 3375405) (lf 139652339056726)) (node (lf 1062946280693858444) (lf 140202699579551) (lf 864783491727163416) (lf 6272640657369000624136))) (node (node (lf 1695919) (lf 140200551866543) (lf 61030076604459) (lf 11275272232)) (node (lf 88521223397525) (lf 130306155323589) (lf 2007251) (lf 125356808634426)) (node (lf 127005338443943) (lf 9076770979996205891734) (lf 3318163) (lf 15704457322)) (node (lf 132503030849705) (lf 15504023779) (lf 12482723864) (lf 8781695088973470040072)))) (node (node (node (node (lf 4630585349) (lf 7674728322658879438870) (lf 4630585349) (lf 4630585349)) (lf 12550824083) (lf 9003074085041039229124) (lf 1053958868151468056)) (node (lf 14161191059) (lf 15235342531) (lf 15906676909) (lf 105565196386356)) (node (lf 53328528777241) (lf 1712209) (lf 974935) (lf 8265105220901695832128)) (node (lf 128104447385737) (lf 14966939803) (lf 3375481) (lf 9371972926716181774420))) (node (node (node (lf 1368199) (lf 8560172046994641551398) (lf 1368199) (lf 1368199)) (lf 532505) (lf 131407143297191) (lf 125354795368476)) (node (lf 954862087519248516) (lf 1026937276495052932) (lf 140203773485287) (lf 139650057355316)) (node (lf 11476967587) (lf 14430150867) (lf 140204243271902) (lf 117661971955796)) (node (lf 1351106279510458404) (lf 15101321375) (lf 98965107179572) (lf 1103500667370799146))) (node (node (node (lf 112711552966797) (lf 8781695128555888640080) (lf 112711552966797) (lf 112711552966797)) (lf 104466155454618) (lf 62129454227497) (lf 98967321215016)) (node (lf 1269787) (lf 129206509461699) (lf 132507057856721) (lf 1026919679140855860)) (node (lf 99517145063557) (lf 1098995421161226388) (lf 3375413) (lf 131956428636256)) (node (lf 12819243183) (lf 123710025179345) (lf 11543085080) (lf 8560036922513145774088))) (node (node (lf 5435957261) (lf 1144019871287689374) (lf 131407546245323) (lf 7822284272944942678060)) (node (lf 87971467575436) (lf 936861435992506508) (lf 2023603) (lf 12483231802)) (node (lf 2751782949) (lf 53332287348821) (lf 3457381) (lf 17046683768)) (node (lf 106114751766673) (lf 15772475619) (lf 963875879145439256) (lf 7674521151578461880332))))) (node (node (node (node (node (lf 1335429) (lf 8560262104693537964044) (lf 1335429) (lf 1335429)) (lf 132504104607889) (lf 8634112179769926238370) (lf 13690830872)) (node (lf 11879456909) (lf 106115691323553) (lf 1071986469458690218) (lf 123156845821996)) (node (lf 10805829787) (lf 14027448523) (lf 2007269) (lf 125357211287616)) (node (lf 2751766537) (lf 66526426882073) (lf 3441003) (lf 1008918474770874444))) (node (node (node (lf 11074084997) (lf 8781623039076013375510) (lf 11074084997) (lf 11074084997)) (lf 134152566751380) (lf 131407277777123) (lf 128650914381848)) (node (lf 99516339626131) (lf 55531042086981) (lf 69826572574827) (lf 8855301945472603127860)) (node (lf 106113677893777) (lf 132506252353741) (lf 8121032793) (lf 9371999937318829768768)) (node (lf 1044931881915941000) (lf 794709) (lf 3539321) (lf 1008923972329013334))) (node (node (node (lf 756683911430455428) (lf 8560262121186212380714) (lf 756683911430455428) (lf 756683911430455428)) (lf 4362510361) (lf 9076843046387410583718) (lf 139648446742556)) (node (lf 1677910037) (lf 127008023109831) (lf 9372026984762366017710) (lf 9371864822732938641460)) (node (lf 15235080355) (lf 14430134467) (lf 3482023) (lf 131955623329876)) (node (lf 97318390243469) (lf 140202833862815) (lf 139647037456504) (lf 5903624711100845686792))) (node (node (lf 1302673) (lf 8523358271) (lf 128108608659625) (lf 116559507521576)) (node (lf 12550660251) (lf 42336231399437) (lf 1085498367919390896) (lf 9372026952319524274228)) (node (lf 6641602578041397330052) (lf 122610110881991) (lf 3440955) (lf 15301804132)) (node (lf 12819226791) (lf 123709958062240) (lf 1008905279020367896) (lf 7453367386077380771848)))) (node (node (node (node (lf 1597575) (lf 7969669061156398088212) (lf 1597575) (lf 1597575)) (lf 434227) (lf 1603336999258325028) (lf 15301640216)) (node (lf 11879587985) (lf 12953452704) (lf 15906726117) (lf 954857687056285740)) (node (lf 10671579287) (lf 13893198023) (lf 8523817079) (lf 12885884992)) (node (lf 7046766601) (lf 66526963769369) (lf 3441009) (lf 8412679184486756958292))) (node (node (node (lf 13221601413) (lf 8560145022098342395936) (lf 13221601413) (lf 13221601413)) (lf 319511) (lf 131407277777063) (lf 105563585773596)) (node (lf 117108525670533) (lf 125908377247941) (lf 132507192090831) (lf 116560312827956)) (node (lf 864779649745649808) (lf 1080987069898670284) (lf 2089087) (lf 123158993305676)) (node (lf 129204361732267) (lf 696349) (lf 3408255) (lf 1053968764695822438))) (node (node (node (lf 1155085) (lf 8781623064364780814404) (lf 1155085) (lf 1155085)) (lf 1414164371814629418) (lf 62129454243941) (lf 918820093944234012)) (node (lf 5972893719) (lf 1035945575865442438) (lf 9372022478413690945710) (lf 8855392017465150701620)) (node (lf 1351717) (lf 5704933445) (lf 3293453) (lf 128657222615126)) (node (lf 792728653582860428) (lf 17114587343) (lf 10469212184) (lf 7969714090555602108424))) (node (node (lf 1695879) (lf 140200686117051) (lf 128108541542568) (lf 126455112319016)) (node (lf 18143888236557) (lf 130305886871749) (lf 1666396739890462770) (lf 116560715481146)) (node (lf 8412526040113757855876) (lf 9076798002144061571270) (lf 3522881) (lf 15436021862)) (node (lf 62126769446957) (lf 6913040483) (lf 98964099989528) (lf 8781587002582412951560)))) (node (node (node (node (lf 873787397950718084) (lf 7969714098252183502870) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148170915) (lf 130307766132901) (lf 983064)) (node (lf 10134659219) (lf 15235326147) (lf 16175177933) (lf 8855491092258906521644)) (node (lf 14966579351) (lf 16040714439) (lf 8523800679) (lf 8634031095177303195712)) (node (lf 128104984289447) (lf 15034163414) (lf 3391859) (lf 8634103163766457532500))) (node (node (node (lf 73735) (lf 8560054953404329705510) (lf 73735) (lf 73735)) (lf 434201) (lf 127008828350631) (lf 116558702215196)) (node (lf 954848892909928580) (lf 1026937276964839618) (lf 132507192058031) (lf 128654940913716)) (node (lf 1008911880453062800) (lf 1080987069898653840) (lf 140204310388927) (lf 131955086458956)) (node (lf 1053944578930204834) (lf 15101321431) (lf 1105944) (lf 1144042956669255786))) (node (node (node (lf 95118293082253) (lf 8560262138778398425162) (lf 95118293082253) (lf 95118293082253)) (lf 105015911276699) (lf 62129454243881) (lf 1008892086491807772)) (node (lf 2214797321) (lf 129206375243971) (lf 1657386792259289136) (lf 8412724202890844700724)) (node (lf 125906229436579) (lf 119311307415701) (lf 3391789) (lf 125359358771296)) (node (lf 3154468903) (lf 9371954918370892693662) (lf 11274616856) (lf 6494001586253917896712))) (node (node (lf 927837191354318982) (lf 140200551866527) (lf 1630363545429098570) (lf 139649252048936)) (node (lf 86322065875085) (lf 130306155323533) (lf 2007219) (lf 126456320278586)) (node (lf 783718705347707014) (lf 9076798002144061472918) (lf 3375461) (lf 139653681234026)) (node (lf 132504104607919) (lf 15772459235) (lf 1144016568389681176) (lf 7969660049559096819724)))) (node (node (node (node (lf 2483134469) (lf 8560172038198548529174) (lf 2483134469) (lf 2483134469)) (lf 837768498751226002) (lf 9003074085041039229092) (lf 116556286296088)) (node (lf 10403111059) (lf 14161633475) (lf 15906480301) (lf 7822284277342989189172)) (node (lf 87045020344130017658339344) (lf 62128917192781) (lf 17114783975) (lf 8412724209487914467392)) (node (lf 792726454291169416) (lf 14899888330) (lf 3408249) (lf 1053958869091172436))) (node (node (node (lf 1630343) (lf 8560199068592405823526) (lf 1630343) (lf 1630343)) (lf 991297) (lf 135805189808295) (lf 126454307012636)) (node (lf 5838675991) (lf 1026937276964839556) (lf 131407411994831) (lf 7822338320538517733428)) (node (lf 12013838499) (lf 1745107) (lf 140204243271870) (lf 123159530176596)) (node (lf 1351106279510458380) (lf 123710025162959) (lf 1144013270459334708) (lf 7231754255613330292744))) (node (node (node (lf 774704907479523460) (lf 8560289168072744091736) (lf 774704907479523460) (lf 774704907479523460)) (lf 104466155389082) (lf 66527500738601) (lf 8855247895680004816936)) (node (lf 102815008792731) (lf 15772246211) (lf 132507057856689) (lf 8855491096656953032756)) (node (lf 125906229469349) (lf 1098997070629994644) (lf 3424565) (lf 15033368672)) (node (lf 16040468655) (lf 123710025179297) (lf 954857684640038936) (lf 8781397851398063046664))) (node (node (lf 2214731785) (lf 1144019871287591070) (lf 131407546245291) (lf 8265006130714777223212)) (node (lf 86321998758028) (lf 1062963875027697804) (lf 1859795) (lf 139650460008506)) (node (lf 3288670247) (lf 66526426882133) (lf 3539301) (lf 8265096220299510841420)) (node (lf 132504104607917) (lf 15504007363) (lf 1008911876090232856) (lf 7969687071156861091852))))) (node (node (node (node (node (lf 1597573) (lf 8781623033578455236620) (lf 1597573) (lf 1597573)) (lf 8855234388183685070992) (lf 1876069) (lf 14227767320)) (node (lf 14026940557) (lf 12953567408) (lf 1062978719843958954) (lf 131952938975276)) (node (lf 10805829783) (lf 14027448519) (lf 2007253) (lf 126456722931776)) (node (lf 7046766629) (lf 66526963769429) (lf 3457387) (lf 1035940072535146572))) (node (node (node (lf 13221568645) (lf 7969714100451206758426) (lf 13221568645) (lf 13221568645)) (lf 1098977826827436180) (lf 128108608643271) (lf 94568469331996)) (node (lf 117108525670547) (lf 117111747289283) (lf 69826572574823) (lf 864790092555223092)) (node (lf 123705863938193) (lf 123709085556881) (lf 1693419988264484952) (lf 1144019866925072448)) (node (lf 1400875) (lf 794701) (lf 3416479) (lf 1026943868396666976))) (node (node (node (lf 92368171745412) (lf 8560262132181328658494) (lf 92368171745412) (lf 92368171745412)) (lf 8120705077) (lf 9076870068535266164902) (lf 7822338307344378200092)) (node (lf 18143619768329) (lf 963883583311200390) (lf 8855513644349823500462) (lf 7896161325630509187124)) (node (lf 12013887651) (lf 14430134419) (lf 3227913) (lf 14228062292)) (node (lf 130304007577765) (lf 14967038159) (lf 774704900767711256) (lf 7969660047360073564168))) (node (node (lf 1433745) (lf 8523341883) (lf 132506789404841) (lf 117659019165736)) (node (lf 837756402579759250) (lf 44535388872717) (lf 1085498367650955440) (lf 1144013269855305780)) (node (lf 8412526040113757855906) (lf 135804653084887) (lf 3473723) (lf 139653278580836)) (node (lf 16040452263) (lf 123709957996704) (lf 1026919677798285336) (lf 7674728314962298044424)))) (node (node (node (node (lf 1335443) (lf 7969687075554907602964) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 1603338648727093284) (lf 15435874328)) (node (lf 14027071633) (lf 13356277955) (lf 15906726093) (lf 9371900847131911159852)) (node (lf 12819095707) (lf 14966972619) (lf 8121147495) (lf 139650862661696)) (node (lf 97318121824421) (lf 123709622509781) (lf 3457393) (lf 963886876543598676))) (node (node (node (lf 11074183301) (lf 8560262115688654241824) (lf 11074183301) (lf 11074183301)) (lf 4228177943) (lf 135805324288199) (lf 7527136358968959959068)) (node (lf 117110136348821) (lf 117111747289221) (lf 132507192090799) (lf 123157382692916)) (node (lf 1008894837821505680) (lf 1008921229322190992) (lf 1720444884563640414) (lf 125358016593996)) (node (lf 102816082649251) (lf 630813) (lf 3441023) (lf 1080990362460094566))) (node (node (node (lf 42334217805837) (lf 8781695121958818873412) (lf 42334217805837) (lf 42334217805837)) (lf 1414164371814629402) (lf 66527500755045) (lf 8265096193911231774748)) (node (lf 2214797333) (lf 1663051) (lf 1657386792662138960) (lf 954862085102796852)) (node (lf 55528894341157) (lf 5704818709) (lf 3244321) (lf 131955757547606)) (node (lf 1062946280693907620) (lf 17114587295) (lf 1053928081825431576) (lf 6125057697579801018376))) (node (node (lf 1433759) (lf 140200686117039) (lf 131957033582760) (lf 128654135607336)) (node (lf 15944730714125) (lf 112713566560397) (lf 2023669) (lf 117660227125306)) (node (lf 6912548903) (lf 8191327264458147414166) (lf 3547567) (lf 139653412798566)) (node (lf 106114751783085) (lf 7181475939) (lf 1144013269854748696) (lf 8560262102494514708488)))) (node (node (node (node (lf 872488965) (lf 8560009908611962896406) (lf 872488965) (lf 872488965)) (lf 12148170899) (lf 128108474179749) (lf 17046683672)) (node (lf 10403094675) (lf 13624729795) (lf 16175177901) (lf 1144008871808794668)) (node (lf 14966841503) (lf 16040845519) (lf 8523800663) (lf 8855392024062220468288)) (node (lf 97318121808009) (lf 15034163412) (lf 3424627) (lf 8855464092651374805076))) (node (node (node (lf 1122439) (lf 7969786164642314584102) (lf 1122439) (lf 1122439)) (lf 991285) (lf 135805726941383) (lf 117658213859356)) (node (lf 954862087519248530) (lf 954875284410613892) (lf 140203907735759) (lf 131953475846196)) (node (lf 2885984291) (lf 1728595) (lf 140204310257855) (lf 13691191372)) (node (lf 1053944579064422562) (lf 15101321423) (lf 9060679704) (lf 1144046255204139120))) (node (node (node (lf 112710479126669) (lf 8560262142076933308496) (lf 112710479126669) (lf 112710479126669)) (lf 105015911211163) (lf 66527500754985) (lf 1053928082765594652)) (node (lf 5972959257) (lf 15772262603) (lf 132507192107241) (lf 1008905280631341108)) (node (lf 99517413531813) (lf 1098997070630109380) (lf 3457325) (lf 126458870415456)) (node (lf 11879702699) (lf 1843297) (lf 92367030124568) (lf 7453232278088559411208))) (node (node (lf 1187857) (lf 864796144299262110) (lf 1630363545429098538) (lf 98967589650476)) (node (lf 88521223348365) (lf 130305886822541) (lf 2023651) (lf 128655343566906)) (node (lf 1035920284480454790) (lf 9076798001593970114710) (lf 3391845) (lf 16107110512)) (node (lf 106114751766697) (lf 15369789635) (lf 12885426200) (lf 7231799293808627335180)))) (node (node (node (node (lf 4630618117) (lf 7674755344256643710998) (lf 4630618117) (lf 4630618117)) (lf 1387137825643986964) (lf 9003056068993060733092) (lf 1026943867054456856)) (node (lf 12013756563) (lf 15235375299) (lf 8855504637150434525356) (lf 8265006135112823734324)) (node (lf 106113677910173) (lf 12396644407632502292496) (lf 17114783959) (lf 8634085138372831739968)) (node (lf 1044931881915957412) (lf 14899888282) (lf 3424633) (lf 1080980466855444564))) (node (node (node (lf 9739988966106397196292) (lf 8781587019075087368230) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 335897) (lf 9076870068535266394310) (lf 128653330300956)) (node (lf 86871553228934) (lf 118211393151171) (lf 131407411994799) (lf 8265060178308352278580)) (node (lf 15235063971) (lf 14295916739) (lf 140204243140798) (lf 125358553464916)) (node (lf 1351104630041640972) (lf 140202833862871) (lf 1106040) (lf 7453115184498247565320))) (node (node (node (lf 918820095555379332) (lf 8781695132953935151192) (lf 918820095555379332) (lf 918820095555379332)) (lf 102816283967642) (lf 66528037642281) (lf 810740299956912168)) (node (lf 10671595675) (lf 1053955576194228418) (lf 132507057660081) (lf 1053941276905127988)) (node (lf 99517413499013) (lf 1761367) (lf 3473717) (lf 126459138850916)) (node (lf 11745452199) (lf 123710025113761) (lf 94566053412888) (lf 8560054936911655288840))) (node (node (lf 5435957257) (lf 1144019321196232862) (lf 131407411962059) (lf 8633941012189639344172)) (node (lf 87971467526284) (lf 1062962225558880396) (lf 1859763) (lf 112163071557696)) (node (lf 2751782921) (lf 48934106603545) (lf 3342697) (lf 8412670172889455689804)) (node (lf 106114751733905) (lf 15504007331) (lf 1026926274868150296) (lf 7969714092754625363980))))) (node (node (node (node (node (lf 1204359) (lf 8781695091172493295628) (lf 1204359) (lf 1204359)) (lf 8855301943827497320592) (lf 1603338648727339076) (lf 14362001432)) (node (lf 10805715081) (lf 12953567392) (lf 1071985919098699946) (lf 11543707692)) (node (lf 12819112095) (lf 14966989007) (lf 2007221) (lf 128655746220096)) (node (lf 3288670217) (lf 53332287332377) (lf 3539307) (lf 1053954471044661324))) (node (node (node (lf 10000375941) (lf 8560262112390119358490) (lf 10000375941) (lf 10000375941)) (lf 134152566636692) (lf 135805726957799) (lf 98966515908636)) (node (lf 117110136283283) (lf 125907840311491) (lf 69826438324327) (lf 9371810779537410097204)) (node (lf 123708011454621) (lf 132505178579089) (lf 2007277) (lf 116561923440716)) (node (lf 58827831877675) (lf 794653) (lf 3359103) (lf 1053965466160939104))) (node (node (node (lf 106507) (lf 7969930296323065118788) (lf 106507) (lf 106507)) (lf 8120606745) (lf 9076870067985174806694) (lf 8265060165114212745244)) (node (lf 2214797335) (lf 1035941177349128326) (lf 9372026984762365821102) (lf 8265096207105371308084)) (node (lf 15235113123) (lf 1728707) (lf 3326217) (lf 139652204838996)) (node (lf 130304007577741) (lf 17114587351) (lf 837755296490422296) (lf 5903633718300100444168))) (node (node (lf 1695889) (lf 106115691405487) (lf 132506789388457) (lf 123156577386536)) (node (lf 1286173) (lf 130306155323595) (lf 1085497268139327664) (lf 105565599039546)) (node (lf 8412490009117514285188) (lf 122610110881943) (lf 3522875) (lf 128658296356966)) (node (lf 16040583343) (lf 123709555343520) (lf 1053941275965161496) (lf 7674755336560062316552)))) (node (node (node (node (lf 1597587) (lf 7969714097152671875092) (lf 1597587) (lf 1597587)) (lf 483379) (lf 130307497681061) (lf 15704342552)) (node (lf 14027202705) (lf 13624713411) (lf 15906726061) (lf 963864886311043116)) (node (lf 14966579355) (lf 16040714443) (lf 8121147479) (lf 8265060184905422045248)) (node (lf 92919941079177) (lf 123159866687700) (lf 3482023) (lf 1008922872817385556))) (node (node (node (lf 13221666949) (lf 8560036937906308562980) (lf 13221666949) (lf 13221666949)) (lf 532533) (lf 128108608413863) (lf 8265006121918684200988)) (node (lf 117110136283269) (lf 125907840311429) (lf 140203907735783) (lf 125356405981236)) (node (lf 1008911880453079196) (lf 1080978823360118928) (lf 1720444884563640382) (lf 126457528238156)) (node (lf 837765199746654370) (lf 1826911) (lf 3473791) (lf 1144040757646000230))) (node (node (node (lf 80999653353768227677749252) (lf 8560262136579375169606) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1414162721943142426) (lf 57731273498665) (lf 8634031075386093895708)) (node (lf 1677893641) (lf 13893214411) (lf 1657386792662138928) (lf 9371900851529957670964)) (node (lf 99517145063587) (lf 119311307530389) (lf 3309867) (lf 14362280022)) (node (lf 1062946280693907596) (lf 140202699579599) (lf 85769960259608) (lf 8560027915313891016712))) (node (node (lf 1695903) (lf 140200686117023) (lf 131957033566376) (lf 131952670539816)) (node (lf 18143888187405) (lf 130305886871693) (lf 2007267) (lf 123157785346106)) (node (lf 127004935774371) (lf 9076798002144061571222) (lf 3244369) (lf 131957099724906)) (node (lf 106114751783081) (lf 7181492323) (lf 864793387331960856) (lf 8781623031379431981064)))) (node (node (node (node (lf 2483101701) (lf 7453367393773962166294) (lf 2483101701) (lf 2483101701)) (lf 12550824099) (lf 130307497435301) (lf 112158239719448)) (node (lf 12013707411) (lf 14161600707) (lf 15906676941) (lf 102266661453876)) (node (lf 1318945) (lf 8781650092566125297862) (lf 1040503) (lf 954868682172563520)) (node (lf 128104984289445) (lf 14967005339) (lf 3252619) (lf 1026937271326900308))) (node (node (node (lf 1237127) (lf 8560081975002093977638) (lf 1237127) (lf 1237127)) (lf 532521) (lf 135805726941351) (lf 123155772080156)) (node (lf 954862087049461892) (lf 1026932878448541828) (lf 140203907735727) (lf 12080578612)) (node (lf 11208532131) (lf 5839167571) (lf 140203773386943) (lf 139651667968076)) (node (lf 24741897609229) (lf 17114603743) (lf 94567060668460) (lf 1103500666968145956))) (node (node (node (lf 112711552868493) (lf 8781623070961850581072) (lf 112711552868493) (lf 112711552868493)) (lf 104466155454634) (lf 66528037642341) (lf 7084360464600666636328)) (node (lf 5972893705) (lf 13893198019) (lf 132507192107185) (lf 8634103146174271488052)) (node (lf 125905692598437) (lf 1098997070630109332) (lf 3522861) (lf 128657893703776)) (node (lf 11879702695) (lf 53332689952801) (lf 864785690750451736) (lf 7969741112153366380552))) (node (node (lf 1140957193) (lf 1144019871287689390) (lf 1630361895557480490) (lf 9371756731943835041836)) (node (lf 87971467575444) (lf 1062963875027697860) (lf 2023635) (lf 131953878499386)) (node (lf 1035923583015338118) (lf 1777753) (lf 3424613) (lf 139654083887216)) (node (lf 132503030833321) (lf 15369789603) (lf 954868679756480536) (lf 7453160222693544607756)))) (node (node (node (node (lf 9463472261) (lf 7969930271034297679894) (lf 9463472261) (lf 9463472261)) (lf 99517816152213) (lf 9003074083391570215076) (lf 123153356161048)) (node (lf 1220629) (lf 8338874188302428700867) (lf 1957999) (lf 8412580087702768582708)) (node (lf 123705863954589) (lf 123709085573325) (lf 16577781975) (lf 1008911877701107776)) (node (lf 1044928033423917192) (lf 14899822746) (lf 3449251) (lf 1144030862041350228))) (node (node (node (lf 9740061023700435124228) (lf 8560262118987189125158) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 991273) (lf 9076870068535266394278) (lf 131951865233436)) (node (lf 117657878806662) (lf 127007486173379) (lf 140203773452495) (lf 8855355988668131672116)) (node (lf 11476983971) (lf 14295916691) (lf 140203706269886) (lf 126458065109076)) (node (lf 1351106279510409228) (lf 123710025162911) (lf 116557293224020) (lf 7674476113383164837896))) (node (node (lf 918828891648401540) (lf 1564735) (lf 13282196226605860028456) (lf 864783495485456424)) (node (lf 102814874558611) (lf 44535388921925) (lf 1085498367919587536) (lf 9371999930721760002100)) (node (lf 125906229502117) (lf 52232641372183) (lf 3359035) (lf 128658162139236)) (node (lf 12819226795) (lf 123709622460577) (lf 864790088797028376) (lf 7969786148149640167432))) (node (node (lf 9731940489) (lf 1581121) (lf 131407411765419) (lf 9371810775139363586092)) (node (lf 2214846491) (lf 1062963875027648652) (lf 1728691) (lf 116561118134336)) (node (lf 7046766631) (lf 66526963769431) (lf 3359083) (lf 8634031101774372962380)) (node (lf 132504104607913) (lf 15772442819) (lf 105561169854488) (lf 8560036924712169029644))))))
set_option maxRecDepth 524288 in
private def p15705 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x266e021828a93330ef41f147fd8aee16b2076c0ed0ff9265e045818d026e075c0b38205092214a24cac02b00bd05160a281470a01264e280814704b9070604181c100bd2646289852e931f041c039483785d614a2084c08b021201ca165c31305951f864c787e102fa20da4c7c18902f6061c3ec498d88ae1da24c5c451089a1d824c4c5a70b31261e1a0894692330e3419c8918930b0fb420541d3862614e200dc1d308e2006a4c1c1df00e52606018801292d70c2c4b54275821a09540ef827492ff095444a41c7838e020c02f497d83b209f24bdc28b11b20f9a4bcc3eb081125de22d852492eb13e4111497386820e7205cc09501c902d605c8001016925c6251852e92df077c13d496d891214a24b5c295017925a624c852892cf0cec1aa49658296088215dc49109cd0ace15980050575258e042805e92c313f420f495f86760b1a4aec33b06b1256e0af822492b3084411249578422088a4aac15b044d24ae248892a92a70ce4163495185aa0e824a7c2ab083d253628385289297049c143494985aa0e6a4a3c0e1073925161fb8012922f141c48b494383fe0a2a477c50311dd25061508406927f02ac1ac493d87ee0fd4009493b86760e6a49cc93307c924de25b84b500e624cc19483e4926b12dc0394933824a047c0394931815a0892497c1e7098924b60fd828a9257140c29449298422095a493c139036124960568226924716742c149218a6a096248fc307123b0ca4039491b87da11da48cc0ad058d245e2478528922b225c03948d78212023446b491387f21202488c3c5121f0d041cd490d8216026c072490b89360bf2484c51d0a75241e04e821101c924161a083b30735240e04a810301e203920b2c16502ce084c11148e78916239a475c20500e20cba200c40111d5240614c82970a0106a604481a891ff0c1405e48fd86720d5247dc4b50a7123e618980bc8a9314741de853c80a30054172803d0a920142089c113006d23de246848491eb0fcc20c48f389ba14a2478c11504e9236e134807291b3076408a88d891a702cc05c8097044116a604480408b4b12ac039459f892614a22cac585057106de18a81b68b1f0c4416241b78a6e163a00dc1b70035136626c85288b23004415b458f83ce132209ac13504e9152e09d81688a8b1514019413583ce14e2024c51d0a71011e14682b88037006c09a80470a9601222c2c293052214022bfc51d077a14e2196c08d06590db620985288047008c02041a980420102027c36d06dd00fe01d88da806700cc01f403d806600f2024c0490351011e023804e80a3011c02845778b3e16522b6c59f0aed154e2d285528ad715b42b545678ada159a2abc56d0aad15f62c785848af3163c2bc441b8b52106a2b4c5a90afd13ae2b4857c8837164427540398072234a1abc50308350896283822482e700e40b94177807205da0bac03902e90b1e2828356817b00ec1634037806e02f2060c037018102fe01b80be8833140c20c44218a06108220ec5030839107e281841e86b714141ad43558a0a0d521acc50506b1088e2838222844f141c11342c980760b22165c03b05950b1601d82c49113141c4444885852a2212430c03910c123be24b852891db041445bc037116d23ae1ff801291d3123429445558b1e1552473c3f309092396179852891c7126c0e6488180462202003c007001e0b1a470c10907b604b246fc4a90a7d010e011804291bb04dc0b348db811e0c1403948d9811e235e183807291ab0f6c1b848c383aa01ca2c9c4a10ee516362d2859309d515c60ed84de8a9315142a44561807216322a7c5a50ac1152e2a785710a95070e04181c31185234e0eb81728b1b075c2c6459d8b3e1672468c1270511233e28a83b10a6101fe459828a803f007c03f8040919b083c132824c9167020445945a78b52169c45348cb80460112464c0210089165e08a80728a9b15342a2c5970a89157e2d4855e918f01bc13e48c590d215ca461c02900b52306093828a917f008444048bd860601ca459c0f5116522ee13e8107051522e6040828a916f024c05e48b5824e0f922c0c5ab02d716942c0416582ca000c0b548b3804e016a458c06504f922be01c81e30b1b04dc0b94045806a01122a1c5430b1922b6285852f10d721ac292427982b6088213bc27900da09da0a1c4af0a7505060a081430a0122ae28285289153015417f48a78a1614c2452c13b0025228e28b85308b2b165427548a18782226a44fc12707cd227612c825b042e06c22adc59f0ab5226e10181f300e5226602a812501f1225e091805501f122560ef81ae912707740d84333891a0b5417b432b8656019c19948918002003c15a488f84b2097409c888d83be06c2110c5070441222e033806f025922261088220910f01ac009413b827604f4280436d8a3e0db401d830b058d221601d830b0589220e27a84fb06dd22060438041806a0102099c093016504be0998063025d06561838330808700d40448195008521fe28d846886e70dcc27b836c90fb0dbc1b6851f060a21ee01d828d058d21e61a1834509fe13c4110887782c2054c009487589e214a2439c13f035d21c62cd85758b4a15d2437c4f110db126c294486b8b3221a62d485a690cf13ec27b8443087a07940b94865867a0cfc009486383d6134a430c13f03ba05da42fc1eb0371) (q (ReplayFast.packedGroup 6 0x13f432680690d5a16ec224841d02c617a435986b70d7f114435846b3888610f40b884c68bd317a437045bb8b761adc35c886b0d6516ee1d286be80d32234168889d0b7601a42dc4a77842229d605682228bd309042f44237846e1a92539c10701ed29c61c9835490d7128c4354a6f87160dfc30340df81be2232536c60907061d2244ec2170432004a2dac5b5067627e407083cb074223bc16e8011111a13e444e85fe94d7096427c889c8bff08bc2ff4a6984d60a1a2ffc2350bfd04c607b80fb010204c22ffc2330bfd021617e80850661299e0d2825a913b09ac44e825b14c7078429d461784d614f22dac33b01c20e844fc830d14ca0d640558a5707a60d541b28a5f014a298c11a85a700260b441d286168b4f08cc2da4069911a13f424b82d10832004c2248069137222742cc825f0b4d1936248864c94cb0aac14782dc94c708d4530c2330c3d297e281821707ee140252ec1230511296e11a870e94b3110c21f831386260b1252bc06d022a22724bcc97914ad28162a9859a8dbf091436f4a01804e016e041805a911b09744468258939f21c4292464b8a0a167a2adc55b0ada0874325840a8c2f08cc30b46538676194a230c49107e2118420c470f845e1c7a32ec51f0a01194e1aa895f051e273a325c2a1013e0d62317c62f0c960e94329462f875a0e9c3c1462d8c5a1c3c1d6862e8c5b0e941d3862c8a2728042c085128bcb09042f24513894e144c29645718ae2197214dc3a90c950956502829b061e095252bc26b13f919261d48648928b038c139839d09ee14f2157c42106ae0abc4a24a5583fe0a122b8c57109cd294e23384e694a30e8c3294201840201ca3bdc0550ef5293e0ff84e2949b0c8c1f24a0b91360a2a504c32307c1137e19184de8f430dec1c287a094030fbc25384728e231c445058a0101c21dee05b80fa8e2300340078a088c9b107c20c846702c5191e38886c68c8b191c3bd8645074a19323bdc3a7075a1dea323c3a907460eac3234a338ca20eb43c049c193821c5e366822f0e2d270611a8a32880711344e0429d853a100a32bc23f0cad292e1f8846106ad28761818a1c94930dec3a54a478a3e10f2185c29506160b7243ac0e110e9197618784ca846f08dc32e49fd93fa14f2522c51d0a01290e18183e08bf7091c2fd4a4190ca0d54163828f014a004a4d9c9b3124628aa51fc5110a4928f622b86b48bdb09042f6493f855a24fa51dc90307c528e60078005016d28de1a18012946b145c131852e946708ec34d469f84761a7a518c23b0d3928be18c84cc945b146c2234a2b88a22702514c3850eb1289e252845111592896046833092f309ac4bc4a23861e131a510c4a3094e1da250fc3450a01287618784e29187230c142406b866201aa50dc4a308ae21aa3b3c7670edd21d643a839c9433128c4564a17845e1c8250ac57d0b5e14ba509c32307220f824c8c4a513211c463c782450e212846320898d88ae18fa0eec1fb050904fe09f81dd036925e629f853d0a361f021bcc38506f21d3a2efc5eb0476177a18ec3850d6d01f603e831c80f311344c6405180f20142225c44b12f121ce0ee8872941f00c415b4a019402282c02f4a0d85ba0cec147835885370b74008829b128e06ca505c003000a28260d8807105b9095629c853f09ee09541ce4a0781c20e7a502c0e114070e7427f825c9403019403381b100220b724ffc31503c201ca4fec4f904ad27ee0a681bc93f303844f4458783d20a2a0ddc5870aae06ea0bac13702e927de27e844293eb0fcc2458356904b084412c4561831a15823e0c30f03c211fc262476d8a3a0d041e3836a81db0f1c4b940e981d203b441240d181a21f022c9c7670b261db23b3c4a509461d9a229c45308a2117433544538ce2114c3b549f38c261144306469993e61a6412385f493e7091412485e093e31d8c22e866893df0a8c33049ed8896115c3b5498b8ec6262c3ae49eb8272059a4f4c33b073923e608780b891270ff4009486b8a1621ac296480b885223e2261c13f11250b4e24683ff05a61202260c4c100e2130a3fdc02b00b51f163e280c9101503be1be838107061e3a074c0ef01d21fea4f3c4fb06b127961ca839313c70ce41ac49e189f20dd23f3c4950a511efe3f382e30f7d277e1f8835693bb13ec27a8370888b11bc23683f1083d101e1f584068883111427a844093b70b54240406b8936016417f400b80d6002c4ecc49309120b723e3c0cb0f8d20ae06387c08f871f1c06187c29013034c06780c9101108b6116882a93af12640af896192c208822b7c497129915161f88442863b0c742a2856e93ab221c05e49d3828205ca4e8c0970006084c05849cf805e0ada4e6c2cf1221272e283886c938f04a44e349af871a26944cc88ed135d272606c824c938f0c941f249c5895e270e28d85389383143429249bf867a0ada4dec3ed080d26ee1a0839b12d60dd21eec33b07ba0f7c1ce890312bd26e62858524936f03e407b802700bd26d610a80a7044926ce25083ef08e5073e24d8059039d20660aa81ca8287146c0a147f9875e0e7a3fac8190ff20b7c3fa481985c20b8c40c49b1840a0a2a4d7c339077a14741b749ad893e14fa4d5c15b135313f411049a78af215724d2c38d12a5268e1f6840893430cec1d04423884614024cfc1a7049e11d44cec57d0ac9) (ReplayFast.packedGroup 6 0x6940ef82550772047c50380f9059a012c0dd891a84e7161c267425b81c20964133826904ab01a4070888d1132002403982cf076a281a06dc27301b60962105c9370a7105261388a6304ad051e192831f00e5027e03480e1076e09644468945140e09c4004825511322a340394069813e01a420d809f00d2051c1d1879300d2027c0a387a9067603844fc83a1061a0bb405682350dad051e0a3821104b6027c0348362828f0bbc36a82ef04b6027c034820b07460e943cc877d01c2051c1e9888f04b2223412e889706fe1e2c27884f709f609a426181490762167c1678795140e21ac22883150622112421e879086c708d42f242ef84b6027c034836305dd0dfe3d0837f0f150d8e10882350d3d096e034809f04b61b6404f80690466188212dc2110bad085e1358a6b0a76036c25b409f813e08d410b409f842e027c29682110b75085e04f852d0422160204fc363046a134404f85c104b614b410c821709fe03841e9894707420f1417680ab00260e94168878689a30d8c04f80e114d6285a1b1c52d0422027c1a6c34d0db9096e12d82350a5a027c10883a30d910d3612085e6813f027c29682350422058e12085e0813f058c268825b0a5a084410c821709fa13cc10484ff13f203841d0865f075e0f241e282ed013e02ac1a683630b6e004c16883a50d110d8e16683af07da05342ad821d0b06157423983a50af2127c4d1898508920a841aa83630b4e291c00982d10f12144c3c2434d87da1b941a685fa82c717fc296821102c5134629684d109fe038453583d289a317fc26842ed86b203ec1768a0c89a3096c296821109f213cc27f85b907a613442fdc3a50d8114b638886d50e1e1aec122870f0d7614b42fd470f8d7614b438747198a3e140438bc3fb11251c4612d82350d751b560a387108d772a0429685bb0d751b1615283588d7714b42eb86d48d3b00c415b801102cd175e53a825a8b7f08ec2eb452d85de051c388869d0b7e2a04070825d046a082c1e984f1034a0e8c35d86c50d92167c1d883ed0a5a1b2a295c59b0b3205ac434891b114e0b343fc42ef8e2e14ac35c871105dd1ae607086b9130d0bbe38b852b150203841e9825904ba25bc2788a57020e0e7c2bd80f905de14a238bc5bf0e2e27e4070865f0d711c5e38885be8d3b1a7438b814781c2223c446825d0986051a34ec69d01c2096c295896f14ae27e234eca810bfe096c37280e101da1a7238bc25b0e23038434e46b9879225ba34ec2590a0a0cec4fc83d30a6a1c42348c14f02b2004a33dc88f01e2088a2dfc3a30b7d19de11a86b88c3b08d433b45bf8416096c070888f046a2224367425b80d219ec545825b0b03298436a414781c209740a3801104b209a44c38341078a0e840a4889705b90d362dc88970b3e01cc370826714ce14b212dc3a304161e3c30e8a8b0d9a1e6c3cf83ed01c2160412c825b09fe13cc0d28947075e0e94296834d0f01160607085bf04be09a413383a50f02225c03982cf139a0e843c6833511de16b4467452d894614b42c084748c3b2a2c38b420b84161a743488a7b00d21c6c124861c896f12d425b469d94f61a441d186468d23082c034867b8f4a0e8c3cb420b8cbe082a311c2390c45191e11d82410bed0d362cf879c841729ec545877b0c8e19ec11d87a70d221e8c36a814d041614641a6467b8c8e1c7c33d871d0e321a740a6850f04160d323bdc3a315162702369c52510e2268a2acc23b0472186a103c2070106022c07c44b7896e226c52e807289a3038419d877b074224fc44e441b81c22a0c36982330c390d361f68337083615cc2ac8985069a087206fc00d01bd06fe1f685ab0b5e15d42a9816b0a8626140df847310be1342477c20b0a3215da462c8c51345217e02582a1059a2a3a140c1eb05022a24477885e942b28544c9c3ed08e9155e0a681bd0aae268a388c993111915ee0708711073d0f4e07089470742295c1e945578aae15ea44ec2d111392a4617780f8951f0c6417c4a8181c22a023bdca8d111a097412c8003001200340ef814504e601cc19d877a951b0f2c167839e94f7038453549a181c22682477c14b11111e0e001800d14f51b1e07b80f9004e02da35ec1e513a501a6034878301c21af44778a830d8d23be3c18069151623bc35d46bd87462a2c3c188ef0d792a2e0708a829513097c0d28928950f0d0c5224a8582b61072541c2111503223c4444a7f805603ea53ec2dd000a29ee05b8a5e92df09744b78258826f04dc22146bb87460e9435d46bd87521af23c1c8ef00d208d453d87828a5b128c28b852c94d709ac5354a7b87460e943c047838f1e0ea43c14a7987e21072525c4911495299627c853a94bf03dc07d808100bd21f6001801105691ace39383a50e75197e1e38986870f0e1c30946578476195a1c3c3870eb51936476887c8bd71154358431d8d5a0c7435545df8d32090e35b861304861c2a117c22f0462197a1ebc5ff0bbd0f4e18683d286f3215441683d710b505260048149035a01ca077c5eb06f229bc30d80ef0f1917ae39d875b06f61d222f4c2c50881178e04688a880d301a419d89f901c20e841868a6480d301a419d89f9078e29c22ddc2410bc516d61f784a108e9058e2f582390d4901a62da833b13f203841aa8359075e0e8452b8377014a02ac056830d07a60d8c1b28a5f111a))) (q (q (ReplayFast.packedGroup 6 0x119a241c48b090517d61f885f48cf312540e64667876e0e7232dc093017d195e08880c08c470ed4521839a8c4308c4461892889a707a42694169806205a21abc15b092226ac1ab461d842214022ffc3fb0582110a2fdc4ff09f20dba2fcc0ad12bd179627c822089c313844b844ab943a12ac2404597864e165a270c25f0bc9119e0ff846709c117d623183568be70b6c1cd45af90c20672139c4a30a160a1c12f89710b5e150c13945ed8062130a2f4c3c7121d040e08180e489070fcc241454d89f213dc0708921128d046e10789c880f711fc16e403d80f6046c2a6803c8bcf12540fd84e08bcb07a414244b388ca12ca2eec497129d176e01788910165175e0aa82208bab00bc15a45d1842a088a2e1c1290b7512d625a89348b83055444445bf8b7614ec29e8287050a04260ed81088b7709bc13680728b730edc1f245b7931226e22d6c06500ce131a2d3c06d00de131a259c1f1096613922c3c3f5055210622c1c1271285160652d8a30886f10dc280457b824e03f22bcc39b0742244408780728abb1acc1d183a90e55156e1a1829e85df05841774557847e09042e841b9834e06e2298c3b312e514b6154833d06b114ae28f8a1e837f11040df88848a2706fc2f441d583aa076c24144d783aa06ba268c2410be9033e09c81b281871f1406780c30f91042e12086148137042c04d803689870a3c00944b78dde0e14375447383f6073414481df03691146056841b86b20f5e27f822287a70c8c4b143c583ce132a1d8c31101790e1e06e839c86ff0e8c333435f86be1d22177c87704e20bba1bec56908e90dae1468270861b29bc53642ef8146088a176c9a906ad0b26051801284e3084c10a801284cf099c302838b0e75099e1c483850c1109761c3874484b709842f942438a4214020c4c7e1031606240bf87d2812f025c04c8500846f025407c405380a603e2117c243045e08da121c2350cad08c613388da840f19ec110411f8dfe0dec37f83890bf1002e004800b00d20ddc09383e701c2047c07c84f311c907ce1038740813f1d14309837d0e9d002e005859f09e60bb2005c00b013e29dc34c409f813e002c004823101f708d4355409f813e002c00480fb071216fa07dc6790472176a04fc0690016002404f80fb0422085c12181f30712181a121c37b03e5027e04f869884630e241eb421794921d02005c00b0485081e103860e8017027c108800914ee1ae400541bf8a3e10fa005c21100161d1430981bf040f0df43a541bf86fa1c043a681bf0ea107ce37f8743037e1d1a04fc211013d037e493892880171a2c347837d0bb90026005850501be07cc2948207042e127411a800900d2049c28285110bda0a2c143894311e6097c45a83af0a6216b42ce89770cb1085e034800b03e6049c282852906760bba103c1f3001614142948217040e127403481271286086611882330ba9081e2d38206842f037c35b4207840e096a089c37102260daa103c4ff127e038410341f383e6037c34c420789fe22741d0420187c20f9c1e0893283e7037c12141eb851a0b220e0c321123906ee1f68472835b0684011819c81bf29dc005404b88b6115c337400980d2049c00484f309f20dfc294400b80d2012c06f84ff09e614a400580690096037c279852909fe049c177849c81bf047c025400980d2049c13580df04ae0a2427681f3042e00240d8411f81c2096c0e040df80d2049c06d826b04ae0a240f988f3036222d400488a0809706ec025821101be012c10c811f047606ea08fc04b042213fc0dd8069064a251c1d785ff0d46286c353404b80962a04176830c81bf08ec11a86a0816f27140a18465016e09c448f40b7938a12bc0a183c109ca09c4100404b950206ec070809f111e0964446825d016e097c0d681a50986012c10380df023e0f4c0f5859b0a56154c36d89fb0d2507ae28589b912ee1124122819d0cb5047e11a86a281bf01a40dd8a8101c2027c12c825f04ba069405b804b076222341d481ad0012037c22b83c5023e1b7c4dc859910d2229c1d78a070af60b3c49986c6823f115c070825904be027c50c861d01c209740d2809f03d6155c08f86c2878b115c1e286a10e4619f44fd8a0513710f4e12286e2878b115c50c86a70aae19fa1d8c3c508360f4c1d8441b848a1b221e9c45714321b3c2ab868c878b1a6c38a87130cf2115c2ab43b1848a1b2a104c691044106ee0dd821904110a8e1518734801703841d0800b024e251c1dc83b514150dfe135828909ae14ea10cc4f30b3e0dfa104c1bb00d203ec10c820885df038454883a0843301a4093821104320ec2104c211041213fc1e285ff0d4a1b3436e86e10da21b941f684a3066e145417743c5864a01a21d8c0e10d8d0dfe108821909fe01a4070894707420ed453e4325876e251a177c7fd146903ee1d98986816f037c44680fb000602da0dfc51704c606fa0ddc1bb05dd07060348127111a097407c800303820a2a186c0e10f062232177c0e1111e223411087828377027c12d81bb0c461c820ddc1bb05db124c03480e105da002444641bf894607ac2978965037d06ee0dd806901c2096412e825f034a077c12a83b9140e0b3448d857d0b5e145c29784a30ee906ee03485c30376124c176c0e110ea096412e8899076a0ee44c141bb8d2a1c943da81eb023f01a4070825904ba) (ReplayFast.packedGroup 6 0x25b403447cb892625323e4c5150d911e7e108879e8f8f13fc1ac47c5815a0d6a0e8c05903a1125624a894c80a7048c02947c3805e29fa3e0c2350c4d1ed622481a1088607fc03c47b3879627a228cc5190e9d113e338876b089e1d8a3d8c83302fa1f7235ec1e7050906e627e84f909fe110c35e81b88f5f13fc16347ad83be13aa3d5c06700bd12d625a85bb12111166043828a8097116402589f10ec111663ba89f108b219c215ac2b9056a125c4ef47a98a7209f20c7c18f11950d261a4834700251df63fa877d0fee0b9440e47a78a7a0f8c3c383e084a70554113407b861e01ea04ec10d04a602723cfc26b04ad16d651589230b691a3e3478882894b0eb41d4863287031cb41d68638853728cc1d5829a821314ec084853c8663023c198435d86ba0c343ad83810c25128625284a08b870a142e1828a85f70c8c27382fb01061e7a3d2c4ff067a0cfc34889308f470c343a747a189f213f421f479f85f61fec17b479d863216e216ec30f05b9180616a86008daf05ac36b426384c61bea347c3b113b904ae347812b07c51e6651e86b6809f0d04027839a8f2f0d041e380ed0a3a24341b74795832604fc0e5404f868225cc486804e86cf26ec1b3890d12e513ae27c84f309fe13aa0e9c3cf03a51e4e27e84f909fe051409f8695087d1b861fc86e08f0f02343c3478f91d21e3a38dc49114a503ae28280ea8dbf0b4436f44ab891212aa005c40500150026202800881ab14dc06a45c98926172233cc1fb0cf117fe28f85fe81eb03d438d4579891623d2239c49508e50e0e1a08578840f0844103409f8706027a1e6c3cd12890a5e146829706b102d601688a4816302c405a802f12cd1d464e2875102851e4619d8a708f1f21b4034478d8176207a2a2c265144d0c561e588fa83cb0fc42a2843d03ca0c523c5c97b12950c5618a84c689a7134c1454789906e0d623c3c3090bdd0dc61b88354894f0a3c4ec44098d1e0cbc1f0420d8812269c10644a5894a1eb425387b0894b128c25287aa89431ebc3da84a10f651b8625c8913090e123c43943838dc20e0c1c487388dc318141bd86068c9b00bc370437187c219341f1421d86e2024c089420d841a08723c2c19b0f07078c0bb427b821a09ea1b5c36b0a791a96135836b0c2d151e2458546878b083c2c641838bea13ec4a84179830605e20dbc537062a06dc4b683c4896b16ec35284b48783146c1e084bf0a710dae1438285021214ea01dc03b06d51e063f282e10fc51df63fa88168ef700bc51c82b8801b2404162400380060034059475183c623c2040c0810cd1198e05480a30e2d02064f7866280c30204030474b8a3614f209ac1350a791c9613082650e19009e07c802701ed1c8e04c8a368e4311d44ce824a8e3f1254455471d927a057c20f471b8102009c02e418382fe060a0bcc18302fa05e43e7471587720e1a389c48d13b506be00881af036607841694001801a00040b34711895214ea2d2c49503f6139a256c4ad0b491c3e20e84fd044910e6156835883a3126c0e843f387f20fcc23440d381a610e2380c2150146256a20fc499083d1b660d388428c4b0e4c16345f585aa23da1dac15d015e08920abc3b507561b6206bc01310ca1b12068c48d093601a2019c4a107de00ca065c49902ae17d2061c0c30196035c06845ef83ce263a12dc25b04c609942f744c989360bfa03cc98b00f227b43ba44858982132418784848c031234489455190da0cba2a3c3f3083d0a66214887b1016131423482990916107a0ebc1d702ed10de219843b0a0110c6218843689d705140da408980de018c1984035806a0224039447f8b0a2602213c1e1061e11fc3e082dd00221f9c0d8442391aa0dd2133c42708450976133825c88bf00b405941cd892a07dc0e6425b84b6180221cc4390f960324409443981ae1f1a117c439059508b60fb81fb045d061607188248307060c417818b0f99060e0c181850fb1039640a822d1051027604e80e486fb1a041d58624819b202406687c281d70ce432e40e981d203aa0dcc4f909fa10f2019c1b9034e0df42a84015802a117c01984eb0a8d1b9627c89f68dc71f4423887da8dc30d4c15c46bb8a360fe435d42af892e0aba10dc011001e086a20cc49708310aae15589e70bb91b7e0078347021f0e84087839a8ca3273c4de43b594a21942167c2cf076a0e6a36ec50312d107360aa81cc80930f1c02446db876a0f9230fc3a30c3d1b661d3878e8daf0b340dd46d584821842368c44708d508be283822e8d9f049c1f146cd896a15fa365c73d08ae1d0a364c8c512e11b1e0f189d28d8709ac14246c1874223e41cd46bb897210f22c8c0030b211ae624c815f13bd042618a81088d4f0b5450346a58a3a0f4429e46a384ca083c12546a1894611d206ac31501a9108624b842085d30ba401389628d3f025404c839c8b930c8c17b41738b9208ec2e7407783c605ca019c07700651a6e26084c5062a14f234ac1e103691a4e2dd853c8d1f0f8404683e281d71fcc40680eb101d03560f384c681a7031c06980d50f911a360a281ae8d170404062803c8d13018c037832e8cff12542498687009a1cd233dc0e5000219ea33ec00f0002123424582b6849b083c126410f821e0392066c0cd022e2024415467b801e0ada098c011001e086c2c241058262041407b44678922)) (q (ReplayFast.packedGroup 6 0x24520f0c5b311ad07462d988d8839f16cc44d41b58b6621da09cc5b310f101ce2d98072802716cc00941258b66219208fc5b310cd01ae2ef800b0f9601ac2ae40858fce25b4004406b80d6177a03dc5b3076e15341e6820a80d7002c02985070b3e01ac1f485b30422141c3f380db066600241bb809f13320494366406b819e002c1d482e90e59002e005855880b30ffc543400b801609d411c800b8016197c029400b80f60e7c03d838700f6157434a80ef00a603441d1875b0eb203842878457151a0214005875700b2194407c82a10bc601aa042c08512a21f0c1a382b8822f1dd439a82a3045a1d6a03dc053023e01ec09c831f0756190431f862b131a143c1bd85250b3616842d182350aa6150c2b5862713960df41408863022e1e720a4c3b7129104e61f4807b8b66047c029807b027213cc27680db0292051c1c885b3040104e643688e9001501ee02983b70a9a03841928a0700f6280a08fc0cf00a60ea439683b7079a153407083250d4e280c29c84ff10de078412a40cf875618e2029c053023e06d41014053823e080c0e8839f0b660ca408f8203092614a4276831500a60f1c2f484b5138a0b444b5832702460154454876d0c9a03f2029c203023e0ca4249852900a604e44a681d1039e03bc1c7869507461d5c34186ad034e05343dc80cf0f6d0ca608f820306520e7c1db89c514120d9c1c843298406047c249894d05d20d2c1d1858085d30edc1a08a128407047c1748727094a080c2ac42e987d2047c255820386421572029c5b3095212244b684ed09de0c543888539090216ec1cc8203024603dc02980f905d2138a190c5b3076e22d41f5852909ba0ca419085bb11a10d9e28e83670f2d0fa61d583a90c610d062d983b7068214741f443eb8b660edc27884ed07d31c5410543338a0e25b216ac3a70c65021624682d5010a0cca1cfc3ab074618da1c3c3a30e910c7e1d5863484eb0eac3154239875608e42e54135826a077e2d9806f0d1224e208fc1cf03be102408f874504ea0c7c1db834a863f1d141a585b3041e271c2cb86ab0ed613341f5831f0b761a4c2a8853f09ee1a1c24f8667129203644cf877084eb1d1413a834b87461d6a13ac74504ea0eac32042758e8a1c2c107826106961a1c13a877107da069c1c38721066e127c2bf874e84eb0edc16a847d12920e7c2fa84f704ea14f21c3c3ed034e14621a5c3b710da21bc2768386823f047c3a1840707d2047c3a1840903be073c1a585b3041e271c2cb86ab0ed213341f5831f0d2616ec2a884f70a7e1a143338949093e03644cf876e880f0edc1a543e9823e09221a5c3a30eb10926124870886330eac31f424b83060cd43b783ed0789047e20481df039e115c08f8319078e03bc1a587390a1e14942cd854f02d603ec1078507139623a43408741034e1b4c4c9824b0296088424f825f14c90d2e1d18749066e143c22b85250b36101c1e2875507d20fb43ab84b90e250c6612e845706321444292859b0a9e05ac07d8507139623a43408741034e16d423a873e8633115c1d18511080e14943aa859b0fa21d5c10bc3ed0ca20d2c1e2411f8b66077c22b8409076e047c4e386ab099a0c7c18c86930b7616242c584f70a12147429f816b0b3a25241cd849f0a4a0b340dd8216899b0edc3ec83e0863316cc4e38319063e13342dd89ac823f191c26983770f4e147411d811e89a7073c0ef8511076e115c29285a10a86101c269851b13861d2c09a849f020e1e7426644d384761c12204c55d0be61d143a181df08ae1c9c38183b708120ddc28885250b42150c2528127116a0c6426945f38aba1bc42048377076e077c0e7862908ae0eac1d486310a22101c292872f0b42150c2f94409876e1022381c4ab0ab3156437f44098f4e102427b86228de30ea439944ab895618a61d4873489570ea411d86fc83bf1cf40ef86290d2a1cf41db83ab095618e2355c5b30a360f04349469587461d4a314c70304761d8a0efc73d07521cb20e8c3b7138a1f6450441cf83be07440e745978b6613b427883b7059e271c34941d18dd607441db84ab09d30eac31444ab8b66271c45a894b063e16ea116c31b108d077e27486e683a30e8c37741cf8dd60ea437441b58e8a124c4a680fa835708d40b1413990da13b411681d1039e04e40d581b50d2a077c29d41ab8b6621b411681cf09de13b424984a90e2212ac0d584e30b2e14e22bbc6f108ae1bda28cc20f04961c842b1849f0aee15fc28c4245848a1aaa124c2490c2117ce2d9851b13860f0429e849f03ce28bc49c45c38b6616fc0fe85c288f711ec294449984761c32151c74505461d8a1a4c5b3069217cc009447d876e13ec27a839b08fa1262095c3b70fb204aa200c5b308011e9e2d983b70f4e126203dc34700f61262104c5b304111e8e1cc848086bb0d743d144278c2e13b427b826b0e9614fc4fe839b0a5225e424984268fb30e4428e8973013626ea3e9c2350d2d13a611d86f8870f0e1c09a44758a361d2c29c825f093e092c27484748fa312e44e142ff892e0bfa164c5b301520b223ddc7bb09a21c2a3ddc23b0472184a3c0c7810f7515d604e89e8880f0fac515859b0aea0f141a5840689330edc29c42ed82be126417645bd891a25322d9c5bd048216ca3e3c7c704491f3e05687c712611ebe05687af12611a2e00b868a8f9b) (ReplayFast.packedGroup 6 0xcec1db886d0292271c37c812b0ee21aac30983ed00f20284106405588ae0eb4282833b00aa0ddc51f859b0a9e08d433380d9016e1aa434b886d0292083c1278675034e0d3202cc7c10c81011600b804500b20e9c3ad80bb8482182202cc0b10c8101163dd894d001601d400b804508ae02ec1d680b70676199c1db805912760ddc1668a3f0b36153c0b580c10a7e127c23c81bb01bb090430740c181b2141412f826f049a02e43c486e88177011400b80b18482172a022c00b135e1d3c30980170f7602ec06e80b101ee01141b5828709f2146c090822300f2030405c881081ef02dc3dd40b18f76002c309825f04d61be4022824d0ac615b411e8671016203ce28d82ac808b036402240dd90fe0b52062c6d50ee902c63dd8075001611a43b5844b0296088411384f9042602bc1b58783022102ae120823f0ba5029612085f0812302dc0c240758f76005c00587610c721d8c1d383810ea602dc19d83b7029224ec02c89c70ebe0b341bb86ab13661d7202cc33b12be199c1db8a3a80ab257c1db869f0161014e31c83a70ea501261d3875a808b0cec333403d807a0eb41d3872a807b18dc1d28630806b0d643e3833f067a05740a88012802f014c00b800b006a29a428281270f1e077a01ac01700a629a40298017024e0e0c1c9401b8506042200cc77d01921e043df82df05ca1ef200bc00b0676002c029801701ee03fc2828529007a006428e851b10fe196c1c9835d14e201e40f5884f05e2208400d8535050d006e1bc835f10b5006600c800b00a600f407c801701ee02b405280ff01561414294886d0a96006c1e385e9009203744e6853d00b20b9c157809b04da004c1ba81410532015401a804480ab02440fe81790cb219c412385d28037002c2828053002e03dc05580ad10da152c00c803d014a03fc29480e707260d7453882a505d6004c0a0814512760f2c1628287054614dc03a801b068228b200dc07908d2214c41f885d100620c400d8842807b002c029801701ee240c076800b0a0a014c00b80f7120603fc2948a7105d60e8200cc00b00a6005c07b80ff01561414294886d1166015417a82f3003e03cc27b84fb06720d3c092835d020a0dac029827f01ce195c1518537062205bc03c8469105a21243f68821018a040400c803c820b0d7429c82af0cb612fc03c8469105a0de43f68821018a1822079c5050a520bd402a886d116603cc538851d020a0f441e78201054614ec0ed8288820b147429e81d304de22da07fc5050a52049c1db85b905ce24ea07bc5050a5203dc19d83590c4a0bac2f440f7824e15ec07b82f505e60d641cb88b4802f002c28285290392127416e800b06760c0c005805303921414294849d061e0d741c980ab015a0cac13f8a710b22080c0b4865b020a146c43f807910aa2084429883105c2039c07980f5003e209c41687ed01fe031400b803c861f257c1c985050a520b762f4847900910726181832b00a6002c282852904fe039c18780ab05ba13dc28e851b10fe196c1c9835d14e201e442a88210b22080c42981c905c3200c170860301761ca20e4c0f5003e072441687ed0d1620c216ec00b061e0d6c2828529091e0c0c19d83cd078e17a4024805905b90f36005833b06b60c0c1c9810482df28b421e816f08dd0f0e3f680c91041074e1ba81d3055d0c3e00585050a52123c181830f12bd0d6e00585050a52123c1818347815a17e4187c3930bd201241878a0c8607014c0058127076e16e449d8303065e023c46042d588d211bc156c3c10b85077e32989a0826302b43d7835b058e00c44df405380a6002c53b85de820b14141638355015604c415b40538bbe002c056810500a6088c27f81df058d086e1d2873483bf0f1c1c9419d874a1d6a095c12b0d6d041608285de8223067c2d4819c80b302ac05285050262086c4808a7106ea0ca402c88b700da01bc08884c50a8100960cf819d004a16a2082c053001602b42288223044e00c427f84f900760b1c08283750725041604d8104829b02b41eb41358aee1be2029c0530bbd00d60ce8035033d04ae0a6868681b701b4037810d020e077c1a382f301f103460868a7280a7014c1db800b015a25d429e4053876e002c056822309fe13e406880530a71034605683590d8a0ab411c822280a714cc0f381348017036c005805302561cec35980d105a908960018224873f116c226866a81b704ac029800b07860e7c068c26b0f1e034428384f309da095c06d86170a76101c0918a5d011e0154454877b01f9061613586c314d206140fe812c870714741c143c382561572122c64106f618d2095c053001602de1db842680f70904305406b938a0f0c05b400b80d61bfc3a282450016141c2cf855d00a6002c03d83b7079a27140954409894a1c9a203c5b313fd0fae2d985be816b16cc05a43998b661e92084c5b302110e3e2d98786870f16cc3c5436b8b660daa1c1c5b30d490d9e2d9871c869716cc39143478b6624e21a0c5b30e2d0ca62d98718864f16cc33143258b6612b218fc5b311790c562d9847e85df16cc2f642e98b6617ba06bc5b301ad0abe2d98692854716cc2dd42818b66188213ac5b3070509c62d984c284ab16cc17742318b6608c205bc5b3016d08e62d98270828f16cc0a341c18b660702116c5b30d21082e2d982ae840716cc52042018b66)))) (q (q (q (ReplayFast.packedGroup 6 0x2ca05bc3e90811026e09388c103fa03844db4055802e06ac2e080aa804f0e641634017802e0134013800b0ef21d8c30981110df20154320871f0d0e0cec282894d12da19fc3b881a70d4615942aa857d016e06f202ac0550c81009e00b804d004e1d6c1d180f70e89009e3dd80170016009a026c04d0f76026c0678016809b090411a85e1002e026c3dd80d70a460ddc00582410c2a182c28385f101b225b4307804d12ce0fb42b9894081b309042e583ab0c09035e00582410c16034430a81010be202ac4a1812107ba013413e84b30b32100c30640d1846a09042f082410a0e172c25283ab0b3e1c9a067c00b015629544a18107116204b2050c339014103061c688fc814326941c683708137005c00587bb004e028412086090136090411a80170f760284282896d0016042c285860b0156178430780ad08a2250c52a822704460344150812304fa008c0ac84f909fa19440f1803b0f69028600580170f76009c120860907461812013c1271182252c496897d022a043445a8a4d01f2009c4b1409b87160ddc5378953015a041200bc00b002e141404d87790ec61dd437c851704ca028432083ad0e6a184c11986b7139623a434387710946069c50a40a18136005c050844900f21eec09280ad08a2088c1138215042600c406b803b0e6a1b942b088c10339028604d80a1024902961198612809b0994434855f11460ebc02640a1802e026c37c876300161de413280ad0c2608f42288227044619c4150814b0062053c10a8253081a035c2b98a5f0abe046a04dc1ab00ea026c052801700160284132810a816f052c48d89b5059a043a050c00b021602841bb833b12be259c053810f0ca60bac4a640a18a2214942db859b075e153c026c04d0499026e03d809b08ae1b5204dc017015a029404d837712bd026e28885250b36153c02282650b6e23341d7804d81b227a2022c00b0215005e00b87750df2002c3bc82650a2e1d8c0508744802f005c07d801706c603fc00b8045002e02dc06080cf009a026a060c01701f602dc00b80ed01fe033c06082650a1626e41d485b70b360ebc2a788cd0d4603640d2839d066a0f141f682350d52060c1a640ff846a1e62060c2350182177a076c01706c5033e005867681830ddc030831c816f1f4c00bc00b002e1de43b187750df21d1428b8265014302dc2b380a0816f16c4297899112e20ea424f876b0ee2180439a40a184ca145c46686a301b206941d183a90eb61cd429881830e9e1dc419b897107da0f142d5401781421b2c00b80cf07562842050c0170016026c050850b018202dc3a1826501da159c2d8852f132225c4252849f0e7e1d04300872681db233435180d9034a129439381830e82272c0d3837c816f005c04d80c1001602841bb837b009a28a405b874c809b0994285804d0ace16c4297899112e20fa41d5849f0c76180431e404d870a233406c83ab009a14c431b40c186ee1bac25b837b0dda02de29883b3120a013c486829506e502863a383890c29026e04d80a10a1626e42cd85990a9e21a405b874304ca1a8c2a28971034a1cfc3a084a507f217d439340b786320994456849f13721664434850b0a8a25c41d5863b0c7a18041f440a180161d1c1d58642813713a43754017802e01d6120860b08ae184200bc01700ea1eea00bc09b0016005c05080b70eee1d0c28889b9075209942cd87330b6e153c1d788cd0d4603640d2824b073902de28380b7018203961208604818326e42cc88690b36153c1d18265119a1a8c4518a1901b206941d78973072201842ae81830ead02de3a385110752149439b859b11d2085c3b940a180161d9439e876104ca151450c88ad0eba1d7c24f83a907f21c4c39640178016005c1248499143222b4513849f01420ea432340a18476030204dc50700161bac37b8135016e1bec1d483a30dd21bbc04d80a1002d030637e87050c021c1a05bc3890be10286093827311d21bd204dca19115a289c37a849f0c021bca03ac37704ba018609383870d9d01561d58744809b09143194049897612f40394017802e1c94373401784c2098a005c0170f7601d4024826b00161adc52a8218801701243dd80a1002e09ac00580b700aa29ac03a86870c961cd40608641009a1d6c0a1876b0f3e0244309809b10c219c4227846b023205b407280610ffd015625484890e22237c27c84f50f460962024c07500aa190407f804880ab01d4050868701fe1be43b1801700161414455864b12da1cd43b880550d6e04ac0d38131041e093c06c833b01da1ecc1d084a714e104c61f685630aca15b42aa857d081627ec171847681ff01d400b800b01fe1904282859f075a1cd2092c613022308cc35b40758f7601d400b826b0203295405540858a0a02141bb813080eb040403a80e7002e002c084c64b007901d60d58101048201d2080c07b02020292082c2350bc104060058017041e14143f381010212069c08241098a0a25b406e410586760edc333893b01b20b34127899d1235040612085d881ff005c19087ba81ef14142948493043503160188124818314143e640a180161c7c00b4075802e002c02a85ca80b311543ae40558a0a0ccc2948493068d005e00b80c4808b08d435a4017802e011402c8055074e1d6c11a86ac80ab002c00b87bb00ea011402c83ad0a0a015435b8735016e) (ReplayFast.packedGroup 6 0x3920f2c3ab0b9d0786510877683770cc4512828a837301c446341338442088c0168132836f10540c282208233007c08c846e834f19541d5879a8233275c1a98118834b1d9c3b9406385160a1c4be81d900c504660af811912b614b41588238830703540da80e282db125c2228420829b043411141418582044e1ca8112827f114415480b0819f01d4108888912ae22340b080ce826b069c2da412f8bba04d41554119936a0d9c20f84fd0769043627f81b881f30fc408c40f789e61e4a071c0d50415032e27c80ca81ab0fd40b640d184a21eb2058c255023d02360568955011a160c0db407b88c60fc40ad8a8512aa00bc469406b8cb6174405f405d842209e4283807a803f094c05785c103ea034400f805d027e02c2026c06b02aa2224026405d83ea094c0aa8925015e007c3ca88b900b903460aa88e3027e007e2eb81550336007c020881900ca13aa065c4ff0376199a026c06b01960132058c155034a206204bc4bf07d501ae058806b08c6056c52583f1150a141c4aa82790bca025c01784ff042600ec13881e5073502c6035846302b6292c1f88a850a0e146c3dd895504f2025c017823900760aa406a80b2811b0e64362810080d70114232806b03fe250c52a81070162031c108820701ae0cec071808788ca04b4043808d01f20682063ca5503fe11940c140b1895e271413681e109c901ae0588045009a01ac23280d0816302c4026806901ed02c602280b100d2031a068c0d103e205e2063c64b028102c6086804508ca00240588277061a0534097833b0726211441682c704b6031c32d8820821b043402640e587fa0392058c9c50a3612bc232875101610536056814d0c4901ee294807b0939080636f849c821b084407583fb07fa0432013c0ad004d07de04d822d044d06e6109809b087208e206ac51b06d610f4137826d01aa12fc0398123037107ae25185890b56138426740dd8a36077c2838221044614040ac80dc83bf13fc19f833d0411074e0fa81a2839b049c11b857a8373146c29c836b051612fc0fe82a280eb054c03a41b7918207d40d5c49d129906760ce86490c9d06761d583ad0efd05ce2a4892f0afd05be27981b882bb06dc2724141847618b2086c09b12ad02e604e810d0172088a080c11f02b2053c080413789fe0854089411f8442089c0548238820308e4164822281ef08ec1208173075617da068c2111112034413d888e81a30844444892704ad021611082230002117a03ac2130449016609b811e80a709a4494400980ea0024120816e80130404283807502ba014c2cf80f71256013402c858300121134068400992561d74306808500120e2439f40f780a6040403a815d00d20502029c10100a611241ab80aa80a701d402980f7089a0e0207bc63b075a1cba029c10100ea0574005844901ee06742268052833b0904306415d88920574176805882bb07340aa81f70b5d05161d980a0820301d411a815d028a1ac422686af089204042ef41419256013203ac1ab00ea1eec22486b90339042628d83c10a020b140dc407580ea0424022814103550746056852d0f5e0b1c19f81b482830504055410980ea042423082b1149606ac0a984490922161c09241098f7601340848449035602ac071c1ff1286038c0bc8121038212c42724109809a01a4084807483770edc04e853c828305044aa8279030b0aa4109809a824b08e4072c09b044501d607287bb030a01d4092845d03a206ec0ad837f02b6112412a894b00c222bc2ff83908377074403a844914f2277c24b81bb0ab90746092845d030a01d40e8815b0482174a0e8c0750892277c24b80b6824b04940c2807503a2056c11f866e83a3049403a844913be125c37841bb83760a3c0308905072107261a281b4837b169c13e41bb856a1754015857a830b06ec03a83f10a06112411a81bd083206120dec4170a5106ee03a844913be125c11a818587521aa206fc06d04d2037a092c92b00eb002c022852300e9034611d82410bf901d6068812500ea1a62092c12501a306140688449015629544a181ff020e05e413e820701ad03461b1804d001203420d2c01f03450676092804480eb011402681250b8201d20c2c23b09a1060e13e817980ca05c40d6416f93e618420b6c2a7083105ae04b80b282d300a401680fc82bb17ac32c4149877a0f920a2c6bf0d6905060ad814082870a1c1f181d107cd0506224841d0e1e04d61fa83f70135018e03182048263174c00c8660825704841dc83e4820307fc2338a5502020aea092c92d0892046e2f385a5071e077208cc3f50d1d044647f82f881ef03dc24983230ae20bea085c011000a059a082c33906e901661cf80590cd104061c7828a81ff257433d89e881f70cec36040f989ca10c429384e6813702bc04d40f78926137a06ec0a7068102ee4408942816310fc22083fb0b1d026e053801280eb08ec2ab404580ea011202ac957042208840a781590b82141c1a5805506520c9c1fc80a701ad01ee16780e280ab0d2c32e404583561b5400b8889029601ec022850b00aa03741f689a30d9215cc12f856912520694350405580aa02c42de83ad0482180a02ac0170f76255c05680e5015601541d180bb0a0e23a404d40ed86860ca2071c2110442223c071828101c304a406cc1fd0515035e108822102b2223c4ab80cf812a)) (q (ReplayFast.packedGroup 6 0xf6c1ef801903421354232800b002e1484140850112020a7418b401983221e0c21884e4802b02ac33880ab047a184a006c021001a00c407a801f004200340188015003208240d540198062141c017816502ce0d4409e846f0276002c02285210ce2025c0c4401586a6088c11c820b129a0aa424e400d8042259c00f8021083601fc00a801902b6003403c801c801b008400c814f0072106c057812502b60054006834f043e007c06e8033034207bc124888500b62532019c18d02e20a2c142812100ba09f200cc0150042003420d834f003e01fc10f814b0a0e00bc03e815300ca00644a6840f0a0214843cf8033015619c2019c18903d208f4019860e8033007c032802100fa0bfc035841b015e141c1f885010a36006421a806d1446076c35e406d853e049200cc1bf003101960d881b300ca01b4038828080fb012c00ec94d008a1dc40f5874e802b008401c841b003e02bc1ef828b050e023c0ec820502b6053c092894d01be0802004c4c1034a00540048851109a201c3f88301003a0b94106807c801300240de40158fd62164400883d030200242298014801b008400f820f08360d3c10f80a7015e141c2378469029e0494072800d0a520a7c168849c80ff070c03f4039804200e41108889044e084c0578125019e0a3c07d40cf8072088427f8a710041021e02d807e8073008406783930c9603dc0ad894314aa07fc096888b020e0cb40ef803909ca002c16384cb043e021a01cc02101ee053c0ac80cf024a00e414981df02b6141c232800b002e148430e40f7819e24ac06780210c96007c0858a0f0071006600c817f0261006639880190c1d033e07b8393019e056c03c846903c103de0678021009a0e4c104862e819f00841c9835d003e00e401880f5009611bc46e806b019d03d60a980bb8552049204bc46f02ce2374008824b048900e63c88020803f008400f821b017600e4444846d05da005a01cc0210436089c0578221042602ec444801f13961b740b7811901ee00e414580f5039500e627e84f903da07e401c809714b105be27f835508de00ec0b742298042089c44480fa83c3002c1ae84c110ba06960f081a48437008438f823b0042007c0af802f050a097c0a5846f0096062411b866c816f08c444a848705d20a2a010c0210b7a02da0f9c8850626121a0eec825002d069e0228612833b05c4039828505b21b840dc4199910a10a4243418f8a8e09c44734187856609c447b417d865e1a2401f83090881046e165848681d327d412340d18916253203ac8bf044d008603a888900420336495801680ef00e403b8288817719e40ee80d1044101d601080750176232a03ac075019a056c11f40cd80ea05f4010407580ea033408d802080eb008407480750a0e13640c3871b047d061e01080e902fb2534248808502af084400b40e9892a008203ac075004103360be802100d624b4066828b050e255c11181c301a202740ab8391013e03a42e785cd0b8e171400486d882af055c010417d8042250c496821f125602120bdc221042608620b5c02d0276140405a83f502cd055e03a828a80f701ec0bd817d0fbd01ee3eb8187106901d626d894c8043008403a81f3049e01ac1c8807b031e086a03ac02102d607cc1c8807481bf141c06f828102ae1b6a0b5c02102d602640d3407580f601d42e683ab0c3105ae2b7819c80f700243b8407580d60f0a017c561115e0a12010c50700f600241c8809f005e01d4035818f0442089c27c84fd004205aa0c7c18f0332033a03ac207005f01ec04f8391001200bc127804d00d620841e1809f0c1a181c30286110a1a0fbc51583370b3608a42c6402f80f60e4404c8075049e01340ad895504f2234c27f802f12c2125c10c81ef03fa19140a181210c4601ca127c0ab00f504b6032806d0259093624b82a712c107960c1832a82c3105c4a641578a52051c24e409988d20134237407b80f602641108889044e13f4469802f0213107400b40cf904208ac41f409789f21e843728097057e131a04cc07b0a0e0e4404f806b03ca0bb40ad8161019e081c30980d301860f0c059800f0132055c08481bd88a61dd2084c12907e204241268285115e06e40de8512849b265c102824b80e2076c28941e583ca0906440899a83cb0794035809f072201ec1e18241009509261fd844114460a7a122c167040a004409e806714b2144c28d85ac84670c14198407b84660914110822709f2084c4698391013e01ac010824900f608640f7861301a60a0c00d869b0942208c06487ee84930914123c889002d0916119815b0483055411fc0d7002d07960f2861a846711bc2b7829a841f104c4a6400d885a2404443800c8317187c30d417f8316083c0bf82328317062c0be87b1108211c441d420d82fa21020f3c20d07be0a2a0dec1e7037908ee0e2894c846f002c33786730cca1f2433440338c2218342ec80330be107862c981e084671b8c3ea422583421e0c142421b844e008446942198f0a0a1210bc02f0062089a107c7e90fba11c43f841eb8eea002c3b1849d0ef20be428a84a30dae07aa02cc4fb09ee0162106c08f11d5016e24e805b05f1008e0118041015e089a105c353029b0a940a6420983be0d5416382a5014e043410442079192232c113420380e2019c44589b083e3158401c822113a2089a072c4fd07f6) (ReplayFast.packedGroup 6 0x15436f805280470e544698005076202f4011836e80b308840cf821302ed013e1ca83c9009d014e07280eb042a084c0fb405189fe0854089404d829e01262348224808b062400e403b842e00ea020c957002d00e647685d1006d00ae479802b116900d61f383e3011e23cc183832e80670ccc034403180e2019c102402b877e0eec0e740278a0e291454381c8804b054c1f88012803f0acc00f40138a5603b4009402380de22da00ec0450ce1002e4408074800300040058241044d00060058001015222fc46480d90081006e444827c801b045406d400b801600042838393024e23041c880ad08a203f410b85290416071a005c001001a007400582a70161002e035800b0036030a005c00b034d006e00d800d00020074012806b00620ae414782910046034a012c0ad0299006e000801d0036089c05180e3048d0076000800d004e05840068001004e074443e8891013e006c00589f5017e018400e80ab009a00940eb81a2803b0cac00e40278566164405687af018a0b1a00dc00d0002006c0138415054e047a013c01b000201840068217001611bc234806b04120404148828f004e0554019802b05260a4400780110a0e0b4c0c38267042206ba019c00b08de0004006806b02020a4414780d30046030a013c46f0412018401380d3129a1234015c0990315009e113802381e20e8200dc00b0002003400d84111299006e237802705650036006801b00021f1404f800b00c201ac0588023001e03540ad81e50156007600e86128047107438783f707ea0b2200dc00d0ade003400089d701620014008806b0f8a008c44f80ef0016039c00a815b04f2118c2a38961111213e410c81c70056006c069860f0be218343098611026a1762015c4c1034a1fbc4258857104620140648050803b1d3c00e878c80470004030800b065615bc006401f808a007a006c00100c20032010c30503750036000800d0a0e1e3c00b401f8656045a00ec7750e6a0c6c3ad400b803a002c0008391072602b42bd892b0056082c15b828d1256160c283801f0fce1a7200fc92b015a15ec01582b70526049c2c1859100ee141c4b6893112b213e423988ab07a626540e3801f07ca2974221815c80170074000892b004202b43d7800b058d0086495801d0f960aca00ec01d004222140008391072602b43e78297024e172401a857b02d21eac1624021803a141c4b6800107220e4c495808d015a1f3c1ac81270af600d427b84fb067a05a41e9864b129a23741f2805f038e007c52c815d14b900764a68493001b000422880610ab9002e19e80310c960ada000c0210002008c10381fd08b10006283800d12da003400e80e900020074010800b029e014c02481a1042e00cc006850703be04941ff828d044a05e435d8059042210c401c405991760a12029c217051e0492024c00103fa06340a7815b0016085c00e800d0042141c092800f051a012402982110122148418a405380020084005814f042e049400781df021d012628384410092005c23d8052801700740068579048e0074000814f00160894000801d001606840a78159001a00cc010817903be049416d83f90a0e0a7c21b843b045e084434684868017003400580210002053c0ac82db0249002e00081fd03de06340e1814f02b20074019800d0042141c02c81df024a0ffc14f805b0016135c10880910485016e1ff829f02fa0afc039835502560e4a02cc48d05f900ce0aa81d2803b008400e8217006626d41108889044e084c13880fa806700840068001003a00cc0ef82c7003a085c0008155004200340ad814f024a0a3c0ef8469032e0fcc283821f04ce00e6243828512fe0e82019c3f307260d4c4a680e1044e094c4ab89550cfa053c0cb82ef08d203cc14281b9016d0076000800d00420fcc00e82210a8e13fc23483550442084c11380af024a13e427f88890726253424780330336135c0cc829f08f2111a019c0e103260674090828a803b000401081df06aa0084000814f02b204940078197001a0e4c070828b11c20d22005c88502350006006850712da0004444800d001627d400b400b844e008423781b70a8d0006006850712da003401080010062007407a8032800300e4010806b001a141c2bc89170002042c3c885bd08362534057809b00fe27ac20081f300b2259c1a7813b0016148202cc02f0af2110402c847906aa079c0d3823d026100e600680d108dd00ce2de869c803b245c006c00d1112089c0108221003a061400b401f89aa1b4200ec039001a008411380af0442084c092801f01c200cc0cd81ef003a016c09582d700e5016e0068228803f003444480cd001a088400f80cb0071007e00f8039001a22240318021044213fc1aa83db044e240c4f44033804200e4006822109fe0d5410984fd09f22224019805b03460a2c142821902420f6c0f1842b0f51016e0c981088067141c0f886c7050900760108039001a088427f835507be0f642ba8286801b008401c8507001a00540ac814f14aa07fc0ef8125003a00640d0846509b200cc16383e1043e161429a85208067003400a80390042141c00e859f128604840ad835307b6255c07f4019928604840ff8a55029e141c3c181e301e6031c10881c10031007601c8021001a005452a81ff02b2038445589430242053c09281df02b6141c20d8355043e))) (q (q (ReplayFast.packedGroup 5 0x8544ab800300020a1c0818530801300840ad8040800f00840e185610006000410f802d004600c400481d905060814047801d010a15bc012846d080a176c2bc8173000d00761c681428013008c018800300020a1c045812105020072003c46d07aa030400480070165008e0018001004200fc1418023005a011605980950a6100fe0f7800301c2056c0168001050e048403983bb014202cc04a81dc807b00a4142403b83b20a0c1028063011e052201ac22109f213fc113828b02f623b4009c01308450086010800300022224014c0b90a61008e0008507071a08241c680348043089c444800300020a1c00ec9030a61000e01e87cb0006014c01e803f008a25ac010801d044e255c111803b05f200a402b401d809a11b40118175031200b44b5801d051a011c05e815f0405007617c801d02be01fa011c001044213fc27c8022809b05ec0ad804c808b000c00082c1008a089c4ab8223042a013a022c001000600fc029803d00260154016821f008a00962838024808b087c01680130a0e01140a8834b072a097421b807b0039011623788dd0089004e2838051005a087c0a78013084a10cc0d04051834610bc0cd403f800600f4119803f044e255c11181c3042a00ec17c8295009f06d400b403f807a014c0018233009e25ac01f8051038600b417c828d008e02f40af803080a325ac444822109fe1b0201fc96b03de07d4500805102b6056402382f9011200fa028c96b0442014401d8110809f000c029803d0002141c28f82c30662013c02a81c3005a087c02d815f0b2a132202dc21f0a3e016c04240559112088401d816d002d013e0018001058607bc0fe80730002015400182c100a6013a001c0030f9600f202dc21f0a0e04e40b5850101260e5407c40038006005202bc6df0471000e029800300ae09e403c8469072a097409983c3034d015e000821509f213fc089405182f609340f7846900b1000e000805300a2088c110802d0006015a028c0010a3e014202bc51f06960e5410e4053807a00043e5805b00a60174236896b00ca015c111803b13c5015e000805d12d61f2c28380af014e060c02b80bd13aa05441014057854a042c15e805f1216015c2a840658002089c110812f015e00ec08682bd0376017e17b82f909361234043405d8582039408680ea80a7016c01e87cb00020ce4283820904160da44f280a700a6017405a821f12010176110812f042611a411281ef00b1014e160805280b7005401e87cb0002082410589e5014e016c02e815b029e08b4234822503de07f40e1805f0112065401b831f020a13d42ad405f85a20be202ec889025e005a02dc03d0002) (ReplayFast.packedGroup 4 0x862009c0010006001c09f80b10272005c1ca811d0072048c009846d03de09e403984f90bf60c4409b40058516000c00380b1000204e40028013800604fc0008017002a07bc0ad8058800b001c283800506da089a002c003000e02c400884d707ea00140078001027204fc1ca8013002e11b40f781fd032e09e412684f9026e0c2c13a4017801e147c0a040138916063c24181d5043e00940138484800f002400380028013000c2838157044602b400b825d072a1e3c00f40078066005a001c507000e24ac3f38003003a141c003859f00420a1400480010d3a030400940098006007414581210252001c1428507000200d40aa814f02b20024111834b003206b426c802304620eec05080d709120c945274023800600f400040098002000c00e8009050900760018007000207fc0fd801d0242073c1dd80a1125602144838530803b001c495800703f6000c0ff8001003a0a1c009c085001302742984007800600040108007139605540af802f08de012c004828b0312048401c81450566020441c822b10350026010823b000f000c0008007050a00244ab80288013000c00380210002087c01680090026054c02280bb0181004e0a28084801300b41458121007200040ad814f0696012428f8012800f001c00489570006000401d80070446)) (q (ReplayFast.packedGroup 3 0x1ada000c0030002010c005828a8007000411388bf051600040d482268003000c00080051296230428385290056003400380090dba0714123400780060014460894b03b2000408080e1000e003c1a1807304f200dc1dd82bd13c1002628388c10056252c0ec8061024e08140478083116a05242bd81cd06c20d9400d821f02d5001e00180051182252c0ec800112320404070800f068601cc01b83bb057a22d41ba8147063e13d4159855a800b000c0008005092a002409f815f0e02275c09c8221023e0a3427c8112800b001c4958007000a084413c8014800b000c00380b10022000409c813f000a005c009801502b6) (ReplayFast.packedGroup 0 0x8235014900063dd800102c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15705 : (runProg 6 (evenMask 217) (s15705,get4 s15705 0) p15705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h64 h69 h76 h91 h94 h100 h109 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s15705 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z7030,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1227,(R u121 Z2551 121),(R Z4837 u76 76)⟩,⟨(R u71 Z362 71),(R (R Z1630 u30 30) u64 64),(R Z2766 u125 125),(R (R Z5248 u36 36) u100 100)⟩,⟨(R u7 Z710 7),(R u7 Z1984 7),(R (R u121 Z2964 121) u125 125),(R (R Z5589 u36 36) u100 100)⟩,⟨Z980,Z2249,Z3803,(R Z5715 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7288,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1336 u92 92) u94 94),Z2612,(R (R Z4892 u76 76) u124 124)⟩,⟨Z452,Z1712,Z2826,Z5348⟩,⟨Z794,Z2064,(R (R Z3069 u91 91) u124 124),(R Z5648 u124 124)⟩,⟨(R Z1021 u92 92),(R (R (R u109 Z2346 109) u110 110) u125 125),Z3862,Z5796⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z7632,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u28 (R u27 Z1404 27) 28),Z2662,(R (R (R Z5000 u36 36) u100 100) u124 124)⟩,⟨(R (R Z544 u76 76) u91 91),Z1805,Z2872,(R Z5371 u124 124)⟩,⟨(R u65 Z851 65),(R u121 (R u109 Z2121 109) 121),(R Z3263 u125 125),(R (R Z5668 u36 36) u100 100)⟩,⟨Z1105,Z2435,(R Z4714 u124 124),Z6731⟩⟩,⟨⟨(R Z297 u69 69),(R u27 Z1554 27),Z2693,(R (R Z5127 u36 36) u100 100)⟩,⟨(R u109 Z635 109),Z1928,(R Z2926 u128 128),(R Z5415 u124 124)⟩,⟨Z910,Z2216,Z3591,(R (R Z5695 u36 36) u100 100)⟩,⟨(R u71 Z1171 71),(R (R Z2501 u110 110) u128 128),(R (R (R Z4787 u36 36) u76 76) u100 100),Z6837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7038,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1235,(R (R Z2582 u54 54) u58 58),(R (R (R Z4842 u36 36) u76 76) u100 100)⟩,⟨(R u71 Z366 71),(R (R Z1656 u94 94) u128 128),(R u126 Z2800 126),(R Z5266 u124 124)⟩,⟨(R u71 Z740 71),(R u71 Z2013 71),Z3018,(R (R Z5595 u36 36) u100 100)⟩,⟨(R u28 Z988 28),Z2258,Z3827,(R Z5752 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7421,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 (R u27 Z1344 27) 28),Z2645,(R (R Z4967 u36 36) u100 100)⟩,⟨Z483,Z1746,Z2853,(R (R Z5352 u36 36) u100 100)⟩,⟨Z804,Z2076,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z5654 u36 36) u100 100)⟩,⟨Z1046,(R u62 (R u46 Z2365 46) 62),Z3881,(R Z5858 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7813,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u28 Z1413 28),Z2666,Z5008⟩,⟨(R u28 Z554 28),(R Z1815 u100 100),Z2876,Z5378⟩,⟨Z859,(R u121 (R u109 Z2128 109) 121),Z3375,(R (R Z5673 u36 36) u100 100)⟩,⟨Z1121,(R u109 Z2440 109),(R Z4738 u76 76),Z6760⟩⟩,⟨⟨(R u71 Z328 71),Z1582,(R (R Z2713 u100 100) u124 124),(R (R Z5132 u36 36) u100 100)⟩,⟨Z653,Z1954,(R u57 Z2946 57),(R (R Z5521 u36 36) u100 100)⟩,⟨Z915,Z2223,Z3613,(R (R Z5699 u36 36) u100 100)⟩,⟨Z1182,Z2507,(R Z4796 u76 76),Z6872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7186,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1268 121),Z2598,(R (R (R Z4846 u36 36) u76 76) u100 100)⟩,⟨Z386,(R u65 Z1694 65),(R u126 Z2809 126),(R Z5296 u124 124)⟩,⟨(R u71 Z748 71),(R u71 Z2021 71),(R u57 (R u27 Z3022 27) 57),Z5610⟩,⟨Z1000,(R (R (R Z2292 u76 76) u100 100) u124 124),Z3833,Z5774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7562,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 (R u27 Z1396 27) 28),Z2652,(R (R Z4991 u36 36) u100 100)⟩,⟨(R Z487 u76 76),Z1758,Z2857,(R (R Z5358 u36 36) u100 100)⟩,⟨(R Z809 u76 76),(R Z2081 u100 100),(R (R Z3234 u61 61) u64 64),(R (R Z5659 u36 36) u100 100)⟩,⟨(R Z1072 u69 69),Z2407,Z3886,(R Z5869 u124 124)⟩⟩,⟨⟨⟨Z269,Z7832,Z269,Z269⟩,Z1484,Z2671,(R Z5019 u124 124)⟩,⟨(R u28 Z562 28),(R u109 Z1902 109),(R (R Z2902 u54 54) u64 64),(R Z5388 u124 124)⟩,⟨Z895,Z2171,Z3527,(R (R Z5679 u36 36) u100 100)⟩,⟨(R Z1128 u94 94),Z2446,(R Z4755 u76 76),Z6806⟩⟩,⟨⟨(R u71 Z332 71),Z1594,Z2735,(R (R (R Z5136 u36 36) u100 100) u124 124)⟩,⟨Z679,Z1962,(R u121 Z2952 121),(R (R Z5526 u36 36) u100 100)⟩,⟨Z950,Z2239,Z3756,(R (R (R Z5703 u36 36) u100 100) u124 124)⟩,⟨Z1215,(R u121 Z2535 121),(R (R (R Z4814 u36 36) u76 76) u100 100),Z6883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7267,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1280 121),Z2607,(R Z4864 u76 76)⟩,⟨(R u65 Z422 65),(R u65 Z1701 65),(R u126 Z2816 126),(R (R Z5340 u36 36) u100 100)⟩,⟨Z771,Z2030,(R u57 (R u27 Z3034 27) 57),Z5618⟩,⟨Z1012,(R u109 Z2336 109),Z3858,Z5778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 (R u27 Z1400 27) 28),Z2658,(R (R Z4996 u36 36) u100 100)⟩,⟨(R Z492 u76 76),(R Z1762 u100 100),Z2862,(R (R Z5362 u36 36) u100 100)⟩,⟨(R u65 Z843 65),(R u121 Z2112 121),(R (R Z3258 u125 125) u128 128),(R (R Z5663 u36 36) u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u109 Z2431 109),(R Z4306 u124 124),Z6478⟩⟩,⟨⟨⟨Z293,Z7848,Z293,Z293⟩,(R (R Z1496 u94 94) u125 125),Z2679,(R (R Z5076 u36 36) u100 100)⟩,⟨Z599,Z1909,Z2916,(R Z5406 u124 124)⟩,⟨Z904,(R Z2187 u110 110),Z3563,(R (R Z5690 u36 36) u100 100)⟩,⟨(R u71 Z1163 71),Z2485,(R (R (R Z4772 u36 36) u76 76) u100 100),Z6816⟩⟩,⟨⟨(R u7 Z338 7),(R Z1602 u91 91),Z2748,Z5237⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1972 u110 110),(R u121 Z2957 121),(R (R (R Z5530 u36 36) u100 100) u124 124)⟩,⟨(R u28 Z972 28),Z2243,Z3780,(R (R (R Z5707 u36 36) u100 100) u124 124)⟩,⟨Z1222,(R u121 Z2544 121),(R Z4829 u76 76),Z6912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7032,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1228,Z2556,(R (R (R Z4838 u36 36) u76 76) u100 100)⟩,⟨(R u71 Z363 71),Z1640,(R Z2767 u125 125),(R (R Z5251 u36 36) u100 100)⟩,⟨(R u71 Z733 71),(R u71 Z2007 71),(R u126 (R u121 Z2996 121) 126),(R (R Z5592 u36 36) u100 100)⟩,⟨(R u28 Z984 28),Z2252,Z3805,(R Z5736 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7289,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1337 u92 92) u94 94),Z2640,(R (R Z4899 u76 76) u124 124)⟩,⟨Z472,Z1729,Z2827,Z5349⟩,⟨Z798,Z2070,(R u28 Z3091 28),Z5649⟩,⟨(R Z1022 u92 92),(R u62 (R u46 Z2360 46) 62),Z3864,(R Z5800 u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z7683,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u28 Z1406 28),Z2663,(R (R Z5001 u36 36) u100 100)⟩,⟨(R u28 Z549 28),Z1808,Z2873,Z5372⟩,⟨(R u65 Z853 65),(R u121 Z2123 121),Z3335,(R (R Z5669 u36 36) u100 100)⟩,⟨Z1114,Z2437,(R Z4730 u124 124),Z6733⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1560 27),Z2696,(R (R Z5128 u36 36) u100 100)⟩,⟨(R u109 Z641 109),Z1931,(R Z2928 u128 128),Z5416⟩,⟨Z911,Z2220,Z3593,(R (R (R Z5696 u36 36) u100 100) u124 124)⟩,⟨(R u71 Z1172 71),(R (R Z2503 u110 110) u128 128),(R Z4792 u76 76),Z6857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7049,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2585 u54 54) u58 58),(R (R (R Z4843 u36 36) u76 76) u100 100)⟩,⟨(R u71 Z368 71),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u126 Z2803 126),(R Z5275 u124 124)⟩,⟨(R u71 Z742 71),(R u71 Z2016 71),(R u57 Z3019 57),(R (R (R Z5596 u36 36) u100 100) u124 124)⟩,⟨(R u28 Z990 28),Z2261,Z3828,Z5755⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7459,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 (R u27 Z1349 27) 28),Z2646,(R (R Z4979 u36 36) u100 100)⟩,⟨Z484,Z1755,Z2854,(R (R Z5353 u36 36) u100 100)⟩,⟨(R Z805 u76 76),(R Z2077 u100 100),Z3211,(R (R Z5656 u36 36) u100 100)⟩,⟨Z1053,(R u62 (R u46 Z2367 46) 62),Z3882,(R Z5864 u124 124)⟩⟩,⟨⟨⟨Z247,Z7814,Z247,Z247⟩,(R (R Z1469 u30 30) u61 61),Z2667,(R Z5010 u124 124)⟩,⟨(R u28 Z556 28),(R Z1816 u100 100),Z2877,Z5379⟩,⟨Z864,(R u46 Z2141 46),Z3378,(R (R Z5676 u36 36) u100 100)⟩,⟨(R Z1123 u94 94),(R u109 Z2441 109),(R (R (R Z4739 u36 36) u76 76) u100 100),Z6789⟩⟩,⟨⟨(R u71 Z329 71),Z1583,(R (R Z2716 u100 100) u124 124),(R (R Z5133 u36 36) u100 100)⟩,⟨Z654,Z1956,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5522 u36 36) u100 100)⟩,⟨Z916,Z2236,Z3619,(R (R (R Z5700 u36 36) u100 100) u124 124)⟩,⟨Z1197,(R u57 Z2509 57),(R (R Z4797 u76 76) u124 124),Z6877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z7198,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1270 121),Z2599,(R (R (R (R Z4847 u36 36) u76 76) u100 100) u124 124)⟩,⟨(R u65 Z415 65),(R u65 Z1695 65),(R u126 Z2812 126),Z5307⟩,⟨(R u71 Z749 71),(R u71 Z2022 71),(R u57 Z3029 57),Z5613⟩,⟨Z1003,(R (R (R Z2293 u76 76) u100 100) u124 124),Z3835,Z5775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7576,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 (R u27 Z1397 27) 28),Z2655,(R (R Z4992 u36 36) u100 100)⟩,⟨(R Z488 u76 76),(R Z1759 u100 100),Z2858,(R (R Z5359 u36 36) u100 100)⟩,⟨(R Z810 u76 76),(R Z2082 u100 100),Z3255,(R (R Z5660 u36 36) u100 100)⟩,⟨(R Z1074 u69 69),(R u109 Z2428 109),(R (R (R Z4002 u36 36) u76 76) u100 100),(R Z5871 u124 124)⟩⟩,⟨⟨⟨Z287,Z7838,Z287,Z287⟩,Z1485,Z2673,(R Z5040 u124 124)⟩,⟨(R u28 Z563 28),Z1903,(R (R Z2904 u54 54) u64 64),Z5397⟩,⟨Z899,Z2177,Z3528,(R (R Z5687 u36 36) u100 100)⟩,⟨(R u7 Z1141 7),Z2452,(R (R (R Z4756 u36 36) u76 76) u100 100),Z6807⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1595,(R (R Z2740 u54 54) u61 61),(R (R Z5137 u36 36) u100 100)⟩,⟨Z683,Z1966,(R u121 Z2953 121),(R (R Z5527 u36 36) u100 100)⟩,⟨(R Z964 u91 91),Z2240,Z3775,(R (R Z5704 u36 36) u100 100)⟩,⟨Z1217,(R u121 Z2538 121),(R Z4825 u76 76),Z6897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7270,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1282 u91 91),Z2608,(R (R Z4866 u76 76) u124 124)⟩,⟨(R u65 Z424 65),(R u65 Z1703 65),(R u126 Z2818 126),Z5342⟩,⟨Z779,Z2044,(R u121 Z3055 121),Z5632⟩,⟨(R Z1017 u92 92),(R (R (R u109 Z2342 109) u110 110) u125 125),Z3859,(R Z5784 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7621,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 (R u27 Z1401 27) 28),Z2659,(R (R Z4997 u36 36) u100 100)⟩,⟨(R u27 Z503 27),(R Z1764 u100 100),Z2863,Z5363⟩,⟨(R u65 Z845 65),(R u121 (R u109 Z2115 109) 121),(R (R Z3259 u125 125) u128 128),(R (R Z5665 u36 36) u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),Z2432,Z4310,Z6723⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7849,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1497 u94 94) u125 125),Z2681,Z5085⟩,⟨Z628,(R u109 Z1914 109),Z2917,Z5412⟩,⟨Z905,(R Z2188 u110 110),Z3566,(R (R (R Z5691 u36 36) u100 100) u124 124)⟩,⟨(R u71 Z1165 71),Z2487,(R Z4774 u76 76),Z6817⟩⟩,⟨⟨(R u7 Z339 7),(R Z1604 u91 91),Z2749,Z5240⟩,⟨(R (R Z703 u94 94) u110 110),(R Z1974 u110 110),(R u121 Z2961 121),(R (R Z5531 u36 36) u100 100)⟩,⟨(R u28 Z975 28),Z2245,Z3783,Z5710⟩,⟨Z1223,(R u121 Z2547 121),(R Z4831 u76 76),Z6928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7033,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1231,Z2560,(R (R (R Z4839 u36 36) u76 76) u100 100)⟩,⟨(R u71 Z364 71),(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2770 u125 125),(R (R Z5255 u36 36) u100 100)⟩,⟨(R u71 Z736 71),(R u71 Z2010 71),(R u126 (R u121 Z2997 121) 126),(R (R Z5593 u36 36) u100 100)⟩,⟨(R u28 Z985 28),Z2254,Z3806,(R Z5745 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7303,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1339 u94 94),Z2642,(R (R Z4925 u36 36) u100 100)⟩,⟨Z473,Z1743,Z2830,(R Z5350 u124 124)⟩,⟨Z799,Z2071,(R (R Z3092 u58 58) u64 64),(R Z5652 u124 124)⟩,⟨Z1023,(R u62 (R u46 Z2362 46) 62),Z3875,(R Z5841 u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z7792,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u28 Z1407 28),Z2664,Z5002⟩,⟨Z551,(R Z1813 u100 100),Z2874,Z5373⟩,⟨(R u65 Z854 65),(R u121 Z2125 121),Z3353,(R (R (R Z5670 u36 36) u100 100) u124 124)⟩,⟨Z1115,(R u109 Z2438 109),(R Z4734 u76 76),Z6744⟩⟩,⟨⟨(R u71 Z321 71),(R u27 Z1566 27),Z2699,(R (R Z5129 u36 36) u100 100)⟩,⟨(R Z646 u69 69),Z1937,(R Z2929 u128 128),(R Z5417 u124 124)⟩,⟨Z912,Z2221,Z3594,(R (R Z5697 u36 36) u100 100)⟩,⟨(R u71 Z1174 71),(R (R Z2504 u110 110) u128 128),(R Z4793 u76 76),Z6858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),(R (R Z2586 u54 54) u58 58),(R (R (R Z4844 u36 36) u76 76) u100 100)⟩,⟨(R u71 Z369 71),(R u65 Z1689 65),(R u126 Z2806 126),Z5276⟩,⟨(R u71 Z745 71),(R u71 Z2018 71),(R u57 Z3020 57),(R (R Z5597 u36 36) u100 100)⟩,⟨Z997,Z2269,Z3829,(R Z5759 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7484,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z1358 27),Z2647,Z4980⟩,⟨Z485,Z1756,Z2855,(R (R Z5356 u36 36) u100 100)⟩,⟨(R Z806 u76 76),(R Z2078 u100 100),(R (R Z3232 u61 61) u64 64),(R (R Z5657 u36 36) u100 100)⟩,⟨Z1060,(R u62 (R u46 Z2368 46) 62),Z3883,(R Z5866 u124 124)⟩⟩,⟨⟨⟨Z267,Z7817,Z267,Z267⟩,(R (R Z1470 u30 30) u61 61),Z2668,Z5014⟩,⟨(R u28 Z558 28),Z1871,(R (R Z2899 u54 54) u64 64),(R Z5380 u124 124)⟩,⟨Z882,(R u46 Z2154 46),Z3471,(R (R Z5677 u36 36) u100 100)⟩,⟨(R Z1124 u94 94),(R u109 Z2443 109),(R Z4747 u76 76),Z6793⟩⟩,⟨⟨(R u71 Z330 71),Z1588,(R (R Z2717 u100 100) u124 124),(R (R Z5134 u36 36) u100 100)⟩,⟨Z657,Z1957,(R u121 Z2949 121),(R (R Z5523 u36 36) u100 100)⟩,⟨(R u27 Z926 27),Z2237,Z3620,(R (R Z5701 u36 36) u100 100)⟩,⟨Z1210,(R u57 Z2512 57),(R Z4798 u76 76),Z6879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7200,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1271 121),Z2602,(R (R (R Z4848 u36 36) u76 76) u100 100)⟩,⟨(R u65 Z418 65),(R u65 Z1698 65),(R u126 Z2813 126),(R Z5312 u124 124)⟩,⟨(R u71 Z751 71),(R u71 Z2023 71),(R u57 Z3030 57),Z5614⟩,⟨Z1008,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3837,Z5776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7584,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 (R u27 Z1398 27) 28),Z2656,(R (R Z4993 u36 36) u100 100)⟩,⟨(R Z489 u76 76),(R Z1760 u100 100),Z2859,(R (R Z5360 u36 36) u100 100)⟩,⟨(R u1 Z817 1),Z2083,Z3256,(R (R (R Z5661 u36 36) u100 100) u124 124)⟩,⟨(R Z1075 u69 69),(R u109 Z2429 109),(R (R Z4042 u76 76) u124 124),(R Z5872 u124 124)⟩⟩,⟨⟨⟨Z288,Z7844,Z288,Z288⟩,Z1487,Z2675,(R Z5052 u124 124)⟩,⟨(R u28 Z565 28),(R u109 Z1905 109),Z2905,(R Z5401 u124 124)⟩,⟨Z901,(R Z2183 u110 110),Z3531,(R (R Z5688 u36 36) u100 100)⟩,⟨(R u71 Z1158 71),Z2454,(R (R Z4766 u76 76) u124 124),Z6812⟩⟩,⟨⟨Z334,(R Z1600 u91 91),(R (R Z2741 u54 54) u61 61),(R (R Z5196 u36 36) u100 100)⟩,⟨Z689,Z1969,(R u121 Z2955 121),(R (R Z5528 u36 36) u100 100)⟩,⟨(R Z967 u91 91),Z2241,Z3776,(R (R (R Z5705 u36 36) u100 100) u124 124)⟩,⟨Z1219,(R u121 Z2541 121),(R (R (R Z4826 u36 36) u76 76) u100 100),Z6909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7278,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1313 u30 30) u58 58),Z2610,(R Z4883 u76 76)⟩,⟨(R u65 Z430 65),(R u65 Z1704 65),Z2821,Z5345⟩,⟨Z787,(R Z2052 u36 36),(R u121 Z3056 121),Z5634⟩,⟨(R Z1018 u92 92),(R (R (R u109 Z2344 109) u110 110) u125 125),Z3860,(R Z5786 u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z7626,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u28 (R u27 Z1402 27) 28),Z2660,(R (R Z4998 u36 36) u100 100)⟩,⟨(R (R Z540 u76 76) u91 91),Z1802,Z2864,Z5366⟩,⟨(R u65 Z847 65),(R u121 Z2117 121),(R (R Z3260 u125 125) u128 128),(R (R Z5666 u36 36) u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2433,(R (R (R Z4506 u36 36) u100 100) u124 124),Z6725⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7851,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1498 u94 94) u125 125),Z2684,(R Z5086 u124 124)⟩,⟨(R u109 Z629 109),(R Z1920 u69 69),Z2920,(R Z5413 u124 124)⟩,⟨Z907,Z2189,Z3568,(R (R Z5693 u36 36) u100 100)⟩,⟨(R u71 Z1167 71),Z2489,(R (R Z4782 u76 76) u124 124),Z6827⟩⟩,⟨⟨(R u7 Z341 7),(R Z1605 u91 91),Z2757,Z5243⟩,⟨(R (R Z704 u94 94) u110 110),(R Z1975 u110 110),(R u121 Z2962 121),(R (R Z5587 u36 36) u100 100)⟩,⟨(R u28 Z978 28),Z2246,Z3800,Z5711⟩,⟨Z1225,(R u121 Z2548 121),(R Z4832 u76 76),Z6942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z7036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1232,(R (R Z2581 u54 54) u58 58),(R (R (R Z4840 u36 36) u76 76) u100 100)⟩,⟨(R u71 Z365 71),(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2771 u125 125),(R (R (R Z5256 u36 36) u100 100) u124 124)⟩,⟨(R u71 Z739 71),(R u71 Z2012 71),(R u126 (R u121 Z2998 121) 126),(R (R Z5594 u36 36) u100 100)⟩,⟨(R u28 Z987 28),Z2255,Z3809,(R Z5748 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7393,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1340 u92 92) u94 94),Z2644,(R (R Z4940 u36 36) u100 100)⟩,⟨Z476,Z1744,Z2836,Z5351⟩,⟨Z800,Z2072,(R u126 Z3204 126),(R (R Z5653 u36 36) u100 100)⟩,⟨Z1032,(R u62 (R u46 Z2364 46) 62),Z3880,(R Z5848 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7808,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u28 Z1410 28),Z2665,Z5005⟩,⟨(R u28 Z552 28),(R Z1814 u100 100),Z2875,Z5375⟩,⟨(R u65 Z856 65),(R u121 (R u109 Z2126 109) 121),Z3359,(R (R Z5671 u36 36) u100 100)⟩,⟨Z1118,(R u109 Z2439 109),(R Z4737 u76 76),Z6749⟩⟩,⟨⟨(R u71 Z322 71),Z1581,Z2705,(R (R Z5131 u36 36) u100 100)⟩,⟨Z652,Z1953,(R Z2930 u128 128),(R (R Z5509 u36 36) u100 100)⟩,⟨Z913,Z2222,Z3596,(R (R Z5698 u36 36) u100 100)⟩,⟨(R u71 Z1175 71),(R (R Z2506 u110 110) u128 128),(R Z4795 u76 76),Z6869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7078,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2593,(R (R (R Z4845 u36 36) u76 76) u100 100)⟩,⟨(R u71 Z370 71),(R u65 Z1692 65),(R u126 Z2807 126),(R Z5283 u124 124)⟩,⟨(R u71 Z746 71),(R u71 Z2019 71),(R u57 Z3021 57),Z5601⟩,⟨Z999,(R (R Z2289 u100 100) u124 124),Z3830,(R Z5772 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7499,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 (R u27 Z1395 27) 28),Z2649,Z4984⟩,⟨Z486,Z1757,Z2856,(R (R Z5357 u36 36) u100 100)⟩,⟨(R Z807 u76 76),(R Z2079 u100 100),(R (R Z3233 u61 61) u64 64),(R (R Z5658 u36 36) u100 100)⟩,⟨(R Z1070 u69 69),Z2401,Z3884,(R Z5868 u124 124)⟩⟩,⟨⟨⟨Z268,Z7828,Z268,Z268⟩,(R (R Z1472 u30 30) u61 61),Z2670,Z5017⟩,⟨(R u28 Z560 28),(R u109 Z1899 109),(R (R Z2900 u54 54) u64 64),Z5381⟩,⟨Z892,Z2166,Z3524,(R (R (R Z5678 u36 36) u100 100) u124 124)⟩,⟨(R Z1126 u94 94),Z2444,(R (R Z4749 u76 76) u124 124),Z6804⟩⟩,⟨⟨(R u71 Z331 71),Z1589,(R (R Z2718 u100 100) u124 124),(R (R Z5135 u36 36) u100 100)⟩,⟨Z663,Z1960,(R u121 Z2951 121),(R (R Z5525 u36 36) u100 100)⟩,⟨Z947,Z2238,Z3691,(R (R Z5702 u36 36) u100 100)⟩,⟨Z1213,(R u57 Z2518 57),(R Z4813 u76 76),Z6880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7266,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1279 121),Z2605,(R (R Z4857 u76 76) u124 124)⟩,⟨(R u65 Z421 65),(R u65 Z1700 65),(R u126 Z2815 126),(R (R Z5328 u36 36) u100 100)⟩,⟨Z758,Z2024,(R u57 (R u27 Z3031 27) 57),(R Z5615 u124 124)⟩,⟨Z1009,(R u109 Z2334 109),Z3854,(R Z5777 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7586,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 (R u27 Z1399 27) 28),Z2657,(R (R Z4995 u36 36) u100 100)⟩,⟨(R Z490 u76 76),(R Z1761 u100 100),Z2860,(R (R (R Z5361 u36 36) u100 100) u124 124)⟩,⟨(R u65 Z840 65),(R u57 Z2086 57),Z3257,(R (R Z5662 u36 36) u100 100)⟩,⟨Z1082,(R u109 Z2430 109),(R Z4246 u124 124),Z6386⟩⟩,⟨⟨⟨Z289,Z7845,Z289,Z289⟩,(R (R Z1495 u94 94) u125 125),Z2677,Z5075⟩,⟨(R u28 Z566 28),(R u109 Z1908 109),Z2908,Z5404⟩,⟨Z903,(R Z2185 u110 110),Z3534,(R (R Z5689 u36 36) u100 100)⟩,⟨(R u71 Z1161 71),Z2463,(R Z4771 u76 76),Z6814⟩⟩,⟨⟨(R u7 Z335 7),(R Z1601 u91 91),(R (R Z2744 u54 54) u61 61),Z5207⟩,⟨(R (R Z701 u94 94) u110 110),(R Z1971 u110 110),(R u121 Z2956 121),(R (R Z5529 u36 36) u100 100)⟩,⟨(R Z969 u91 91),Z2242,Z3778,(R (R Z5706 u36 36) u100 100)⟩,⟨Z1221,(R u121 Z2542 121),(R Z4828 u76 76),Z6911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7283,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1322,Z2611,(R (R Z4887 u76 76) u124 124)⟩,⟨Z440,Z1706,Z2825,Z5346⟩,⟨Z788,Z2058,(R u121 Z3058 121),(R Z5636 u124 124)⟩,⟨(R Z1020 u92 92),(R (R (R u109 Z2345 109) u110 110) u125 125),Z3861,(R Z5788 u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z7628,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u28 (R u27 Z1403 27) 28),Z2661,(R (R Z4999 u36 36) u100 100)⟩,⟨(R (R Z543 u76 76) u91 91),Z1803,Z2868,Z5370⟩,⟨(R u65 Z849 65),(R u121 Z2119 121),(R (R Z3261 u125 125) u128 128),(R (R Z5667 u36 36) u100 100)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2434,(R Z4582 u124 124),Z6726⟩⟩,⟨⟨(R Z296 u69 69),Z1553,(R Z2692 u36 36),(R Z5125 u124 124)⟩,⟨Z631,Z1925,(R Z2925 u128 128),Z5414⟩,⟨Z908,Z2207,Z3589,(R (R Z5694 u36 36) u100 100)⟩,⟨(R u71 Z1169 71),Z2498,(R Z4786 u76 76),Z6835⟩⟩,⟨⟨(R u71 Z361 71),Z1606,Z2761,Z5246⟩,⟨(R u7 Z707 7),(R Z1976 u110 110),(R u121 Z2963 121),(R (R Z5588 u36 36) u100 100)⟩,⟨(R u28 Z979 28),Z2248,Z3801,Z5713⟩,⟨Z1226,(R u121 Z2550 121),(R (R Z4836 u76 76) u124 124),Z6969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15705 ok15705)
