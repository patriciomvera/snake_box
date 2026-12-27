import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19035 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134702523875376) (lf 155653) (lf 155653)) (node (lf 11732417495893935505438) (lf 7674728331454972461094) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 69825364451407) (lf 3293511)) (node (node (lf 11879587985) (lf 8560036922513145774088) (lf 11879587985) (lf 11879587985)) (node (lf 117111747289221) (lf 999913472794493008) (lf 117111747289221) (lf 117111747289221)) (lf 61029808365607) (lf 119859250413626)) (node (node (lf 1026915284114751620) (lf 7453250294686092181516) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 981897982156300482) (lf 16040911023) (lf 105565599039546)) (node (node (lf 7449468967) (lf 7010501426313609642016) (lf 7449468967) (lf 7449468967)) (lf 1745107) (lf 1153061708313116862) (lf 139653010145376))) (node (node (node (lf 11074084997) (lf 1103509465343000646) (lf 11074084997) (lf 11074084997)) (node (lf 106115691323553) (lf 8560199070791429079082) (lf 106115691323553) (lf 106115691323553)) (lf 53332689952801) (lf 3440987)) (node (node (lf 153937533730836) (lf 7453340364479616499720) (lf 153937533730836) (lf 153937533730836)) (lf 15503794375) (lf 1044962122311188646) (lf 125358016593996)) (node (node (lf 7046750217) (lf 7305631310497920057364) (lf 7046750217) (lf 7046750217)) (lf 8707854109071898132676) (lf 2007267) (lf 9371981922920320254016)) (node (node (lf 4362477613) (lf 8191264183819008819232) (lf 4362477613) (lf 4362477613)) (lf 9003002017000365523092) (lf 3293453) (lf 1103486371437723656))) (node (node (node (lf 1206988890464952324) (lf 828743704423596040) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 5033746499) (lf 891820490707484740) (lf 5033746499) (lf 5033746499)) (lf 6913040483) (lf 3482023)) (node (node (lf 4362346513) (lf 936823495189987336) (lf 4362346513) (lf 4362346513)) (lf 44535120437257) (lf 136904835915977) (lf 1835104)) (node (node (lf 11745452195) (lf 7674611227969055965204) (lf 11745452195) (lf 11745452195)) (lf 7449862223) (lf 206716307161176) (lf 126457259802696)) (node (node (lf 12550824099) (lf 8191147092427720228900) (lf 12550824099) (lf 12550824099)) (lf 8120901705) (lf 3211559) (lf 1103472078591655956))) (node (node (node (lf 2214731789) (lf 6493992579054663139336) (lf 2214731789) (lf 2214731789)) (node (lf 97926090784102505085681668) (lf 8560199081786545356862) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13134568224772871192612) (lf 3506557)) (node (node (lf 11476983971) (lf 7453151215494289850380) (lf 11476983971) (lf 11476983971)) (lf 114912455598217) (lf 129757540335786) (lf 8265096202707324796972)) (node (node (lf 103915460010125) (lf 8191291198819703324692) (lf 103915460010125) (lf 103915460010125)) (lf 12396644407632502259728) (lf 2007277) (lf 9371954912317672259668)) (node (node (lf 34638576050203) (lf 828759099599880230) (lf 34638576050203) (lf 34638576050203)) (lf 1810525) (lf 3359035) (lf 1103509462792863776)))) (node (node (node (node (lf 1597573) (lf 1103496269726875696) (lf 1597573) (lf 1597573)) (node (lf 17114341567) (lf 8560181054193896308774) (lf 17114341567) (lf 17114341567)) (lf 15101321435) (lf 3195211)) (node (node (lf 1812111379) (lf 7231916385199915925512) (lf 1812111379) (lf 1812111379)) (lf 7822338331541218279556) (lf 108203214755541699262988326) (lf 112163071557696)) (node (node (lf 1368103) (lf 7453340366678639755276) (lf 1368103) (lf 1368103)) (lf 42336231399437) (lf 140203773452463) (lf 119859250413626)) (node (node (lf 12819243183) (lf 828753601639006240) (lf 12819243183) (lf 12819243183)) (lf 1728707) (lf 17249067201) (lf 136354743648356))) (node (node (node (lf 13221601413) (lf 134705073340504) (lf 13221601413) (lf 13221601413)) (node (lf 141300197695665) (lf 909828291610361904) (lf 141300197695665) (lf 141300197695665)) (lf 12986944727638820388896) (lf 3408225)) (node (node (lf 1270064576834289691) (lf 7674728314962298044424) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 44535120453701) (lf 66527500755045) (lf 123159530176596)) (node (node (lf 7046832137) (lf 6125057704176870785044) (lf 7046832137) (lf 7046832137)) (lf 8707854107422429315212) (lf 1859763) (lf 112163608428616)) (node (node (lf 106114751766673) (lf 7305658340891777351716) (lf 106114751766673) (lf 106114751766673)) (lf 1728711) (lf 3244303) (lf 1103496267042521096))) (node (node (node (lf 112711552868493) (lf 7453151213295266594824) (lf 112711552868493) (lf 112711552868493)) (node (lf 15235326147) (lf 936857586492899398) (lf 15235326147) (lf 15235326147)) (lf 15369789603) (lf 3408249)) (node (node (lf 12886220944) (lf 1044909887320686600) (lf 12886220944) (lf 12886220944)) (lf 57730333810761) (lf 128108541542600) (lf 1884262)) (node (node (lf 1417261) (lf 792714904183635988) (lf 1417261) (lf 1417261)) (lf 16040730831) (lf 140754200461496) (lf 116561923440716)) (node (node (lf 20669825044) (lf 1044936279626416164) (lf 20669825044) (lf 20669825044)) (lf 122610379350219) (lf 3457321) (lf 1103489670777962516))) (node (node (node (lf 3288473609) (lf 7453223270889304653832) (lf 3288473609) (lf 3288473609)) (node (lf 112713432342723) (lf 936856480538820676) (lf 112713432342723) (lf 112713432342723)) (lf 130307766132933) (lf 3408255)) (node (node (lf 15235113123) (lf 8559955859918876213260) (lf 15235113123) (lf 15235113123)) (lf 936859236700815496) (lf 7315497005) (lf 8412724198492798189612)) (node (node (lf 8707709976289488486540) (lf 6051252716781923729434) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 123709085556937) (lf 1941693) (lf 9150621005030519259220)) (node (node (lf 102816351084699) (lf 8560081975002093977638) (lf 102816351084699) (lf 102816351084699)) (lf 6510321749) (lf 3277119) (lf 134702523777060)))) (node (node (node (node (lf 872488965) (lf 134703463465030) (lf 872488965) (lf 872488965)) (node (lf 1144019871287689390) (lf 1044926379995103270) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 140202833862863) (lf 3244369)) (node (node (lf 14228299908) (lf 792708307113869320) (lf 14228299908) (lf 14228299908)) (lf 8412670172896167501956) (lf 131407277777063) (lf 126456722931776)) (node (node (lf 15503515811) (lf 5903651739295679725588) (lf 15503515811) (lf 15503515811)) (lf 130306155323595) (lf 974931) (lf 126456320278586)) (node (node (lf 16040452267) (lf 7453277327278972731424) (lf 16040452267) (lf 16040452267)) (lf 48933972254741) (lf 3195139) (lf 1103458883646619656))) (node (node (node (lf 1122313) (lf 6051162634893771505672) (lf 1122313) (lf 1122313)) (node (lf 9445602264933595545760) (lf 855780692129726512) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141302345375905) (lf 3391845)) (node (node (lf 2214846491) (lf 7674737322161552801800) (lf 2214846491) (lf 2214846491)) (lf 48933703852103) (lf 8121032807) (lf 136353669906516)) (node (node (lf 1400875) (lf 7674584206371291693076) (lf 1400875) (lf 1400875)) (lf 5436465223) (lf 2007269) (lf 9371900862525073948744)) (node (node (lf 105564995960976) (lf 7453250307880231714852) (lf 105564995960976) (lf 105564995960976)) (lf 66526963769429) (lf 3408153) (lf 1103512759717183496))) (node (node (node (lf 385055) (lf 8781316786604770230280) (lf 385055) (lf 385055)) (node (lf 8338874188302428700867) (lf 111063023157322) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859779) (lf 3506553)) (node (node (lf 1335331) (lf 6051198665889813790732) (lf 1335331) (lf 1335331)) (lf 99135754527527676485861384) (lf 16040960227) (lf 8412553061706957799468)) (node (node (lf 59926403964941) (lf 855765298966937620) (lf 59926403964941) (lf 59926403964941)) (lf 14966972615) (lf 1007675) (lf 126457528238156)) (node (node (lf 12819308711) (lf 882795692824231972) (lf 12819308711) (lf 12819308711)) (lf 122610245066955) (lf 3309867) (lf 1103509461987557396))) (node (node (node (lf 5436219409) (lf 8781388844198808289288) (lf 5436219409) (lf 5436219409)) (node (lf 125908377182403) (lf 936857580050448454) (lf 125908377182403) (lf 125908377182403)) (lf 9003074085041039229092) (lf 116559775957036)) (node (node (lf 368677) (lf 6125039685380314759180) (lf 368677) (lf 368677)) (lf 1663051) (lf 15906676941) (lf 125355869110316)) (node (node (lf 3288719403) (lf 7453232287984164061210) (lf 3288719403) (lf 3288719403)) (lf 1008921229322191048) (lf 69826438225983) (lf 9372062998708729348180)) (node (node (lf 855786745484361882) (lf 909828290939273254) (lf 855786745484361882) (lf 855786745484361882)) (lf 14832853205) (lf 3522881) (lf 134701180977188)))) (node (node (node (node (lf 4630618117) (lf 1103509464806129726) (lf 4630618117) (lf 4630618117)) (node (lf 175926223028256) (lf 7453367404769078444074) (lf 175926223028256) (lf 175926223028256)) (lf 1144037465621479630) (lf 3424597)) (node (node (lf 2214764553) (lf 909828288926007304) (lf 2214764553) (lf 2214764553)) (lf 1468229558850871362) (lf 127008828350631) (lf 1638472)) (node (node (lf 2617548809) (lf 6272613642368306118676) (lf 2617548809) (lf 2617548809)) (lf 130306155323589) (lf 811091) (lf 123158187999296)) (node (node (lf 8781505959783715651750) (lf 7453340377673756033056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12544200349672429617172) (lf 3514795) (lf 1103472077786349576))) (node (node (node (lf 109960827576452) (lf 5903624711100845686792) (lf 109960827576452) (lf 109960827576452)) (node (lf 1597507) (lf 8560181059691454447664) (lf 1597507) (lf 1597507)) (lf 9445746397716005126304) (lf 3539301)) (node (node (lf 6375596059) (lf 8781541966586139164680) (lf 6375596059) (lf 6375596059)) (lf 48933166964745) (lf 7047258185) (lf 136354072559706)) (node (node (lf 11745468587) (lf 7453232284685629177876) (lf 11745468587) (lf 11745468587)) (lf 6375989323) (lf 8523800679) (lf 9371954905720602493000)) (node (node (lf 417827) (lf 7305703376888051138596) (lf 417827) (lf 417827)) (lf 8120901717) (lf 3277083) (lf 1103478675124649996))) (node (node (node (lf 1695919) (lf 6125039683181291503624) (lf 1695919) (lf 1695919)) (node (lf 55530505183301) (lf 127555697705048) (lf 55530505183301) (lf 55530505183301)) (lf 57731139018789) (lf 3391869)) (node (node (lf 11208532131) (lf 828743704692031500) (lf 11208532131) (lf 11208532131)) (lf 128107132035271) (lf 15235375275) (lf 7822320301741961707564)) (node (node (lf 95119232770189) (lf 891794095985967124) (lf 95119232770189) (lf 95119232770189)) (lf 53331750395977) (lf 2105589) (lf 8412724220483030745172)) (node (node (lf 1564839) (lf 936838888352776228) (lf 1564839) (lf 1564839)) (lf 999920078253867210) (lf 3424565) (lf 134702523744288))) (node (node (node (lf 14026940557) (lf 7305658325498614562824) (lf 14026940557) (lf 14026940557)) (node (lf 125908377215173) (lf 1044943972181147718) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 1409068)) (node (node (lf 125905692565667) (lf 7453223273088327909388) (lf 125905692565667) (lf 125905692565667)) (lf 13893214411) (lf 69826438291535) (lf 9371981911925203976236)) (node (node (lf 3154468903) (lf 7453340374375221149722) (lf 3154468903) (lf 3154468903)) (lf 1008921229187940496) (lf 140203773386943) (lf 125359358771296)) (node (node (lf 105565801365676) (lf 1044936279760633894) (lf 105565801365676) (lf 105565801365676)) (lf 14832804045) (lf 3342661) (lf 134701315194918))))) (node (node (node (node (node (lf 548869) (lf 1103489672657010736) (lf 548869) (lf 548869)) (node (lf 11732696719070832476190) (lf 882796792335859750) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 12913153249393756454942) (lf 3342663)) (node (node (lf 14027071633) (lf 8781397851398063046664) (lf 14027071633) (lf 14027071633)) (node (lf 125907840311429) (lf 1044949469739286608) (lf 125907840311429) (lf 125907840311429)) (lf 61029808136231) (lf 1523770)) (node (node (lf 125355399856260) (lf 7453277316283856453644) (lf 125355399856260) (lf 125355399856260)) (lf 1679437) (lf 17114718415) (lf 112162668904506)) (node (node (lf 7449600047) (lf 7453223284083444187168) (lf 7449600047) (lf 7449600047)) (lf 14698586323) (lf 140203706269886) (lf 9372063005305799114848))) (node (node (node (lf 13221568645) (lf 134704133767248) (lf 13221568645) (lf 13221568645)) (node (lf 106115557171377) (lf 8781559999676346351658) (lf 106115557171377) (lf 106115557171377)) (lf 53332287299617) (lf 3162463)) (node (node (lf 1261056276323008520) (lf 855758701897170952) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 15503777987) (lf 1071984270166769830) (lf 1671244)) (node (node (lf 3288637449) (lf 7453205263087864905748) (lf 3288637449) (lf 3288637449)) (lf 8117504253868195217548) (lf 2007251) (lf 136352327729216)) (node (node (lf 4362477585) (lf 8781559994178788212768) (lf 4362477585) (lf 4362477585)) (lf 1098999269653250196) (lf 3326221) (lf 1103489669972656136))) (node (node (node (lf 1207006482650996740) (lf 7010429355525432049672) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 13356277955) (lf 909834889216999492) (lf 13356277955) (lf 13356277955)) (lf 15504023779) (lf 3359091)) (node (node (lf 6510092321) (lf 8191291192222633558024) (lf 6510092321) (lf 6510092321)) (lf 57730333745221) (lf 136904835899593) (lf 136354475212896)) (node (node (lf 12550791339) (lf 828759098391920660) (lf 12550791339) (lf 12550791339)) (lf 14027448523) (lf 206716307046488) (lf 9371981927318366765128)) (node (node (lf 20669939748) (lf 8560081973902582349860) (lf 20669939748) (lf 20669939748)) (lf 1794139) (lf 3227943) (lf 1103473178103300116))) (node (node (node (lf 3288473613) (lf 828752500516749320) (lf 3288473613) (lf 3288473613)) (node (lf 97926681079912863791333380) (lf 7674737355146901635140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108474425541) (lf 3539325)) (node (node (lf 12013854883) (lf 7674512144379207122956) (lf 12013854883) (lf 12013854883)) (lf 128106595131529) (lf 1941613) (lf 116559775957036)) (node (node (lf 6936768500368374268044) (lf 8560226080294565445652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 114912858317001) (lf 2007261) (lf 125358553464916)) (node (node (lf 11585104751532957909034) (lf 7305703377987562766374) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6510321755) (lf 3391803) (lf 1103473179177041956)))) (node (node (node (node (lf 1597603) (lf 134701986283568) (lf 1597603) (lf 1597603)) (node (lf 140200686117039) (lf 909818390100131878) (lf 140200686117039) (lf 140200686117039)) (lf 140202833862875) (lf 3244363)) (node (node (lf 1220629) (lf 7305703361494888349704) (lf 1220629) (lf 1220629)) (lf 8412634141899923931268) (lf 128108608643271) (lf 116561118134336)) (node (node (lf 6912532515) (lf 7674737324360576057356) (lf 6912532515) (lf 6912532515)) (lf 44535388872717) (lf 1144045712428351662) (lf 9150566947541339553850)) (node (node (lf 16040468655) (lf 7231871362397781671968) (lf 16040468655) (lf 16040468655)) (lf 14698569923) (lf 17249018081) (lf 139653278580836))) (node (node (node (lf 11074183301) (lf 134705744511064) (lf 11074183301) (lf 11074183301)) (node (lf 141300197695649) (lf 101166881636400) (lf 141300197695649) (lf 141300197695649)) (lf 123710025212065) (lf 3440993)) (node (node (lf 1523867) (lf 882780299661443080) (lf 1523867) (lf 1523867)) (lf 48933166964805) (lf 57731273498697) (lf 125358553464916)) (node (node (lf 1333122666856742920) (lf 6493992585651732906004) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 8707854109071898083468) (lf 1728691) (lf 8265096218100487585864)) (node (node (lf 864788446912544912) (lf 7453232293481722200100) (lf 864788446912544912) (lf 864788446912544912)) (lf 1827015) (lf 3260687) (lf 134699301928968))) (node (node (node (lf 94567664820356) (lf 7674512142180183867400) (lf 94567664820356) (lf 94567664820356)) (node (lf 13624729795) (lf 108863999901766) (lf 13624729795) (lf 13624729795)) (lf 1892579) (lf 3424633)) (node (node (lf 15033704592) (lf 8781695088973470040072) (lf 15033704592) (lf 15033704592)) (lf 48933703852041) (lf 1117020816129425608) (lf 2031736)) (node (node (lf 26941055131685) (lf 8560081965106489327636) (lf 26941055131685) (lf 26941055131685)) (lf 13893198023) (lf 136905574121656) (lf 125358016593996)) (node (node (lf 12819308723) (lf 7453340379872779288612) (lf 12819308723) (lf 12819308723)) (lf 122610379350171) (lf 3195179) (lf 1103492969312894996))) (node (node (node (lf 5435957257) (lf 7674584199774221926408) (lf 5435957257) (lf 5435957257)) (node (lf 125907571876035) (lf 8560226106682844512324) (lf 125907571876035) (lf 125907571876035)) (lf 130307766132901) (lf 3441023)) (node (node (lf 8338730055520019054755) (lf 8781316788803793485836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8560226109437932765320) (lf 1941733) (lf 8486511174787770613804)) (node (node (lf 8707709974640019669132) (lf 7453205266386399789082) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 114912724066449) (lf 1810621) (lf 9371981933915436531796)) (node (node (lf 855787295844221098) (lf 855785095410728998) (lf 855787295844221098) (lf 855787295844221098)) (lf 6510321741) (lf 3350935) (lf 1103489671851704356)))) (node (node (node (node (lf 4630585349) (lf 134704134553680) (lf 4630585349) (lf 4630585349)) (node (lf 1581121) (lf 7453277332776530870314) (lf 1581121) (lf 1581121)) (lf 14967070927) (lf 3260753)) (node (node (lf 1736853) (lf 8560081958509419560968) (lf 1736853) (lf 1736853)) (lf 1468216364308684866) (lf 128108608413863) (lf 1572928)) (node (node (lf 15503581351) (lf 693635712381304852) (lf 15503581351) (lf 15503581351)) (lf 112713566560397) (lf 974899) (lf 112163071557696)) (node (node (lf 12819226791) (lf 909828290536620064) (lf 12819226791) (lf 12819226791)) (lf 12544200349672429731908) (lf 3318163) (lf 1103463281693196296))) (node (node (node (lf 139273) (lf 7231754255613330292744) (lf 139273) (lf 139273)) (node (lf 9445602264933595480224) (lf 7305793455477668479024) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1153045214564942032) (lf 3424613)) (node (node (lf 4228128799) (lf 891787498916200456) (lf 4228128799) (lf 4228128799)) (lf 57729796874311) (lf 7047274569) (lf 139652204838996)) (node (node (lf 1342097980676988962) (lf 8560027921910960783380) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6376005711) (lf 2007253) (lf 8486511190180933402696)) (node (node (lf 105564995944592) (lf 828759099465662500) (lf 105564995944592) (lf 105564995944592)) (lf 6510288981) (lf 3490073) (lf 1103463281961631756))) (node (node (node (lf 1216014783430770704) (lf 7305604282303086018568) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1613893) (lf 114361558040656) (lf 1613893) (lf 1613893)) (lf 1859747) (lf 3539321)) (node (node (lf 2617548835) (lf 6124985642184786214924) (lf 2617548835) (lf 2617548835)) (lf 114912455614661) (lf 16040878283) (lf 102266124582956)) (node (node (lf 26941055082509) (lf 7674728321559367811092) (lf 26941055082509) (lf 26941055082509)) (lf 16040714439) (lf 1007725) (lf 9371981929517390020684)) (node (node (lf 1564857) (lf 7674737337554715590692) (lf 1564857) (lf 1564857)) (lf 122610245066907) (lf 3211569) (lf 1044916485665652756))) (node (node (node (lf 9731940489) (lf 6494001586253917896712) (lf 9731940489) (lf 9731940489)) (node (lf 117111747322053) (lf 8191291226307494019142) (lf 117111747322053) (lf 117111747322053)) (lf 9003056068993060733092) (lf 119858310889516)) (node (node (lf 6778363941) (lf 7453205258689818394636) (lf 6778363941) (lf 6778363941)) (lf 12175256455500821782594) (lf 15906676909) (lf 9150611975841031946284)) (node (node (lf 3288719399) (lf 7453250302382673575962) (lf 3288719399) (lf 3288719399)) (lf 941365585509941392) (lf 14093884496544902529118) (lf 136354072559706)) (node (node (lf 12953559227) (lf 936849888703545382) (lf 12953559227) (lf 12953559227)) (lf 14832853197) (lf 3547567) (lf 1103509463061299236)))) (node (node (node (node (lf 2483200005) (lf 1103490773510832196) (lf 2483200005) (lf 2483200005)) (node (lf 175926222913568) (lf 7453376411968333201450) (lf 175926222913568) (lf 175926222913568)) (lf 1843297) (lf 3490133)) (node (node (lf 5972959253) (lf 936849886690279432) (lf 5972959253) (lf 5972959253)) (lf 13490512067) (lf 131407143297191) (lf 116561923440716)) (node (node (lf 7046750245) (lf 6493974571253223391252) (lf 7046750245) (lf 7046750245)) (lf 114912724033677) (lf 811059) (lf 9150593972437638709312)) (node (node (lf 1450033) (lf 855771896036704288) (lf 1450033) (lf 1450033)) (lf 1098999269653364932) (lf 3178765) (lf 1103473177297993736))) (node (node (node (lf 109960827576452) (lf 6051198663690790535176) (lf 109960827576452) (lf 109960827576452)) (node (lf 4765294659) (lf 936845485422542896) (lf 4765294659) (lf 4765294659)) (lf 1153045214564843680) (lf 3408231)) (node (node (lf 6375858207) (lf 7674755336560062316552) (lf 6375858207) (lf 6375858207)) (lf 57729259986953) (lf 8121032777) (lf 139652607492186)) (node (node (lf 102815948431523) (lf 7674593213570546450452) (lf 102815948431523) (lf 102815948431523)) (lf 7449731147) (lf 2039929) (lf 8486529204579442917448)) (node (node (lf 417811) (lf 7453277329477995986980) (lf 417811) (lf 417811)) (lf 66526963769417) (lf 3178785) (lf 134702523580428))) (node (node (node (lf 13825851536) (lf 6493974564656153624584) (lf 13825851536) (lf 13825851536)) (node (lf 55531042054213) (lf 130854232637528) (lf 55531042054213) (lf 55531042054213)) (lf 13134568226422340206660) (lf 3416479)) (node (node (lf 11476967587) (lf 7010429357724455305228) (lf 11476967587) (lf 11476967587)) (lf 114912455614601) (lf 130857723248842) (lf 112161729380396)) (node (node (lf 103915728511141) (lf 8560181044298291658772) (lf 103915728511141) (lf 103915728511141)) (lf 101553310987325458780586000) (lf 2105581) (lf 8486511196778003169364)) (node (node (lf 104465954128038) (lf 1044925280483475492) (lf 104465954128038) (lf 104465954128038)) (lf 999920078253867162) (lf 3473717) (lf 1103496268653133856))) (node (node (node (lf 10805715081) (lf 7453232278088559411208) (lf 10805715081) (lf 10805715081)) (node (lf 117111478853765) (lf 936859779073704010) (lf 117111478853765) (lf 117111478853765)) (lf 61029942616135) (lf 136350985551916)) (node (node (lf 125905692565637) (lf 738667310608580620) (lf 125905692565637) (lf 125905692565637)) (lf 13758980291) (lf 69826438291503) (lf 136350985551916)) (node (node (lf 4228243499) (lf 909811793030365210) (lf 4228243499) (lf 4228243499)) (lf 1728595) (lf 140754603065566) (lf 9371972933313251541088)) (node (node (lf 1564735) (lf 1071957877524906022) (lf 1564735) (lf 1564735)) (lf 1008927827197329612) (lf 3162439) (lf 1103509463195516966))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1103490772168654896) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12953575611) (lf 7674737338654227218470) (lf 12953575611) (lf 12953575611)) (lf 105785658228184424664121374) (lf 3408201)) (node (node (lf 14027202705) (lf 7453250292487068925960) (lf 14027202705) (lf 14027202705)) (lf 125908377182341) (lf 108203214782563847118798918) (lf 136351925076026)) (node (node (lf 1026915284114751620) (lf 909828289194442764) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 44535388921925) (lf 17114718383) (lf 116560715481146)) (node (node (lf 11879702699) (lf 7674584212968361459744) (lf 11879702699) (lf 11879702699)) (lf 14295916739) (lf 17249067257) (lf 126459138850916))) (node (node (node (lf 10000375941) (lf 1103503968455868496) (lf 10000375941) (lf 10000375941)) (node (lf 106115557171361) (lf 882806693846089776) (lf 106115557171361) (lf 106115557171361)) (lf 12986944728738600517712) (lf 3277151)) (node (node (lf 50031738740763) (lf 7305793433487435923464) (lf 50031738740763) (lf 50031738740763)) (lf 1035941177416278210) (lf 1071983720075411622) (lf 139651667968076)) (node (node (lf 7046832165) (lf 7674566191972782178324) (lf 7046832165) (lf 7046832165)) (lf 8707800064226900869260) (lf 2007219) (lf 139650862661696)) (node (node (lf 11215908654132681342992) (lf 6494001601647080685604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14967005383) (lf 3162383) (lf 1103490769484300296))) (node (node (node (lf 9887797121270329483268) (lf 7231790284410349322248) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 13624713411) (lf 107764488273988) (lf 13624713411) (lf 13624713411)) (lf 1876195) (lf 3252619)) (node (node (lf 10625756967207516225552) (lf 8560226073697495678984) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 48933166948361) (lf 1117020816129425608) (lf 139653010145376)) (node (node (lf 12550758563) (lf 7453277320681902964756) (lf 12550758563) (lf 12550758563)) (lf 14027448519) (lf 141303956185273) (lf 136352864600136)) (node (node (lf 20669939732) (lf 909828290805055524) (lf 20669939732) (lf 20669939732)) (lf 52232909840411) (lf 3309863) (lf 1103478675661520916))) (node (node (node (lf 5435957261) (lf 7231862342004387381256) (lf 5435957261) (lf 5435957261)) (node (lf 97926681115941660810297348) (lf 891820484265033796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108474425509) (lf 3359103)) (node (node (lf 15235080355) (lf 666609716570521612) (lf 15235080355) (lf 15235080355)) (lf 128107132035209) (lf 7315693645) (lf 9150539918246993887276)) (node (node (lf 8707709976289488486564) (lf 8781587009179482718228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 123709085573325) (lf 2007229) (lf 9371972926716181774420)) (node (node (lf 11585104751532957909018) (lf 7453277330577507614758) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6241869909) (lf 3440955) (lf 1103475378200330276)))) (node (node (node (node (lf 13020446852) (lf 1103509463866605616) (lf 13020446852) (lf 13020446852)) (node (lf 12819325103) (lf 936839987864404006) (lf 12819325103) (lf 12819325103)) (lf 15101321423) (lf 3178833)) (node (node (lf 696341) (lf 7453277314084833198088) (lf 696341) (lf 696341)) (lf 8412670170696942895236) (lf 128108608643239) (lf 119859653066816)) (node (node (lf 1324114368627269666) (lf 909804096448970764) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 114912724082885) (lf 1007735) (lf 123157785346106)) (node (node (lf 11745452199) (lf 7453232291282698944544) (lf 11745452199) (lf 11745452199)) (lf 1744981) (lf 17249018049) (lf 136354877866086))) (node (node (node (lf 13221666949) (lf 1103512766159634536) (lf 13221666949) (lf 13221666949)) (node (lf 7121298999747529801888) (lf 1044936280431722544) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 123710025113761) (lf 3490145)) (node (node (lf 1786011) (lf 8560172030501967134728) (lf 1786011) (lf 1786011)) (lf 57729259987013) (lf 7047274597) (lf 126458065109076)) (node (node (lf 1333122667527847944) (lf 828752501322055700) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 1695823) (lf 134155586912434) (lf 116561655005256)) (node (node (lf 105564995961004) (lf 747687704002871332) (lf 105564995961004) (lf 105564995961004)) (lf 14899888326) (lf 3293455) (lf 1103503963624030216))) (node (node (node (lf 112159850864772) (lf 666607517547266056) (lf 112159850864772) (lf 112159850864772)) (node (lf 15235342531) (lf 1044943977549987910) (lf 15235342531) (lf 15235342531)) (lf 15504007363) (lf 3449251)) (node (node (lf 15033958561) (lf 5682263784414951669772) (lf 15033958561) (lf 15033958561)) (lf 57729796874249) (lf 136355080093896) (lf 2080894)) (node (node (lf 26941055131661) (lf 909828289731313684) (lf 26941055131661) (lf 26941055131661)) (lf 14966972619) (lf 1040507) (lf 9150611993433217990732)) (node (node (lf 12416606375) (lf 7305793448880598712356) (lf 12416606375) (lf 12416606375)) (lf 121510733439131) (lf 3244331) (lf 1103496267847827476))) (node (node (node (lf 3288604689) (lf 738665111585325064) (lf 3288604689) (lf 3288604689)) (node (lf 117111747289283) (lf 1044942872669519940) (lf 117111747289283) (lf 117111747289283)) (lf 128108474179749) (lf 3539327)) (node (node (lf 1351717) (lf 7453178237092054122508) (lf 1351717) (lf 1351717)) (lf 1044945627757707400) (lf 1941709) (lf 123156845821996)) (node (node (lf 8707709976289488437388) (lf 7453223280784909303834) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123709085556881) (lf 1153055660864929980) (lf 136353669906516)) (node (node (lf 855787295844221082) (lf 882806693175001126) (lf 855787295844221082) (lf 855787295844221082)) (lf 6241820749) (lf 3408193) (lf 1103490771363348516)))) (node (node (node (node (lf 1409392645) (lf 16443179096) (lf 1409392645) (lf 1409392645)) (node (lf 35738356162593) (lf 909828291207708714) (lf 35738356162593) (lf 35738356162593)) (lf 17114587355) (lf 3342673)) (node (node (lf 14228299908) (lf 882806691161735176) (lf 14228299908) (lf 14228299908)) (lf 12027736546106405347394) (lf 131407143526599) (lf 139650862661696)) (node (node (lf 126455515504802) (lf 6051252713483388846100) (lf 126455515504802) (lf 126455515504802)) (lf 121509793849485) (lf 1007699) (lf 116561118134336)) (node (node (lf 16040452263) (lf 936849888300892192) (lf 16040452263) (lf 16040452263)) (lf 12544200349672429731860) (lf 3350935) (lf 1103466580228128776))) (node (node (node (lf 598025) (lf 7453115184498247565320) (lf 598025) (lf 598025)) (node (lf 9445602264933327044768) (lf 7674728336952530599984) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1013431976714698912) (lf 3457381)) (node (node (lf 6375612447) (lf 8191246156226359771144) (lf 6375612447) (lf 6375612447)) (lf 44535120453641) (lf 66527500738633) (lf 123159932829786)) (node (node (lf 1342104577880981547) (lf 6494001592850987663380) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 7449747535) (lf 8523817079) (lf 123158724870216)) (node (node (lf 1466419) (lf 7010555471708161441828) (lf 1466419) (lf 1466419)) (lf 66526426865737) (lf 3522841) (lf 1103472078054785036))) (node (node (node (lf 1433745) (lf 7453178234893030866952) (lf 1433745) (lf 1433745)) (node (lf 55531042021443) (lf 1044949475108126800) (lf 55531042021443) (lf 55531042021443)) (lf 1876069) (lf 3187075)) (node (node (lf 2885984291) (lf 6272559594774731063308) (lf 2885984291) (lf 2885984291)) (lf 128106595147973) (lf 16040878251) (lf 8412580083304722071596)) (node (node (lf 97318390292645) (lf 8560172037099036901396) (lf 97318390292645) (lf 97318390292645)) (lf 16040845519) (lf 893021) (lf 136353133035596)) (node (node (lf 1515687) (lf 891802892078989348) (lf 1515687) (lf 1515687)) (lf 122610245001371) (lf 3375413) (lf 1103472079396962336))) (node (node (node (lf 10805715085) (lf 828753600028393480) (lf 10805715085) (lf 10805715085)) (node (lf 125907840344261) (lf 8560226107782356140102) (lf 125907840344261) (lf 125907840344261)) (lf 9003074083391570215076) (lf 123156845821996)) (node (node (lf 827429) (lf 6493992581253686394892) (lf 827429) (lf 827429)) (lf 1486230763086635074) (lf 15906480301) (lf 9371972904725949218860)) (node (node (lf 4228259887) (lf 7453277323980437848090) (lf 4228259887) (lf 4228259887)) (lf 1008921229322190992) (lf 14093884496544902529086) (lf 139652607492186)) (node (node (lf 12685107373) (lf 101166210547750) (lf 12685107373) (lf 12685107373)) (lf 15101305045) (lf 3195205) (lf 1103478676869480486)))) (node (node (node (node (lf 9463472261) (lf 134703328460868) (lf 9463472261) (lf 9463472261)) (node (lf 106115691389105) (lf 7674755355251759988778) (lf 106115691389105) (lf 106115691389105)) (lf 53332690018385) (lf 3539285)) (node (node (lf 5972860937) (lf 101164197281800) (lf 5972860937) (lf 5972860937)) (lf 13893181639) (lf 1071984270166999238) (lf 119860458373196)) (node (node (lf 3288653833) (lf 828750302298767380) (lf 3288653833) (lf 3288653833)) (lf 121509793800333) (lf 679987) (lf 125357211287616)) (node (node (lf 3288719405) (lf 7453376406470775062560) (lf 3288719405) (lf 3288719405)) (lf 1098999269653364884) (lf 3195149) (lf 1103478674856214536))) (node (node (node (lf 13422895236) (lf 6124985639985762959368) (lf 13422895236) (lf 13422895236)) (node (lf 5033730115) (lf 909831590682116158) (lf 5033730115) (lf 5033730115)) (lf 1153045214430625952) (lf 3457383)) (node (node (lf 1318945) (lf 8191264170624869285896) (lf 1318945) (lf 1318945)) (lf 48933703852101) (lf 136904835916005) (lf 125359358771296)) (node (node (lf 11611234467) (lf 8560036929110215540756) (lf 11611234467) (lf 11611234467)) (lf 6375989319) (lf 1693419988264484952) (lf 125357748158536)) (node (node (lf 1532083) (lf 7674638258362913259556) (lf 1532083) (lf 1532083)) (lf 6510288969) (lf 3277089) (lf 1103490769752735756))) (node (node (node (lf 1187857) (lf 7453205256490795139080) (lf 1187857) (lf 1187857)) (node (lf 55531042086981) (lf 7453367415764194721854) (lf 55531042086981) (lf 55531042086981)) (lf 13134568226422340206628) (lf 3441021)) (node (node (lf 12013838499) (lf 7231790286609372577804) (lf 12013838499) (lf 12013838499)) (lf 128106595147913) (lf 130857723248810) (lf 9150503889449974857772)) (node (node (lf 97318390243469) (lf 7674755343157132083220) (lf 97318390243469) (lf 97318390243469)) (lf 12396576851988690042896) (lf 2105565) (lf 123159530176596)) (node (node (lf 16711688377) (lf 828755801064947750) (lf 16711688377) (lf 16711688377)) (lf 999920078253801626) (lf 3506485) (lf 134700912541728))) (node (node (node (lf 11879456905) (lf 7674593206973476683784) (lf 11879456905) (lf 11879456905)) (node (lf 125907571875973) (lf 1071967769371279434) (lf 125907571875973) (lf 125907571875973)) (lf 61029942616103) (lf 105565599039546)) (node (node (lf 94569074278532) (lf 828753600296828940) (lf 94569074278532) (lf 94569074278532)) (lf 14698520779) (lf 17114718439) (lf 139649520484396)) (node (node (lf 7449468971) (lf 6125057710773940551712) (lf 7449468971) (lf 7449468971)) (lf 6107603027) (lf 140754603065534) (lf 126458870415456)) (node (node (lf 69823350956091) (lf 7453340380972290916390) (lf 69823350956091) (lf 69823350956091)) (lf 1826911) (lf 3211591) (lf 1103478677137915946))))) (node (node (node (node (node (lf 1335429) (lf 909823890007081008) (lf 1335429) (lf 1335429)) (node (lf 140200686117051) (lf 891803991590617126) (lf 140200686117051) (lf 140200686117051)) (lf 12913288357932668928030) (lf 3162443)) (node (node (lf 7674638256168252833928) (lf 828759097586614280) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8412670172896167502018) (lf 108203214782563847118798886) (lf 139650460008506)) (node (node (lf 125355869642884) (lf 101164465717260) (lf 125355869642884) (lf 125355869642884)) (lf 44535388921869) (lf 140203773452495) (lf 9371900854828492554298)) (node (node (lf 11879702695) (lf 6494001599448057430048) (lf 11879702695) (lf 11879702695)) (lf 1794259) (lf 17249067233) (lf 9371981942711529554020))) (node (node (node (lf 11074117765) (lf 1103509466014089296) (lf 11074117765) (lf 11074117765)) (node (lf 106115288670369) (lf 891813893100847152) (lf 106115288670369) (lf 106115288670369)) (lf 12986944728738600517664) (lf 3318163)) (node (node (lf 1270046982769172498) (lf 7453367386077380771848) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 1646665) (lf 1908841) (lf 119860995244116)) (node (node (lf 7046733833) (lf 720657310145576980) (lf 7046733833) (lf 7046733833)) (lf 8707854109071898132620) (lf 1859795) (lf 8412634141893413404744)) (node (node (lf 106114751783085) (lf 828753601907441700) (lf 106114751783085) (lf 106114751783085)) (lf 1827027) (lf 3211535) (lf 1103492968507588616))) (node (node (node (lf 1207006484530069517) (lf 7305577260705321746440) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 14161584323) (lf 909835988728627270) (lf 14161584323) (lf 14161584323)) (lf 15369789635) (lf 3375481)) (node (node (lf 123708011454609) (lf 999873890375893000) (lf 123708011454609) (lf 123708011454609)) (lf 57729259970569) (lf 136355080093924) (lf 1867876)) (node (node (lf 837765199746654370) (lf 7674638249566820237332) (lf 837765199746654370) (lf 837765199746654370)) (lf 14966989007) (lf 140754200461544) (lf 9372062992111659581512)) (node (node (lf 169328146415636) (lf 101166076330020) (lf 169328146415636) (lf 169328146415636)) (lf 104576584825608357357961290) (lf 3408169) (lf 134702523645972))) (node (node (node (lf 2214731785) (lf 7305649318299359805448) (lf 2214731785) (lf 2214731785)) (node (lf 97926681115943860034904068) (lf 8560181070686570725444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 125909316706469) (lf 3383707)) (node (node (lf 12013887651) (lf 8191020978444014092300) (lf 12013887651) (lf 12013887651)) (lf 1044949476249747652) (lf 7315693613) (lf 9371900847131911159852)) (node (node (lf 8707655931444491223180) (lf 1044916484390453268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123709085573321) (lf 1941725) (lf 126458065109076)) (node (node (lf 105015911211163) (lf 792724799788285990) (lf 105015911211163) (lf 105015911211163)) (lf 6241869901) (lf 3211583) (lf 1103478676735262756)))) (node (node (node (node (lf 1089541) (lf 134703329247300) (lf 1089541) (lf 1089541)) (node (lf 17114325179) (lf 8560226090190170095654) (lf 17114325179) (lf 17114325179)) (lf 17114603743) (lf 3211601)) (node (node (lf 1220740) (lf 7674638242969750470664) (lf 1220740) (lf 1220740)) (lf 8412670172895966150788) (lf 131407277777095) (lf 125357211287616)) (node (node (lf 11745419427) (lf 8560199054298754662412) (lf 11745419427) (lf 11745419427)) (lf 121510062301387) (lf 974947) (lf 125356808634426)) (node (node (lf 12819226795) (lf 7453250305681208459296) (lf 12819226795) (lf 12819226795)) (lf 48933972369477) (lf 17248821441) (lf 139653412798566))) (node (node (node (lf 13221798021) (lf 5460866824533992112136) (lf 13221798021) (lf 13221798021)) (node (lf 9445602264933595545776) (lf 7453340386469849055280) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123709890896033) (lf 3514795)) (node (node (lf 14631256219) (lf 7453376393276635529224) (lf 14631256219) (lf 14631256219)) (lf 40136939708425) (lf 66527500755017) (lf 1736788)) (node (node (lf 1333122667527831560) (lf 7453223277486374420500) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 5436465227) (lf 2040053) (lf 9150539933640156676168)) (node (node (lf 97318457409680) (lf 8560036937906308562980) (lf 97318457409680) (lf 97318457409680)) (lf 53332287332425) (lf 3326223) (lf 1103509461182251016))) (node (node (node (lf 112161729912964) (lf 8559955857719852957704) (lf 112161729912964) (lf 112161729912964)) (node (lf 14161633475) (lf 936859785516154954) (lf 14161633475) (lf 14161633475)) (lf 15504007331) (lf 3473785)) (node (node (lf 123158188531856) (lf 5903624713299868942348) (lf 123158188531856) (lf 123158188531856)) (lf 57730333745161) (lf 136355080077512) (lf 139654620758136)) (node (node (lf 24741897609229) (lf 101165002588180) (lf 24741897609229) (lf 24741897609229)) (lf 16040714443) (lf 1007707) (lf 9371972922318135263308)) (node (node (lf 1515699) (lf 7674728330355460833316) (lf 1515699) (lf 1515699)) (lf 121510733373595) (lf 3260715) (lf 134700107235348))) (node (node (node (lf 5436088337) (lf 8560027915313891016712) (lf 5436088337) (lf 5436088337)) (node (lf 125907840311491) (lf 909835982286176326) (lf 125907840311491) (lf 125907840311491)) (lf 9003074085041039229124) (lf 105564659515436)) (node (node (lf 303139) (lf 6051252709085342334988) (lf 303139) (lf 303139)) (lf 1044949476249747592) (lf 1941677) (lf 9371954890327439704108)) (node (node (lf 1433647) (lf 828753601236353050) (lf 1433647) (lf 1433647)) (lf 123709085524113) (lf 2089087) (lf 139652204838996)) (node (node (lf 846779546229620890) (lf 891813892429758502) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101305051) (lf 3440961) (lf 1103496268921569316)))) (node (node (node (node (lf 2483134469) (lf 134705745166440) (lf 2483134469) (lf 2483134469)) (node (lf 175926223028272) (lf 7453340383171314171946) (lf 175926223028272) (lf 175926223028272)) (lf 17114587343) (lf 3391829)) (node (node (lf 14228299908) (lf 891813890416492552) (lf 14228299908) (lf 14228299908)) (lf 1468229558850879559) (lf 131407143526567) (lf 116561655005256)) (node (node (lf 3288653861) (lf 6125039689778361270292) (lf 3288653861) (lf 3288653861)) (lf 121510062301381) (lf 1007667) (lf 9150539929242110165056)) (node (node (lf 16040583343) (lf 101165807894560) (lf 16040583343) (lf 16040583343)) (lf 12544200348022960848916) (lf 3449251) (lf 1103469878763061256))) (node (node (node (lf 9664798852) (lf 7674476113383164837896) (lf 9664798852) (lf 9664798852)) (node (lf 9445602263833815416992) (lf 882802289893998640) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1153045214564941984) (lf 3506533)) (node (node (lf 4228112411) (lf 8560181037701221892104) (lf 4228112411) (lf 4228112411)) (lf 57730333745223) (lf 8121032805) (lf 1785946)) (node (node (lf 1342104577880973346) (lf 828753600833699860) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 5302214727) (lf 8121147495) (lf 9150593976835685220424)) (node (node (lf 483379) (lf 7231916400593078714404) (lf 483379) (lf 483379)) (lf 5973385289) (lf 3195163) (lf 1103475376589717516))) (node (node (node (lf 1695889) (lf 6051252706886319079432) (lf 1695889) (lf 1695889)) (node (lf 46734412161093) (lf 122058139484248) (lf 46734412161093) (lf 46734412161093)) (lf 59930430971973) (lf 3219847)) (node (node (lf 2886000675) (lf 6493920523659648335884) (lf 2886000675) (lf 2886000675)) (lf 110514274869385) (lf 16040681643) (lf 105564659515436)) (node (node (lf 97318390292621) (lf 7674737328758622568468) (lf 97318390292621) (lf 97318390292621)) (lf 1712209) (lf 208915397443676) (lf 139651667968076)) (node (node (lf 1564851) (lf 7674755351953225105444) (lf 1564851) (lf 1564851)) (lf 120410684874907) (lf 3391797) (lf 1103478676466827296))) (node (node (node (lf 11879456909) (lf 7231871349203642138632) (lf 11879456909) (lf 11879456909)) (node (lf 112713432342661) (lf 999907975236354118) (lf 112713432342661) (lf 112713432342661)) (lf 9003074085041038983332) (lf 125355869110316)) (node (node (lf 6778363941) (lf 7305649320498383061004) (lf 6778363941) (lf 6778363941)) (lf 120410416455883) (lf 1957999) (lf 126455380754476)) (node (node (lf 7449485359) (lf 909828290133966874) (lf 7449485359) (lf 7449485359)) (lf 1008921229322158224) (lf 14093884496544902398014) (lf 8486529217773582450784)) (node (node (lf 12953559213) (lf 999900283486847014) (lf 12953559213) (lf 12953559213)) (lf 15101305037) (lf 3227973) (lf 134702523793446)))) (node (node (node (node (lf 10000343173) (lf 1103509465208782916) (lf 10000343173) (lf 10000343173)) (node (lf 106115691389089) (lf 909820589123387434) (lf 106115691389089) (lf 106115691389089)) (lf 53332690018337) (lf 3391835)) (node (node (lf 5972959241) (lf 1044936277747367944) (lf 5972959241) (lf 5972959241)) (lf 127007486189767) (lf 1071984270166999206) (lf 123158993305676)) (node (node (lf 7046832167) (lf 7010483405318030360596) (lf 7046832167) (lf 7046832167)) (lf 130305886822541) (lf 13651140118577370775602) (lf 126456722931776)) (node (node (lf 35737416622125) (lf 7674755349754201849888) (lf 35737416622125) (lf 35737416622125)) (lf 1098995421161226388) (lf 3244301) (lf 134702523547656))) (node (node (node (lf 13422952585) (lf 6493920521460625080328) (lf 13422952585) (lf 13422952585)) (node (lf 5570601027) (lf 104465953390654) (lf 5570601027) (lf 5570601027)) (lf 1859683) (lf 3285391)) (node (node (lf 4362346527) (lf 8781559980984648679432) (lf 4362346527) (lf 4362346527)) (lf 57729796874309) (lf 128108608659657) (lf 126458870415456)) (node (node (lf 12550774955) (lf 7453250299084138692628) (lf 12550774955) (lf 12550774955)) (lf 7449731143) (lf 206716307161192) (lf 9150611991234194735176)) (node (node (lf 1466531) (lf 792723700276658212) (lf 1466531) (lf 1466531)) (lf 8120967257) (lf 3326241) (lf 1103509461450686476))) (node (node (node (lf 1140957193) (lf 6125057697579801018376) (lf 1140957193) (lf 1140957193)) (node (lf 55531042021381) (lf 909831584239665214) (lf 55531042021381) (lf 55531042021381)) (lf 13134550210374361710628) (lf 3473789)) (node (node (lf 15235063971) (lf 7305577262904345001996) (lf 15235063971) (lf 15235063971)) (lf 128107132035269) (lf 130857723052202) (lf 9371864818334892130348)) (node (node (lf 130304007577765) (lf 936830092259754004) (lf 130304007577765) (lf 130304007577765)) (lf 12396644407632502292496) (lf 2105533) (lf 9150593983432754987092)) (node (node (lf 16644571321) (lf 7453250308979743342630) (lf 16644571321) (lf 16644571321)) (lf 990912328639266970) (lf 3522869) (lf 1103503965234642976))) (node (node (node (lf 14026940553) (lf 747672310840082440) (lf 14026940553) (lf 14026940553)) (node (lf 125908377247941) (lf 8781650089261079969866) (lf 125908377247941) (lf 125908377247941)) (lf 57731273252903) (lf 116560715481146)) (node (node (lf 125355869642914) (lf 7453232280287582666764) (lf 125355869642914) (lf 125355869642914)) (lf 14698504387) (lf 16040911055) (lf 9372062976718496792620)) (node (node (lf 4228243495) (lf 6493992592248802672672) (lf 4228243495) (lf 4228243495)) (lf 5704933395) (lf 140754602934462) (lf 9371981940512506298464)) (node (node (lf 69823350956079) (lf 7305793449980110340134) (lf 69823350956079) (lf 69823350956079)) (lf 69825498701915) (lf 3227975) (lf 134701583630378))))))
set_option maxRecDepth 524288 in
private def p19035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85410080990bce24e45848025026e04d406880d5029200344d58af9009e01e419045e992e202dc0f0807502f6032457c82130bd2173a2e8c17b0ba10c8600483208cb70cdc5ae465982f62cc232bc06b169919561998b3c8c831534545463f894e2b4a31ec54d15e118be1658ac8878f153c1e345738a9a15ca0f1c55103c507962a881e48aeb15342ba46078cb619622d2c6550b4917ce32a86068be317cc2f845df8be6177a2dac5f30b6918b6317862c8c3718bc30d46358c8218f230ac6410c69147e333851e8bd717ac30a45f98bd617e2312c63f0c4916f631f85bc800b195c00245f58cae17d22abc6630aad197633085568cb319642ab46438cbe155a2c8c65d0aad147e321851e800b16440024b8583c202dc0bd8200970302c45c04ab581062ad2238c53108e1151e2978546873b14cc1ce446f8a6211ba23bc53108ed11ce298847288eb14c423a43a38a660e8a1cfc533073d0e6e299839a874314cc1d0454b8a5e152a558c02115612ae603f8ab89707161c2b64627813e297a2dcc1750c4e20d2053c8ff1272053404481350b72029a5c0c089014d2dfe228800c96fb027c50f497b813e25ea505c09f1415058603a804d009603240b084f503ee05925bdc075009a012c06580c909ea163c1fb81f70ada1484270416180ea013402580cb019213d40b0858f151d2c1e01081171361286e480898f00da25cc49f8015023e00dc01e8a2100fe0b741718a1d14362864198830b160d189e031814d0ba3078409b85d10c4e1684598800100812de60a6814b11f12cc605b81e11662029a5bbcb6513950c8600581050642025a57cc137026a03540a48af913552dd6012808e966304dc2dccb310b712dce2ae856b045d08d6514811d113108b611a855f04592dc60b58b6f80ee06c22d5c0d90205014e02985ab0c7e1894201410780fa041a2e5c5cb026d2b5e0108ad696db008401d4b6b86a212925b4c07501912d9e00f8036803b007455e4b6580422af25b1c2d707592d8616e803a96bf02145a84b05960a0112588c3530759191600e8b108bff062c0d845a980a616a432285ff167d2d765818b4096b702145ac46098cae18225acc18500b52d5e040805a96a702045a94b558102032a5a9c22701912d461a3805a8bf717ec32a860d06c12d3e0c3805a969b0b041ad4b4b80ae2d2602c81ae8533014c2d486450bfe0a625a3c08500b52d1600880449687015c0d84b41865e090415a8294967f0ad414b45af8b5e014a555c421155517a631f85e9040116962d28052967b10841b04b3b8c7e17a257dc00500a62bec2c84b398c4e17422fbc6450bed2cde06d81688c0717ac3014b05960a014a59ac0db01f9169e2d380528b6f014c2db80a69557014c1b08aab0b4906ae03b81aa9667068410d421783fa085a2f1c65b0bc52cc631f85ce965f007c55e4b2d803e2b5a595c08103612ca630a85eb0b452c9e015808e964b174431385a09647061c0d8415d80ee057457c4b218c9617ba2cac5950c292c7e29f8b1d8aae192432d86589637176c2e4c6410b9116662cc861a8c9b14d429f461f8cb6187a325c64d0c9516b62d680528c2f196c30b4b19836e071258bc1b703852bd603a8af48ccb199c3328576962b0d2402d441986aa1062589c1330b97014c57d85ca962301cc01b4ae3803a2b8a587c0d7090604322e1c6450b852c3610f8ac295d3070c574853e8b3b195c2ce4b0b8b822c2632b85ca960f02c40298043160b169432a859a9607180c2cac0530b2a16ba580c5a900a52bfe32285fe8b8b171431386008533120c12082989573008455c4afd8c7e16e22dbc5b715f7195c2d34af9804e012a57bc2db0759164e2c985c4820f007401b40ff81fe001c0834af5804a012a579c0d902292bc629a857515df2a2429e4aed8012002c07e42e180460b82571c07300752a2e29a8a8a84e714cc13983f90735178657185e08a9314cc2a440e381c603942964aeb8a5e13042a345998b3219422bbc5350aed2ba632485d78cb6175a2c6c19b042d0776297858d03ba1522573cac50019176606182188aef15342bb45978bb208642cb85ee95cb1994571c6670ba92b860e28ac78aae2b1c2ec46198c9a18622d9c5990b652b7e015810095bb19342ec4adb831e051a190c3f909e209fc190462b89da0fcc17e832086f31094325864d0c550dc61b8805706f12b6606e80db03dd2b5e03e8036954f092c5534ad58eaa12a43a8471189621c42569cad311820acc4594ad39592231415b88b095a307d40f74acf8b122b360fb856c9597015c0654ac985920ac445b448b854a122c29646338aae18cc563c64d0cb92b1606e80df0a592b0e03d80c895830fdc1934abf80f6032a55ec07b006d188e32a862295770fdc1954ab985ca00ea55bc52f0a912ad62168ab3868e0dda558c07d00752abe171803a955b020411381b0955719543064aa98316142a553c34b060110c6218842f0ad92a9606480cb0b1e10ac2b64a9b848a2a6a551c34505a62a8612182a4953f10b41a38418953b0d1416d82a485c301fc170803895370c3454cc34306012a5e2ab82170cb2196c2f64a9581c2051a549c53f08ba1924318c65b0c612a4629184f5151f0fdc2b6436f86ce0dbc02d4a8d8a6a153425084a5094e13dc545c53f0aea2a263238a878cce1992542c3850019) (ReplayFast.packedGroup 6 0x2cb447c40a9820e287405480651441041e03e89b0815325cc50e807d003a2af4480893f001e008c50b8a1902fe02dc18580430b36169419683350cb2288a044c0890066022400a85c5015221544b58061020e23b2054c5c5011221ec00a80a9026e22644cf8088826f05e406b8b2d10ba03040e985e7114102a606b82010ba601740838869124502260448221015225ec4b540a9844202242bc801510f6022411082030b9e284c06b8213013e02a42e58a5e81530cb452f817901ae078405481368427284c042817901ae26644d085cb04260d042e645cf8442005443d80890b9e080a313c45316fd173e509817901ae0eac2e7809f14be29bc2e58213067e29f40c58a4e8b9f284c042817901ae26644ce85cb04260cfc2e6c5ff1345080e101857983a615e44c94495892a14b2101ca1301ae2124313817901ae07842e58137065a02a62e685cf0b862cec086820308f215bc55480a89093284c1d588490b96189e3138998909325d404f8a7b066229ba32cc18b00b5088600a8a2f002a21ec1108a5c815305e406b81e1016e172c09b85cd0b9e170c57e8b3b021a02a4101840109f229fa110c17901ae088411382131479022643d80150b8a022442e889910aa1964042884910d22282424c65902f202c406b81e10b9604dc2e685cf0b862cec06b817910920cb45a34849831622fc08684f90405196644c88bb0cb2074c45046598162035c2e58333066222f41d588ae8403251410045d3929a264c04d8a508113005443d8b2d02f2022456b896d020e174c476408995ae05e406b80890c8a2412044cad7020e02240e986588b8b0054040887b02f2035c4248b2f10aa032411088a1042707842e28212920b24142e989c49213103c2194849802a2d4c4bb801510f62d4c040893f1091196648485d31395022632c892f0112174c470487b921e21ec49c8a0b131924e64f88b530029243e00a8b2d121d172e0bd81e10b95243e00a8ad7135603544b88939011227c432c890e9443041c48049b196ca26c401f811b05ca2882569c189043a293a564c24905112b0e1a282a495170e041cd499f80ba2d9a491c9230112196448480611331248e491806111c1212651e80d7133d08064508201109129861be83c694bb02040644a4f810a06c2523c2d50549290e19985a4945f2d4c4bb4223844615b2514c587081e15fa497c201125d287e27684e0933f08044a6497592ea267a50dc44508dd284e05b80b1133127f60c48b2a93af020449f421384262e124c8c5890af924fe0c482210361243e0e989fc90d308740c481b084e70e04139465f88460d6a2e8c23b0525005632f8a290cbe005450a40a786aa029a2dcc44509c1005632f89770b72035c0b9890f029a04cc59c80630cbe005405888690b5a174400780191132290c1708a4f0662291c16b803c921f197c48280150cbe191444c8579813e2942053c579014d174e0a785d28ba3004402f85d0920706dc0f148f9927e026c50f48f38616010a446c3f9073921a6036814d0ba116860058102846b090c144400380060a4a053c1970a1500562dc80d702e2029c08b8903002a23cc4c1814d00c604cc59c85a1164e223200ac11f023a045c06b8015165e074c11a401582e221a4482894d029a018c00a85d090d305c44eb813316721684434807100c6264441a88f91572243a434cb0d10d1275e0a68b7916ca20d24c8c8bb16ca275a481c11d1206264400e823493cb2b1408249bb86a62a824c8c075043e03224bcc021006d25d6198899c928b074c44c49038c8a217247fc431019d22364798167124521a641a884902cf0054020416382ce15a40b140df81fa037c270480784860b54146466789da15b2331c63308c11986121828c8cbf074c05345e989de05a22e9c01701aa17460208b25026516e605381d313e1092612482470a59069605c85a482c3161455b41518b0e103c2bd40a7814e05840d28a2f12ea284c403890302f6078405b80d7026e17342e78b091672170c57e8b3b0b42043410185390b72264403080a90cb217442d384010002054427c8573008619a41f386068b7328bc06b8201128a2cbc4468119164e26ea0d2c161014e19840d285e902e62c1c0478a1a834b1984053817302c2035c32f8b090ba616e44bc896b11da0854030814d034916e605380d702e6058432f811f023a045c59c85a10b9e2cec33086630b722282331c66300c6053433389cb14c20084020803d00320b8c52e466780c605342e8466391e6242410a8b848cbf04cc32f814d11d919860538661022e04744d88b651109198605381610cc2045c08e896d16ca2152330c0d702e6197c2e78b3b022e04743308b771141198608e80d7170a084c0d081a31586174441a465f826e04cc0f0814d12110586053864502c228bc4ba8a13111a05ec0f080d7026e173c57e81191376009c32f89911702023c4a2465f911a04644dd802716f5058632280a702c217a608e888486432df44c74161814e19140b0832101ae05cc08e885d10aa08542f3c1e1170a171609b8b090bcd0c8608e88a082c3045c08e88690f4e009c0b042018112196209ac5c50529029e4b889fd13be27940f0817b016e080447f80a7029a04d42e78b3b170a084c10a898d158621ec5938123135508064b889fd016e277c0bd81e113ca191443d85e9131a)) (q (ReplayFast.packedGroup 6 0x10a60618428981f0e1c1d64c0d97f2071a2dac61d0b6a0282605c2a1075929065208556981307cc0de820503d91a6e604869b07d61aa2604c3ed07d21a7a603c0270099301631b86390bbe186c60281c697f714445fd4c058a3a0e5a601c0f512d53006107857e95a302b456845e58c66117225ac4b50d3116e62f285350b712ffe2c2857e86d70dac02d49038a5e162c2b645e18bc2240a5f6c61b0c6d19ae5f6866a97fb09d453d4bfb8a82192458ec5d70c2e2c725fcc51d07292fde0418376972b2e542a14bc58a9a2f1231fcb9b0c9118be31f862e97eb00bc08149ab935622725f9c00902051996332854097e30a0c5f7c0fb08e92fb6325864c978b181c324864c95df11fc577453d8a9a181c324853c8fbf0e6450c81c88fbb1f7420e84230fbd2c761ca851d038920a658e85428fbb1f742108828920313b448045cb816e172a32dc06b0cb52eae2778bc48b2b005c2ca4ba997522eaa57cc3f315f12c362998b0c8e7b12a439e48f380ca23ca4d0c08513412fae0c48b569427161c509465580de1952587c17d161d0bce19782f297b7062c5564af189de2bc25b0c07d16c12d1602f8b44978716245ed489989d62262246c48d17852fa62c2854697cf162c55b4be58b0a15f254ac18d15292f8e2ad857a97c30d540c8805a97bf06f40ed4bdd840e15f25edc2090af92f6625680f309ce25aa5ebc4ad01e6139c5eac12b12d618c42e34bd383e2038c5e8c38701592f3e22284eb08e10c8606b8320974f161c2bf4ba1810a0204101473b8886127231fc73b0c7d1cfe03e81b08c5f1cec462862f11911cee5d38ba0895f1cfc257873a979b15ac2b3813d02d5040606d81009797113c0064aef8a6a2bbc2b942f3847a0c141794bb3891e2df24d4c9a9023a2eca5e4c4ed08a20bec26d467781e203d433b4a47948e02b25e3c009011d2f1609f81649787148429380e3030e0452130c2bd06160064032833104762e1c2fe8aff0bea184413083b306b52f0611d83310152167c5dfcaff05252ef60658acd0191116e272845a97770fe41d04bb987ca0df41c94bb78ae62a242a04999811623b2214c99908512ed61ea80ac976704644dc485182b2012a2cac153008908a641e848310a1088e114822286bf16541af45998b32150a520c5df0391225644a8897058a290244ac2b9055622525d8c2b7058622925d7c2b514a52eb61658a4897572eac53282cf14cd2eae16282c714f12ea615782bb057229b25d3c2b9056a0aec5414ba5916e0aac45648bb8702253241bc8bb061220da510c3e514412e8e1fc8a8a97432e8416582cd14f12e8653882cf14e92e7e22184709127224c4404b9d899e133422184749737175c0e44b998a6a15ca5cbc1fd0aed2e563248b938bae070a52fca5f0a85109e1f48426959f13cc56749a99352048c4f14891822e04644484b9194a2070a449c1171125252e4a5883f024224d25c7ca1916312e3608e811913652e2e22184a09713120c4454b8784760aac1494b858012002c5c0ca85073d2dfe2fb860a96fb0d4c1524b7b86262de6122830096ef05dc0318b00864305e408642f787e60bdc1904b5d850a00ac23a4b51841e28a25a6c36f08652d1e29b86c9167b13f40a84b3b818e0db421c4b31810610da24ac40f02a228a42c3843303ae0e0429983ad07361254551496d83e625b2596c08d0d552c960f9856c961b0e042964acd8b1e2b32583c01f00792bf6264854695f7146c0e345118a22144c50e4a178412285a29ec5350a792be617e832894f7110c53d492f88e211bc017892e95e3111409c84dc958f09ac13e800c955f00a40274a7f888629f615084a094f712fc2374a6f84822bea52fc6490bae2c62528c6150bb5291e1f780ca947b2b1c58b4a2f8c92288e2eb8b1694430df41ca4a1d872a071450cc5df0c39285e2c4857e942b110c2964a13881e10da505c18d01c20452074c18715e5039e07380e90a59277e1218a46939704a44fc49c582fe02ec58049b183ce02aa4d5ca450582294a4d1c185035d26861a283728e83036c0a3473d896a1d02257c4af09521cf2332c6650c8d267e183830511b926760158094933318b432e418f831e016a4c9c4ed09b9263e2f6821892f700bc236810292ef00bc00649758b0e15ea4b9c1a903ee13d4024816892e305c406a814b02650a4602c8057022a001c01d41b386960a420d6c1b300aa06b22f7cadd0bdd25b610281bd03d525ae220845c929b0fd41cd49458736149c237493f87060e6a148c24b05490a1e1438009052124e60148313125f0914144439d87e20e0c1ce490187e614d422282fd07b2240426d492384f2243e1c0839e920b163c219490189ee0ff42b948f98a4e11c4237802f048e0a22476c3f5117f0e041ce48bd84fe11d2450c13f15a1226622284da910b0fcc17e83d890f7112400646218c4218641ca485d8a6a150242ac18f0421212622484470019179e1c383da8ba707d42b645cf827e13722e6cb1d0a79171609f81ea8b73192c2a0457980ea016a21dc3f307bd10d6014804c8827020c5a843d38a62040a1a0c44b09b50c86209838707b1088627a832884270f4c05642038876157421a420180fa04de0118aae820f0e1c1f7840907b102a6032801906160112044c4eb0b71005600a808913be02a4442832116a62852054c0a9131e) (ReplayFast.packedGroup 6 0x1f43ea803f0fb60b9421e469799be24241dc83bf0aca158434b864516ca01ec01f86a90fb6209406480590fd6327c0b647eb8a6219da3edc5310a6603d43ac46a980f600fc3f787ea8d2f337c04e87af0f3e24241dc83c1077e148c3ed83ad0ac6156429986a90d2e0b6421947db8a6614c4596852f03be158c35487db08121acc0568c6b181219fa3f5c03716ca008c3f547ef8c8a2d943da87f305ca0b743f782610fd924260468ce68a1f139c2874151945205440cbc9091426065c64e4b4d827e25b2412c5630ab22d3402d47db945205444848a130416327220fc7dd0fb6107c211882499db0c4c1474ce385da0bbc6718ceb863610d2674c0230cc12d362068b4c8eb70efc3ad4ce78a5e14cc3584ce5811a1ac2361c6b107661b0a66fc08d19bd338e03c807305dd3386298852f197d337e29885330ec614bc29984b70ed9337615084ce98d703d46354cdb882a02b2620c1e90426310266cc4fd09b9143e07b850e99af21ac15c89d2999b333445f4cd581ea143a64dc4fd178530de279847093d30fe461b49c386aa326a4d7c355069a0d02449c387049d21be4d7889310dd26be4d7811d0232270a4d7c9af024627a20dcc1b90389031621080c4986b14d42738c3499a7159c2b5816896ff08f417a8b7f04c51b4607a86d099a30e0445f8cb90735333e47683f5199b00b41cd4ccb89e211da664c1911939331e059806f0b5d331666289c9145a045c4fc4cc5998a049408d89e0998b26cc08f89a69987162464c857e96632cc42194cc1801200ea65fccbf096212dc3c24cbf8f1212b43c64cbd89721e2265dc5010282137265cc02d011d32de0738146996b0d345bc4cb381c2124408a4cb1878602b2082c46d020932be0738ada995b14ec2674cab958a11c2485c335067e242a654c2e1087917e62fc85a28d7f008408180fd09e611ba348c6bf01861a425c8c58b08792bbe03e8b228d2b1a5406186c49553062c5a18aa88cbf0ac432f4a9389d62bba21dc2fd0875143e549850f17212a4e549853e994f0cbc1ae4105805e04124a4c08d076602544a446e1877e0ee4370463d89ee18f2652c02f190516de2c58546800300042db4ca388260d141d64ca1867a2e1a0c6c18d00b5323619b824105252bbe22284dc95cb2b9458c463389062bba22dc63308b52fc62a881b70a3d17160fa85c48b9f173c09f8c2c8b9f13bc2e74bd389ea2fc245ec4f111792eae0fa8baa8b2b018c2ca4af989da2be24d0c2d91341059e03081668bcf0fbc2f3432589e63232191c1c117a5099619285670645006e00d82b7047611641c88264993f06a40d3805a892b0fd424a4039803e00e2284c5090af932760418b149937062c5ab4c998416016a62fcc5f1719325e011803c992b137454a84a49927321c0d74a57975222ac52b88c8992306dc0fe8596991f320c1ef4c8d889203e423845e78812179a0f2c1b703fa0792645c1df03b532265db8c50990f06140c584dc98eb11142388c75190b00bc23748f3803223ca641c2450019093e12783008b2f165c0e14c81913a28ac08e89f498ff064c08a4b8d83fa086252bc2ad116528fe51f8a570ae2296a431cbb70a590d661f583588ec31d844318b8d134d31f602a821098f70acc166889698eb11142708b3508e12ede0df800c8ec31d8463a4783832a0452395c3b9077e1caa2bac5350ae91d7e29a8bb68e6f27d44e3811911391cbe39b872f0ebd1d86091811710e91ce644f8a2d023a27e21d7c3af0e721d82383cb170e0d1dc61d687478a56076a1d7c7470ee20ebc3c14739876a0ec439c4c7983fa078a63bc08d124d31d64f08b8d110d31ce016809498e3015c0674b9997322784090888698df0e241284c6d962e07f42f04c6b945e19325ccc11f025221d2335c66b17311b661dc83c10db131a6188856c986b03dc61a4c6781e61b72255c4ab0f1924262c3890898cb03dc37d4aeb8b162baa1b2c36d06ca016a5c8cb9108b92f2e296844d889a2f2a631c26d0741199629a866493cb00bc4f24c61882e15ea5fcca19072d1ca612e825b0e5118662c88ae10c322fe261cc0c31871317e2f781c498bb001c04a436b86c60daa62dc07b007d316601280949513130c5f445758a822a242ba472f877a1cba4c8c1911321315e1c4829b04a110a61c4852c86b30d642144c55958e11ba629c1d103d531461c3852c88e7110c2394c4f8542127210dc0c304350de61bc8540989b001c005828898970e9c2964a158a62285239bc3b3076e1cda3b0c76107761cc2624cc4703d507b60f68c4783820032622c44901d5310e194807906ed31060f584d50a5930fe29881c1089214b2214c3bd085130f607881c297fb13c45fe4c3b837a083c0f54c398c0e17b410d493f87e224fa61bc27f07352e8e13f8ba2986b1934549ca930c92146c5c94b918a262e4231fc63f0a852bee56e8afa9867113c2964c318a4e30c2212c359084930c608884a4985f0b2416182b714c530b629481ea985706f45864c29827605aa3a9c5350a6e1d4a613c1bd041a07aa612c6bd07d61a82611c3f1070600bc01583a0984314bc0de852c983f06f40f841ef8ad607ba60ec08d072930662ef8c18983700bc1464c198a26070a60bc5fd170d07be05681ee982b148424e4c1384a61f7a43dc47708e20a0c43d458d83f61632608ca510391))) (q (q (ReplayFast.packedGroup 6 0x8ec14a860301a6233c50588d502fa34742d7806911ae03a439344a389ee02c40868d2509452c0e0bb8b008e4f02c4474824d11c60b84468810d11be0cfc46e82ad04760a542fe8b0900fe235469980d5030e0a7e0d781491a950936472810d11be02c447482b300d60cfc06988cf1a4234220c1ccc111c1043605888e9021a015c1a2834b11c623840c188d7049a0a7c5588d0511ba09944cf847319e20afc393424d821a0d1447180d3119e0d44473842104061df20c1c10d0336015c02c80b111d2047c09288d311a2356c14f8b6c821b02c4474810d11ae047c09288d311a2008406c800d0486093435f410d816223a46a480d3119e01f45ac8d3b169e23540c488d301ae236c6a280b305b6238c086806b0b86060a058c0b111c617ee172813580fe00fa058c0d3119e04d405a88e70756237c67980b111c104d658188d700fa2d845c385fb11d6239c1a6813496c3034c46788e119e634fc46f45fb9606235c2fd82dd16c2092c69e8d4111a517ee1998b0311ae080446e8cb300d6237c154823b0bf60a4a5c3c34f170d34fe58188d700fa34fa581c7b31606237c46c82dd007e00f402b83a9039e00242454b03960623746aec02305c600f2659c0d3119e108c4724b0384760aa41988cb300d62c0c1494d2981a6233c198835511ce34a42108d2a9ab7235c08a80d9024a234268bc44508e92cfe46a80b31a71131624789df1766131412684eb08e927f64fe807f105e2cfc46b88d903aa047446949fd967e235c1a48d1711a604744fe882e9a2f065402d4bdb8486345a59fc8e9167e20bc47288d917b6027c4674d5986e60fdc1bb4d579a5a233a58ac08516292d065a088e095a72b4c46c4d55823e048446b8d3b105d2d6e0c088eb06922d6a6a9c0bb03a6236a466c0bb1199353e20e833300d6169430686571a9e0c0c55383c300a533d619a835711c234346a7823d19e92aae05a8aaa9aa306fc6188c3283070cd40c18b0096a7236c0598b53119d353e035835711c23434197835a9a9b0d4c5c3c18b1a752cfe1728085007d2c560c58b1493fb045c08f88d1157223a22d4c5a9017602d446d88cf1a6a27f22d4c33f02fa2cfc2d48483170e234a2d4c17d067e01ac2d44b3f80d616bc3018b3e9a9705f40994d4982de05dc69d88d69a8b046c08f88d11562235a035c06b00de35122e8c2a90ba1351e186837280d301b40348d45919e034c4174d3782aa06ba59fc479167d33061a688e6970f03a469b88d0953b0cbc11e82f492e30cc43088aff170d034e69280d292170b6c6608a9c81a7234c06988e912e2242c46b4d43823e235a0c6c11f11d1034e6a288df01a623ac0c68d429a8b0b7462d4d4391b22f6c46b4d1d81663472555c3331555350601088d1022e340446b4d3f85ba00fa69ec2dd09260a441524d3b80fa016a69cc17b16012d6e0b9817911ae2d6c46a4d378232349a4bbc24912ed33ce694806f19e6184468488e4996705bc0b8817302ee23544698cb311d534d610e88d89a672344698c12511ad34be02b807d11ae34c416e8d2e9a63002c15284931a5f0494474418d831a234c4b8cb65022e23420c6c0d311d606542488115000e2af2069c0d3031a235a069c20111ba0cfc4728b870c02164c56b88d101a6061c69740d391a6060424180d30219063603d803700f604dc46e833f0042234408b88d3007e239415382e5170e238c2fe8aff00e22c24308835d06c2343420e88e7069a06344b888d49a5f2cac696c22711b104d65a78b5911a604d446a4d2b80e20d82694c2b111c9349e4698d2583aa2362691c33f052d348668d8610919b233446d4d1f8756239a466c1d311b102c60588bb5119934760ec88da9a372bfc14b4d19905e0ae44724135826a23a4485c11b15ae234209acd01054e080446e82dd05ca237c4858483047604d45874d1785aa2eca68acd1511560ad45344d1585520abc460472f8e5e1cae1e0872a9a27139c27286de8eb30ee41df87589a2304a409189da8dff1bfc37783b10dcd343e04686709a1b34344ae830911c53436185830511c1342e5b38b99973220522d5c5310b553426198842305620d8267cc00905491eee29781df0f7533b601485310a6633b2653c305194e33d6307860905e933b61228cec994f0c146534c4f8a5e077c3e34b998d2e1f1a4a5c697105524f62908c4e8e731eac34b87928d5b0234356462197321ce21e3c37d0c420f1a427c94b19ea213c08e893c99eb33e408f883c90df21bc6858cf51a1221bc6858cf510c100e603f80389a1721bc0928127023621ca684c11f10bd341e03e8d05804600ea681c2bf14e1340603e803e99ff001c005828c99fb023c4764cfb8a8e15746684cf9824204a449a4cf7841228a262fc1b718bd33d60908129024e2692537c33714dd33ce57f8c8c917311fc45c4b1b96362c5a678c8d108b22372677caff0529331e3018cc690f713c443d4ce789e211ba66ac4b719a9337e34083e50cfd2fbe279828517dd2eae09f81f5175632760b58077009907a60f4852c972710542bd448d9416123426e4a138f5e209c15a882092132e4c28d845e8b4300bc2d0828c8dd303d407886e88fdf146c0e147eb8a6214bc26347db85b2133a354c5310a5e133a34bccdf0ac615942ac852f0136027448483b9077e1a5c3ec87e10f2e077c0e9823315ae) (ReplayFast.packedGroup 6 0x318a468c44f1975216e1fb885a8823161c20848cf89d6286a466c381199d22c603c8cea914f0aa45e0432381c20c8a452c20b132107be1f781ee90d306fc619485b8b1e2cea42cc0ff0206036c669443580ea10d242bc02b15cd20be0478093005a24fa0c6c18d1a2a0ae415882ab115106360c6882f058a0af4458482f94c60b2c452418d831a29923d9c58b086508be2c4822e8eb70444075473d87ee2e0a394c4f50ba51c9e5908b8c831b063453846a78a5606f40df80ab191d1a561a483768cb7138426d81910a150e6e1fc839a8cb30514075460b982225aa301c469099108be117857e8c0313ac68b445d81ea11722ffc3871109117632185570c2a177c3f7845c8b8728bc42e42598e521cb412c8748884b0fac21245c1811a1a2a2d7cb17039216b6046867e8a0f11140af84f11a2e012e57c802702b2012a208c4110a0e15ea254c4a90a6e2ba2117c589046208bc4e1857c8b5322a418388a68b27002c626887b051912be2c78b24895715ac2af8436894704fc568404d80ea0094026447f8d2a03344cb440789c205ac1a78b7a821b043425d84ab0f110d46005814703222f2214fc0f5053e07221a1c34306a2216c08c898686a3048c08b8858868725fc42b811d12f90cee010803c863313bc09f81f502d50c461408bba853f294422f4299811a1aba126c08d0d4d08f61dc875a844307cc118418d9a2a0b04459418589e611d20c1c4ef027e13820c0caf904da05f60068453028a057e17e8a1e8097012c03c862a82b70ccc05d85a482af01b4581411b80de290a086c4af0e7a1d12074c50b069e1382069c07702ae268a034c2f909da0d02033c0d912ed004e0098069105e019c04088cf013e2392058c155035901ae210840680cf019c46b40138026019e69288d300d2047441740139a4e02c447188d700ce004c19a8182802703a406988d502f202c4471806b11ae004c0c08b0081d3236446b886916a5019e06988d501ae05e446c80b111c601ac46b806700b20cb41a8835311ce23ac6a985ad16720a7a069c069105e04640be40b191ae02c40338345169e234c0698b5911aa035c4fe88eb002606b40a483210b822c246a540d3816223a4033834505b227f44758b5911aa35644d083030026034c188831911c2237419d823d05ea06043054067821a063405888e901d2046c46f8069105e0884470815f11ba0abc46f80b111d2046c074822111c2057c46e823b13fa23ac19f801300d220bc14a8aff15a6056c0d888db119e06140338b3e82bf0b7c6a3415b81d201a441787b3023206b4468815f02b623fa110c8df016203a44fe88eb067e004c1208221052a17f458481b1035a06140a488d501ae352a110c0691a31063659188d281d3237c471833100d220bc15a806b0236004c0748b5911aa06c446c818911b62d4c68d8d3881d3046c5a788d311be03a40c1c65911d506062e1832081d30cc4034882f00d6046446888d9044e087446788db016603a446a8d390b862c3a08dc8df00b206c45a4832d002602c4034882f1a4a234c69688cf00ce0634471818111d60d5408d88e715fe271469a88da830301a441781810232234446c8155043a23545a985a90cb6060a0c6c069105e34b44678067065a01644fe8b5f06862d6c47588e711c202d414c411b80d220bc4fe834f1682238a069c7b304462362009cd2511a611e405888e9021a17fc475848311be034c0d9801311c626845518345035a35641104013816223a408685ff11d63494469848311be11e406981b311c201a4417801311ba277c02c81b080270d5c19d8013058234345bf84550991034e69288d3016223a408685ff11d6060416c80d311c50436034882f11ca027c6ab40d39a3e0b5446e88e5054e01a441788cd1a9d02c6034882f0242349a034c0d308f20934034859311ad01a6126806911d602c4474810d11c60d2408d805a821b09340698479021a237c03488eb016223a419882b3031a065402d834f1a522384308824119dd093606980b111d201f446b807f11c6043446f82b3066211e46598d211a55034e05888e9049a234c069805500ae3552069c10d11be02c4474824d11a611fc03488eb01a6233c0c684a311ad063646980b10319164e08688df00d223ac05888e901a6233c251cb1503162e1c471805b11c201ac19882b306aa0904473829508422bfc308835b133e0a460118036849b01a447581950f062bcc00388d1006e02c4474807d1a61043603488eb049a0a4408688d10946234c6978782894702c4474806911d635346a1410d852202c4474806911d6353446b824d00aa2bcc0864291816223a403488eb1a9a235c24d810c849b01a4475835300b601a44758d4d11ae02c4474811b832a043608f88d280d302c4474806908f211f423d88d311be0434471806b066a046c468802101b22bcc00680550472090c125803b11ba23841538ca6823702c4474806908f6237c23e88d308f2046c02a8d2f0229046e05888e900d211e423d88df021a238c23e88d301a6233c01d82a705ae2374472842319ea0d2c5a78d30807700ec1488cf8821b01fc4854069849a238c08688df067e02c447482e111ba0ab411d82950c02164c03488d300fe02c44748321023e046c46a817d91ae2344074c1851a6d01a6251810d11be0cfc05888e9049a238c17088dd055a)) (q (ReplayFast.packedGroup 6 0x282c08a4541953a2e2a258c4b10ecd031e64f80c703ee08ca25bc3a715890d3e2a084b7161e09f41358275176e129c275834e94c709c4531427f84fe339a58ac3b9077e1d721a7c34f179d2c3e25b84a7119d2c0e258878e847b12c411e41ff89e607fa491cb2712452c062338498822b04540c3816495f314dc3c74ae780aa01641ba4ae584e22c340df8a6388860a14531434f8a62129c22288cf03fe14b413e8c75166a224c1a784dc95a7301c0b44ad1976e2c32557c89d129e02644cb4aa38676325c23b4a9d892e0bb2538c3ef0ad929be29983830a59298e2998a8510c529461ec85630a59290e012816c841b083402d4a31800205aa517c1650d9e05a21bcc53507c60ffc1bc4a1b8a4e0ea425044b7896e1b1a50ccbb7179525d61b7897500b527f650b8355178527a62048c0e8443081411045ef962e17bc10b49cb822212822e7c1f50b9d0e261c48bca938b0f941be8bf91631268e1fb843c934313fc280805a933f05a456286ce840f081c0f98a17178631044b6499b84a6022c487483789fa160a064c057019120d650584e0882f105c02d45a98b5220dc182830b10691cd61df873493232dc40b24987815a30224bac0c7087925460fa895092b30fdc0a84951827e30ea4a2c415142d23861f2837d011a238460e44df874a32da140c44b192905f6136828102f910ee09f8c2d03050e861428b5d074106060c0828115f1013e0278aaf004e18020d5cc870355029e05381e70875029e27682fd02be137c22580a687bb221429383f305fa057c4d883dc832f0fbc0cb417d82fa0a2a205c6270a59065e2058197126b102c4ba492787e6199a2bdc4fd0af5244e277856c9217112c27e8be309b923fe2788aba91db09b41cd48eb83ce02ba419c111093d16a62d4883291d3045c3cd48e589de137246fc935107e046449548bd898616da458c3c30601116e272844108b5228e091887e90bb130c13c85470ab615744a248558ab2158c2194843896a205a3a2c58f086d12d625a8cbd0e890b5e16b8c96892f125c19d4807855a340a3a6ca6d14f20aa454143d18b3a02a21a6c3d1069a093a39dc6fd03421c9236ec1f503d51afe0d086fa8d630cbc183835b1652011224cc42900190e2e1c5800c892f008401b805515e61b7406c84990922125c35f44998d6200ec24c46b1804200dc02a8af301b21ac40814499804200dc02a8af30dba036424c86be8e4f0cd41b046dd8042036456381028db7008408145b9898616e22c3c3ef0b16102412641978b0e065a367c02702051b1606b817902651aee2778453027a137235cc1f5027e17a2358c4bf0e7500ee16e8d3d0926002c01d80550229187622080f50c391a362be89c30afd1a160b88b008d0302141bb467f8cfe1d3427486f28cff139c27286dc8cfb139c336c4e50db519962058ba68c3b12b422f45c193d2149c45e4401827a114c07541e5979e09d4266400183ca15ac6688401000207dc066809301861abc1d98c768b7309d446745b589ca1c0a2d7c4fd068116b65db800d08a62c322cbc4bf173d15de36283b10d6515d62668bce8a8312ec34c40d580ca0352200c0010d810f1e13a860083c72a6c26d40bd869e0c02000c00103ee15ac2af80bd0802078c126840f0d660ee43674339811a1aca0f1c00103ca078c05e84010672339442e83fd03fa15dc33685f101362e3219cc1e303ca07dc05e856b0abe0ce41fe824c8673239436540bd8ad633442af856b03ee093420786cd00022f9c2db81e303ca024c35781fd0ad6157c0468c5f017a027c21e85fb03a6210a108c70309ca1c3a0ffc32518a907960fb869283c707d434141c5805e11b440341b9878a0ce402940d5860e0cbc58240a58126233404740018b7207d40fb856b0abe078c42e83fd000207ec0528665038a1a12052c56b0abe21740fb81f50b72078c00083fd014a237c0dc88ed01aa07160e98be6837315ac2af81f703ea16e40f1856f000231f4064843d0422062442a8093070225344588b2702c502960fb85b908020792000c1f50b7221742af856b03ee078c0a48575087a100405783fd0126150405286810cfa337c33f85ad017e03041be839512a2244c1e383ab0c3a07fc4ac85df066e07140dc8001037629ba052c09303ca07f4052895101aa02642db85fb114515064cd89270a8207f42e0457583ea16e42af85650ad607dc0f18569017a2ef403d8081080215040f281b703fa165c4518123146115063408cdf0cfe16b41be85b507290796346868b0b8223aa0f1c54103ca078c343454183c61aea0f2c24d081e07943598401919a33f2126cb31019210da0f2c08d11d5078e207857b032f065c2bf40d58d72339435888eb0d09029629a85410c92175c2d780a519be23a433f40a58a6a150432985f10c92178c2eb81b703fa2c640f2872711be085c0f18575049a0294060840102ee035458948eb971e288242ec56b0aca157c2b48b31177a10da2dcc1f511ba07dc2b58cd1019a024c14c86c10b72249c06186928b730ecc35741e58b720792393c72710b923a62d68bfa82f705fc0bd89dc91cf111464448e595ca2e5a471c27d04d63222470ca19038d237e0fe866491bb02ac2f344b5896a1b1a1efc0ab07bd0f1e1f283c691b712dc63548d9823a272a46bc3051539235604286948ba30cc42e848d387f2) (q (ReplayFast.packedGroup 6 0x10d429d84eb0a6211143008bcf0396199421984bf167110ce298858f088a14ec266827d04d610cc5db8c4a886b13ac29884450c022f3c21a827d04d62edc32784af0ad61d0c20384988e8714c42758bcf0c0210d4257866599ee1992257c58f095e15b2332c12d069e0f8433286b28e5b13a437e4665978a0ee43c2464f8b1e29b41f784af844a279a21aca8302590a1611b8600825b18040968237888a0886142827115a1087e14c83988397163c11084ae825b087c22281f709d618042988a6d080e163c5e7853b025a08bc0e582010b2e271c44e8115023227d20e5c4eb0c02163c298822f035207dc2228a6d03962b345e78c73099a2a6411b842b9342076425242378b1e08c421589a1129e28fc19c422f83ee05b421a82368397163c1048bc313fa031c52a412d89d614c410f844503ee18045368407158e13ac298821f03ee18045368acd07c2072c0d4819b0c022f3c29d84cd1532094c222834f0a86192432786170b9208bc08481cd025a28541bd8393006a1cb2117c9a10949072e0fb858f02da10d4014823303962b2210fc58f043e15ac0f9822f04122f0c4fe86650e8614144ba422f843e07cc46e8934843f087c27585310b1e1114536856d044224d4104822e84430814110889116e5087e2c78601179e14ec10f856b03e608944f38b3991ba1b4a10fc4eb0a6218045e7853b14da2ce436982df043e24d6275853b179e18043698597088a228c02c80e9152a24d2369c44509d6133462686d309fe14045bc814709c12ce6275853114da261a219c2df08651c263848bb90e0924d626688a305c62d2c43648298a2a20a2208c41109fa16bc49a8b7888e712fc2394b0b80fa05b2560c9c7113a048c5154abd89e605b239ac3c10e690c0609e86bb011213fc18049ad96720c66014831882a30f840a8453d87261e1429e876e8e8713ac3008445189a1b4c2828743028e26b254cc48f154e22621e4c3fd079219ac27b889895070f041dc872c94eb2f3c32c8a4c94e3282c629463d8c7a2a4a398c3c107721cc2536c58f14e129ae1da8bb88d670ee43594a6987de0f6a369ca931132051c02c8b788a1314243694407827a101a533c36b0655299632285fb04c91c86390874694b713f454946c596161b124cbc023157a32a2391c9a910f2045c4454691819a27d44cb8a5b1496120c34846bf8d7e1c8a52bc26f0be1242e4858caf106d2956282850300b51e163a484e90dc5142627487028417162410585088ea31d44272878481e703cc2f241e583ca180222dc25d08b5293656384cc94931804171886c8b9b173437d48a5914a1d023bfc36915311da652487788cbb0d945604643850611d228cc65d0c86186c30a84610a3211041cb87688ea71d9c12280888e87002400385050a06051c18084e08e430e9c0e9857e8b9b13a43aa4581860232d42c043598a7a173429b87530e421d0c1ac877e85ff0e2c17f46f59a261bd21a8c62706a2003233ac0c30ce919ce1aa865a8ce319c41f286728e9f1b5c273871c8deb1d3c27486f481d7111407589ac85ef0bdc17e865a9493139c37649e785be10f244dca1f0f110d461a889e6900f015402b850a8e9b125c44d42b3856630bc5248a6b0562299a159c74d100e29a41598a6494930af41558a7485ff0bfc1284a1f89ca1d52502cc9d02c91d9624884dc8b03140c2c0470b8a0631822a8c54f0aa21c2a1d8c3b10ec9279e17d8a1e8cfb19f437889bb89d21d2a36cc6d9057d23164dd862e91830bec04446d994920a3215fc6d9057e0b3c16182c91151227e52b8ba91762227a1c4c389001922b60d98b7d1131228e5bc865a907b112c58646e59076045c41e46d9857e1b6416282bd11891b6645682cb14d50b3636c83b70dc90afe16688a3057e0b0446448a391820b1c5414895912e228a441c3f9065111f644a8b4088f711f443c847b110526b63008c830111228e5258baf113903a607484dc9123020464942cd94da29a416688aa90db228c448886d023a26fa451c9e7114626b245cc86d13b20ad44ea447d88fa22e243eca0510fa0ac443c4a0585720b2c5024a0790fe281c15a8a0c855f289c51282af110d2926121862e913f2ea45d2489b9492227a44bca4d11360ac444b4a4d85722eb244fc89f14aa0ad45264b41948a22741578a4a8d6b0fac1f386b4921b0c14185890c967f14641cb4b338506003231fcae3040205b22f8c4f1173a332a097c5430ca617c432785c903422ccc078812f013218fa54ec299129d1a7614c891c87c70f8c34e46c18d26030c360472780b2328a038c0710e4d01ae199806a8cbf01bc32f40c580de031243dc44710f529fe25f8a7e9067113c419443b83ea10ea223c4471539234e1c288d29677079c6204407880e1372262c3530989164e0038592823702d408d406b816a01aa59cc4ef1755197e198865e818b02d40624a3d8aa228f2594c4eb18e91a3e34780c30d7910e61518c6e881f0d9421c421f881e28a410f82028d3f0e1c2048c0a87c70f8c34f4b2396461aba1f4c6af07d21b02355cb290d551dae1dc876a8d171dac1d8877e8d131a2c1f6868896530fb43504b2580aa032a569cad302c9292663d889b0576292239ec53109e21cf242dca29081e216c64c4b2387da1a8a590c3ef07bd2c3e0648202953b09bc6734767952602242818300822b) (ReplayFast.packedGroup 6 0x1506158888e8a7b0d24285453589d610ea28cc35516d5139e1a78640895f06843784449889212bc4a644c5827606a20bcc0d702f22c4a0f5ca0b18fe07aa137c26f16650c962238325001a03ec43d43dd81f20f72224c4f3089203e423a44af8a4e2fbc54244a9978e2e1223fc09312ce29e450883390c661ab222dc2fd165110ee22280e8886b11146154433888a3142218c44b152a1d921c9c26f05062eda136cc65143e0e4c28c876d04ba2b52128c44b05460bec136825088330fb422d4411837a1712206c9a113250f8e5718b6d07bf01fc19543dd835206fc070840087b72f2400643c98a561262146c02305190e6633984da872f0bec006426985f609a42288c568727164457d85e4870b0bec21c42f789da0bda1c1c24710ad0d665e48993028a003218cc4cf1055091e0058bf2830303fc08740f389ce03ca0bec3830a6607cc2768273110a29b40be8ab300f206020bec17d0c5508062c7870b10b5060e0fb858f15222532053c2fd030610ec29380a683830704123413182620802180c00103f109c612e8396826304c43514107820e06cc4f4424788a61962110c6b507c506a622781a884230e144764207871a25220dcc4bf0a8102e605c81b8836f01bc555412f840e3022053c0a707b9043e0878bc3025e013c1008b4d19aa084427e80f5036e12a43a84201809e1b1a097c04f025e19f466a412f821e013c0978201009e19f4612870f147a03c43784201942e2f0c0f9896d18122cec299875901262cb43e7412f99ee043e097810f19aa06162728756825f043c027878a821f013c0978b4d021d04be363813111b61c0a087c04f021e04bc37a8cd48263139466a412f821e0d3c61a866d19a9043e027878b009e1bc41a7864d0c92175c2a6812f0cfa043c0788999039104be29a854d0d5626ec58f410f984a181a064ccc70525013e027812f0192110c0c2853108862fbc13881310602298a064c04f025e043c06484f30b2e110c0c284fd19b216bc5788939000208040b68b4316f1080627e8b93070e10542ae883713620f6a0d8c11309490326110804f025e13cc2cb8443030a043c61b834f0a7606c41008a9903be1cc439780c916f2226427b84910cd619041fe81fb0ee1080627985970a76237439741b1869e04bc0d885430c92185c10041b1809e110c097818509e6165c6398c970a76043c0ef8221186e091c64381b101022aba123c387000213cc1a7853b02da24e444c8b2107be13141d683c908fd08860278443025e061427985970a6206f418c8ac8825f013c097844315ca180210fc531070624fc4348a6282630e0c431412f809e04bc25f8bce825f043c097853b009e13ac30084110e5e06b40ef8c97158104be02784eb0b2e2a0c087853b009e13ac0ef86010b2e325c0d68253179e110c1a785310ec2124c2488281026206f410f8c510d1204bc338421f8a86192430b88290a7904c612985310a7615543c285430c92175c2f1861707260dec28e8a15187a06f436985090dae04c40f184151215078e39686de839703c44d9419780ca1ac2027c445009e0884300413198f207f4098863c809f013c0cb8b148193032420682030692078a027c04f069e18044d68253032e1a6c2a186490c2e072c382829914bd065e300804f135a11145e7800109e614ec46e819684030d3c30089ad04a60a6452f8708839702341cc4197880e2932027c10f0a7613ac5e78601088a013c0cb80cd043e072c10082d505be06b40ef808714aa2a4c5058b150d21087e08781970c02094c22284eb069e14ec10f8201035a077c58a8ac0843f14ec34d872f0a86192430b853d0a2a0d6410f8784845f136c1a68582832f111430084eb021e14ec0e58201035a077c11781970ea6282c3b0422f8396043c300827d04d62edc5e782df088a13ac2988c5118962c3c451422593521c8c43342238a7e193457c420188ea0b8c23841a9837e1d6a096c1bd18a2261a087c601088a08840968b15021e07dc30081a904fa09ac5db84eb088a14c4502813d0931043e30081a904fa09ac5db84eb0b2e1114298810f169608044518c4b142d043e087860103522f3c1718ac0840314c4473410f8c0206a413e826b09d604b42228531021e088c64483fa821f04b4275853104020fec087822b044a15b2087c201009e18040d48bcf05c60b7c043810f03e624d4116cbc313fa141402d4201835214c422288e30c01043e3008bcf03520b8c2758597088a14ec5638201045a08cc2c4886d152a043c074422d83522f3c0e88a488403180413e826b176e13ac2cb844514e229d20d4cbcf040213ac30081f70c7e10c40968445045a06a46398c87155e2b2c02d422d8c0204b40fb84eb0a6205b41178029127215742c482891592226412382430d4e10641d6420188621804626812d088a2f3c275853b18e6013c0e58371086608b44488201155d10ce4c386d2845b14c42758bcf088a10cc3008c97045a2c940a38a9309223202116c22d010e2b6c4d08a92886706f41028c0917be14b424883d709b510c6300812d179e14ec2668253069e150c21881cf142910c632486170d360dec215c3930d5d072e29d8574825b180411b812d09d614c42c784450c022f3c21a81cb03ee08bc53682010352101c21984bf153210ac21888970d3110ae2c7842b046110ce29d8a4c8397))))) (q (q (q (ReplayFast.packedGroup 6 0x1c44fb819d00a2014c0f389ef00d627c20cec05d079e27cc164807113ee0ccc20186250c260d820cbc003032e075c4f5419780e227dc1e789f3019223f40cb80c5042a278403e86a6832f01c44fb80b5079e27cc2108333059201742dd85bf0c4617ac202835b0ae20c1c4fd89f109ae05ec2d240c9879e27cc03889f70666000c03b807513c2262421080b503ae27ac10a80c50b76188c201407180e227b41e789f3075627bc4fa82610d1101c61e789f300e20cc4339407180e2075c001407180ae0154038898900f62d5c0644177837a02aa064c87513c2000c46c876101ba25ea038c9eb071621d4011838b10ea01f44f0817500060b241e789f3075627bc5db82390191000e03888fd13ea000c43a80750a0d01c64fa8071079e27cc0bb89ed04c219ca0bbc05700e201540bb898916ae000c43a89f50fee027449b83a70492215c3b041778d4e000e00189ef075601c2001c07311fa27d403883cf13e61fdc0bb89ed0046000c181830713e20d342054003879e27cc198807b131227d4164865f0c22183c57f859d000601cc47e805d008505de03d898900e623f41e789f3061625c432f41598b3e2bfc2e84071879e27cc4fb8071020310744fa4071879e27cc4fb82c905e627bc08088fd00e2262403d808110ea2784008806b13e2079c0ce819680d701ec43a808113c201ac1e789f306660b2402e815906b6183c2ce863d16890566040807b079e27cc02b87f706060c2c26989ed048a2de43b0802f191101c61e789f3059206dc03583cf13e60ccc164838b10ea01f44f0817113ba092c3088aff09ae32344f8406b93f601c44f0808113120b241e789f302b21954308860d02ee188c27d806a82ef0b2457f8d2282b326241e789f3059206da038c3cf13e60ccc164805d00ae1fdc0cd817700e206dc307860d131216740ad81a500f61d844f5896f10ea079c00889f107b20c0c18589ed1126193a080c2f313de27dc1e589f100e621d41e789f313ee056408089ec82b30c14307860911ad04064f8824100ea262405a807713c20f3c4f983330592017408089dd177e1a12080c02900ee01cc3b08159020211b459443cb80ee27841e789f306660b24695807513120f3c4f9860d023601dc24542f393ee1a4417989f1079621d403e848b891627821e5c2f313e2122c4f080810795122e0bb81710c4e27ea179c3cf13e60ccc34d860f0c12167417989e1010201f424546a7871621d2179c3cf13e605d40bb817113d6277435388fd060e16544d380db05e627b401786aa85e70bcc1e183c511d625ba355c24300191a9e0cd80730c4227ec1e789f317b6235c4f6469b85920f3c4f9805d06b60c1c47e80771a562782348c0530d1323f4039807509170f2c43a424b85920f3c69589f280a727dc02b805500a6262403d8b5703ce27c412588750ec21fdc1d489f510ae027449b41e790ea00444f083cf13e60ccc164805d00aa0c1c0cb835b02920534306876113ba06940ad874112de079c4f5405393ee02d41e789f306660b2402e85a500a618341e1835b06060c1c34442c9879e27cc02b87f7054e27d415e82b1059227b44f789f904861a441d4848a8d230f3c4f989f5057a27b4165887500460ac44f78243176d1a2655389f08ce70eac4f7463d829a189e26b89dc8a0f027c4c4447f976a27c21ecc045029a26c44ee43cf80fe21d404183cb93120e2e04f89f484ef1f442b64265801a09dc13242bf8a0e11140af813d12020a0c1c5426d976e076a115cc8715a5071e0e38c050bba11840f9c61b167d07ae46282be82fb12440ca8af2825b21f4503401380261114298812c80270f2c1a781f312da05140de801303d609b45a68c0903ba131c07f810f079e1fcc4e48667045616240568387110a05f41fe83ab0c7a11fa1e7cb4d0ced0f2e0098b4d03ba0f2c2988cbf098e0f3607f82050fe50f2e60480ad037a004c1368b4d03ba31441c384450c4e32fc26380ff199a20bc67286771265004e4c3844b037a2d3460481dd14de004c17e83d7142a14b407f813119ca024c1a0c7c1040b03d43394013870e06f42258a6f04da25b40a18b4d040a07cc0ee83d9142a14b42b0855901fe0d044d789a101260f2c11980d316be0c9c0988ce50f821f2c3e680130ce60c1c63343cb812615840408cc90af201ec193813119ca1f043e281230f2509b660481bd130e0f2c1e683cf04da112c528426d8d12158c5a6898707e207cc2ae892707c207742638cbf01fe024c0988ce512661f4c13686728d13158c5a68987025e30241e783cd0aba159c10281f3037a111450a88990cb6201c5a58a47046519ce07886f28ce314ec52b804e89cf13dc27345e18aae306458f44a38bc22c62053c44517a6029c09f88c1188e128a257c4af0e3919b645c8cd705960ac4433466581f603e400641f1988e07c232cc6590cca22dc08f88788ccb04a408e8a088cb328e4445812113c5193e5628ca48c8303d407886d486c70afc561889e811309d4300844517fa13c432d808900ae0d8c132802710a1165e29885968c7f0004340816c8c7b2c5420483ef0e8905560aa80fe865f024c48e4305865e0c1432b430f861e31a2319c6e303421c52315c13902d5016602c8b428bc700fc2fd807b172117163228b0b007d16be6388bf6849f093c32d459789e22a3a2bac18917c9) (ReplayFast.packedGroup 6 0x4f402180070056243c0ad85891786251454480ed0a62046c3c187210a5a06d40ff805d0eda23843b941ff836a0d3c58a8b9482b700ac48780fb000e14c40768a89023607fc1a7822f162a056a117cc8b18961e0c2c141ff835a00ac01086bf03be28ac4a1809d110d056e2a186490bae03f60da81c280872a240ad813d053631bc00580fd027a2bb40ff8a89178e077c48780cd045e05a458a8042845f05a458a8aae82d33394361894e81fb2f0c26b80fd13fa285c2c4853103ee327c2798169046601d4552415b8a622edc006852d01b2322c1d38a16827b04f40ad420784fa09ac5db8531054212fc0af838882b709f41358bb704ea2a24298844509d6322429684990ece08bc07084fd0582322a09ec27d04d62edc544827907d209d429881fb0412083c1648c890932056c3b380db027a013c2a885cd0d7e2a5c38b82070e35056e29882c904fa09ac5db8499191208240ad86650359056e0d6800102b50b262338463179d0b062c48581106a1c8208dc2a1023612fc0af8ac681e7110425680f284e31f1c2b6426781b21b3a131c4ad17a9095e12b85a90232098c04f898b11e20c244c6426394062434506425781ea1a82128c2cb0d31093e15c8698807f00fc01e805719f1071e1f680f509ca09740e3424b8c8a25e40b6424982da008442c423981ea3042115cbeb0d19085646f86e5024604744944213831615d2106c6750cdd082e6ae8b07121d07ce2ab86630bbe1fba0f4cb170e19079e22288e50876201c11541d782b600320e5c513012106e607a81c9053e07cc2ee41b78b82013a0d7c4e507d611720d4c63101ea24220d2c3bd076e1d720cfc8bf0aba15220cec44504fd065e277862a830709e4224417b870209420bbc3ed04e105c66ae8a64818f163c063416f87ca29820afc44f139501a627f806882b713bc203415980160bfa0a2c2a70599046e0dc8472808719142fd82e305ba241c5298a450086292a082c2570d3101ae45f855d0a8d014e27e805300d504062988ace81bb084c0f4404b888a057c06d845b020a012a067c1450351032e571803f192e0f7a064c5851842083c3904037898600da062c3f70e5102e66438b6e815b321423840a989d21642052c2050fd1026e1eb80ac80d7162429884fd041601ac2bd40998a7607940274091869e14fa039c3c7009d01ae2758a5b09be0a02032c33b0b89017e07f805f0de2077c032405f8cf2017c287834f00bd01960d684af0395017e07f82050d7e06b40ef89b280a716245ee4051925a250c0918840808f000455e40378a9607542a58be90a8e156c028805314fe14c402f8021006e015c03f884905ce073c13a826b008e3144127405f88ee11c413e884880a701441778a7f17d216dc176827515ce14f42a3855b00a60eb41c38a9b1131014e176827d0a622b1c42483a719550146028854b0a62073c21940518a8e2fa42ad829d0542233c22285b91145013614c884e808f14c413e846710c5010e0ac88f2803722ec0494011858a1a62001c003008e262402689f313ea006c00880cf03ba1cbc1c0872717ed0046008887513ea02740528936803701344f9800300360d9c0288043041a02aa021c05313c2011c4c4801110ea01344f9801b06ce000c028818f13ba05c421689f7083627d404e8937008623f402f896f0bce02e44f88bc70efd014602689f3008e262400d842d13ee0da420d805313c2004443a804311fa017c4f581db0e8e1dc40ba805080a7011c4c4804d13e6000c00d836906ce2d644eb804d13e6011c4c4842d13ee106c0088875008623f402f89eb03b61d1c3b8817b00a305dc5348aa712de02e44f8401b808e262400180ca802301344f980471312014421689f713ea0b844f6801105ca0b6c4fc89ef194217f42fa8b2f16ca24dc00d89a680a3011c55f898880871914021404d80a21914026404380d6010a026c051008e2624035893715ea0094026887500a6000c5b480910306032a029c051008e262400187f700ca014c49b4065809a2bd418e831f17790146001805113da0a4443a89f5013a32e449b4035806a1a6202ecb150d8501460018051054e0b0401f887480a323f40288073008e262402e8875061601940a480a90b4617ac32b841b16a90196023898913ae27ac02e88750616019400180990c1e183430481af02de16940ad80b713ee235c23f896e8133195c20d80ca80e7014443a876100a62c9c49b405191fa0144010801f134e24dc03989f908b233141858019008e262402e80990bee099c1c889f481330c2c0328047131218441ad841b157d01ce001803f05ba27d413089ee80e316c4051405d866a0ccc4fd89c313ed01460018036808f0e2c43a800313ea026c5b38936802300fc001c0031312004447e807310ea0264021cb75126d004603889f7000626241e789f308420ccc164805d00a20d6c307860d0c2616742de80c50086005c008811b134e21d456b89e1033e011a028c3cf13e60c2c4f68051079e27cc02b8303060e2de44f84003800624dc03d806b90ea014e04e89f48007015402b857911fa01ec43a80110102000c29582c9079e27cc3fb805300d6037442b82390c42040c07e845508da05244f6830b015217e4131406b80f602043b04053810201ec015876080a30f0c1e789f300e227dc08081971312020403d80c911fa)) (q (ReplayFast.packedGroup 6 0xafc0eb40438a76046c021809303be0334360869c82a3070c0da8498825f023c32485d7069e013c07681e48237010c097853b02362d440fc873d00bd046e5a88151069e04bc09880ed03ca177c329811a83cb0b0413e412f92b22544098808f0c92175c080c0ed00a72c5c341404981fe21ba021ccf7008601240298101128a003c1fd40438092014c29d80431936133419240538092014c29d812f03ca285c22284f10a62080402184cd19ce02b425b815a83ef110c5c5823508dd04be4a28049009e04bc4528aed0ecd04be0248531025d031e59a80bc80b715fc1aa857c8093031c02d84ed178614144fe8269056607dc116836b193e01244b9801f09ae099202dc08f1786141432489fd0412251435b854f0262088402d80fe844304c407685d704420b243038b170b690b2609880ed0bae2c5c38742b38d8e08460358678841325144c340c79786031c1048ab50692020c6614209818e326c656869918b607aa063c503018e16240fb8c9f041208ca063ccad069e33dc0638211056615ac1648cd10e550b2607f867713b50ace50b82090b12065c1194211995a060415980090d32084401e86d885671a646568c9b13fa0a941648c9705650b2634c8cad13fa326c152862e818f06045e1818b19ee23544fe8c9b195a1a64164800b054a031a164cbc319ee23544fe8c9b195a1a64009835100120a945e1818b13fa031e69d862e80b70824063805a85832c5c28442a987d229020e5c47b03950a7658b868684bb1b14190421f963604aa0b4c169088606f429882af0931078e5588d0708ed06de321804e80cf14ec033825c82d303e426240918676325c23a408f869e024429b864d053a003c0478495117605a437c850f046e1e1a0b4c29d011e1254007834f0c9a1bf40b4829d011e12541a7864d0a1e1e2a0b4c29d011e12541a7864d174606dc10f80ed0eea0a740478495001e0d3c32682c102d2078c13e4169853a023c24a80910a1a0d3c326816905510b061f386a4855302a43ab408f869e19340478781069e0efc2a1408f853a003c1a78543012214dc15483c1011e1ccc375804300d61dda047cc9b011d0aa6047829d001e0d3c2a183bb0d32010c1398180811f0d3c2a1808f00861cd2047c29d001e023a14ec34f0a862c5414e82a8855f03ec5e9804e85530d3c32682a882370d3c2a180910a6e193429d82c102360b041a7864d055e0b24165877507ca1dba165c34f0a86193434f87308593024429b834f0a8619343b542af8582024429b834f0c9a1e3c16082af069e150c326853b0592138c3b783b50d32017c103c20714f50b26048850d0b222b74160834f0122144c3268c3d0df90b060488b47055e0d3c2a1853b0e56010c02f429d968e024208dc3af0d161bfc08d806b07620a72157c2af069e2c542a142af869e193467b82a98d66150a14ec77b00d61bba14dc533158a279456f839e82d32b74325816884fb1784286851715d109760de81db03f60d3c2218013035a097425f8a2d093e139c39d425d837a285450d8013035a097402785f11aba1d8212ec699002606b40de81db03f62854221846d07522a3439d8a27144a0abc15482ab157228ea033c69900ce133c12e804f0be20a0c3388111001909ee30b842a80cf124c35481bd092e019c23e425d8d321bec0de80130d7e017c29881ad01e209744d9878d01b2125c4bb8887055e28941628493058e296212ec4790966133451641c7811a2e6a0bbc25d01ea13940e3851b0a3a11845f6817681130bec044427980fe0b841b98b6d0be101962f1856b00c909d65f381d31451095e0e485550bb618540cf414f811a2c72053c001014d05360a6814f02a61ff20a6c7e5029a1f9a117c2b10d3107fe155869883cf0aa434c41cb910222dc24188ca834b0edc34c419f895a300a0cbcb25082505a60e581c2814f04fc05381e6825b069434c4115811a1d7206ac4910f05023e29d805e80d70d3c2874029933e0592012c66d025a045c08c886d0a82089200fcb3702d9003e007808f003d003e00f84ef005a00ac01288cd001e09cc1fc888306560be431f400f803e003c0168029151615740e785488053003c0de801f005a00ac277852916ba24fc0988551119a08840da808b11362b8200fc39d0052003c00f852907020c442778aa709b6243c0178bdb026201ac3654029803e00a4017890e8053007c06a8029121d02f626e80bd09c1035600f800f09de00040cb816d121e0e0413d80230d320eb40e78b5f1129007e00781bf003e003406a88d304e903560e7819e803f003c0df801f046e040a00fc00f037e2e02007c00f161a11442228453107a0e04487888d117e15745fa8131001a09ec2228afd0d95003e1178b0d08a611440b481ff088a20f42778001070205242998383022a102c007802d003e009466688cd0736065c518855d019a02ac26c82750a92293c0e986c101aa0e041cd825681ab25a44c088ef130625f44c280b702fe035213ac1310d9505a600083810a6605a2117c1dd161a1144222883d070214cc1178b070996102c016826b86c61a62117c83d00020e04299840b04f6007c0b48c9f098e0a7417641ff89de0e04299813f16ea215c518416989de2f1c42b8a43011d056e2988393160104f608c89ce808704f4300804312462a240e9899d02d22c5454e4043888a) (q (ReplayFast.packedGroup 6 0xff4299804309ee000c2b185650ab2158405987cf069e09dc33582e5087a15da011c0030a46008c57b80b3004601ac299805b00fe02dc41187dd022902de2998391083e1d7203fc0b30006158c2b285590ac2148c1d6834f05ba09da02dc05b00fe1a5c3e440b38a66024a03fc0030a462d8a02dc003103a0b8c1a7882a804701ac29980030a62148c34c83c100b601fc40e80230cc20eb203fc533078214c441187dd0eba096c35e405b80b6000a035c5630ab210da015c02b102a14bc299805c80b701fc34a402d800614c42998ce8805700ac2b18559087a000c03d8d0a8057000c29885210a5e00ac17282db102e01ac015819506dd00ae298852f099e14bc2988842802f0af434c40038006005c015817f0a6604744ce87c3013a1fe2015c0410006005c3ce880b008214cc04e899d0f89005e00b802b021e1e62015c12311d1005e020879d005a1f9a001c0410a6214bc00184c7197e282c3d7880d0056010429885650ac203640c340038006005c24981d68007000c0ea879e8007016c00b800301661244509869905d602dc01540b380b6000c29885210a5e127426782e9016e048c059405b808207544004017800601042b185310ac2016c40480d3016e099c401832b002e1ee2069c04100b605143ce40b7805e16aa02dc12900061ea42b185310ac204943cc85ab04ce00bc19587910f46005e185834f00b5000e0698003002e129c17682a1016d000e0898003002e01040948145824e1f9a089c00302261e9c676830d0289044e00b80d305a6129c6718113000605163cc80410f3a1e440a985610aca05b429781310cf5044e06982d30f4a090419b80030f3201043ce830306361e442ca859b0be60bd2069c167002d02ee020814d0f721ed40a587b6816f338400bc523002e0d1408940178006005c05d87f0802f034c0018041002e02dc02087e7021f04743f140b7824600b608c87f4802f000c016801701a6051405b810f0082027c3eb81230fa9043e041818e816f064c16f80410aca15840b280b7013e01042b185310a5e158409187d70af20814087805e828b1fcc020817482270d1c1d640d3802e074c3cf402d800614c429784cf0f5e1fcc415802d0289005e00180170f3202de02087e7023a1f8c059c1d50fd1005e00b82a702a2034c23c80410ab2148c0aa879d0f5e1e843d282df0f4608ec08b879b092215f43d8833f052a2bfc1d680410f3a0d1c059815716ee1e5c3c881130af102ce1a385630a66158405980b70f2e1e540418a9f085a0f541ba873918b20ca20bac123101905560208123023220040ea87f4817701043d581231015005e0a880030a6214bc34c815506321a6400180410a6214cc0a2879d0f421e940ba82ab0f460a1c186831b06061e9c3c88337002e018c0a98b05016602ec3cb8ab50f59051634c80410a62159429785330ac20b1415c881b100a0a1c18d816d0f7a054c0a241558f321fb415c87f082a3034c0a885310a5e1f6a0a8c7af10560a84016c5630aca15642b0869902a2055401681898d2e09da069c00300821fac3d7880d0057048c3f940038056000c298852f197e000c06982a1094e0bb2001c0d30ac615942ac85330ac2000c16c8189133a09da0c4c0d300060b644a5400381a6000c1764187945e03fa001c52f0a62000c26380d3008215942ac852303be074c1198c0b085a065a0bfc7ab0a661a5c4ce879281a71aa434c81670f5e054406941678a6214bc25a41558a6214cc1698660805700bc02085310aca14cc2b080ff048e0f4c147831b003d000e02088010f3e2054015811d000500ae2b185650ab21584015809d04e1054616782c5103d034e40e82c7105500ae01585aa80d7128465f405b8a5e1d52020c15500d6149402d815103b6089c02085210a46034c1d6851902ce05fc0c3809f0fa9043e533810e830f1a5c299811901261f0a0bfc7f902321fc20b3c531193e03fa069c0d3008214c42978cdc81a701ac292805b02a2076c11380410ac614842ac852f0a6629f425083ab086e1cbc069882a82ab01ac292805b02a2076c11380410ac61564297853302aa0a841d58d01086e1cbc3d5415580b601042908523094a0eb40c585191a7614cc3d5869701261e4a0a8c06b043a14cc0498b9880b7016c298852f099e07642b2806b0ab207541188081030e14bc299882500ba205202dc1d50ac615942ac852f0a66158440b834f0eda023402d40a58a6214bc07f80a481a714c4290852f094e29f425a406b8a4a14bc0358189030e322a035cb2b008214c4297805f149e2dbc0a4806b08f214bc29982a70542077c3dd87d91026204419888a7052e203c2fe859d18e6059c627406b899e12d40f240418a6214bc263804080c314c4299875900d61b8202dc09304e10106298852f197e08040a88209034e052440b82270fc2087440c80b30a4215642b08c9f065a016c0748a0b01a605543fd87bf0fe605fc00b80610b4e167402042098a6214bc1e642018a6214bc65f81e583be205a0a8c6c90a6214bc65f85210a66010c2b08c8701d2054426b882d03ca282c3fd81550fe6046469d87ae82ab14c40aa41e58696208424187fb03af075440b41518a66010c29085610a460e6432d8b1109b5046e22282af011e191c54386490bae14c4000811b01da03e40a8411b888a0abc300804f0ce2) (ReplayFast.packedGroup 6 0x27344ff81171465014e0f58698809f105435b400980121e22023c0090cfd010e00486ca8083002437d402d837a02ca009c3f702a10026004800f0059002602186990976004c004853b099a0104467810704a61adc03f804e808700b400980530306010c27780470012029c03085df0ca60d3c1114061820204c2029c02d001e0106023813101da004c01684ef0012010c05380530082088a029c02d09de00240098043014e011c09880ed16061c4411e85c2809f00b427780090026010c0538047026203b42588043044619245118704808f004c0238073005a09cc02180890cc9011e004853b099a1a6425d8013088a00b42778009119e2f3c0ce825301da010c05382f704461adc324807f0bae046c383402d805a0aca020c6490bae014a016c02d0cf203c40208052805b19e4078808f0c92175c0e48445001214ec023802d0531011e33c80f1011e19242eb81c30a2e192c21a8b2301521a8a016c273099a09fa012c6f703421c7a011c4ef089604e46438501033100260048013828e1b1a004c44b0a7613ac1038023167a0094027802d161a0514059810f0cca23e405e8a99166a011c00480670026077a016c025036a023c32485d7009e03b40e14025804613ac04786490bae112c0128283055e06dc01380ed11fe03f4275844b005a02ca023c44b0a0206c2016c36d08960ea41b2840d1342050c1404025804600b42758207008e018430086710726055400680eb075218041c9840102820fdc27582070d32112c0a584d7074e02441b2865d120a06ac0124061805a112c2368061037e2edc1cb843880c313ac10383f7005a11b41f1814d01b62344549848f06ca05b2016c4eb08962f3c46780ad00c1008e27582070896008c5e788cf015a08dc0168061888e056c0aa804b8222286a016c061022607340fb40238896008c027802d01f6012c611810f07d206f4097404b8046013c016802108da13ac1038a9902d500b6011804f08da13ac103844b005a05ec08680c6805b013c07684eb040e1a6404786510c5a192430f85d7089605a400780f90cca07a41e080a5054631bc0ac83ad05e21adc1fe816f084a1d22011c44b005a0abc011848f07ba0034137839718dd008e0118898808f124408883da805b011c016804309d6081c225804b00ce10c434c83c109d602444d5846d0e6d012e02384eb040e1a6401683c107d2023c324844b0122073c059837b00961804129827a8097112c059846d075205b2023c4eb040e1a641e080690a761a0413c837700f2011c0258099086221b2025c4eb040e00b4034868106ee01e4023804b031a0d5c35b80ed0d320f04021808f0c92175c29d81df002607a41bc829c82f72bb4338402d89d605ec016418d89d6081c034868106ee01e4023853b04f21a6402183c100ce10c464040478896011c332846d070905ae1b8816c821b1194576810c819f17fc35b4099888a02640398671036e033c00641658d72163420840b989de059405c816a831306ec28f41478422003c14c808f0c9203d45cd4009800e00240a380bc830f07d46138990830321c4433848304c505fe2c386b682eb08a4423416d831a0ba434c4005800a17f2014cb690879000e001802881bb000c06e416780060c3a0aac0031431054e001891282a3000c333414d80060e220a5c0031aa1051600184288227000c564410f80063142086c0031911039e001886881c7000c2e940d380060c8a065c00301c5031600180e68177000c56240b7800615b2059c0030a59029600185270791028600181cf0a5901fe1da859914d501ae1f986b680c31a640fb8371046a1d3202fc38d011a0aa202ec25b0d31016e0a785b1014101062ef8653011d00e600180c4805b11141c083f9074216b2015c14f0c51008e35d8396803b114c00386bb06b207e2001c0030a420074015802d05ba14bc29880410ac20b9426384a5092e008c2b185650c8a0cac0b6805f03020754052402d8ac6159429980930ac21564298852f005a32fc14c8276805b007449e802a8047008c00185630ab214bc299899700b900ae298852f0d5212d4001802b0072008c2b185650ab215840c4402b8d32008c298852f005600b435484b5103e0af4413402b803a1a6401185310a5e1aa460a810d10420ac441340238a6214bc01184cf0046007400185310a4214bc16e84c7094a075440a40238a5e20ac2988cbf003a0104405882b0006148424f8497024a1fc200ec0030ac2159400e853101fe00841e980410c8a007a00ec0230d2e007400180410a62159429785610fe20814322816c804714cc049856100821594011816d003a14c4297834080471914001401d8056000c011807b0082158c29885650a5e158400e805b069e092c322829103be060419582e51055016e0018c5b0045007600e800300c2215402d813480c30074001802316ca01042b285610a4601841d6816d02ca0d4c0c8857880b7000c2918af710a9007627b83fd003a0d3c335401d808215942b0800300462d9403d8be102ca14cc02d806b003a02ea035c04307721b9a02dc05b0006008c59787ce80b7000c0118b6500f62f841fe805b09ee1a5c3af405b808215942b081650a66010c34b880b0fe21ffc0a5808d0dcd008e299804309ee008c1fe805b069e19ac19c405b80b6000c2b185610676032c098405b8046)))) (q (q (ReplayFast.packedGroup 6 0x124598402f816a002c003813b01fe00ba03dc053000e002c088826d0096002400b8121016a33fc03c808502e60544024c01f10b219dc024407582c2070435c80fe80a7005c05a800919fe05b4025c3a901cd0126112886d049e07fc432402f8922070200ec8891466093c51b40178042156c2af804b0196031405d80550236029c4374011803a002c02b807500222ecc00382a5089a00842ad808100f6126c00b814d08e1005e2af855b003e0122008c00b00ae00741528083005e004400b8567028e014c0b540118016015c00e8081010601ec1528493016a002467f80010021014e1d280e6802f00bc02b800b003a0a9403a8081010601ec24980b5001233fc00f801181fe21b4008801704a22194444811710ed004600886af072204f2017c00b00ae007441982a4803b01ec0418075003a03e4029802f004103e600e815e805f00242ae855b02da33fc2c98c4d005e0c9a00ec147032e064402b8055010601ec0b6800919fe142c6268119003a165a07bc0f701f222d411788c681f3094407c8a76832f020c03d816d016a064e0048cfe8323010c0a3402f82da0914017846700120a2464180db1325063e27884c8827b22a409e8a008237046c4c8404384ea010a0c3c11b030d02e608d80b8804b046c0124029823600a200ec11b0039063645e804280cb0194021418b82360832064c0c90085060e08d84ae82ff046c2d74059823601620bdc11b0c6505ce08d830082df046c3a7416b8f66010a0b4c11b0499058e08d8a4e82c3046c63e415b95d6010a0acca89008504de481804282672ffc021412797d2010a092cafd0085048e5f2804282431514021411f8b0a010a08cc58b0085040e08d871481a3046c38940cd82361a4a063c11b0e3902d625e80428153130402140a7823606b2052c4c30085027e55b804280fb046c38c406d82361c9201dc11b0e01004600880278012024a010c54700850036065800c8023010c008803b09861304053807d013e251c010806d1096040c0138001023a24ec50585e880db010c010807d002200ec26186da8043010c010895d013e251c03e80a7002200ec26180cd12be151405d80db128202a442582dd05c62d94068895712a624944b08ca100da02d419e80a4815301f406c80a912750086010884b013e251c066811d03aa24ea010c04300fa004401d84c30042040c008803b05ba255c19b81191612027c4a3807d092e24ec0b980c68233004401d82dd12ae0b8c4a98c1712bd03461a684ef0286000418a8248818f0344053814901b604cc4a040a9813e04744a3409f80fa027c56b884a813f257c0aa809e80fb046c021803b126203344af85450152251c02c807d0456084c39f809f109501f64a380f50236010c008803b09822aa44b2807d014e130c3c384ef091a24ec08c848310960b744ab407d8086046c008803b00b2029c0a484c10ade2aa44b284ef091a24ec08c884b05ba01f44ab8b59090609744a040a98086066c49880a7002200ec2608123022e212c49d8a0b0c8a058a053c11b0086004401d84c3035a251c25780ff01ea24c2020c11b0d8100ee02189630076251c2db8b5502361b04492403b823e04a4092893b1096125c49840118082258c4af803b12ae093c4258d5d0021011e23685a08077046c008804112c600ec425804702b200240e28931024601644a340478012010c0208963092624ec25e80110076212c1218c1b023224c201dc043048604dc02b89df097a0024146401192be254c008884b007a011c4a3804112c6257c4a98011109607fc4ab803b1276008408b8930808f254c4af80111a02212a020c041008e254a020c4a70152029c4a380411a0e212c063802f024e24c2063c0090cc102a64ab80c712bd029e023895302520b5c4254047814e257a020c11b12c601042218047093e24ec0c5873f0242212a023c11b006e2bbc0234037806e010a020c043006e046c02081e309e606b2020c11b12c6212c02080a912a60164550415992be0044127895313be255a0aac11b14b9033e06787488163046c058409f813e027449240fb834a017407d41538b6e010a0a6c3a90175052e0b08042819b046c09880cd02361b044ca41478236033209dcc4702761b720a2c043023605fa0a1c00102a505060008012821f046c14c810e827301740dc413197ce010a097c8b5115e0f1442940ad815a079c4b1411b83ba010a089cc4306e1043e06686c1065d01c6046814f00e1043650780f9141103de5398a81049e230a075c0f50e1d029657f868480e702344e240479096257c05289628083212c4b180eb12ad003e6588ad880130024021885d001e12f45d1820b008222ec2548371115a05b2020c00f001211b4142400f99f6010a004c00f070233442ae83e100e60fe400485490a8e129c020867d01ea153c2f2843f0141010666883f500120774066800f07020a6c039854f07f20f8434781ad0cfa12bc4bf864118721ba2004ccd107f2003c0238009008203dc039854f07c229044cd81f2820f0fdc2074101854e0d7207ec2a7052503ee168869881f30ad434c40eb85761a62063c2b70d3102f62598698815f12e434c40ad855a1a62054c2c70d31029e1618698814b0b3c34c409987860fea047c3c3015d022617e86b680ff102435b407387e21ada034c3ef0d6d019e1c386b680c3) (ReplayFast.packedGroup 6 0x294004800102860f8400980110d8d004e012801d094e153401d870f0e0a03ac20c8703004e004c3864011806a009400e84a709f214e422080f5162e176c2ea85d70c2a18d45f885ed08be00f410b8b8d047e047405f815709122bfc07e400b804a00cc29c8011007600fc07680f5018e111430082530012002c081807300cd00fe019803b003a129c58b821f0baa12045f8837b007a031c222800a807b2c5c2ed861512d61394068800902060df401cc06b028500ce00b841080230044015c009053100462778149004a13e427d801101da03bc004802b005e1c1407580a5088a024430081a518e62132017c4ef027e061a015c1fd18be128c05f80c11625004600486af004a129c0e485db0b9204ac08484f9029200ac277847909ee024c00880a51132111404881b302e9004636381c90bae17b42ed8615004a129c2a684f712d610642aa8027005e1a0c0de8010805b217c2418866805717bc6368c91043e068c05f8178804b00940158009017a11e427b8a93113213ac2228bcf119e282c05881b3154624bc0e58659061a120c086402b806e009601284ad0059009600480250ec6054c1f4877901860ecc015814f0ae2263a016c153004a153400483e901e613dc01681150dda03d45cd85ed005f00bc0208218805f07ec0fe85cf0e1900b6012854d00120fa407a81af004f009c357802b81860ecc0158426804f0ff42b883ff0bb2033c0e385ec804b009c0128479007e00240818025034a00d405e88c8804f00240818025017a023401a81a5004e232464b8b07026a02b44aa402791662c1c4ad40258012054c03e81030766023401b80c7095a03d4011c9db004326744b3400b8142002a00fc1d500150076090800a802f074c00540158012002c00a801d002e02a462d80b5050e05b4249801f0046009c01280211112094451a40279402094443b4025803e005c0548c5b016a0054143811d022e219400b80a9016a00541438c5b003e267414c88448047007c00b80a918b6007405a8015050e05b424988ab1406008c08e8a368047002c00b80a918b6005405a8287003a05b42498021814e2ab402c8beb0045007e00b80b50152007c00ac009002e02a462d809302aa003c00a814707ee008427a8173026d008600580170152002462d8121028e024c0aa800f007200566878014803f09643a581050ec5007600580170152007c1b8842f0039007e0058017015205fc1fb801d956a04840b44017804204640a34015806a213441f81a502f5001e00581d30016048c00384d50029001e003800b002b04cc1d380a0800f049c09184d30266013c0048043023e005c0b984d1016e02640b88007015600541d58147004e0a6402089211222245c48c891f10720cdc06b80330b95005e003811f041e3004064812309aa336c60f40078016049c0e88123032a035407280e102fa04cc0218009009e034c20b8c5d011e001c0ac814702e6003c05c818b1a1e244448c8915123e078436840118232138c071813f03dd003e04981490532003c00880a70342005c07f86771255005e0c68035107e325c19d86008023003c14c80930342052405381470082246a007c2990292024c00780f1039217742d98011006a04b402080a28023051c01b80ff00822452007c0930532052407881c90bb61854007815b031a029c07f892b004a2f640c1400f8392177430d8103034a28840a2400d80de108c19a875d0efa1de420c835e801704c4004810e800f002c003803c8017002400880170992007c0038849001e11d42b38017001a004402b800b054a05b4016818f06e22cc42b4801d000e025c005802f189203740f6402f82620a640e88214801f005c02a80db001e010c29a400f801a005c008801f00ae002c152816d08d6001c06d884900aa0dc4007811301d20224658820f03e1003e2b5800f00d500b6003884900ae156c2ae855f023211d40898ad9013630fa00fc00700220074236801f0242025c14c8050803f0044236800d0382003404f81d101a50076008800d00ae002c00b82a5010a01dc0b6800919fe11b423480a703ea30a2008c017001609ac0088009189900460108011000e0034424887b0abe003c033802c8023005c005819304d50036005800d002e09ac00380090b2633fc06c8665014e025c026400d80ae002c00b82a50022002400e811f001a05b40238603189a05cc05b831d010e2f34053400d800e005c2648849003a047c006808500f20dc40c78173016e059c00f831708ea036c06f401d803a001c0058bb7002e13244248057016601542858009001a0a9400883a700ce01240b1816d01ee094c01783ff0d9900be08a802e8093002c02b88990c0222c4189830d010d007600380170992212402b80550a16036c23584dc801b001c0058bb7002e007400680c501763114264401d8092023c0038009012a046402b800b002e0a940088055074e2cc425581071742080c2b38c4d116201e400f8035025e007414c884c803b06940ff817b0039012608c806900fe2cc2017c70d138a1d7200bc02f09da005c05a800b000e0a2c017855b0ace012c0b6837116620e9c073402f802e014c017804902c2074c0a5404980f2021408880b5041e01d2017c017016a002467f805300f20214088800700162edc226826d016604841d3804b186200bc03d837102e6)) (q (ReplayFast.packedGroup 5 0x140064007803a0002002c08d003612b407a8b9b0882001c00c800b076608e45ec819f0c3a154c12a825f071e07242ea801f0a720624002401f800200743c086fd0282061200dc0f504ad002e00c84ad01ea2e6c0bb844100362f6430e825504be14440e485dd0c3628841ca837f003e0016334863b001615cc2428487067a042c00280fc803f000400e875700721bf200dc6370c72186c2ef8c0c803312b4220805d053d005e2648000802702a4000400d80121aba000c0090532054c00480010206004c1d983e9001a004406380f50fbe115c0114011808200dc008401380fa0006004815307d2000435780c30766016a008c009025a0fa401a80710d5d0006004815307d200442a6875d00260004376876901e200dc467812d1825004e004875d07d2003402f812d01ea00dc3bc40018012054c3ae83e9002200040968035008201c2001c0af027100062718153006e1de407a81c90bae17b4000870d0082317a000c001037a00bc0b2813f114205745e8800280230024008815307d2049c3b787810766030c0a780710bda086c688812900410046093806c801b186428a85171439002e012800b0022003400e847909ee029c0928a93113213ac2228091141606cc01a81a5007e2e24439400d80160094052867701fe029c00884f909f615340068031013a005c33e82730026024c4954013804a0294005854d09f613e4008800d0062005c33e8273060605bc2aa809d003e19dc00e84a7030606842208027053e1bb4129836907ee00a455d400d814a19dc07f80a7094e11e4019818300760424241803d005a0b6416a886b10ca00644188043002620ec0b7867d15ea09cc1a1801b017e0032021c391007f00240bd403d814a19dc07f80a70c8a17ec6ae82dd11ee274c030801980c6006418581010c1e167402281a1019900ee0958bd704c6171c33e8b9b011a09cc371403390c219142fd8d5d05ba00ea00fc00b004a029433b80ff014e004425384e30ace00cc01886450bf6357416e801f007723d44de89b704c226e200fc67701fe029c0c1801304c6022c08484830746007c03040338ace138c0058025014a19dc07f80a70022129c27b801710c2060c009818101160b541d18865003f0e440bd401780160094052867701fe029c00884a7013a004c00b801f136a26942b8848313820eac11240138cee182c0c140118016009427c8011014a029c07f8677137e060c00980310c8a17ec6ae82dd11f627644e889d500c60c2c241810117ae0f443074013803e21b2008c025003a11e427b8125006a2a4c44c84eb088a024450581b310fe120c459400b804a0074019800b006a) (q (ReplayFast.packedGroup 2 0x2c0004003800a1b22000c0090d8e0004591800280031b1c00b80070012003400a89a306ae1abc00084a700ba06a4302803501f5003600483e90007002435780090532000a002c00b000a1b1a005c00b001200dc0d286ae80170024000800b09e600dc01a801100ca024c015884c801700240078678800b) (ReplayFast.packedGroup 0 0x400980028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19035 : (runProg 6 (evenMask 217) (s19035,get4 s19035 0) p19035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h56 h64 h75 h78 h84 h90 h91 h107 h108 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4109 u14 14) u56 56) u78 78) u120 120)
  have u67 := (R (R (R (R Z4110 u14 14) u56 56) u78 78) u120 120)
  have u5 := (R (R (R (R Z4111 u14 14) u56 56) u78 78) u120 120)
  have u69 := (R (R (R (R Z4112 u14 14) u56 56) u78 78) u120 120)
  have u12 := (R (R (R (R (R Z4748 u14 14) u56 56) u76 76) u78 78) u120 120)
  have u20 := (R (R (R (R (R Z4918 u14 14) u56 56) u78 78) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4949 u14 14) u56 56) u78 78) u90 90) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19035 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6494 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1574 u27 27),Z7607,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2415,Z3649⟩,⟨⟨(R u71 Z368 71),Z6816,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1756,(R Z7843 u108 108),Z1756,Z1756⟩,Z2626,(R (R Z4971 u14 14) u78 78)⟩,⟨⟨(R Z913 u84 84),Z6976,(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z1919 u69 69),(R u117 Z2864 117),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u7 Z1148 7),Z7402,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u107 Z2112 107) 121),(R Z3261 u125 125),(R (R Z5851 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6646,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1640,Z7676,Z1640,Z1640⟩,Z2463,Z3737⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),Z6850,(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,(R u107 Z1799 107),(R Z2663 u123 123),(R (R Z5006 u14 14) u78 78)⟩,⟨⟨(R u20 Z980 20),Z7075,(R u20 Z980 20),(R u20 Z980 20)⟩,Z1971,(R u121 Z2951 121),Z5646⟩,⟨⟨(R u20 Z1193 20),Z7476,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2187,Z3378,Z5994⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R Z6738 u28 28),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨(R u1 Z1672 1),(R Z7741 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2509 57),Z3830⟩,⟨⟨(R u12 Z775 12),(R Z6874 u108 108),(R u12 Z775 12),(R u12 Z775 12)⟩,Z1831,Z2700,(R (R (R (R Z5039 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u117 Z1062 117),Z7113,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u7 Z1997 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R u121 Z1279 121),Z7519,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u12 Z2262 12),Z3500,Z6114⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6795,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1734,Z7785,Z1734,Z1734⟩,(R Z2585 u58 58),Z3878⟩,⟨⟨(R u65 Z849 65),Z6895,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1857,(R (R u117 Z2770 117) u125 125),Z5270⟩,⟨⟨Z1119,Z7164,Z1119,Z1119⟩,(R Z2055 u56 56),(R u126 Z3204 126),Z5773⟩,⟨⟨Z1461,(R Z7578 u28 28),Z1461,Z1461⟩,Z2348,Z3589,Z6342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6514,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1586 91),Z7616,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u107 Z2428 107),Z3663⟩,⟨⟨(R u1 Z392 1),Z6831,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1760,Z2637,(R (R Z4980 u14 14) u78 78)⟩,⟨⟨Z917,Z7003,Z917,Z917⟩,Z1931,Z2869,(R (R Z5563 u56 56) u120 120)⟩,⟨⟨(R u71 Z1163 71),(R Z7413 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3294 126),(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6690 u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1650,(R Z7691 u28 28),Z1650,Z1650⟩,(R Z2480 u64 64),Z3759⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z6858,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,Z1819,Z2668,(R (R Z5014 u14 14) u78 78)⟩,⟨⟨(R u20 Z989 20),Z7082,(R u20 Z989 20),(R u20 Z989 20)⟩,Z1975,(R u121 Z2962 121),(R (R Z5660 u56 56) u120 120)⟩,⟨⟨Z1222,Z7494,Z1222,Z1222⟩,(R u107 (R u75 Z2230 75) 107),Z3385,Z6010⟩⟩,⟨⟨⟨Z289,Z6742,Z289,Z289⟩,⟨(R u65 Z1695 65),(R Z7749 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2542 121),Z3859⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R Z6879 u108 108),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,Z1835,(R (R Z2715 u84 84) u120 120),(R (R (R (R Z5048 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1076,(R Z7124 u108 108),Z1076,Z1076⟩,(R u71 Z2013 71),(R (R Z3120 u108 108) u123 123),(R (R Z5714 u56 56) u120 120)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7529 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2323,Z3512,Z6138⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6800,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1739,(R Z7808 u108 108),Z1739,Z1739⟩,Z2598,Z3882⟩,⟨⟨(R u65 Z856 65),Z6899,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1866 u108 108),(R u62 Z2792 62),Z5292⟩,⟨⟨Z1126,Z7293,Z1126,Z1126⟩,Z2067,(R u126 Z3208 126),Z5781⟩,⟨⟨Z1490,Z7586,Z1490,Z1490⟩,(R u62 Z2360 62),Z3610,(R Z6362 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6542 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1603 u79 79),(R Z7628 u108 108),(R Z1603 u79 79),(R Z1603 u79 79)⟩,Z2435,Z3691⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R Z6835 u108 108),(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,Z1764,Z2646,(R (R Z4986 u14 14) u78 78)⟩,⟨⟨(R u91 Z958 91),Z7053,(R u91 Z958 91),(R u91 Z958 91)⟩,Z1953,(R u57 Z2940 57),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨(R u71 Z1171 71),Z7438,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2151,Z3319,Z5954⟩⟩,⟨⟨⟨Z141,Z6717,Z141,Z141⟩,⟨Z1655,(R Z7701 u108 108),Z1655,Z1655⟩,Z2500,Z3776⟩,⟨⟨(R u7 Z707 7),Z6864,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1823,(R u20 Z2675 20),(R (R Z5019 u14 14) u78 78)⟩,⟨⟨Z1023,Z7090,Z1023,Z1023⟩,(R u7 Z1984 7),(R u126 (R u121 Z2996 121) 126),Z5671⟩,⟨⟨(R (R Z1233 u84 84) u120 120),Z7506,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2254,Z3433,Z6026⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6747,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1706,(R (R Z7755 u28 28) u108 108),Z1706,Z1706⟩,(R u121 (R u117 Z2550 117) 121),Z3863⟩,⟨⟨Z811,Z6887,Z811,Z811⟩,Z1844,(R u117 Z2746 117),Z5229⟩,⟨⟨Z1086,(R Z7141 u108 108),Z1086,Z1086⟩,(R u71 Z2021 71),(R u62 (R u57 Z3131 57) 62),(R (R Z5744 u56 56) u120 120)⟩,⟨⟨(R u91 Z1372 91),(R Z7542 u108 108),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2332,Z3524,Z6162⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6805,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1746,(R Z7823 u108 108),Z1746,Z1746⟩,Z2608,(R (R Z4927 u14 14) u78 78)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6933,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z1871,(R u126 Z2815 126),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u7 Z1132 7),Z7326,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2077 u120 120),Z3231,Z5788⟩,⟨⟨(R Z1499 u125 125),(R Z7591 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2380 126),Z3619,(R Z6386 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6594,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7661,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2451 u79 79),Z3710⟩,⟨⟨(R u12 Z557 12),(R Z6842 u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,(R (R Z1791 u3 3) u43 43),Z2655,(R (R (R (R Z4999 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u20 Z973 20),Z7070,(R u20 Z973 20),(R u20 Z973 20)⟩,Z1962,(R u57 Z2945 57),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨Z1177,Z7455,Z1177,Z1177⟩,(R Z2162 u58 58),Z3337,Z5974⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6733,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1659,Z7716,Z1659,Z1659⟩,Z2504,Z3783⟩,⟨⟨(R u7 Z720 7),Z6868,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1827,(R u20 Z2682 20),(R (R Z5034 u14 14) u78 78)⟩,⟨⟨(R u117 Z1053 117),Z7101,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u7 Z1992 7),(R u57 Z3029 57),Z5692⟩,⟨⟨(R u57 (R u26 Z1244 26) 57),Z7515,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R u12 Z2258 12),Z3446,Z6058⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6780,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1724,(R (R Z7764 u28 28) u108 108),Z1724,Z1724⟩,Z2576,Z3874⟩,⟨⟨(R u65 Z840 65),(R Z6891 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1850,(R u117 Z2764 117),Z5248⟩,⟨⟨Z1108,(R Z7154 u108 108),Z1108,Z1108⟩,Z2041,(R u126 Z3200 126),Z5768⟩,⟨⟨(R u91 (R u75 Z1384 75) 91),(R Z7557 u108 108),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,(R Z2342 u125 125),Z3566,(R Z6310 u28 28)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6811,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1752,(R Z7828 u108 108),Z1752,Z1752⟩,Z2613,(R (R (R (R Z4934 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z897,Z6953,Z897,Z897⟩,(R u117 Z1900 117),Z2842,Z5306⟩,⟨⟨(R u7 Z1141 7),Z7364,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2082 u120 120),Z3257,(R (R Z5840 u56 56) u120 120)⟩,⟨⟨(R (R Z1547 u78 78) u90 90),(R Z7595 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R u126 Z2391 126),Z3641,(R Z6434 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6502,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1579 u27 27),(R Z7608 u108 108),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R Z2423 u43 43),Z3651⟩,⟨⟨(R u71 Z369 71),Z6817,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1757,(R Z7844 u108 108),Z1757,Z1757⟩,Z2632,(R (R (R (R Z4976 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6986,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z1924,(R u117 Z2865 117),(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R u7 Z1149 7),Z7405,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2115 121),(R (R Z3263 u123 123) u125 125),Z5852⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6674 u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1643,Z7677,Z1643,Z1643⟩,Z2472,Z3750⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z6852 u108 108),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R u107 Z1805 107),(R Z2664 u123 123),(R (R (R (R Z5009 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u20 Z982 20),Z7076,(R u20 Z982 20),(R u20 Z982 20)⟩,Z1972,(R u121 Z2952 121),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R u20 Z1199 20),Z7478,(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R Z2188 u108 108),Z3380,Z5998⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z6739,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R u65 Z1689 65),(R Z7742 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2535 121),Z3833⟩,⟨⟨(R u12 Z777 12),Z6875,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1832,Z2706,(R (R Z5040 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),(R Z7118 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u71 Z2007 71),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5701⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7520,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2295,Z3501,Z6118⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6796 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1735,Z7798,Z1735,Z1735⟩,Z2589,Z3879⟩,⟨⟨(R u65 Z851 65),Z6896,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1860,Z2772,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨Z1123,Z7165,Z1123,Z1123⟩,Z2057,(R u126 Z3205 126),(R (R Z5776 u56 56) u120 120)⟩,⟨⟨(R Z1469 u30 30),Z7581,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 Z2351 62),Z3591,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6518 u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1588,(R Z7619 u108 108),Z1588,Z1588⟩,Z2430,Z3665⟩,⟨⟨Z440,Z6832,Z440,Z440⟩,Z1761,Z2642,(R (R Z4981 u14 14) u78 78)⟩,⟨⟨(R u20 Z921 20),Z7017,(R u20 Z921 20),(R u20 Z921 20)⟩,Z1937,(R Z2876 u120 120),Z5564⟩,⟨⟨(R u71 Z1165 71),Z7415,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2126 121),(R u126 Z3302 126),(R (R Z5861 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6694 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1651,(R (R Z7693 u28 28) u108 108),Z1651,Z1651⟩,Z2484,Z3760⟩,⟨⟨(R (R (R (R Z646 u69 69) u73 73) u78 78) u79 79),(R Z6859 u108 108),(R (R (R (R Z646 u69 69) u73 73) u78 78) u79 79),(R (R (R (R Z646 u69 69) u73 73) u78 78) u79 79)⟩,Z1820,Z2669,(R (R Z5015 u14 14) u78 78)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z7084,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,Z1976,(R u121 Z2963 121),Z5665⟩,⟨⟨(R Z1229 u84 84),Z7495,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u107 (R u75 Z2233 75) 107),Z3386,(R Z6014 u108 108)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z6743,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u65 Z1698 65),(R (R Z7750 u28 28) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3860⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),Z6883,(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,Z1836,(R Z2716 u84 84),(R (R (R (R Z5054 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1077,Z7126,Z1077,Z1077⟩,(R u71 Z2016 71),(R (R Z3121 u108 108) u123 123),(R (R Z5740 u56 56) u120 120)⟩,⟨⟨(R u91 Z1368 91),Z7533,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2325,Z3519,Z6146⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6801,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1741,Z7810,Z1741,Z1741⟩,Z2599,Z3883⟩,⟨⟨Z859,Z6900,Z859,Z859⟩,Z1867,(R u126 (R u117 Z2803 117) 126),Z5293⟩,⟨⟨Z1127,Z7301,Z1127,Z1127⟩,Z2069,(R u126 Z3209 126),Z5782⟩,⟨⟨(R Z1495 u125 125),(R Z7588 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u62 Z2362 62),Z3613,Z6370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6550 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1606,Z7637,Z1606,Z1606⟩,(R u107 Z2438 107),Z3692⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),Z6837,(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,(R (R Z1787 u3 3) u43 43),Z2649,(R (R (R (R Z4988 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u91 Z961 91),(R Z7064 u108 108),(R u91 Z961 91),(R u91 Z961 91)⟩,Z1957,(R u57 Z2941 57),(R (R Z5605 u56 56) u120 120)⟩,⟨⟨(R u71 Z1172 71),(R Z7447 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2157 u58 58),Z3326,Z5958⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z6723,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1656,Z7705,Z1656,Z1656⟩,(R Z2501 u108 108),Z3778⟩,⟨⟨(R u7 Z713 7),(R Z6865 u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1824,(R u20 Z2676 20),(R (R Z5020 u14 14) u78 78)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z7093,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R u7 Z1986 7),(R u126 (R u121 Z2997 121) 126),Z5688⟩,⟨⟨(R (R Z1234 u84 84) u120 120),(R Z7512 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u12 Z2255 12),Z3437,Z6030⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6772,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1712,(R (R Z7759 u28 28) u108 108),Z1712,Z1712⟩,(R u121 (R u117 Z2551 117) 121),Z3864⟩,⟨⟨(R u1 Z814 1),Z6888,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1845,(R u117 Z2757 117),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨Z1088,Z7147,Z1088,Z1088⟩,(R u71 Z2022 71),(R u62 Z3181 62),Z5746⟩,⟨⟨(R u91 (R u75 Z1373 75) 91),Z7547,(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,Z2334,Z3546,Z6163⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6807,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1749,Z7824,Z1749,Z1749⟩,Z2610,(R (R Z4929 u14 14) u78 78)⟩,⟨⟨(R u20 Z877 20),Z6940,(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z1893 u5 5),(R u126 Z2816 126),Z5301⟩,⟨⟨(R u7 Z1135 7),Z7337,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2079 u120 120),(R Z3232 u64 64),(R (R Z5835 u56 56) u120 120)⟩,⟨⟨(R u126 Z1530 126),(R Z7592 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2382 126),Z3620,Z6394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7667,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2454,Z3713⟩,⟨⟨(R u12 Z559 12),(R Z6843 u28 28),(R u12 Z559 12),(R u12 Z559 12)⟩,(R u107 Z1793 107),Z2658,(R (R Z5002 u14 14) u78 78)⟩,⟨⟨(R u20 Z974 20),Z7071,(R u20 Z974 20),(R u20 Z974 20)⟩,Z1963,(R u57 Z2946 57),Z5636⟩,⟨⟨Z1182,(R Z7457 u108 108),Z1182,Z1182⟩,(R Z2183 u108 108),Z3372,Z5978⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6734,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u1 Z1663 1),(R Z7723 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2505 u108 108),Z3786⟩,⟨⟨(R u7 Z725 7),Z6869,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1828,(R u20 Z2686 20),(R (R Z5035 u14 14) u78 78)⟩,⟨⟨Z1054,Z7102,Z1054,Z1054⟩,(R u7 Z1993 7),Z3071,Z5693⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),Z7516,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2259,Z3469,(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z6782,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1726,(R (R Z7765 u28 28) u108 108),Z1726,Z1726⟩,(R Z2581 u58 58),Z3875⟩,⟨⟨(R u65 Z843 65),Z6892,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1851,(R (R u117 Z2766 117) u125 125),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z1113,Z7156,Z1113,Z1113⟩,Z2052,(R u126 Z3201 126),Z5769⟩,⟨⟨(R (R u91 Z1389 91) u123 123),(R Z7562 u108 108),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R Z2344 u125 125),Z3568,Z6330⟩⟩,⟨⟨⟨(R u71 Z365 71),Z6812,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1753,(R Z7833 u108 108),Z1753,Z1753⟩,Z2619,(R (R Z4935 u14 14) u78 78)⟩,⟨⟨Z909,(R Z6955 u108 108),Z909,Z909⟩,(R u117 Z1903 117),Z2843,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u7 Z1143 7),(R Z7384 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2083,(R (R Z3258 u123 123) u125 125),Z5842⟩,⟨⟨Z1553,(R Z7596 u28 28),Z1553,Z1553⟩,(R Z2396 u78 78),Z3642,Z6442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6506,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u91 Z1580 91),Z7613,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2425,Z3653⟩,⟨⟨(R u71 Z370 71),Z6823,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1758,Z2634,(R (R Z4977 u14 14) u78 78)⟩,⟨⟨(R Z915 u90 90),(R Z6995 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,Z1925,(R u117 Z2866 117),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u71 Z1158 71),Z7406,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2117 121),(R u126 Z3291 126),(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6678,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1644,(R Z7689 u28 28),Z1644,Z1644⟩,(R Z2475 u64 64),Z3754⟩,⟨⟨Z615,Z6856,Z615,Z615⟩,(R Z1814 u67 67),(R Z2665 u123 123),(R (R Z5011 u14 14) u78 78)⟩,⟨⟨(R u20 Z983 20),Z7077,(R u20 Z983 20),(R u20 Z983 20)⟩,Z1973,(R u121 Z2953 121),(R (R Z5651 u56 56) u120 120)⟩,⟨⟨(R Z1206 u56 56),Z7490,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u107 Z2226 107),Z3382,Z6002⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6740,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u65 Z1692 65),(R (R Z7744 u28 28) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2538 117) 121),Z3854⟩,⟨⟨(R Z782 u14 14),Z6876,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1833,(R Z2713 u120 120),(R (R Z5041 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),Z7122,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2010 71),Z3115,(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7525 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2310,Z3505,Z6126⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6798,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1736,(R Z7799 u108 108),Z1736,Z1736⟩,Z2590,Z3880⟩,⟨⟨(R u65 Z853 65),(R Z6897 u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1863,(R u62 Z2789 62),Z5275⟩,⟨⟨Z1124,Z7166,Z1124,Z1124⟩,Z2058,(R u126 Z3206 126),Z5778⟩,⟨⟨(R Z1470 u30 30),Z7582,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 Z2354 62),Z3593,Z6354⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z6526,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R u91 Z1590 91),(R Z7623 u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u107 Z2432 107),Z3689⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z6833,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,Z1762,Z2643,(R (R Z4983 u14 14) u78 78)⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z7023 u108 108),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z1951,(R u57 Z2938 57),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u71 Z1167 71),Z7417,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2136,(R u126 Z3303 126),(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1653,(R Z7695 u28 28),Z1653,Z1653⟩,Z2489,Z3762⟩,⟨⟨(R (R (R (R Z647 u69 69) u73 73) u78 78) u79 79),Z6861,(R (R (R (R Z647 u69 69) u73 73) u78 78) u79 79),(R (R (R (R Z647 u69 69) u73 73) u78 78) u79 79)⟩,Z1821,(R u20 Z2670 20),(R (R Z5016 u14 14) u78 78)⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z7085 u28 28),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,Z1977,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z5669 u56 56) u120 120)⟩,⟨⟨(R (R Z1230 u84 84) u120 120),(R Z7497 u108 108),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3388,Z6018⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z6744 u108 108),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u65 Z1701 65),(R Z7752 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2547 121),Z3861⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),Z6885,(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,Z1837,(R (R Z2717 u84 84) u120 120),(R (R (R (R Z5055 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1079,(R Z7131 u28 28),Z1079,Z1079⟩,(R u71 Z2018 71),(R u62 (R u57 Z3125 57) 62),Z5741⟩,⟨⟨(R u91 Z1369 91),Z7539,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2328,Z3521,Z6150⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6802 u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1743,(R Z7813 u108 108),Z1743,Z1743⟩,Z2602,Z3886⟩,⟨⟨Z864,Z6926,Z864,Z864⟩,(R Z1868 u108 108),(R u126 (R u117 Z2806 117) 126),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨Z1128,Z7314,Z1128,Z1128⟩,Z2071,(R u126 (R Z3210 u125 125) 126),(R (R Z5786 u56 56) u120 120)⟩,⟨⟨(R Z1496 u125 125),(R Z7589 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u62 Z2365 62),Z3615,Z6374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6554 u28 28) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1614,(R Z7646 u28 28),Z1614,Z1614⟩,(R u107 Z2439 107),Z3696⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R Z6840 u28 28),(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z490 u73 73) u76 76) u90 90)⟩,(R Z1788 u3 3),Z2651,(R (R Z4990 u14 14) u78 78)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7068,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1959,(R u57 Z2943 57),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u71 Z1174 71),(R Z7448 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2159 u58 58),Z3328,Z5966⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z6725,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1657,Z7707,Z1657,Z1657⟩,(R Z2502 u108 108),Z3780⟩,⟨⟨(R u7 Z714 7),Z6866,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1825,Z2680,(R (R Z5029 u14 14) u78 78)⟩,⟨⟨(R (R Z1047 u5 5) u53 53),Z7096,(R (R Z1047 u5 5) u53 53),(R (R Z1047 u5 5) u53 53)⟩,(R u7 Z1987 7),(R u57 Z3019 57),(R (R Z5690 u56 56) u120 120)⟩,⟨⟨Z1235,Z7513,Z1235,Z1235⟩,Z2256,Z3439,Z6046⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6773,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1720,(R Z7761 u28 28),Z1720,Z1720⟩,Z2560,Z3866⟩,⟨⟨(R u1 Z817 1),Z6889,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1847,(R u117 Z2758 117),Z5241⟩,⟨⟨Z1103,Z7150,Z1103,Z1103⟩,(R u71 Z2023 71),(R u62 Z3191 62),(R (R Z5750 u56 56) u120 120)⟩,⟨⟨(R u91 (R u75 Z1375 75) 91),(R Z7548 u108 108),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,Z2336,Z3563,Z6294⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6808 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1750,Z7825,Z1750,Z1750⟩,Z2611,(R (R Z4930 u14 14) u78 78)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6948,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R (R Z1894 u5 5) u53 53),(R u126 Z2818 126),Z5302⟩,⟨⟨(R u7 Z1137 7),Z7347,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2080 u120 120),(R Z3233 u64 64),(R (R Z5836 u56 56) u120 120)⟩,⟨⟨(R u126 Z1535 126),(R (R Z7593 u28 28) u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2386 126),Z3633,Z6406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6614 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1637,Z7673,Z1637,Z1637⟩,Z2459,Z3715⟩,⟨⟨(R u12 Z561 12),(R (R Z6844 u28 28) u108 108),(R u12 Z561 12),(R u12 Z561 12)⟩,(R u107 Z1796 107),(R Z2660 u123 123),(R (R Z5004 u14 14) u78 78)⟩,⟨⟨(R u20 Z976 20),(R Z7072 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,Z1968,(R u57 Z2947 57),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u20 Z1183 20),Z7468,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R Z2185 u108 108),Z3373,Z5986⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6735,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u1 Z1666 1),(R Z7735 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2506 u108 108),Z3789⟩,⟨⟨Z758,Z6871,Z758,Z758⟩,Z1829,Z2694,(R (R Z5036 u14 14) u78 78)⟩,⟨⟨(R u117 Z1056 117),Z7105,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u7 Z1995 7),(R (R Z3092 u58 58) u64 64),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),Z7517,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u12 Z2260 12),Z3472,Z6074⟩⟩,⟨⟨⟨Z334,Z6787,Z334,Z334⟩,⟨Z1729,Z7770,Z1729,Z1729⟩,(R Z2582 u58 58),Z3876⟩,⟨⟨(R u65 Z845 65),Z6893,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1854,(R (R u117 Z2767 117) u125 125),Z5266⟩,⟨⟨Z1114,Z7158,Z1114,Z1114⟩,(R Z2053 u56 56),(R u126 Z3202 126),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u91 Z1427 91),(R Z7568 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2345 u125 125),Z3569,(R Z6334 u108 108)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z6813,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1754,(R Z7839 u108 108),Z1754,Z1754⟩,Z2620,(R (R Z4966 u14 14) u78 78)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6961 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u117 Z1905 117),(R u117 Z2862 117),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R u7 Z1145 7),Z7398,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2089 57),(R (R Z3259 u123 123) u125 125),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨Z1557,Z7599,Z1557,Z1557⟩,Z2401,Z3644,Z6450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6511,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1583,(R Z7614 u108 108),Z1583,Z1583⟩,(R Z2426 u43 43),Z3661⟩,⟨⟨Z386,(R Z6829 u28 28),Z386,Z386⟩,Z1759,Z2635,(R (R Z4978 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6997 u28 28) u108 108),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1928,Z2868,Z5550⟩,⟨⟨(R u71 Z1161 71),Z7412,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3293 126),Z5856⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6682,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1649,(R Z7690 u28 28),Z1649,Z1649⟩,(R Z2477 u64 64),Z3756⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z6857,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1818,Z2666,(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R u20 Z986 20),(R Z7078 u108 108),(R u20 Z986 20),(R u20 Z986 20)⟩,Z1974,(R u121 Z2961 121),Z5657⟩,⟨⟨Z1210,(R Z7491 u28 28),Z1210,Z1210⟩,(R u107 (R u75 Z2228 75) 107),Z3384,Z6006⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z6741,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,⟨(R u65 Z1694 65),(R Z7748 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2541 121),Z3858⟩,⟨⟨Z804,(R Z6878 u108 108),Z804,Z804⟩,Z1834,(R (R Z2714 u84 84) u120 120),(R (R (R (R Z5044 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R Z1070 u69 69),Z7123,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2012 71),(R (R Z3118 u108 108) u123 123),Z5707⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z7527 u28 28) u108 108),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2316,Z3509,(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6799,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1738,Z7801,Z1738,Z1738⟩,Z2596,Z3881⟩,⟨⟨(R u65 Z854 65),Z6898,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1865 u108 108),(R u62 Z2790 62),Z5276⟩,⟨⟨Z1125,(R Z7168 u108 108),Z1125,Z1125⟩,Z2061,(R u126 Z3207 126),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨Z1487,(R Z7584 u108 108),Z1487,Z1487⟩,(R u62 Z2356 62),Z3608,Z6358⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6538 u28 28),Z35,Z35⟩,⟨(R u91 Z1592 91),Z7625,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u107 Z2433 107),Z3690⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),Z6834,(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,Z1763,Z2645,(R (R Z4985 u14 14) u78 78)⟩,⟨⟨(R u91 Z954 91),Z7025,(R u91 Z954 91),(R u91 Z954 91)⟩,Z1952,(R u57 Z2939 57),(R (R Z5574 u56 56) u120 120)⟩,⟨⟨(R u71 Z1169 71),Z7428,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2138,(R u126 Z3306 126),(R (R Z5867 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6713,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1654,Z7699,Z1654,Z1654⟩,Z2495,Z3763⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z6863,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1822,Z2674,(R (R (R (R Z5018 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z7089,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R u7 Z1981 7),(R u126 (R u121 Z2992 121) 126),Z5670⟩,⟨⟨(R (R Z1231 u84 84) u120 120),Z7499,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2253,Z3390,Z6022⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z6746,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u65 Z1703 65),(R Z7754 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2548 121),Z3862⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z6886,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,Z1838,(R (R Z2718 u84 84) u120 120),(R (R Z5056 u14 14) u78 78)⟩,⟨⟨Z1082,(R (R Z7133 u28 28) u108 108),Z1082,Z1082⟩,(R u71 Z2019 71),(R u62 (R u57 Z3130 57) 62),Z5742⟩,⟨⟨(R u91 (R u75 Z1370 75) 91),Z7541,(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,Z2330,Z3522,(R Z6154 u108 108)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6804,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1744,(R Z7819 u108 108),Z1744,Z1744⟩,Z2607,(R (R Z4924 u14 14) u78 78)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z6932,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R Z1869 u108 108),(R u126 (R u117 Z2807 117) 126),Z5297⟩,⟨⟨Z1129,(R Z7322 u28 28),Z1129,Z1129⟩,Z2074,Z3211,(R (R Z5787 u56 56) u120 120)⟩,⟨⟨(R Z1498 u125 125),(R Z7590 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2377 126),Z3616,Z6382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6562 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7654,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u107 Z2444 107),Z3708⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R Z6841 u28 28),(R (R (R Z491 u73 73) u78 78) u90 90),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,(R (R Z1790 u3 3) u43 43),Z2652,(R (R Z4992 u14 14) u78 78)⟩,⟨⟨(R u20 Z971 20),Z7069,(R u20 Z971 20),(R u20 Z971 20)⟩,Z1961,(R u57 Z2944 57),Z5615⟩,⟨⟨(R u71 Z1175 71),(R (R Z7449 u28 28) u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2161 u58 58),Z3333,Z5970⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6726,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1658,(R Z7708 u108 108),Z1658,Z1658⟩,(R Z2503 u108 108),Z3782⟩,⟨⟨(R u7 Z719 7),Z6867,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1826,(R u20 Z2681 20),(R (R (R (R Z5033 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),(R Z7097 u28 28),(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R u7 Z1990 7),(R u57 Z3020 57),Z5691⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z7514,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u12 Z2257 12),Z3443,Z6054⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6779,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1723,(R (R Z7763 u28 28) u108 108),Z1723,Z1723⟩,Z2572,Z3868⟩,⟨⟨(R u1 Z823 1),Z6890,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1848,(R u117 Z2761 117),(R (R Z5244 u56 56) u120 120)⟩,⟨⟨Z1105,Z7153,Z1105,Z1105⟩,Z2030,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5751 u56 56) u120 120)⟩,⟨⟨(R u91 (R u75 Z1379 75) 91),Z7552,(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,Z2339,Z3564,Z6306⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6810,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1751,(R Z7827 u108 108),Z1751,Z1751⟩,Z2612,(R (R Z4931 u14 14) u78 78)⟩,⟨⟨(R u26 Z882 26),Z6952,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1899,Z2825,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u7 Z1139 7),(R Z7356 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2081 u120 120),(R Z3234 u64 64),Z5838⟩,⟨⟨(R u126 Z1541 126),(R Z7594 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2388 126),Z3635,(R Z6410 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6622,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1638,(R Z7674 u108 108),Z1638,Z1638⟩,Z2461,Z3735⟩,⟨⟨(R u12 Z564 12),(R Z6846 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1797,(R Z2661 u123 123),(R (R Z5005 u14 14) u78 78)⟩,⟨⟨(R u20 Z977 20),Z7073,(R u20 Z977 20),(R u20 Z977 20)⟩,Z1969,(R (R u57 Z2948 57) u58 58),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨Z1184,Z7474,Z1184,Z1184⟩,(R Z2186 u108 108),Z3375,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z6737,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u1 Z1668 1),(R (R Z7737 u28 28) u108 108),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2507,Z3823⟩,⟨⟨(R u12 Z764 12),Z6873,(R u12 Z764 12),(R u12 Z764 12)⟩,Z1830,Z2695,(R (R Z5037 u14 14) u78 78)⟩,⟨⟨(R u117 Z1058 117),Z7112,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u7 Z1996 7),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5696⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),(R Z7518 u108 108),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u12 Z2261 12),Z3475,Z6094⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6793,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1732,(R Z7783 u108 108),Z1732,Z1732⟩,(R Z2584 u58 58),Z3877⟩,⟨⟨(R u65 Z847 65),Z6894,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1856,(R (R u117 Z2769 117) u125 125),Z5267⟩,⟨⟨Z1115,(R Z7163 u108 108),Z1115,Z1115⟩,(R Z2054 u56 56),(R u126 Z3203 126),Z5772⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7572,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2346 u125 125),Z3570,Z6338⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z6814 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1755,Z7841,Z1755,Z1755⟩,Z2623,(R (R Z4969 u14 14) u78 78)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6965,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u117 Z1914 117),(R u117 Z2863 117),Z5312⟩,⟨⟨(R u7 Z1146 7),Z7400,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2093 57),(R (R Z3260 u123 123) u125 125),Z5846⟩,⟨⟨Z1562,Z7605,Z1562,Z1562⟩,Z2404,Z3645,(R Z6478 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19035 ok19035)
