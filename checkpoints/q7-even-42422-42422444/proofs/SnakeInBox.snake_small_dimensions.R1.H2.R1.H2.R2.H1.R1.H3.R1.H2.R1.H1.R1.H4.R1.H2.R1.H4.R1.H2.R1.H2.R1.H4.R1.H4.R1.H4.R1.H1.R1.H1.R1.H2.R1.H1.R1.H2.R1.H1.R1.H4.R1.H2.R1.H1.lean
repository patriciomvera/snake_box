import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s21914 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008906381418037302) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 7453376393276635529224) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 8560199067492894195748) (lf 7449731143) (lf 7449731143)) (lf 958549)) (node (node (lf 106507) (lf 136349911810076) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 7674728317161321299980) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 1044946176573243466) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244303)) (node (node (lf 14161240211) (lf 1035927976699150390) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 8560226080294565445652) (lf 4228341815) (lf 4228341815)) (lf 1843297) (lf 3162443)) (node (node (lf 720662262378037388) (lf 7231790284410349322248) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834057990211) (lf 6494019610548032061466) (lf 47834057990211) (lf 47834057990211)) (lf 66527500755045) (lf 85771235328024))) (node (node (node (lf 1597575) (lf 1026932874555457612) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833034) (lf 6124985642184786214924) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 62127843434569) (lf 7674737338654227218470) (lf 62127843434569) (lf 62127843434569)) (lf 1693419988264583272)) (node (node (lf 112711552835717) (lf 11543314476) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416606357) (lf 6272586620770541846548) (lf 12416606357) (lf 12416606357)) (node (lf 12765570287955625000986) (lf 8560181070686570725444) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244315)) (node (node (lf 30238247673875) (lf 116555749425224) (lf 30238247673875) (lf 30238247673875)) (node (lf 17248493745) (lf 7453223278585886048278) (lf 17248493745) (lf 17248493745)) (lf 9445746397716005126304) (lf 3440987)) (node (node (lf 10805829787) (lf 7674521149379438624776) (lf 10805829787) (lf 10805829787)) (node (lf 57729259986953) (lf 8560181047596826542106) (lf 57729259986953) (lf 57729259986953)) (lf 130857723248842) (lf 126452897726488))) (node (node (node (lf 2483200005) (lf 1008926172627337306) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350157) (lf 6493947545257412608012) (lf 33538393350157) (lf 33538393350157)) (node (lf 123159329734800) (lf 7674755355251759988778) (lf 123159329734800) (lf 123159329734800)) (lf 7449862207)) (node (node (lf 1695883) (lf 917576) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 8560009907512451268628) (lf 105015777091735) (lf 105015777091735)) (lf 6510321693) (lf 3309863)) (node (node (lf 18143619768329) (lf 1044909888193232904) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 1044936278686892054) (lf 14161584323) (lf 14161584323)) (lf 107598678058756990325784612) (lf 3359091)) (node (node (lf 1297089471455674392) (lf 7305649318299359805448) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 14698520779) (lf 7453340377673756033056) (lf 14698520779) (lf 14698520779)) (lf 15906676909) (lf 1116978478823964700))) (node (node (node (lf 581639) (lf 16643981336) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 8560054939110678544396) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879316) (lf 7674755358550294872112) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3449251)) (node (node (lf 14027202705) (lf 16643981424) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 999900282278887444) (lf 32439015923739) (lf 32439015923739)) (lf 53332690034767) (lf 3440955)) (node (node (lf 8043492070650799079562) (lf 6124949611188743929864) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 8191291199919214952470) (lf 125908377182403) (lf 125908377182403)) (lf 56631493189671) (lf 3375485)) (node (node (lf 12013838499) (lf 7674638242969750470664) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 7453250307880231714852) (lf 121510062301325) (lf 121510062301325)) (lf 111225344864161882050265136) (lf 819749699509993516)))) (node (node (node (node (lf 286731) (lf 1116992772206690358) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 8781541966586139164680) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448519) (lf 7453277330577507614758) (lf 14027448519) (lf 14027448519)) (lf 8121147479)) (node (node (lf 1155211) (lf 8043600157037493141532) (lf 1155211) (lf 1155211)) (node (lf 167133284016174) (lf 8560181039900245147660) (lf 167133284016174) (lf 167133284016174)) (node (lf 16711950549) (lf 7453367415764194721854) (lf 16711950549) (lf 16711950549)) (lf 3178773)) (node (node (lf 46731190509573) (lf 1026922976333332538) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819325103) (lf 828747003898052630) (lf 12819325103) (lf 12819325103)) (lf 1585320401457348640) (lf 3342667)) (node (node (lf 990879889489035404) (lf 8191020976244990836744) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768159698950) (lf 828759098794573850) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129454227529) (lf 100064886702104))) (node (node (node (lf 1335443) (lf 116557561380948) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 7305577262904345001996) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192781) (lf 8560199068592405823526) (lf 62128917192781) (lf 62128917192781)) (lf 16712130745)) (node (node (lf 7527046280383705464964) (lf 136350985551916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12349489300) (lf 7453178241490100633620) (lf 12349489300) (lf 12349489300)) (node (lf 999920078253867210) (lf 7674755370644922777670) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178785)) (node (node (lf 47832447000599) (lf 7516897352) (lf 47832447000599) (lf 47832447000599)) (node (lf 140750240546976) (lf 7453232285785140805654) (lf 140750240546976) (lf 140750240546976)) (lf 15504023779) (lf 3408225)) (node (node (lf 10671579287) (lf 7674539163777948139528) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 7453223284083444187168) (lf 57729796874249) (lf 57729796874249)) (lf 130857051963562) (lf 774704907143184412))) (node (node (node (lf 11074084997) (lf 1026943869671735392) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 7453178237092054122508) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 891813893100847152) (lf 5704933443) (lf 5704933443)) (lf 17249018081)) (node (node (lf 1433759) (lf 125358016593996) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 7674584206371291693076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305051) (lf 3260715)) (node (node (lf 32437539397651) (lf 765696606900404250) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235342531) (lf 7453367393773962166294) (lf 15235342531) (lf 15235342531)) (lf 130307766132901) (lf 3506547)) (node (node (lf 10805813393) (lf 828753600028393480) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921925) (lf 8191237162221244547104) (lf 44535388921925) (lf 44535388921925)) (lf 62129856897103) (lf 1105992))) (node (node (node (lf 1630343) (lf 5771952152) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 8560081960708442816524) (lf 7449468971) (lf 7449468971)) (node (lf 14295916693) (lf 936853188446388286) (lf 14295916693) (lf 14295916693)) (lf 3178761)) (node (node (lf 1812111379) (lf 981879282807144492) (lf 1812111379) (lf 1812111379)) (node (lf 11584834533905444192282) (lf 7674728321559367811092) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6510338127) (lf 3277119)) (node (node (lf 1286173) (lf 7305541231908302716936) (lf 1286173) (lf 1286173)) (node (lf 1026937276964839618) (lf 6272613645666841002010) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407143526599) (lf 3506557)) (node (node (lf 15235080355) (lf 891813890416492552) (lf 15235080355) (lf 15235080355)) (node (lf 8707854109071898132676) (lf 8560081973902582349860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811091) (lf 94567328825388)))) (node (node (node (node (lf 1106053) (lf 123154362794056) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 8781559980984648679432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 999900283486847014) (lf 14966972615) (lf 14966972615)) (lf 974903)) (node (node (lf 1155085) (lf 918820090991411228) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 5903633724897170210836) (lf 3959873587) (lf 3959873587)) (node (lf 2031840) (lf 8560181067388035842110) (lf 2031840) (lf 2031840)) (lf 3162391)) (node (node (lf 10182981046451145187332) (lf 112155958018120) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 860289795624386718) (lf 7674539171474529533974) (lf 860289795624386718) (lf 860289795624386718)) (lf 17248821471) (lf 3375445)) (node (node (lf 4228128799) (lf 5903633718300100444168) (lf 4228128799) (lf 4228128799)) (node (lf 126457193447558) (lf 909828290133966874) (lf 126457193447558) (lf 126457193447558)) (lf 136355080093924) (lf 112159514787864))) (node (node (node (lf 1089541) (lf 1035944471588290644) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 5682272791614206427148) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771788) (lf 909828291207708714) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 1153058410315186360)) (node (node (lf 9961593105864873558022) (lf 125356540198966) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 34638307680279) (lf 6272613642368306118676) (lf 34638307680279) (lf 34638307680279)) (node (lf 999919527894007962) (lf 8560289158177139441734) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293473)) (node (node (lf 84023517546408279781031942) (lf 1035951066443415624) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 7453250300183650320406) (lf 4765294659) (lf 4765294659)) (lf 1892579) (lf 3391845)) (node (node (lf 14966579351) (lf 6493974564656153624584) (lf 14966579351) (lf 14966579351)) (node (lf 12101532530700077006856) (lf 7453250305681208459296) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7584194605) (lf 918820095219302428))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 7453205258689818394636) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 7453340386469849055280) (lf 14698586323) (lf 14698586323)) (lf 3187075)) (node (node (lf 9731940489) (lf 15301640278) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 7674593213570546450452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305045) (lf 3244337)) (node (node (lf 85231410240267290920763402) (lf 909820591069544490) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412128323) (lf 7453376400973216923670) (lf 46734412128323) (lf 46734412128323)) (lf 1062977070778040484) (lf 3408249)) (node (node (lf 2617548835) (lf 7674593206973476683784) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 8191246169420499304480) (lf 114912724082885) (lf 114912724082885)) (lf 16040911055) (lf 1138774))) (node (node (node (lf 1188989884648439812) (lf 126450682888216) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879702695) (lf 936849886958714892) (lf 11879702695) (lf 11879702695)) (node (lf 14295802005) (lf 999906881764573252) (lf 14295802005) (lf 14295802005)) (lf 3293449)) (node (node (lf 5570256915) (lf 837769591081353270) (lf 5570256915) (lf 5570256915)) (node (lf 104466155454618) (lf 7674737328758622568468) (lf 104466155454618) (lf 104466155454618)) (lf 105784551419033653416149022) (lf 3457347)) (node (node (lf 15944730714125) (lf 5534689829625983565832) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 7453205266386399789082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266394310) (lf 3441023)) (node (node (lf 1351717) (lf 1044936277747367944) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 7453340379872779288612) (lf 1695823) (lf 1695823)) (lf 2023635) (lf 1026915282369413164)))) (node (node (node (node (lf 1597573) (lf 112159246434380) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 8560289124092278980616) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 7453367402570055188518) (lf 44535523156041) (lf 44535523156041)) (lf 16712130743)) (node (node (lf 9887797121270128132100) (lf 1035913683047874588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466515) (lf 7674521155976508391444) (lf 1466515) (lf 1466515)) (node (lf 52232909905947) (lf 8781560010671462629438) (lf 52232909905947) (lf 52232909905947)) (lf 3293463)) (node (node (lf 14295474325) (lf 1035940071326974024) (lf 14295474325) (lf 14295474325)) (node (lf 12819243169) (lf 7453205264187376533526) (lf 12819243169) (lf 12819243169)) (lf 15101304993) (lf 3424599)) (node (node (lf 6375596059) (lf 828744803935240200) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 7305793443383040573466) (lf 57729259987013) (lf 57729259987013)) (lf 16040960203) (lf 119855827861528))) (node (node (node (lf 4630585349) (lf 123154362794070) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 7674521151578461880332) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 7305793452179133595690) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105581)) (node (node (lf 1433745) (lf 13690830920) (lf 1433745) (lf 1433745)) (node (lf 65424633159703) (lf 7305631310497920057364) (lf 65424633159703) (lf 65424633159703)) (lf 6241869901) (lf 3162407)) (node (node (lf 100066162565254) (lf 954875278705459276) (lf 100066162565254) (lf 100066162565254)) (node (lf 6644359235) (lf 882806692101259286) (lf 6644359235) (lf 6644359235)) (lf 1859747) (lf 3375473)) (node (node (lf 53328528777241) (lf 7453205256490795139080) (lf 53328528777241) (lf 53328528777241)) (node (lf 12175202411205714526218) (lf 891813892027105312) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1941733) (lf 1008892087766876188))) (node (node (node (lf 1105927) (lf 10469212184) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 7305658327697637818380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 8191237171017337569328) (lf 14698569875) (lf 14698569875)) (lf 3293443)) (node (node (lf 10805715081) (lf 15301738596) (lf 10805715081) (lf 10805715081)) (node (lf 2039993) (lf 7674638249566820237332) (lf 2039993) (lf 2039993)) (lf 14832803997) (lf 3424567)) (node (node (lf 102815008792731) (lf 909835984232333382) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042054213) (lf 7674755344256643710998) (lf 55531042054213) (lf 55531042054213)) (lf 61029942616135) (lf 3506553)) (node (node (lf 6644097059) (lf 7674611221371986198536) (lf 6644097059) (lf 6644097059)) (node (lf 112713566560397) (lf 8781559994178788212768) (lf 112713566560397) (lf 112713566560397)) (lf 62129856716849) (lf 15301959780))) (node (node (node (lf 79174032212100) (lf 100066027552796) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 7305766414088694906892) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 999907981276201030) (lf 47834326425623) (lf 47834326425623)) (lf 3260685)) (node (node (lf 14161191059) (lf 1026920777310076982) (lf 14161191059) (lf 14161191059)) (node (lf 4094124061) (lf 8191264177221939052564) (lf 4094124061) (lf 4094124061)) (lf 123160269373598) (lf 3293511)) (node (node (lf 85837127663780156267462668) (lf 6124985639985762959368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56629748359235) (lf 6272640667264605274138) (lf 56629748359235) (lf 56629748359235)) (lf 9076870068535266164902) (lf 100064618266635)) (node (node (lf 11611185315) (lf 7453367386077380771848) (lf 11611185315) (lf 11611185315)) (node (lf 7449747535) (lf 7453376408669798318116) (lf 7449747535) (lf 7449747535)) (lf 1728691) (lf 954863185889493046))))) (node (node (node (node (node (lf 286725) (lf 1026920779927552054) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 7674737322161552801800) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 8191291207615796346916) (lf 7449862223) (lf 7449862223)) (lf 2023543)) (node (node (lf 221195) (lf 774704902646890524) (lf 221195) (lf 221195)) (node (lf 167129056133164) (lf 8560172032700990390284) (lf 167129056133164) (lf 167129056133164)) (node (lf 12618104422856248672278) (lf 999913478834339920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260687)) (node (node (lf 1220629) (lf 918836583665827898) (lf 1220629) (lf 1220629)) (node (lf 4228341791) (lf 8560289130689348747284) (lf 4228341791) (lf 4228341791)) (lf 53332689952801) (lf 3195211)) (node (node (lf 990879889489084564) (lf 7305577260705321746440) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630151012419) (lf 828755800259641370) (lf 56630151012419) (lf 56630151012419)) (lf 66528037642343) (lf 1105944))) (node (node (node (lf 1204363) (lf 112159246647372) (lf 1204363) (lf 1204363)) (node (lf 10994520700901422022666) (lf 6272559594774731063308) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62128917192783) (lf 8560181054193896308774) (lf 62128917192783) (lf 62128917192783)) (lf 1693419988264583272)) (node (node (lf 112711552966797) (lf 112161729380396) (lf 112711552966797) (lf 112711552966797)) (node (lf 12013838485) (lf 828747003763834900) (lf 12013838485) (lf 12013838485)) (node (lf 12765561280206010400794) (lf 8191291225207982391364) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277083)) (node (node (lf 47830433718291) (lf 119852807929928) (lf 47830433718291) (lf 47830433718291)) (node (lf 17248493729) (lf 7674584207470803320854) (lf 17248493729) (lf 17248493729)) (lf 1859683) (lf 3277151)) (node (node (lf 10805829783) (lf 8559964864919107715080) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 7674755346455666966554) (lf 57729796874309) (lf 57729796874309)) (lf 130857723248810) (lf 9060614168))) (node (node (node (lf 4630814725) (lf 1026940571136852058) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 828747003226963980) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 8191264189316566958122) (lf 1728595) (lf 1728595)) (lf 210014640652382)) (node (node (lf 1302663) (lf 16643981384) (lf 1302663) (lf 1302663)) (node (lf 135802102669463) (lf 6493992585651732906004) (lf 135802102669463) (lf 135802102669463)) (lf 6241820749) (lf 3162411)) (node (node (lf 18143619751945) (lf 891789699885613068) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 7305766419586253045782) (lf 15235326147) (lf 15235326147)) (lf 107598678076773038304034852) (lf 3391859)) (node (node (lf 1297089471455658008) (lf 7453223270889304653832) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14698504387) (lf 8560145022098342395936) (lf 14698504387) (lf 14698504387)) (lf 15906480301) (lf 11543863340))) (node (node (node (lf 1122439) (lf 102259413696536) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 7010555458514021908492) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726246480931749908) (lf 8781560002974881234992) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3482023)) (node (node (lf 7674638256168252833928) (lf 819749695013699628) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11584834534455804051498) (lf 7305766418486741418004) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6510338139) (lf 3522875)) (node (node (lf 8043618172539944263818) (lf 6493884492663606050824) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377247941) (lf 8560226081394077073430) (lf 125908377247941) (lf 125908377247941)) (lf 61029808136231) (lf 3391869)) (node (node (lf 15235063971) (lf 8560081958509419560968) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323533) (lf 8560054952304818077732) (lf 130306155323533) (lf 130306155323533)) (lf 13577312604388730732592) (lf 918828891043889196)))) (node (node (node (node (lf 286739) (lf 112159514787912) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 7674755336560062316552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966989007) (lf 891813892429758502) (lf 14966989007) (lf 14966989007)) (lf 8121147447)) (node (node (lf 1269899) (lf 837755297430192156) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 8781559983183671934988) (lf 11879702701) (lf 11879702701)) (node (lf 1835220) (lf 8191237178713918963774) (lf 1835220) (lf 1835220)) (lf 3195157)) (node (node (lf 10182728842672787832836) (lf 102262098165818) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819325087) (lf 7231817313704694988822) (lf 12819325087) (lf 12819325087)) (lf 1585320401323032608) (lf 3408207)) (node (node (lf 1302559) (lf 8559955857719852957704) (lf 1302559) (lf 1302559)) (node (lf 127007486173379) (lf 7305703371390492999706) (lf 127007486173379) (lf 127007486173379)) (lf 66527500738633) (lf 102263909990424))) (node (node (node (lf 1597587) (lf 981901276328181844) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 7453151215494289850380) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192777) (lf 7305703380186586021930) (lf 62128917192777) (lf 62128917192777)) (lf 17249018089)) (node (node (lf 7527046286980976582794) (lf 12214403126) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11946721428) (lf 8191048004439824875540) (lf 11946721428) (lf 11946721428)) (node (lf 999920078253867162) (lf 8191264204709729747014) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211553)) (node (node (lf 84022336846697872777953286) (lf 1008926169741606984) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140750240481440) (lf 7674593214670058078230) (lf 140750240481440) (lf 140750240481440)) (lf 1876195) (lf 3490145)) (node (node (lf 12819095707) (lf 8559982879317617229832) (lf 12819095707) (lf 12819095707)) (node (lf 12101532530700077023300) (lf 7231871362397781671968) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1941613) (lf 819740903416971292))) (node (node (node (lf 13221568645) (lf 123154362925152) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 6272613637970259607564) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 909828291610361904) (lf 6107619411) (lf 6107619411)) (lf 2105593)) (node (node (lf 1695903) (lf 126457528238156) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 8191093040436098662420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832853205) (lf 3309867)) (node (node (lf 50031738724379) (lf 909811794976522266) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 7674728322658879438870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108474179749) (lf 3539315)) (node (node (lf 15100813469) (lf 7231871349203642138632) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921869) (lf 8560172043696106668064) (lf 44535388921869) (lf 44535388921869)) (lf 7584211023) (lf 13691347020))) (node (node (node (lf 40133852209157) (lf 119852807815192) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243495) (lf 882806691430170636) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 891820490707484740) (lf 117112149942421) (lf 117112149942421)) (lf 3211529)) (node (node (lf 1812127763) (lf 1008900880974020652) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 8191237155624174780436) (lf 105015911211163) (lf 105015911211163)) (lf 52232909938767) (lf 3309887)) (node (node (lf 18143888236565) (lf 7453115184498247565320) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 828750302701420570) (lf 954875284410613892) (lf 954875284410613892)) (lf 127008828350631) (lf 3539325)) (node (node (lf 12013887651) (lf 909828288926007304) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132620) (lf 891813892295540772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 679987) (lf 981879286095626284)))) (node (node (node (node (lf 1138821) (lf 126452897726536) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 8191291192222633558024) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 7305766428382346068006) (lf 16040714439) (lf 16040714439)) (lf 7986798647)) (node (node (lf 42334217805837) (lf 981870486714122268) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499315) (lf 828744804740546580) (lf 1499315) (lf 1499315)) (node (lf 16644833492) (lf 7674755366246876266558) (lf 16644833492) (lf 16644833492)) (lf 3211543)) (node (node (lf 10537312403) (lf 981896874993221704) (lf 10537312403) (lf 10537312403)) (node (lf 12819308721) (lf 828750302432985110) (lf 12819308721) (lf 12819308721)) (lf 15101321377) (lf 3391829)) (node (node (lf 6375612447) (lf 6051207670890045292552) (lf 6375612447) (lf 6375612447)) (node (lf 126457663250566) (lf 936849887898239002) (lf 126457663250566) (lf 126457663250566)) (lf 15638249700) (lf 116557292929048))) (node (node (node (lf 872488965) (lf 1117009265149542484) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 7231799293808627335180) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085573325) (lf 936849888971980842) (lf 123709085573325) (lf 123709085573325)) (lf 892989)) (node (node (lf 1187979) (lf 136351656640566) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 6493974571253223391252) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 8560289163674697580624) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 819742003734659206) (lf 123152819290184) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033730115) (lf 7305703369191469744150) (lf 5033730115) (lf 5033730115)) (lf 15504007363) (lf 3424613)) (node (node (lf 14966841503) (lf 828750301493461000) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 7231916398394055458848) (lf 1663051) (lf 1663051)) (lf 7315693645) (lf 954848892238331932))) (node (node (node (lf 11074183301) (lf 126453166243942) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 7010501415318493364236) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 7305793455477668479024) (lf 14295916739) (lf 14295916739)) (lf 3195139)) (node (node (lf 10805715085) (lf 16643981398) (lf 10805715085) (lf 10805715085)) (node (lf 1515703) (lf 7453250299084138692628) (lf 1515703) (lf 1515703)) (lf 15101305037) (lf 3309873)) (node (node (lf 85232590831888008332066826) (lf 111063023394890) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 7674737329858134196246) (lf 55531042021443) (lf 55531042021443)) (lf 1044961022799544484) (lf 3424633)) (node (node (lf 2885984291) (lf 8560036922513145774088) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323595) (lf 8560181050895361425440) (lf 130306155323595) (lf 130306155323595)) (lf 16040911023) (lf 14630871130))) (node (node (node (lf 1188989885655097350) (lf 7516782616) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12819243183) (lf 999900281742016524) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 1044942878038360132) (lf 121510330671253) (lf 121510330671253)) (lf 3178765)) (node (node (lf 10134659219) (lf 918834384642572342) (lf 10134659219) (lf 10134659219)) (node (lf 104466155389082) (lf 8191246162823429537812) (lf 104466155389082) (lf 104466155389082)) (lf 123710025195679) (lf 3162439)) (node (node (lf 18143888187405) (lf 5682263782215928414216) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839556) (lf 6272631660065350516762) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9076870068535266394278) (lf 9059893259)) (node (node (lf 1315075282931302404) (lf 7305766411889671651336) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5436465227) (lf 7305793448880598712356) (lf 5436465227) (lf 5436465227)) (lf 2023603) (lf 1116987274916986924)))) (node (node (node (node (lf 1138823) (lf 112159514869836) (lf 1138823) (lf 1138823)) (node (lf 32438613270563) (lf 8781695088973470040072) (lf 32438613270563) (lf 32438613270563)) (node (lf 53331750412365) (lf 7674728331454972461094) (lf 53331750412365) (lf 53331750412365)) (lf 16577781943)) (node (node (lf 95118293082253) (lf 85769423749148) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824099) (lf 8191029990041315360788) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 7453376426261984362564) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 14295408773) (lf 112157702848584) (lf 14295408773) (lf 14295408773)) (node (lf 17248542897) (lf 7674566193072293806102) (lf 17248542897) (lf 17248542897)) (lf 17248821457) (lf 3490135)) (node (node (lf 4228112407) (lf 7231799291609604079624) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 8560172040397571784730) (lf 40136939708425) (lf 40136939708425)) (lf 16040960171) (lf 119856096296984))) (node (node (node (lf 1409392645) (lf 125353386082390) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 6051225687487578062860) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912791199888) (lf 7453367404769078444074) (lf 114912791199888) (lf 114912791199888)) (lf 2105565)) (node (node (lf 1695889) (lf 15033172040) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 7453205263087864905748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6241869853) (lf 3211559)) (node (node (lf 819742003734659206) (lf 666607519493423112) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97322144410151951708749891) (lf 891813891356016662) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1876069) (lf 3408241)) (node (node (lf 1297054836638056472) (lf 7674566185375712411656) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 120410416455883) (lf 909828290536620064) (lf 120410416455883) (lf 120410416455883)) (lf 1941709) (lf 1026906486276390940))) (node (node (node (lf 73735) (lf 11543085080) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 7453232280287582666764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 981901281160872082) (lf 7453376415266868084784) (lf 981901281160872082) (lf 981901281160872082)) (lf 3318163)) (node (node (lf 11879456905) (lf 136354743648356) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 891813891221798932) (lf 1531963) (lf 1531963)) (lf 14832738461) (lf 3522871)) (node (node (lf 102814874558611) (lf 5460866824533992112136) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 8191264178321450680342) (lf 55531042086981) (lf 55531042086981)) (lf 61029942616103) (lf 3539321)) (node (node (lf 6644129827) (lf 8560054936911655288840) (lf 6644129827) (lf 6644129827)) (node (lf 121510062301381) (lf 8191291205416773091360) (lf 121510062301381) (lf 121510062301381)) (lf 62129454063665) (lf 1138800))) (node (node (node (lf 9195012228) (lf 102265050841116) (lf 9195012228) (lf 9195012228)) (node (lf 12819226791) (lf 7453340366678639755276) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907527) (lf 1044943977549987910) (lf 65427317907527) (lf 65427317907527)) (lf 3293453)) (node (node (lf 10403111059) (lf 100063074910262) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 8560199058696801173524) (lf 4094009373) (lf 4094009373)) (lf 1008928926708908190) (lf 3342663)) (node (node (lf 88521223397517) (lf 6493920521460625080328) (lf 88521223397517) (lf 88521223397517)) (node (lf 47834058006599) (lf 828753601236353050) (lf 47834058006599) (lf 47834058006599)) (lf 9076870067985174806694) (lf 9060401163)) (node (node (lf 15369281699) (lf 7674728314962298044424) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 7674737337554715590692) (lf 5302214727) (lf 5302214727)) (lf 135255098540210) (lf 100064886964278))))) (node (node (node (node (node (lf 548869) (lf 1035927979182309430) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 8191246156226359771144) (lf 30239724199971) (lf 30239724199971)) (node (lf 100949364644900102929465414) (lf 7453250308979743342630) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 991351)) (node (node (lf 352267) (lf 819740898920677404) (lf 352267) (lf 352267)) (node (lf 1369155862660497452) (lf 7453376395475658784780) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12618104419007622332438) (lf 1044949475108126800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293455)) (node (node (lf 46731190509587) (lf 102260353335354) (lf 46731190509587) (lf 46731190509587)) (node (lf 11732412989545260630046) (lf 5903651740395191353366) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 53332555735073) (lf 3244363)) (node (node (lf 990879889489084556) (lf 7453151213295266594824) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630687883331) (lf 7010528444612839030810) (lf 56630687883331) (lf 56630687883331)) (lf 62129454243913) (lf 1138712))) (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 6493920523659648335884) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750395977) (lf 7674755353052736733222) (lf 53331750395977) (lf 53331750395977)) (lf 206716307161204)) (node (node (lf 6346382602072256233604) (lf 11543429164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416491669) (lf 7010456383720266088468) (lf 12416491669) (lf 12416491669)) (node (lf 122610245066907) (lf 8560226106682844512324) (lf 122610245066907) (lf 122610245066907)) (lf 3293467)) (node (node (lf 30238650343447) (lf 123151745466440) (lf 30238650343447) (lf 30238650343447)) (node (lf 17248428193) (lf 7231871356900223533078) (lf 17248428193) (lf 17248428193)) (lf 6913040483) (lf 3318163)) (node (node (lf 12819112095) (lf 7305604282303086018568) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 8191264180520473935898) (lf 44535120437257) (lf 44535120437257)) (lf 130857723052202) (lf 136348502523928))) (node (node (node (lf 9463472261) (lf 119856096477274) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 7010456379322219577356) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 8560199070791429079082) (lf 5839167571) (lf 5839167571)) (lf 210014640652350)) (node (node (lf 1433735) (lf 13690912844) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 7305649324896429572116) (lf 105015642841255) (lf 105015642841255)) (lf 6241820701) (lf 3195179)) (node (node (lf 1269787) (lf 936830094205911060) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 7453340372176197894166) (lf 13624729795) (lf 13624729795)) (lf 128108474425509) (lf 3424627)) (node (node (lf 10805829789) (lf 7674584199774221926408) (lf 10805829789) (lf 10805829789)) (node (lf 8043708269824413548682) (lf 7305793446681575456800) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1957999) (lf 12214951990))) (node (node (node (lf 1237127) (lf 112155286896664) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 7305703363693911605260) (lf 3154468903) (lf 3154468903)) (node (lf 14832804051) (lf 891817192172601406) (lf 14832804051) (lf 14832804051)) (lf 3547567)) (node (node (lf 1204243) (lf 837764093523214380) (lf 1204243) (lf 1204243)) (node (lf 11584834534455804051482) (lf 7453340371076686266388) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53332690001999) (lf 3211583)) (node (node (lf 8043618171440365453450) (lf 7010393326728413020168) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111747289221) (lf 8560289131788860375062) (lf 117111747289221) (lf 117111747289221)) (lf 65427854647335) (lf 3416479)) (node (node (lf 11476983971) (lf 855785093397463048) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 7010555471708161441828) (lf 121509793800333) (lf 121509793800333)) (lf 974947) (lf 918828891312324652)))) (node (node (node (node (lf 548883) (lf 9060401224) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 8191264170624869285896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 909828290939273254) (lf 16040730831) (lf 16040730831)) (lf 974951)) (node (node (lf 1400971) (lf 7527109337371195686940) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 8560226075896518934540) (lf 11879686289) (lf 11879686289)) (node (lf 16644833492) (lf 7453376422963449479230) (lf 16644833492) (lf 16644833492)) (lf 3227925)) (node (node (lf 83418980732527781374738436) (lf 1116994970222919738) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292335) (lf 7305604289999667413014) (lf 12819292335) (lf 12819292335)) (lf 15101321437) (lf 3178833)) (node (node (lf 2214846491) (lf 8781316786604770230280) (lf 2214846491) (lf 2214846491)) (node (lf 113263053914246) (lf 7453277323980437848090) (lf 113263053914246) (lf 113263053914246)) (lf 66528037642313) (lf 9060286488))) (node (node (node (lf 1597603) (lf 1008922874092453972) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 7674512144379207122956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502292552) (lf 7453277332776530870314) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 17249018041)) (node (node (lf 7527046286980775231620) (lf 112162400469046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349374612) (lf 6051252713483388846100) (lf 12349374612) (lf 12349374612)) (node (lf 999920078253801626) (lf 8191291226307494019142) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244321)) (node (node (lf 84023517438318590189256710) (lf 1035947767908483144) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140749837828256) (lf 8191102048734865047574) (lf 140749837828256) (lf 140749837828256)) (lf 15369789635) (lf 3514795)) (node (node (lf 14966579355) (lf 6051252706886319079432) (lf 14966579355) (lf 14966579355)) (node (lf 12101532526851584983048) (lf 7453232291282698944544) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 7584194661) (lf 85770967253020))) (node (node (node (lf 10000375941) (lf 1117015862219309152) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 7010483400919983849484) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 936849889374634032) (lf 5839151171) (lf 5839151171)) (lf 2105569)) (node (node (lf 1695919) (lf 136353133035596) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 7305658332095684329492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832853197) (lf 3178801)) (node (node (lf 32437673615379) (lf 909817292534661156) (lf 32437673615379) (lf 32437673615379)) (node (lf 1613893) (lf 8191237156723686408214) (lf 1613893) (lf 1613893)) (lf 130307497435301) (lf 3252619)) (node (node (lf 15100813457) (lf 7305658325498614562824) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 7453376406470775062560) (lf 42336231399437) (lf 42336231399437)) (lf 7584210991) (lf 14228217940))) (node (node (node (lf 1188963496369373188) (lf 123151745351704) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7449468967) (lf 891813890684928012) (lf 7449468967) (lf 7449468967)) (node (lf 14832804037) (lf 909834889216999492) (lf 14832804037) (lf 14832804037)) (lf 3227913)) (node (node (lf 3422740499) (lf 1026915279751938092) (lf 3422740499) (lf 3422740499)) (node (lf 102816351084699) (lf 8560172037099036901396) (lf 102816351084699) (lf 102816351084699)) (lf 6376087639) (lf 3350935)) (node (node (lf 18143888236557) (lf 7674476113383164837896) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 7010483408616565243930) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135805726941383) (lf 3359103)) (node (node (lf 15235113123) (lf 936849886690279432) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 909828290805055524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13651122103079349665842) (lf 1008900883591462956)))) (node (node (node (node (lf 1204357) (lf 9329049672) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 8560226073697495678984) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 7453340380972290916390) (lf 16040845519) (lf 16040845519)) (lf 7986667575)) (node (node (lf 9887652997285959254020) (lf 1008892084880998428) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1532083) (lf 7305586274501646270484) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 8191264200311683235902) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 14295408787) (lf 1008918473160097864) (lf 14295408787) (lf 14295408787)) (node (lf 12819308705) (lf 7231844335302459260950) (lf 12819308705) (lf 12819308705)) (lf 123710025113761) (lf 3490133)) (node (node (lf 2080595991) (lf 6124994647185017716744) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 999900282681540634) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16644907238) (lf 116557561364504))) (node (node (node (lf 1409359877) (lf 119855827861590) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 7305586270103599759372) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 999900283755282474) (lf 123709085556881) (lf 123709085556881)) (lf 761917)) (node (node (lf 1187975) (lf 12482838586) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 828750302298767380) (lf 34638307581975) (lf 34638307581975)) (lf 6510321755) (lf 3227941)) (node (node (lf 86871553228934) (lf 125351842578504) (lf 86871553228934) (lf 86871553228934)) (node (lf 5033746499) (lf 7453277321781414592534) (lf 5033746499) (lf 5033746499)) (lf 15504007331) (lf 3506533)) (node (node (lf 8191210140627843104918) (lf 7231844327605877866504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 50032947060803) (lf 7453277327278972731424) (lf 50032947060803) (lf 50032947060803)) (lf 7315693613) (lf 85771235803164))) (node (node (node (lf 13221666949) (lf 1117019160754192486) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 7453223273088327909388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 7453367408067613327408) (lf 14295916691) (lf 14295916691)) (lf 3227907)) (node (node (lf 11879456909) (lf 136354072559706) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 7305703368091958116372) (lf 16711622839) (lf 16711622839)) (lf 15101304989) (lf 3359031)) (node (node (lf 85232590957989897477251082) (lf 909831586185822270) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 8191246163922941165590) (lf 46734412161093) (lf 46734412161093)) (lf 1062975421309026468) (lf 3449251)) (node (node (lf 2886000675) (lf 7305676339897124077576) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849541) (lf 7674755349754201849888) (lf 121509793849541) (lf 121509793849541)) (lf 131407076245678) (lf 15033491552))) (node (node (node (lf 79174032212100) (lf 136347495497752) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040468655) (lf 1044936278015803404) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 909835988728627270) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195149)) (node (node (lf 10403094675) (lf 981884780365283382) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 8560181044298291658772) (lf 102816283967642) (lf 102816283967642)) (lf 123160269373646) (lf 3211591)) (node (node (lf 51129505521685) (lf 5903624711100845686792) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630279) (lf 6493992588950267789338) (lf 1630279) (lf 1630279)) (lf 8781695141208057757862) (lf 1105931)) (node (node (lf 10773348923200854310916) (lf 7453340364479616499720) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465223) (lf 7453367401470543560740) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 100064618414134)))) (node (node (node (node (lf 1204359) (lf 981896878281670732) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 5534689831825006821388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434573) (lf 8191237165519779430438) (lf 62127843434573) (lf 62127843434573)) (lf 136356019617974)) (node (node (lf 112710479126669) (lf 100067101294636) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824083) (lf 8559964871516177481748) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 7674737355146901635140) (lf 50033349713947) (lf 50033349713947)) (lf 3162395)) (node (node (lf 954848892909928580) (lf 1026937269984591944) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17248542881) (lf 8560009908611962896406) (lf 17248542881) (lf 17248542881)) (lf 15101206689) (lf 3359067)) (node (node (lf 6375596055) (lf 7305586267904576503816) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 7453376403172240179226) (lf 57729796874311) (lf 57729796874311)) (lf 15906463915) (lf 123154362794008))) (node (node (node (lf 2483134469) (lf 9060614230) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 6125012663782550487052) (lf 59926403964941) (lf 59926403964941)) (node (lf 1008921229322190992) (lf 7453376411968333201450) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1941725)) (node (node (lf 1302667) (lf 15301640264) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 7674566191972782178324) (lf 101717107957911) (lf 101717107957911)) (lf 6510321749) (lf 3227943)) (node (node (lf 18143619768341) (lf 891787500862357512) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 909828289865531414) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304280644) (lf 3457393)) (node (node (lf 10625756950164884652056) (lf 8191075019440519381000) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 120410282221763) (lf 936849888300892192) (lf 120410282221763) (lf 120410282221763)) (lf 1941677) (lf 1035913685262712860))) (node (node (node (lf 188423) (lf 13690830872) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 7305676342096147333132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 7674737344151785357360) (lf 1744981) (lf 1744981)) (lf 3326211)) (node (node (lf 11879587985) (lf 15435956326) (lf 11879587985) (lf 11879587985)) (node (lf 33539064422427) (lf 909828289731313684) (lf 33539064422427) (lf 33539064422427)) (lf 1826911) (lf 3359035)) (node (node (lf 120409073885339) (lf 5534653800828964536328) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289283) (lf 8560199059796312801302) (lf 117111747289283) (lf 117111747289283)) (lf 57731273252903) (lf 3187075)) (node (node (lf 11208532131) (lf 7305703361494888349704) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323589) (lf 7305658340891777351716) (lf 130306155323589) (lf 130306155323589)) (lf 13577312605488510992464) (lf 16644104312))) (node (node (node (lf 9664798854) (lf 10469572636) (lf 9664798854) (lf 9664798854)) (node (lf 16040452263) (lf 7305793435686459179020) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 936859785516154954) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 12013723795) (lf 1116992771199664182) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 8781559987581718446100) (lf 1564735) (lf 1564735)) (lf 123160269275294) (lf 3457353)) (node (node (lf 88521223348365) (lf 828743704423596040) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630151028807) (lf 7305658335394219212826) (lf 56630151028807) (lf 56630151028807)) (lf 1908841) (lf 123154362793995)) (node (node (lf 11611185285) (lf 8191237149027105013768) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 8191246171619522560036) (lf 6375989323) (lf 6375989323)) (lf 991349) (lf 981884783653765174))))) (node (node (node (node (node (lf 155659) (lf 100064618741814) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 8560181037701221892104) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448523) (lf 7305703377987562766374) (lf 14027448523) (lf 14027448523)) (lf 8121147495)) (node (node (lf 614411) (lf 7527091322972686172188) (lf 614411) (lf 614411)) (node (lf 1369155862660497452) (lf 7674737324360576057356) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12618104422856248573974) (lf 1071971072872398928) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326223)) (node (node (lf 46731190542357) (lf 1008908577555415098) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325111) (lf 6272586621870053474326) (lf 12819325111) (lf 12819325111)) (lf 1585320401457348688) (lf 3260747)) (node (node (lf 990878240020267148) (lf 7674512142180183867400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 7453250302382673575962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528037642341) (lf 94567328481304))) (node (node (node (lf 1597579) (lf 116557292945492) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 7010429357724455305228) (lf 11611234467) (lf 11611234467)) (node (lf 62127843418185) (lf 8191264187117543702566) (lf 62127843418185) (lf 62127843418185)) (lf 16712130793)) (node (node (lf 7526974222789667537028) (lf 125355869110316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12349489316) (lf 7305604288900155785236) (lf 12349489316) (lf 12349489316)) (node (lf 122610245001371) (lf 8560289157077627813956) (lf 122610245001371) (lf 122610245001371)) (lf 3522845)) (node (node (lf 47830836387863) (lf 125351037157448) (lf 47830836387863) (lf 47830836387863)) (node (lf 140750240546992) (lf 7305658333195195957270) (lf 140750240546992) (lf 140750240546992)) (lf 6913024067) (lf 3342687)) (node (node (lf 14966595743) (lf 7453178234893030866952) (lf 14966595743) (lf 14966595743)) (node (lf 57729259970569) (lf 8781559990880253329434) (lf 57729259970569) (lf 57729259970569)) (lf 129757540335786) (lf 10470121500))) (node (node (node (lf 10000343173) (lf 1117012563684425818) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 7305604284502109274124) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 8781559999676346351658) (lf 6107603027) (lf 6107603027)) (lf 210014640521278)) (node (node (lf 1695879) (lf 119860458373196) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 7453223277486374420500) (lf 105015642841239) (lf 105015642841239)) (lf 6241755165) (lf 3244331)) (node (node (lf 32437673631771) (lf 882787998188994582) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161600707) (lf 7305793441184017317910) (lf 14161600707) (lf 14161600707)) (lf 130307766132933) (lf 3473779)) (node (node (lf 15100813471) (lf 8560027915313891016712) (lf 15100813471) (lf 15100813471)) (node (lf 1679437) (lf 7674728328156437577760) (lf 1679437) (lf 1679437)) (lf 7584211047) (lf 12483387450))) (node (node (node (lf 1368199) (lf 116553870278680) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 7453277316283856453644) (lf 4228243499) (lf 4228243499)) (node (lf 14295916741) (lf 909831590682116158) (lf 14295916741) (lf 14295916741)) (lf 3383707)) (node (node (lf 1543675923) (lf 94563771940908) (lf 1543675923) (lf 1543675923)) (node (lf 11584825526706189451290) (lf 7305793440084505690132) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6510338135) (lf 3244351)) (node (node (lf 8043618172539877081226) (lf 7231754255613330292744) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182341) (lf 6125039693076896153626) (lf 125908377182341) (lf 125908377182341)) (lf 131407277777095) (lf 3441021)) (node (node (lf 12013854883) (lf 882806691161735176) (lf 12013854883) (lf 12013854883)) (node (lf 130305886822541) (lf 7453277329477995986980) (lf 130305886822541) (lf 130305886822541)) (lf 974931) (lf 954857688331354156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 8560199052099731406856) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893198023) (lf 936849888703545382) (lf 13893198023) (lf 13893198023)) (lf 974935)) (node (node (lf 1663115) (lf 8043618171436002656284) (lf 1663115) (lf 1663115)) (node (lf 97318457409680) (lf 5682272796012252938260) (lf 97318457409680) (lf 97318457409680)) (node (lf 2031828) (lf 7674737351848366751806) (lf 2031828) (lf 2031828)) (lf 3277077)) (node (node (lf 10182981044251920580612) (lf 8043699252721969889338) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819292319) (lf 7453178242589612261398) (lf 12819292319) (lf 12819292319)) (lf 15101321425) (lf 3342673)) (node (node (lf 2214846487) (lf 5682272789415183171592) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 891813891624452122) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136904835916005) (lf 112159246352408))) (node (node (node (lf 7158066364012550996100) (lf 1026937272601968724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8191020978444014092300) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540220488) (lf 8560081977201117233194) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16712016057)) (node (node (lf 647199) (lf 119858981978166) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 6125039689778361270292) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 8560226107782356140102) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277089)) (node (node (lf 84023517546408279848181766) (lf 119854284357704) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1597507) (lf 7305676347593705472022) (lf 1597507) (lf 1597507)) (lf 15369789603) (lf 3375461)) (node (node (lf 12819095703) (lf 6125039683181291503624) (lf 12819095703) (lf 12819095703)) (node (lf 12101532530700077023240) (lf 8560036935707285307424) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 7584194637) (lf 85771235688476))) (node (node (node (lf 11074117765) (lf 1117018060974129252) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 7305631306099873546252) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151123) (lf 7305766433879904206896) (lf 5839151123) (lf 5839151123)) (lf 3162371)) (node (node (lf 7600842271574581133446) (lf 119860995244116) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076626847213796245654) (lf 7453232284685629177876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832853149) (lf 3211569)) (node (node (lf 50031738740763) (lf 909818392046288934) (lf 50031738740763) (lf 50031738740763)) (node (lf 42336097181763) (lf 8560172038198548529174) (lf 42336097181763) (lf 42336097181763)) (lf 1062977070778040516) (lf 3375481)) (node (node (lf 1008894837821505680) (lf 7453232278088559411208) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388872717) (lf 7674737335355692335136) (lf 44535388872717) (lf 44535388872717)) (lf 7449927759) (lf 1106006))) (node (node (node (lf 9740205143286557491204) (lf 125351037042712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702699) (lf 909828289194442764) (lf 11879702699) (lf 11879702699)) (node (lf 14832803989) (lf 936856486981271620) (lf 14832803989) (lf 14832803989)) (lf 3260681)) (node (node (lf 5570224147) (lf 94565516771372) (lf 5570224147) (lf 5570224147)) (node (lf 104466155454634) (lf 7453376399873705295892) (lf 104466155454634) (lf 104466155454634)) (lf 6376087631) (lf 3547567)) (node (node (lf 33537319477275) (lf 8559919828922833928200) (lf 33537319477275) (lf 33537319477275)) (node (lf 1026937276495052932) (lf 7305631313796454940698) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 135805189808295) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 999900281473581064) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898083468) (lf 936849888569327652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023651) (lf 1008900883859898412)))) (node (node (node (node (lf 1335429) (lf 954875280517398604) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 8781587002582412951560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 7305793449980110340134) (lf 1712209) (lf 1712209)) (lf 16712130791)) (node (node (lf 9887797112474035109892) (lf 1026906483658915868) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466531) (lf 7453160227091591118868) (lf 1466531) (lf 1466531)) (node (lf 52233044189211) (lf 8560199081786545356862) (lf 52233044189211) (lf 52233044189211)) (lf 3277079)) (node (node (lf 10537312389) (lf 1026932871938015304) (lf 10537312389) (lf 10537312389)) (node (lf 17248542905) (lf 7305631311597431685142) (lf 17248542905) (lf 17248542905)) (lf 15101305041) (lf 3359063)) (node (node (lf 4228112411) (lf 6493929528659879837704) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 7453340374375221149722) (lf 44535120453701) (lf 44535120453701)) (lf 16644907236) (lf 9060401176))) (node (node (node (lf 2483101701) (lf 119856096297046) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 7453160222693544607756) (lf 59926672416811) (lf 59926672416811)) (node (lf 123159329751244) (lf 7453340383171314171946) (lf 123159329751244) (lf 123159329751244)) (lf 1711431637323710524)) (node (node (lf 1302673) (lf 136351925076026) (lf 1302673) (lf 1302673)) (node (lf 65425170161687) (lf 7010483405318030360596) (lf 65425170161687) (lf 65425170161687)) (lf 6241869909) (lf 3309861)) (node (node (lf 100065692762246) (lf 126451354222664) (lf 100065692762246) (lf 100065692762246)) (node (lf 5570617411) (lf 7674638250666331865110) (lf 5570617411) (lf 5570617411)) (lf 1859779) (lf 3285391)) (node (node (lf 1318945) (lf 7305631303900850290696) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 882806692772347936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315497005) (lf 981870490002604060))) (node (node (node (lf 13221798021) (lf 136348770959472) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 8560027917512914272268) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 7674728336952530599984) (lf 14698569923) (lf 14698569923)) (lf 3260675)) (node (node (lf 14026940557) (lf 126459138850916) (lf 14026940557) (lf 14026940557)) (node (lf 16711622839) (lf 7453277320681902964756) (lf 16711622839) (lf 16711622839)) (lf 14832804045) (lf 3408183)) (node (node (lf 85232590957989897410068490) (lf 999906877268279364) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 8560181045397803286550) (lf 55530505183301) (lf 55530505183301)) (lf 1892455) (lf 3473785)) (node (node (lf 3422871587) (lf 7453250292487068925960) (lf 3422871587) (lf 3422871587)) (node (lf 130305886871749) (lf 8191264183819008819232) (lf 130305886871749) (lf 130305886871749)) (lf 62129856913457) (lf 15033524320))) (node (node (node (lf 79174032212100) (lf 94568469331996) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 7231979437793722482700) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 936857586492899398) (lf 52232641470535) (lf 52232641470535)) (lf 3244301)) (node (node (lf 12013707411) (lf 1008906378532159542) (lf 12013707411) (lf 12013707411)) (node (lf 4094124077) (lf 7674755343157132083220) (lf 4094124077) (lf 4094124077)) (lf 1008928926708908190) (lf 3227975)) (node (node (lf 85837127663781805736280076) (lf 6051198663690790535176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 43435608825923) (lf 7453223280784909303834) (lf 43435608825923) (lf 43435608825923)) (lf 9076843046387410583718) (lf 100064886702087)) (node (node (lf 1315106069256880132) (lf 7305793433487435923464) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6376005711) (lf 7674728330355460833316) (lf 6376005711) (lf 6376005711)) (lf 1859763) (lf 918834388870463542)))) (node (node (node (node (lf 1335431) (lf 1008918476045942860) (lf 1335431) (lf 1335431)) (node (lf 10994466657705893576714) (lf 5903624713299868942348) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750412361) (lf 7453376409769309945894) (lf 53331750412361) (lf 53331750412361)) (lf 2039929)) (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416606373) (lf 6125012668180596998164) (lf 12416606373) (lf 12416606373)) (node (lf 12765570287955625001034) (lf 8191246189211708604484) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195163)) (node (node (lf 1237015) (lf 1035944469373550664) (lf 1237015) (lf 1237015)) (node (lf 12416589985) (lf 7305649325995941199894) (lf 12416589985) (lf 12416589985)) (lf 17248821409) (lf 3391835)) (node (node (lf 6375858207) (lf 7453160220494521352200) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 7674737332057157451802) (lf 44535120453641) (lf 44535120453641)) (lf 16040681643) (lf 125353386082328))) (node (node (node (lf 4630618117) (lf 136348502523990) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 6272586616372495335436) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329751184) (lf 7674737340853250474026) (lf 123159329751184) (lf 123159329751184)) (lf 17181802716)) (node (node (lf 1433739) (lf 15435874376) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 8191075026037589147668) (lf 105015777091751) (lf 105015777091751)) (lf 6510321741) (lf 3260711)) (node (node (lf 13745439023113) (lf 909801899371872264) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 936849887629803542) (lf 13624713411) (lf 13624713411)) (lf 107598678076773038304280612) (lf 3482023)) (node (node (lf 1297089471455674396) (lf 8560009900915381501960) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 13758980291) (lf 1044936279357980704) (lf 13758980291) (lf 13758980291)) (lf 15906676941) (lf 85771236016156))) (node (node (node (lf 319495) (lf 15301640216) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 7453250294686092181516) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509879364) (lf 8560181059691454447664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3350935)) (node (node (lf 14027071633) (lf 136354877866086) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 936849887495585812) (lf 34638576050203) (lf 34638576050203)) (lf 53332690034775) (lf 3391803)) (node (node (lf 6862900449933387776138) (lf 5903588682303826657288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311491) (lf 8781559988681230073878) (lf 125907840311491) (lf 125907840311491)) (lf 61029808365607) (lf 3219847)) (node (node (lf 11476967587) (lf 7453277314084833198088) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 7453232293481722200100) (lf 114912724033677) (lf 114912724033677)) (lf 13577312605488510992432) (lf 16644137080))) (node (node (node (lf 1138699) (lf 126454307012636) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 7453367388276404027404) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 999910180299456586) (lf 65426780905495) (lf 65426780905495)) (lf 3211535)) (node (node (lf 12013756563) (lf 8043699250522946633782) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148511) (lf 8191291198819703324692) (lf 34638576148511) (lf 34638576148511)) (lf 122610177917086) (lf 3490121)) (node (node (lf 121506572181645) (lf 7010429355525432049672) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 7453232287984164061210) (lf 56630687899719) (lf 56630687899719)) (lf 62129454243941) (lf 85770966892568)) (node (node (lf 15369347237) (lf 8560172030501967134728) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 7674755351953225105444) (lf 6375989319) (lf 6375989319)) (lf 958565) (lf 1008906381149601846))))))
set_option maxRecDepth 524288 in
private def p21914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b02373c6bd0e9a1b9a718cc0d1c5f0ad459e47098dda1c22716c75d0d3938ae073813d025509c606e8271051d38a60d180ce9c4f07741014d2b81b634aa6cccd99044938961fb80b08d071a0c0584e23808a3382710c04500c6362270fc04919c101e602480789c3b011403c4de780be379a204c0e10812033a70dc0e10816033a32fc65f013101de099801500ed1a3e39b868e9c331bcc3344e17845e0a0a70ac3c7087537266e481c09c27000c0364d519aa202c2708c2651a451c0e3af87029aa702c46a9812c9c1b065c0418e0c9c1f0ad469c4e0d81d60ad46c24e0b844a002c0a84e0980660262386cd8d0d8d1a0634080b0885f1c3421746818d0236340384e078a3a10fa343c68701613816117828e9c0711c42494e0180b605040964dff816e03241474dfd846e333a6e5c1411b9537ee33e80b09a4b349410647438eca1d0c2f64dbd9b7a1b026f7c05b1bdd37e616f83049bef347c0394df58a1e13d21c6c33d071937ce02d80729be3140427a4def806e01b26f6c14104c234e602d8d5f0e4a1b04105800b000634e26afc05b0ce21a646af4d519aa2083a374c7370dd137ae126828e9a7b34f40e04de984e6369a6f3c0eb032a021416f82b502a2373c6f2cd550d4134fe00780b11a7e194a6f1c0f30551378639286ca9bbf01940d881349bb7065c0418dda9bbb03cc69446fb8dda1bea6edc30502a21bae3758dd98e4a1a9232fc65f0161375e33f80b09a830b7c0588d4102a1375601a805b02d601bc345c68b0215374e6c781ba9ba3363433b4dcf81d604aa10ec2df04391cf6033873c9b9b021410e4db18bfa36c236fc7650dbd372e02d818f037604ac6e4cd550d59371e39b86c89b8b011c03b4dad80c636b26e1c2d30599370604a8dbf8d9636f6392867a9b77022406a824d1ae91946328870e9b7307c41554db784e2084a311c6231b6b18dc3a887650ec536ce05b80c31aad18962fe86248e7b09c439e4db18c0a188a38fc7650e3d1d4e3aa87529b5f1a1405846258c4a111c25b875108c21c4e3b287129b5b036c6ab4cf78d8633dc1414dab83aa35c66b88d229b53072c1954da783560c42666c581199936966d0832c9b470a4418082e49b43034c6a7468b8d161d7c3354d9f882a13ea32dc0d10cb5347605b80bd1a3934a603281af1a51367615281829b37087c6ccc0b11a7e1b126cbc75d0d8536562cb85729b27012403d4d918e9a1af26c7c6ad1b1b1d343364d7f80be35fa6c5c501037d362606880749b0f144c27d4d8580ba02c46a981308dbb1dbc36e4d8381960c426acc6c51ab20a126c0c04719c135fe01a806c8ceb1d7c33a4ccf8bda18dc6678740829f19f436180b1029e08926bec76d0c8d35ee2fe8d110edb18dc667876c9af3330c3974d7781ae35d602780a49ae7021402f81d51ac635c610f8d6f8d7635b63af86c49aa3354435e4d6b83960cb26b4c05f1ac51be60c6816d0162025c32fc67d0eba19ca32dc089008a0292328c0b10cbe1a1a002c6b90d82194432d86690df200126b3c6810161001600280708def1d3437b4d658d72358e0ea820c9ac30cd423e83889abf01b4000812a9abb012466e4d5b812a0a0c33a8d598ebe1b3a6abc04700e91b4e36980b09aab1d3434a4d538d2a35463a686808da71a0c678812a870f196c3694005800a0e1a6a7c08902fa34726a6c75d0d21352e02e8037028235260368d1f8162347c3344d478e6e1a8a69bcd370d7135160ca812a9a871d7435c46f38eba1bca6a0c69f1a7f1d7c33f4d3d9a3e1aa20b1c08b02c534ee07981328d2f1a5c39b86be9a7304ac03686911a6f1d743344d35837634ce0858d318d5634be3af868a888315742204d2d8cb61b02695c04500e934a616081329a4f09cc06a828e9a4b1b04058865b0d09059e04581669a470754105416781f6059a690c28301621b3468fc75d0cf9347602680a49a3702dc68cc0b90621345e033827b0e7b077410946638cc61cf268ac2fd198f18143228cc50c411b6e04581668ccb181466341e98cca1b6a0f3c1e703d217ea0e4c4db0391344e26081b90a11199e3a786670eda344630286469a1f0a4c1544d0d8c22191a36ac76f0da9342e2fe86249a1304a415d47458e8a17b238ec76f0e39198633086d905751c4638887178ede1c5a0e4c1c9013a0612683c6151a0b04a42414d0384f208b2680c4d70b7e0d8c1f447398b7613341e083e88883190c2ee876d0ede1ce221bc4370176110267fc01500560daa67ec1e103be0bd203dc06300f533ee324859699f30a1435c8cf78eba1b3227bc411036213da67ac0bb0196073a679c069071901de06c807699e31cdc34b4cef852a0a9a676c0c1018e00ba675c5ad0bfe150c31b87330eaa1d9a674c1e103c617ea207c069081e0e32673c62f0925339620a80ce99c7134c1f54ce181b2337266fc0f3023901e603180db00f13376031807899b709d42ea4cd9881213e6034833d071d13d627c80cb09e914560d38515081613ea66bc4090719335610081fb005d334e26d863e99a318dc38e8ccf8ede1d82666c5fd0c4614fc3a887318eca1cc2665c5c31993134c31f4cc78c461914662c74f19871dbc3b64cc18202058265fc5f50be215dc2b8827d042532f62fe8cbb8c16189265cc45308aa00ba65bc4b509be112c24f46218bfa188265ac37f0755) (ReplayFast.packedGroup 6 0x332a039c073026230546288b97186e098404181d505ba2f047108a7b046a05b410f86cb0e4a19ec04a8383806201ea16ece2314f60b741c0ce1f17e10b76130808303aa08d410f86cb0e4a19ec01e809502e2076e6c08ae4826304c45c68c09185a2cd40b7c083032e0b7c13581d5056a37e4112413184c638840b781db170e2cc452f8083032e03ac15a81311b262f82098c05f00c6074411f803d04161b0435c87250eba1a1432c867b0d321b34058800f013204c4142832f0702107461e8cd71881076e131808503aa076c5878a37032e0b7c11a82250d8e1b2c3a687250d6a19ec35282dd163205b41bbc0950002054216ec23503aa387c590803d03e50a1e05c85d483b70ad40ea808500be098c0ed8a49046a35c20edc2b503aa021402f826305be38da0b7c26300c630145bf8b2914b602140cb82df01d608d411086cb0e4a1a940a8816d02e22eb46e28ace829f065c02f82b51b9d01ce143816f182a31445cb8c3713ea2d14130808318ce07540398141027e2f0457280d306ed01ce0ed819503aa020c130805f029e01ca158c0eb032a020c334866d0eba1d34348869d0d861ab47008151043e06f416e8237196e12d4668414f81d60754041826100be00d46bf86690eba193c35c814f001e08341f8832f07063234034838c83b706540ea808304c2017c0ed8bc1028213ac0b5807395ca0ac46b9821f0aae1b1c362874d0ebe19b433f86cf00da01cc058828500720df46ec42b184620ac21c6c05f071a0e5433485570eba35921c6c06d00720e3464446959c4a140c69e44eb828203ac0ca808300be054c350869f0e9a1d7c33686950d7a19fc355806d00e6380410680b1037a00e41bd8557083e36aa0edc1d50106098406981db027e2b941bbcd4f045e0ade67b821e83b703ac0ca81d5010609840ed821f0d8e1d343368d7f1bde2b94158c2a517e1076e0698083011208bc1188da117e22b940278d7f014a19a40b4875d0d3a054a0d3c083188d05be14381a7181230144e78b7f1652098c04282df00b6065c07583771c620adc15886a302ae054424a84bb1a462eb40a0816f02d62b3c0ed8c2709d61b143af86ab1be20702275c08504c608940e98499854a2f7a0edc0eb010a253c24c84eb044a08840ed8dfc9a4705a4042826301a61bac691834f184d348e362875f0cfe390a375c0850112089411081d3045e35d45ef44eb8d8e1b143a6875f0d2a19fc275812c8d4703ac0cb82df010a098c350869f0d461d343af87370d1a1aac36482250442000c0e9822f17be1bac5d68141037605ac1528ace8dd7013c04480d31b4202945678169027e042a1bbc0eb032e0b7c042826306ee055c0a881690b96309c3758141175a034c1a746eb832e016c16f82631b9e1a443ae866900b602146af87250d96384c11245cb89da13bc6c2437780b6021435086a30e9a1cdc34a86c91b9e08840a0813f045e2eb46d08ace834f0a1c044805f04d60ddc71882b5161e2cd45988083032e0b7c0ea82250d8e1b14365874d0ebe1c9435a86bd0cfe1aac36786a5041a02c42ab83f10dd6125471a8b5b034e2c6414482830b9608bc1188b5f1642175402780b90192029427d81691b15069e0d38d868dd7020c0ab800101d22a5c1528b21046207ca1bbc26b00be0ddc4d38b8d170e2c3c04281d5033637b46918d3916e21af409f874d15521b1c6d0822f043d0dde135805f010638ec1bb448d854a2b5a1bbc19704d630b459889d71bda2ec469c80d3186204fc569817d069e0ddc24645158a3e18fa1a7c1a70a26073a143c34f0dd612546b78e33181230144e78b7f14b6098c04282df00b6065c019823504421b14365875f0e4a19fc367867b0162382404a816d175a390c6138263050e107428a8c249c87016c1318e3589de02c2719c2b51c662c3a6b7c34f1ade0d3c3758083032e38d46048c0514b6098c16f8235044237e6362875f0dca37e271ac1970106017c1358e3513be30b459a8a6705be07540758033044a1b1c362874d0ebe195435e867f001e08440588e41865e0e0c2ab83f11c7f316c71ec069072938d6135805f010638d471dc2df03aa38de11286c70e9a1af46914e35832e2cc44eb8ded06ee2ec2258c1d1047e07ca1bbc26b032e020c1bb84b1188513ae27580b086ef09ac27784ed1c190d3e60a8c51172e30dc4fa8b4514f6017c130808303aa06540758033046a087c6b986c70d8a1b2c2ab874d0ebe1c9432a866d0cfe1b3c33d800f00e202c41428099069e0ddc6ecc4211b5732246468cd919251bae71b86eb1adf2dfc5c68a49170e017c1358081046a36aa375ce371bb2020c0cb8e35032e020c13586eb185a2cd416f81d501d6311e0ab88af9b8e0892375c26b032e020c37586e71ade37b45d8848d096312c428981a709f912c602f83f1082210546a88c3d0ac6311a246c8af096212b4228851905b21232375c1970106275c4cf82df1bf203ac37581569adf09ac02f8083166228dc16f8d23046a35bc1104e398b7a096271bce3716fe0ad45874e378106065c7198e35981230145948a5b04c60b7c075823502ae08846e3cdc70d4538ce041826b056a2cd45988a3705be075411a8cf70449037e06f843a9bb32e446338e311bb23032373c26b00be065c6fc86e71a453766135805f032e020c6188b3d05be03ac69181571bb2)) (q (ReplayFast.packedGroup 6 0x2c3c6d0819b1abe04fc55442d181d20e52164c2c90be60b42110c045055e2dfc60a8c0518120b7c13386e514b608d411086c90dd21b0a372cb7f182a065c602826705be01141578e21139e1bac5d683050ed21b945678d6d044a074c5ef82a518191bae5bf819705be1bac3b5817d159d1dae5bf82df032e1dac375c0d304ce1bac36486e906091dae5bf80e904ce0b7c0b48dda8b97067c2e54769831a253a3b3c25f056d1a1613386848ecb02046ad465f8102197a3b1c05f1a491d8602f8d50800b0184002475f831e352a1cac26707290876042821c8ebb09ac706475587fa35823a6c0e91ba91d260c78e2a881301a42044745831e380239fc18f1bd91cde1328d7280e3016c038406d80b601b2037c05b00dd15062ff854082a3020c0a8420b80be082a04cc0810131088e0428222843f021410f41538106054a0abc08302ad025604080948773021c1dc438980c20e220aac08302a9084602f8210841b017c106420f80be083a096c05d025904be02e812e8257017409543b7810e0eda04bc081012d118e300846288c318042304225810a089222fc60108bd088604282208a8717fc2a1453d8bfe14f229fc5ff0a7d1cce0328d568e5b1d543a247198eaa1c6236cc7550db11cae3aa87328e4f1d943a446558e9a195235ac74d0d691a363a6868c8e031d746fd464f8eba193a377c75d0e011b8e37786e28d4f1bbc35347258e5a1caa38dc72d0e351c5639687148dff1cb437f433b8e7e0cea37ec73f0df919763b7865c8ddb1bb4393470f8dda1c3a35bc7250d6d1c8e39b87228d5f1cdc35746538ebe194a359c75f0d6518de3b586368e971da431b47498ec618da3a3c7610c6d1d063b386368bdb1d2c2f6470b8e9217b2378c7470bd919763a085ec880b1c2c202433b8de20cea007c65d001d195e32b800e8cab195400746538ca6003a327c64f001d1b2e02d8c468d870b7c0cb826706091a8e02d818d028600d40b58c468cfb017c708465981d601746a2440f80ce36da1e2c08d1a050e4e0348cd68723023c1e240ad811202b2054c0890151084e0338212842f019c10b421580ce0852116c08d045904ee032813a80fb018c03e40a78112029a052c089014902ae04480aa826b019409a4377811633020b0c08b02c1057e045815e82cb022c0b242dd80d20e4203ac069072501ce1a2840e808b01cc03a8c1518a22e5c61b8261010607543518bc1008a29ec11a816d043e1b2c392867b012a00c4019807b13e901163518bc1172e01144fa81330d722b9209bc23117e20a946334133831a19f203bc5bf0c7d01d60398075026604dc5c68c09185a299c041819704d60b7c0ea82250d961c94352807718960ddc5da816d0d861a1456b8239054a2f9a09bc2630d4604dc5bf8a49170e020411a81d50cb104de1318083032e0b7409b89d714be2ec4019816d0cfa356c569823f17c20a946184c479ba601b209bc26300ca075434881369517017c6f7806d00661b461528a5485bb020c1318c05139e2eb452d82df02da00cc11a82dc8d9f00d4074866c8d8b26140b8896a86f3068c0328d3a826701cc1bc8b8d181230b4041819705be09ac0ea82250d961c943528133176a1b0c35c8ad68d87020c074816b02a104ce03281a302660054072813086f301d40398379170e30144eb81970d462ec433e86b915a51af629b802e8d7303cc34ec065026d19fe1528be08cfb050c0b58dd31afd19b63458d7e86f301d403986b900ca311c1bc89a716e202c45458aa8871f0a945bb40b18322075402f808504c602240a18d7f0cd219b43ae874d0cfa1b0c35686d10162087c0e081bb051208bc118842302d22ddc6bb8ba286f301941bc8a8b0d390de6131808503aa0b7c11286c50ebe19fc363874d0d7a19b432a819700be03a41ca816b137200d40588d63001e01c41f88557065e0de41c78bcc8d3b098c04281d505be0894362875f0d9e19fc363874d0d7a065c02f80650162358c14483f10aae172457e85d50172032434e8132988f098c03289cf16fe2eb40cb82df129e2b3c545c0f3026d253e0a1816b115f0e340dd46c1864618fc2df82028263034c044839502d204c235cc0730d47068c09cc06502711a8606980890263029c0528131039d1a7e3268cc88d3b039400a82df010a098c0448225072a1b140b4875f014a1b3c70b407580e6019403a8b8d181230b4041819705be09ac0ea82250d961c94352804514ce01dc1bb8bb502da0e54074869d15ad0dde03281a3026501de04180e501e605440b88ad680eb01cc131837700ea2e1c04180771762011452f816d009301ec018804917c208fc6ad469d9b6604ca34cc18110b101d6131808503aa011403a8a49046a196632c821e8d2303940798395050f0a1c0b6816b14550a1e5288171157501d6131808503aa0b7c11286c50ebe1b3c33f86c70e9a1af40cb805f00ca08342ab8691046a08c452a8289009202c42e3807507e20a1c545469184c6021416f82250cb31b143af86cf0cb11a1604282df044a1b2c392867b072a000404a465984c60a0a275c235046229521cac085032e0b7c457815086ef098c6028b7f010a065c16f8077175a011452d823502da088436587250cf61a941bb438d810a1abc35587370ebe1b2434f8e0a808b01140328d8880ef01940d1807685bb370411041318c9a) (q (ReplayFast.packedGroup 6 0x13c69487670286050454b442f831a075402f842f0cb237744a68bff82822d645ff8c47854a2c825ffc25f010a08c401b821f18521b1c6b68d8d1bae1084038494d83aa017c1528cd1031a25345ff8b21129e08bc0528169056201b401c8bf5180311c44a8c62f091d253e12f8085043e30a43638d6d1b1a375c2108df28cb3335c0c681b703aa017c12f808501121e0c4a788590cb2087c11789508cb3017c3638d6d1b1a375c6bf8658929f0634042808902d205ac0528659045e366a3b3ccd1188e05ac563442f8ece37742178b5d028233441528c00885f37740c681d500be097c042808919f205045ac83a90bb630a411780a9078e10bc1f883f507f20fdc5a88b5f129e2d6a67ccddd19a20adc11780a502d20a944a68bff16420ea41588df28ecf1d9c67bc13315f51d9e0db876719af050c0a086cf152d1d9e3b382b68d77011406c85d7862a2dc22adc2610ab6175c67c820c8b93090c5bf442f8e0210ba09cc0d90486011409c85c9017202dc06881d504be3324157867d0d7635b466b4cc98d7e0c422e4c0450486036409c8cc9031a075402f825f010a33dc20c83f103aa08c439b8c290aae17245088d0384fe175267bcdaf1bc2335e10f82310831253e0d98069129d33260268cdc98a334cc0de4767845e314232cc3f115ee0fdc1fc8af915fa06cc4a74139831a075412f8139016e03444c2816b01d21a8416d8659027a0d0c4cf4659816e02e418882af058219644cf46b184be1ac4144c387051104e60db81d504be1d9c09c821f045e08c4664413983aa097c3638d9104160abc7108985027a04e44cf476783aa097c3b3821f046208bc0db8cc99c42270c0278c5192a202923b3c18d0d921abc710898502d606ea35fc29505e9083e11780a881b3090c0ea808501b2083c3b342c79b2e087a15bc1d504be1cdc10f8c290d8e161435f420f8486075402280fd01b20c5453740fd84be021411a82b681b303f45dd80fd008a090c06c82c718a22aec6648231041d314609f8b1917761b3e1608139835e04e2163c0fd01b20b1c5dd8cd1041d1a860a88dc704490b1e07e80d919a22ea4027824303aa097c0228abb01d235fc01a86690cd6350c6cb8d2f0416087c11282af045e042c16d81691a36029207ec0d90486075404280450d420c546288add027e2cf40d280fd058e0aa2350c1a5062a1a8466b40fd81fa04ea350c04f026e1a8456e81690d9d335e18a8bed19a3097c11886cc988f311c11886cf158d311e0ea825f0d9a087c56386c71b1a35fa06cc24303aa021462380d90ecf1d9c52840d983aa021406c896b0ecf08d43b34419854a270a06cc0d91aba075420c4c47988e0114710831513d533260ea80850ecd33061f180a88833021420c8767046a2952628cda1045e1d9a623ce21137130a612f8d59043d254605484db03051a5e2dd863e81fb03f415446598cfa1a5c32c494f84fe033a375c54b06dd1a2e344810a89331c74270849e8487090c5d680450d16273c24c8c0c8847070421182888d7f36346f946a3831a05ac35f44998d462b3c6ee8b290dd608c424c476f81ae0f7c054476987520e7c6148c1f0ecb11c42a5833d06dd0ac60758141031a097c3348e2d02a6054410d82b08dd7097c0a084990d9b074c01b821f0e1a01b235fc0350d951a2e1218bad1c42296c0b6825f14b608d42588d9317bd13a671c885a896300f40e98441812a36fc10f4419810a08c40e9876686870b0409c434186860d042fd4405809e094c1f380a88487303418a804484431a2c03640498d6a07ca022c045044201245c68c2d18a2075413382df055e1da206fc04719b902c60b882d0809302c411080df0dd630c452f8bb1170e05b41208be10092275c351876e8093297c5d88b8702da020c13080488483098401e823f0ec9083e1528ba881bf011411086eb170e02c452f8c37055e1b344eb8c310066065c041826100be083c35d8d2d0cea19c46d7807107e209045f0894f012e0f1c20c80df1881090601986bb0d6612c2107c261055e082c107800b03a22f844a78033032e020c130805f0d7e00cc13087650482090c0cb895109d219a433586711c5a19d41c38153012e0a2430685cf09de101420e844089d313a4038494f82e21dbe1528ad28d9b1b3470f8be08d9b09840e8823f0416350c3668282880b12e4144841d09de1c9c20246eb8442075413080b1008a0abc3758a49046a1dae10f86c71b2219f2375c1d504c21bac112821f05be08d453d40b18442011415780b118a22e343738c2c8ed30894375c6c70dcb364410540b1808a02c41698c308d7f359c6d78d8d070e01c414485570b0a3114317859489d30fc42ab837d00ea30f209bc04d02fa1a82058c22104c2388402282af03aa1b9405889f5172e2f04099867d15ca1aec6b68137043d02c60ea808504c2017c157867d0d761afc6968d6d0d5e089410f82df045e269c5b880b10e7e06445548b0f1b5e03cc3758169037e13a46ef8ba48dd703cc68e81348dcb075413082af01a61b944fa867d0d7634b46b68671043e08bc1188da117e22b940278d7f0152029409f84db168a319c0d186ea8dcb0abc37281a301a60754130867d0d7635b4112821f05be08bc1188b77009e02a405284db17221bae09a80290d811b960ea82610cfa1aec6968d6d044a087c16f822f134e) (ReplayFast.packedGroup 6 0x1ba4202468b81ba10ea336c053074a1da460c45d796fe052452d804502da19b45d64405863e1b0c15783791c610c6e07482230d15052602280d50d2a273c5bf8c050d522eb40a48353182a175c01b8039006a2f7c60c8acf1b7610140bf831b0c7d1ac626b863e86a7088c334806d0002000c1ca422385be099c7168d970d56002c112414981aa016c041816902d636ec5678bdf009a074c01b80a5014e01b411786690cd61b346cb86b304ce088c0fa8c15029605243278251063618fc26b84cd07ca233c1a98c188d570b7c0cb81508d5319b402246998632305234acb7f008a19643368bad181a296c0b68c050d2a0c4c60a469584ce10bc03c8bde8cdb0c7c60646599c3a01122e4c30b019d13a613981b31c3512c60d98132893f047407b82a6891b175420ec5310b4d02760c688ae808f337442c80470301011604e804518950e3e0de80970cea1aaa022c09d008a30c21c1c03302da1b2a121c4151a0504ce13f8ce481fb14ac2d340d98a6215da022c09d1722090c0ea8261008a08d404e80d902da127c1c1803100f627aa022c09d1722027453780d9048602740228e2113d603f40a18141071e2b7207ec0fd02660e3e59e82b1835e0a260798134846f363c0de413381fa0134668818d17da04cc06b8c7d0512320411b806d1be600e41cf8c6d0eca31d211bc08504c2017c20e413392a603f4026818d02660e3c11780a5015205a41ef82b1046e31b2099c953031a0214130805f18fa32a411780a502d20ac434a806d1be631fc01c839f18da31d419e841119e503f60998adc813b011404e80fd18122e346168a6704ca0c545da816d085e2f9c25889df091a172411044b194ce30241328b8d176a05b42178d9317cd10be11c84b0870700cc220422182e203a4019822081fb02740228243085e0e0c5c38a4903aa03f21c1c38309d2297c32b814302822b4c6ee8b308caf00cc0b685d7831a1b2a275c0e9021513a613081d509d200cc24f44e9826628ac6ee8a370282334436843838706275c27484eb166234a400a807a89d704f42ed8ad289d30e0c52f816d036e297c42c818109d208fc33f438389d6195c018838300f6175a1c1c65704c204f41c1896b130a08d40b684b10831195e0ea8261093e25ac32b86cf146d195e13081d5093e04f451585db808e01ea2ebc96b133e00ec6ee898489d7175c152825509d6216a24fc16d093d175e0db82870d31127e11a8440885f01142eb804501b20c545d8424396fe090c602409d808a388404e8c09171a30b44ef8315176a17242178c6101ae17240c6808304ca075402f808905fa195c03686690cd638b46a18d970e0234bc33e8d69044a0fc414886130bb62cd415d8065035e377436b80cf15ae1c7c13f80e902d60434631864f02a6112420184b7093d176e04180eb0bb5195e06b826503aa017c018803918aa0f7c054822f043e1cdc3638d6d0aae36346eb8cd91be60df462d45db84ca075402f806d0cd2350c380864f1c8235a22e4c14302822b5c6ee8b34885f06342178b351bba1a8c56b442f81d6020c2178037006a12345f3442f84ca075402f806d0cd2350c380864f1ad20fc41fa832f085d14166788656885f155c71f44238a960e163178596813b3884022809d180a2e1c4eb82610106108c5698ddd16620654075842f176219fc0a0805f03a237bc01b875f0cd219ac32983f11a9a350c197812d041a0e142ab8e3d187910be0d2813688472e1c0748035062a2ec40b581430cd904e6129863e813b027406b85c91c42011417e86bb027219620bac6dd0e8d04e604e86bb0b92011409c81751bba108c0a0842f16ba18bc28282b70e6d10be6ee842f0a0b08c4623442f83aa097c10f873718521b1c2ab855d0b0a36345a8807119b200e45a444239bba01340c680d719a20e3c11780a5015205a41ef8c4719a206340ea805f04be02140758423007201b433482b11a861c043278d6907e20cbc19885571c7a2562211c2a517e90e3e06b81d500be097c042821f0e6e1b1c6b685571b1a375c0368df307e200e41be843b07be01d464d4237807201b20baccd7036e035c3b3804f046e05d439b862f056f155c2ca42378ece013c0db80d719ee0adc0bac22f014a02a41f08182813b10bc06985c91c42011467c809d1296269c5d1838f03aa097c17e81431afe19a43378d431b2e1abc1058d69043e08943098233046e0a4417286e10dba1b643a382bb0a0a05d40c781be813b10bc0698cf90b92011404e8138883b19a433786710e021abc1c38422813b06340ea805f013a37745ff809d19a2377405b80b9054a2c8439f82af19910d0e016836c813b02dc4a6809d028605041a18a96813b06340ea805f04be02143b3894f045e0a242ed8859013a217420e81bd083610946fb441d80be097c04286a90d62107438045db809e05a40b580ad15f616ec2d385390a8a080a144c25f0752176c6f982890ce133e606c8b70995306340ea805f04be021410f8737129e1b1c6b685571b1a375c6f983f106fa01d4654494d82662bda217c5c91c42011417e86bb085e19664d38659071f2aa46ee8b0f028233441c7465983aa097c0a180351afe3344334866b16ee350c6cb8d2f009e082c6b4821f044a184c11782330522029417281690dc2042c36c80e7057510be35d85c9008a04e42178015009a)))) (q (q (ReplayFast.packedGroup 6 0x37bc0b5866b15a61acc02680a5045e07ca057c293054d011e002804513ae30c45c38dad15a6387452f817101b60c7c0234005813a01140788147093206ec0c6818b04e609940ea800506322944019806d0cd2350c6cb867d044a0abc16d8310800b06ec18c80d5011206640c680af031609cc13281db17ae019417f813309d210445ec8bd5179a158c1cf80051ad106ee0dd8319062629bc1c18bba83770c6413282210cd207546cb821f045e19bc3578313177606ec3518adc8377035402680a502d206ea17fc065035e033a110c0d504e637bc1898deb17d9051e078809d04ca07540228147172e088417f833b0cd2365c181822486772924019806c85ff03c40a38045013a0884524803304ca075427b821f04722ddc5c8831f16e21b2c0b9833a84432e5c110819116e20bfc3348def00da2ddc01a8dbb02fa2aa217fc26503aa350c6cb867d05fe0892110c14916e22e441108dd31bde01b45bb803506770a94554422181aa0994042805f02d236ec5bb86cd1bde08bc33480ab014a350c38080191ad2155c190822117460f8c1f0863e84430fc41fa8e3d1739051e078809d008a051c06a80dd067629ec5e08c6704ca05b4217822117e10cee345826503aa0b7c27b822484770a1c19d82a5047629ba19dca5502da2ea2170c54f14dd088e52a80b1158d05fe6dd824d009e02a426d831f1b3905360d8813a828f03c404e826503aa021402f804509c2047c0bf81970d1625541118a7b006601b4334866b1a86365c33a8d2f0cfa35a4112821f055e184c1708147029a08e41bc80970c9e2fc457283c7065e149c086845d08920d443788c890676015c1b8855d0a96325a111c19712aa1a2c13281d5010a017c1118da115ca03a401a806d0cd219ac6a18d970c9e34bc33e8d69044a149c30982e1028e043422485ed03d20aea27bc265010a017c3638d6d1b1a36446eb806d1be635a41f8803900660df42ab8a7f09f22a120bfc045013a03c40bf84e086a716ec2d3417f89ee05fc1a98a7b07062f021a9c26503aa0b7c1a98225050e1b1c6c6806d00662a2c537417f84ca19645e086a315ca013411180a502d21b2c0bf80390c9619347018c888cb309940ea808500be0b7c1a9822502d21b1c6b68dbb1b1a36446eb8def00da37cc6b483f100720df42ab8bf509f22fe227bc31f09ee319c0ea86e7055e29bc1bc854f81622b7227bc31f09ee0c946dd824d009e02a42dd8cd289ef319c13281d505be08945f686c71b1a37ba270c65b09c1088611082a515c9138613281d509c22d1416f83530dce08940b48e2f0d8e0c7c6c68b191bde0e0c5908dbb146d13861328d39056a319c18f832117821a8c572838314f605fc111c22f049a1b345f8417f809a0294054816902fe1b2c31f803907ce3222078c09d008a03c4111849986262e42111c22307030c4c4f542238702088a20dce05043d1006694801519b90e0618c8265062608ec2178380871b14ac2a7438180f22fb211dc16d1775088e710831314dd076e0c68195163103c604e826503aa021402f804501e2036c06a80dd01c2269c4fa89b912d61a2c50582df02da0e343508225044606f40008d6d0ce6375c20d809681e30274132804501e22e5c4d3814916e2387452481db161e08ec0b987331551076e15a8e1d1492076c13281d504721daa11dc42f03b701e45bb4149863e2e42078c09d04ca0754042805f008a05240ed868b0702100449f89f513720b7c1ca868504460e34112800101e208ec11e8673037a1b246b68097097e351c6eb874709320552200c265085e100403c8bf08803099421781d50162379c200873300f22b1a200c07916410e06048826503aa05b414389b917820b7c11286c71aaa053c3998b1883b709940ea81db070227d416f80b10d2a08921c0c265085e10041c0440584ea0a3a200c1d5016201e46c08ac683b7024413281d502e2076c4fa86c506370b7c11286bb0d91076e0ed826503aa0b7c11286c90dd20c7c2028adc8293027413281d5010a017c02281490cda1a2c18d89f512d626e416f8de701120e34112899f037a1b246b680650a02351c6eb815507e212542708a0d036213dc0678a0104ea1004508431b813a075432c831a8cdb052404e826503aa011433689f505be0e5411280e90d2b1b2435d89848cdb052404e81d51c460c6e53d83951bce03a451b873314550526022809d04ca0754042805f02921a54345866d13ea25ac16f80890636089412886c71ada35546eb814f07e2267c03286cf819e06c45068403091a2842336c26503aa38743368a7a8d2b052404e826503aa021402f869513ea25ac16f8197011208943638d6d1aaa375c0a783f1133e01947144695813a09940ea808500be018c7118a7b05be065c11286c71ada35546eb814f07e228dc0d180cf05e61e2a32dc197032a2d120a4c169008a09d40a4865b12d61a5418d465b8cb6037c143465b84ea05a432d869584a21692345c197031a2f02336c28705be1ccc1128a370baf1b1c6aa814e863705a432d80a5137201340b5898482930114145831f14de196c4f5409d808a02741898c0c813b30145bf8c1504ce0b7c2eb8149013a2eb20a4c695139e301460a82670292296c2eb842f17be00cc5bf82230cd201bc339809706362b3c3368c25078e065c02d8083008a1a2c1f886830d77) (ReplayFast.packedGroup 6 0x21401a8d7f01ce19a4335864f1a86365c697867d1ad2087c112861305660ad4293823305ca043c37084490e5902ae2a5836c80fb080c14b82a880e309940ea8440808f16e407e404582be058c08084a8800b01140028047180a01f44eb81bb1762050c0a08c3115a62cc40798ddf1886377461b826b170e0634041805f00e2297c019816d0156310407080df187a0ffc37c8701078e19cc04a822f01630a3c066843a815703cc6ef8c4307ee02c4340407181e6377c6218ddd186e09ac5c3818d0106017c06d8c4101be30f41ff87010cd202ac038803702662f82055c3a1073602aa072c471091d036e02680d501e6377c62183f70a061a1c380870f0cd202c4038842d006e0f1c5f0824d015102c61d283a9015730ec6008c4480fb036c03e409d8a3618fa023c0b104ca075402f8085000a01140238131013a2dc40a1814117222aa458780f31bba377c5cb8ba5032202ac5d182890192037c5ce83ff02fd037e34e82ff072502ae5c88143155205045878ddd172e06440798ddf174a09940ea805f010a0fdc6d78d2d1bc2087c1178641174e09d405580b7051d02ae07981990275027609880470162001402280ab013a0ac406f409d808a0014058804702620274055826503aa017c042868b01ca052406480cb036a03cc0aa8c67192a05bc0bfcdaf1bc2087c11780e1051d05be20183ff1932323434e807507260b0c15e85690475055604e80ab029206d4079816e82930a2434580e104ca075402f814905be076c11283f11bc219ec0aa814116b6100c1ff8b5f16a209d42048089087628dc1e3803302da025a0aac2df04ca07540428b1906762f5a072c1310d16011400280b1008e0274055817f036205240c581410a1e075413282df044a1b246a381b1018602f427a8495034e0554072816902da28dc0268d1d04a2169c0dfc5390d79062e0ea826505be2c6407581a7092a37d20bfc50f081613f204ec09d02fe06bc06f417f813a02ac14480df831605041898b3c813b02ac13281d500be021434580df019202dc04e80f3036205bc6498c9507ee36bc6f0841a82df1b9c157869c813b02ac06f80cb0d1609940ea805f029206d416f81db044a1b246a386af013a05045ac8221167a0fd45a8816f016e0c840bf84f5092a05540b4816d146e0134053811d08e21ce20bfc5010a1a06fc31f816902da28dc1288d1c82df00ac07b80f91c7a03c62b4856d0bf502760ea826505be089436486e9013a2c6206fc2890d1609940ea805f010a052416f81db01e2037c0758141056a069c2e58bd681e3052434580f082932f040a08b4481e309940ea805f05be076c11283f10d92351c37486c3056a2c6427f84fd092a14340ab8155095e03940b4816d08a204740268a36815709940ea805f05c20524189868b044603c416f81db02fe089406481b10d92351c14583f101c21a2c57c816f09de055424685bd0b7605a4055828685c32b740a18bba81e30524345822305be076c0bf81b101e20a2e0748143034e13bc5eb40f181e22bda111cae502862f020bfc06505be076c11283f10d921ba436182af0276008c00a80e50d220e5406a8169019e0a2c052414982922c640a18a96829304fc0a08aba826301140a48045016204c413281d5063205fa110cb5907f22d7a0bfc31f0636319a0b7cae515fa2be40cb840303b504c618c831f03aa319c170831f18ce075413282df044a1b243748197060a0abc7178add034604ec0748015026103c61fb8af881bf2d641fb8b5a808f02c40ea804501e2037c4d389b9008e27ac4d3834904420994111818d03aa017c16f81db02de08944cf86c71b220c0c0ea826501e60d4403283f101c202240bf86ce86a3032413a813b14220abc2e78210844327ac505822106930c4c4fa430392d605b4217841884470134029896b06a2270a110c18d03aa017c0ed83f7141a05bc4cf80f31bbd027615a86c2808f011c1c0809c81bf02c4132804501be36b41a440df81b6037c03c826503aa0c0c03c80631a560a1c110831304450d460b6842e869301e45b88aa916ee38745248173085d0c0e710828706050cee07582b50b96069a078c045016209940ea80f11b02269c18c831b13e90c0e537842f17d903c6022831f13d6011418f8b91008a02c418f8e21063203c2111ca7b085e2fc2110c395044603a42178a2a816300140228b7f0162273c02d86a9175a050c0a08c0d159e2ca40798ddd1bbe3054613822107e20ffc60f869d19e60bfe15e82c305a30d2411dc3470bf508865d6818d03b6002c0e9822117be05a46dd823a844302141338d40816301146d680b083b7021413382df1b3102c6022800500f22f7c0e980db16fe2b3c07480b1175a04f40b58c0d16520e542008c148163011403c8bdf159e2dfc0e98e2314b602c434c41bb863e30c20ccc2af0cf9062e1898bba82ff09446604147864218fa078cc6703aa0b8204ec9f505a22612023c98502d626e2002c045000a011c1898c30808f00146188005013a011c0788044826703540bf40f1970e30dc0cb826b1c1e2cc40788a5f006604cc0c58ad303320abc0a3419986f20e0c5d8418b80da19ac69784ea826705b418f8bb081e330dc5c3819701e204ca0a3c67f03a237bc69b820a82670c7c5d886cb0d4600dc33f8ad281e303540b48dbb063e2f845d881d1006e)) (q (ReplayFast.packedGroup 6 0x14fe39387511b611186047808d008d0abe17b85fd0eb21d2c65e860c84ab08ec3f082550fce11843d484c505f20a4430585fd011e023468587510e4e16ac15787e50a7e19ec3a1453f811e022c221844702fe1faa230c60b0ada1fbc23084470da2133c3f54461897a023c044808b1a161d443ac87130e4a14fc230845f036e040c285818709b61f9436bc3cf079229ba12ac7e1047617b434587eb04aa136426887a902961b5a12ac68b0fd6022c3c382550f52052c58481290fd11b5e3d48787017a02cc04587ef0b9f073c0dc8b6a84ab022404585ce847717b416c87df04761f1c12a87c28da3023c0458443088e12bc3f5469586de0fb2340c6370dc6368a157c08f011a0aba29fc089011606140c084cf02061aa43f542af8b66011c3f842558f8a1b443ed80bf004a084c18f83130bba095430585fd0a7e16ac2e187a705f215a434a868b0d021c9c3ec8751055d1a0626384bb103914fe305808f0112023412d81f1054a342c3a887310ad21eec2c385ad0a7e19ee29185a68bbb022404685c10cf515a6340856905be1772368c089011a38e212ac255054a0224046808b0302061c18f863d04b108ee11d87c68d9b022404586bd89b2173e08c81868adb022404586bc84770b643ef85ed01120234045823b0b9e15b43d386cd0d021a5434584d70fa61f2c0a58093147d1b363d383150dce052c3e980bd0166132c2648695039e1a02364c5fd06021992348c301100515b605f822f01660a3c2b645dd8112022c2ee85688adb173c31d80bf017a1b3431e822f01120c5434882df0d9215b436b46918c7a08bc36c86910adb0a942b645cf8bda0b643ef822f0b9e0c7c18a86d10dce1b6436e86908dcf02fc0128213011a022c5838b79170a0ad43e246d18476023c04587a70f8a1e140a587d3095e12b434587d10886137434c87cc8d9308e41188a628b9f17b416c87df04761b442e7822f017e02cc36e828f0dc2023c04680c1017e1b2437385bb0cd91b9e3d8814b10391b8606080bd011e022c27e84ac8dbb023c009808d004a1b822e7c22f011e004c04680250dba173c36c86910dc3011c10146dd817e08bc0598089011a022c51f8b070dba2dcc11f828f17011b76046808b16d20a943408aa1027a1e0236cc089011608e41188a408daf294c11a8be48da3193411786cf817e02f4059828f0d9b0c441954681811a1a04366816d02e22ac2366c68101120234511816b14951b263e987a701120234045814b01261a445208231147d173e11785ce84770224045823b0d7b13540e58184847702fc17b80c1017a006c044808b04761aec26d818b030e0c8c08181190c7e16ac3e687d7046712f4119423b85ee17f42db86bd0e821d4c11d456d811e004c04680250ad908ce2fe874b0e821c5411946c58bfa1fe4361cdb519751af6044808b0966130c25f8187023220b235dc2f70bfa022404587f7103e32ec3a9865b0e8212cc25e81870232205a32dc08f011a16d432d46a9888e1182345c08f0116132c34546a3951e28740b68a908d4318546844699898a1854094810709061c4423046958046004c08e4691811202340458a3b16e608d45ba468b88a212ba12ac089011a022c12a825b063e1a1631e81848bbb177415a8a8f160a05cc51845dd8112022c5b38a9f02e628f2173c6630bb905d6046808b05ce25240ba4681811202340458a3f16d205cc550467f86021ff233dc1ff04b519b624685a48cc31db4322465b808e20822b6c0470b4e080c2fb82aa8ad3022404585690ad907a630581e88ad315a455b81711499196633087708adb15b45b642bb8112022c5b58a4302e62a8a0f4c2bb1a1607a43ad460d811e02342da860c8c9f13741808d7a8c47138c250460d808e200a2f6c023017a04ea2e7c0bf01660a3a2e5c5fd0c4515b65528173148915a60b5816d144d07b62f285e9090107ae0f581ed0bf5153e042825f1b5d14e60ee8214833f09ac0cf8d6683e707440f9452f83560bac0af452d8c1a1912293c1a5019d13e626983d70c7d13de2098074848b09bc12284ef83be08b2275c31f062a313a274c5ad06f1138620d80cf01160bd2251c5df0933198c3ab44498b5216ec1c844418e12003a217c49b076d10b611a80951b7e373220dc08d04f2033a20cc27b0425102607f86da880701746a9440181ce05c40cac19502a2379409643f18e1a37321cac1d51b990e4e30d85fa813f0a342e1809f04b103ee0d480fb0275094612880d581aa02a21c1c27306210e06661864286f3149429f43738c9618fa1b4c4d10c7d0d4626881b4869303d40af433b86d200641b9432181ae02a218dc5f70aa90c16324863e86071c4c398853d0bd2117a17fc45108e90b860ff82aa85870a5415542bd8b8a190a158c22905e90abe2c38620851719340e58328851313341e084a8850f1ca4283423b8c0a342a119c75308c2179c68542258a5e14b4017422388a212a20d3c4b7034d088608c82aa83b708a42d141c9852a0bba0ddc7531a1506d6326863e834f111c251419984f20bac6d340099ace0024106418b89b607240678089030905fe26684ae82df0cf4679416382e602520aac5310b41052626a8188826713242698161002a029a098c1a901f6057a07ec0bb0a62340a079c0ff052a057a06fc1910d95036e0cd82b50255016e13281d500b6) (q (ReplayFast.packedGroup 6 0x2c08440038d4a351c6f08679043a000c04a41578936055a084c25f0859017602e819d1b5d030626a8520817f0a6408a82aa817b023c046841c8167040c1564047864e009e14085de804b185c011c64b0c61006e3e385ed0f8a03042b6801b004a1fa43d4808f0112008c009808b091204743f38787088a041c0948699151e2a5c35184dd0936146425687ea804b08ec2b685ed004a1ed404780270026023402387bb09121ecc3c087af06de04a41ac8b38804b08ec012856d0bda02f424a814b0116022452180930046004c244811d0576146428e8513172a02cc0098cdd011e009c046808b008e1274002836f10361e440948108817b00942b6808f011a022c0028489011e023402385ed0112009c009836f017a134c2648517106e20743cd8129020902f624e85ed0112008c009811d017a20dc415881d0f36024c0838129143902f62f680bf017a023c04584ad0622144c2b4401b818215b43e2801b04761fcc3e0817502ef134c326869682eb023c044808d01162094049804702ea05e4423417590a2209405f80bd0112009c009868b10660dc4188835b060229da060c01b02ea08ec0bb80c10d16211c3f980890116069c35e87c0834f2094044808b012605e60a58a4281830304059808f0112135c2dd843f07d505de00d81750fe60bdc42687c5052220cc30084bd02ee05e442b85b1011e02342dd85a70a4614c4667861310a905e6047808b0886111c0bf884682ef0304059843d0476006c0ba884d10ae2094419808f004e004c0468429008e21441b8835b18dd05d6325823b017e02f40598311051e0c9a084c0890116041440e880b0936263c58883a5161504160828a39079228ca082c3cb079a2d2a012c0bf004a084a03fc5f90551006e11d85ed011e022c2fe825505ee006c28481750c1a1eac40082170ff2131403f87fd099212b425787fb09ba110c2f885f50c120abc3a387270e36330c3a884810c8618841ba85590b8a15f42b8880480ff1fe4262860d0eee0bdc2fe808900fe0234045814b0c6e1d1c353871d034e08cc3fb8093076a28fc518817902ee086c08481050a0a1d22119c4d30939085e326868b09a21ff40a580890116290c04986970fed05d62f6823b04aa006c28482170d1608cc0ba823d06a2210211ec5fd017e02240468025011612ec0a5829105ee2e0c5218b09047a18dc37182e5056a084c5bd417584aa006c2f6823b0a12085c119829105ee17f4044808b0b5618e423184bb029618dc0ba8a4316121b8c11a82e517120bf415a832904e22dea231c5ed0476006c10b868b0182009c009884108c61e6c28e8837101e33cc6708129167626641cf8b3e88c718e43674369851e0cb2119c68b0f7219b43db83690a16182c17b85fd011e02342dd87b109721c9c3a886210466142c17b85fd09721d1c661860b0b0e160433d421784aa006c11d8509042e118c17b808f0112023404585a5008e127441788170b6a024c2638a43029620ac32784ac8b4b095400d823b0a12085c23184c5093a16942d584c505ee17f436145a58522182c17b85fd011e0224046808b0b4a169c2e285f50a4612bc32d85b70126290c3a3814b0cfe330c322449d811e02340238089004e004c24e44638476023c0448027002602343d984630f62011c24ec5bb0d29118e28582f70bfa130c3a0872b0e961c54047808d008e1eec1ad87bf0b0e33ac29e81f10bd20ab40818462842f095400d823b0a12189426984c9096618f4148860b05ee17f410b808f011a142c3d987b7088e169c2918cce842f0a4417b860b0bfa02fc0478089011a009404580470b4e148c2988217000a196c2db80930e82333c521872b093a20ac42288430b0e0d6c29e465b8cb6205c667844710391896259863d0522182c17b85fd011e02344168625099a210422380470b4e212429185b5199d189611d87b9103e024c416808f0112009c009808d008e21241b8835b14d51426366856d105a2004148860b0bfa142431e84b309b6133c40f8841088e023c04680470b4e2124291835b0e16173e38a845e8a1315b441688010c160224045818702061b8431288408037095411d85cf0a121a4400d450b811e023428546918d160bdc2fe808f011a1b343db84b50d21142e2da8233808e1eea00dc23b0a1217f4047808b0d52006c25984bd096a1e544158cbb095a12bc3a7882909ba110c38b8d068037006c0db82f70bfa023c04482af0e4a142c20b8cbd0ea21c9c2d585b70cb6062e26d83ea8037140417b80c1017e02f400d8089011606040c581030d7616dc11986c48d5308ec28487b3097a1aa2336c0c1017e023c04686390cd91aa617b85fd011e0234348c0470dba1eea284c2f70bfa18343d586cd0ff212f43a587150e4a12f4044808b0a1206dc0c28181099e1a42284c4bd011e0224285850909ba1aa426d84cf0fee1ff422386d708bd1aa625e808f0112022c0c384ad0d23040c35487fc8b9f08ec34886d10ff21a2c3fe814b02d2140405e80b30116173c3c446d18476095434885fd09820bdc36886dd8b6a1b0a368c08f011a011c28080c1017a022c417868b108613ec0a584e317291a46260825505ee17f4047808d08c21b443058d0b0ea21d3c3938cc30b5616d42d286910db3171432246d18c1a08cc08387888cf7023c04688530a6216a42e283010c89) (ReplayFast.packedGroup 6 0x2fea0f6c02100220dbc29d806900ce0e7c1d48c7b18161aa433d41c18cda1b9c0ec85610a22143c03480210022070437c858118dd07060ec866d0dce158428785130a221bac28685410e0a122423887970c7e1e942fe86090ee601a4033806500b216ac0f68c9d1696306c1d0837f06f611e431087570e9e198c0eb81c104da09842f087a283db16ac304839f075218843a8874f0e621c5c0f6853d0b721e7a382c06900ca0074008811d054a05a431f86ff0e160e7c5a3870517e51c2e0328b4b17ee1c160c785628dff0084008836f0b7e0daa375c0690042004437c8565978a0e7c5e3456180d2008400885650dd60e7c2b086f10df311c4353c36f0d4e0daa378cca30a3a2f222b0c51f0a361582375c0690042004464f8bd108e20dbc1b5851f0d4f16fc37045658a8201a4032801d0022159464f8c7916aa11c40c7811d054a05a42b18bfc8acb1504033806500b20e7c1d085650a2e146c353848908e21e5c3b987a5169a255c6388c1d06fe0dec30484790c421d3c0eb81c104d60984374cc8b06263162353c0c7016a19746538c710c5e18fc34cc43b0ccb16fc2cb465d804200441b7807706d51596032801d0022328c5b08cb308e2063c354811d180605a42b1c2371bdd1506034806500420074008854108e20dbc1b5811d0b7e334c28f851b0a2215840a08b55073e2d822b0cbdb073e2f422a0c06900ca15041cf8c9f168e144c34c45418a82328c5a5851302822f1a2a0c50f0a3a2d340a08bc8870318841c0874e88870ad464741d98cda0764034806313062bcc0328a950a260ae62b48ab883b3031c05a81d9073e0e8415c8b011606143c21f42b98dce1f540ec839b07420e7c37380650572143c56f862f0a262af420e894500ce2b440328a9900b21e5c3b987a506fe11e423f837b0c421d3c0eb81c104da09ac66342b980ca2bfc54d8aeb0a3a145c28d8abf08860ce41e383dd07a20ae457c8aab07f60cd432d849509520edc23387050d5236346f78aca8673031c05a843a85730f1c1ef8a2f02da1a9a0ecc06313121b9c336806300ce25e4032897112fa031c02c851312ea063c2878987088a184c1fa839d072e18bc15c837f08f211fc0ec833703820204043808312b626144b984a7034d0cde031806712f209ac130897f062625ea0e0c18f0d0636bc3578d2d03810766031897d0c5e019c4bc893b03a207640eb89770e5e1d3c2a585410c42213a0e0c18f042204a40e041d783b2075c32e42b980c6019c4bc806512e224ec02c877b107e0acc15c826b056a359c6c286f7001a03b407783890aca158437442b980c624ec33242b38ac609b46b386f70712003419c83371b0a0ae415986e98c4219743a746e78a0219b2371c39913f51b8600e801119a6047236ec6ff0eb11b5e2b185d5142d1b462cb85950a521552329c0c5016a165c2e0828e8243098402c8dd71b5e086c3298d2d0aca158407680ef04161974090874f0c421e920bec0c3016a019c5e38c1b039e0c7c0be8c5702d2090454046cf8a4a14f2362c26b1c1d15e621f8b008aeb15e42f785748d8708cc35ecc770d770e6c63746a980420044375467b97d600dc6f781d10cf51a9e01980970cee363403646a38d462dbc0b88a4e8d4705cc0b58a468d3305045e246958c7e16fc41146918a8e18fa345c06900ca2c5c09f8ab88cff18fc2dd836c8cf719ac35981f68cf31dd438045a1878216821f7c5c301460fba336c2690921196e061801d19a60582327c26909251916265863e8c6f16044f445b78b6e1ffa312c06900c627a41ce89f08c2701a4031898b073a260a306c06900ca018c4d1839d133917a65ab814117a5169e0348063137e0e744db42bb874a2d1a134c78304d20aea285c06313cd11160348445073e0e94573444580d2018c4c18397130110f603280630a150aee222862f087a122c2d382bb073e0e940348065167631ac09f847115b50aee2d3848b088a18bc32587f5101a04a42f48119057517a640880c3016a01940e787ad03722c4a15dc065057614222d3c4450b4e1fd42f4880c8b4f1114317843d0b4e10ac41e88070bd304a4317806500c626622d3c7ff0b4e20e22dbc42b100d169e032806302522662090c125024234fa2c0c39f074a31aa222c44505af186416b8022888b11142c045a5873e0e7450c4445887a01a416c849d088a0e7c63c45818c9601a403380650fea160416c86310c2e12744098b2d16aa15745b245818252203216ac79d08561e8a104cdef0cd2082438042698c320b54134456982821e0a21ec49d0879142e284850b12fa01940318559827a2662285c0650a12018c4d945098a1205040a18a928a132ad409f8b128a0b334c3de449d818e030c27e4463827e2cfa21ec2d90879111603189ee888704fc0a08abe887b08cc641442d856a2f0a20ec14102862a621dac23d06dd0dc626c84db06d50b7e3d0823d0f3d0aee06180b5004200440e784d9023218fc15682a90a9217e403e84750b860db2157c06900ca018c59d89e902822ee2138c7a10f1a0dfc3cb426980ce019414982ce84ab01940318b3f13da05045de423d80d2019c29485768467031c05a843e843709843b14217899e0622025c04b00f5069e1ec833f072105e601e826903a608e432a86c7043d05d625286da8213079c109400385be08d400181510002))))) (q (q (q (ReplayFast.packedGroup 6 0x20f421389868017001c035800a81570674077406b88e20392005c043006e02ac03584d30242002c0fb83a1025e2c020fbc3c707fe019c0318059130e25e44c583d10aba26143aa83350dea1c0c1dc400b808600dc00380ab00d6048423e834d0afa18bc00583b10dfa1d5c6d8883e8017001c3178043006e02ac035812108fa067426983ff00ce07b40fb820707be0f64568894515b22bdc04383350015081e0338059145a288451283d10a3a28ac50f8087028200020fbc3ff078e134c090819d0c5e07b40fb83d10a3a00cc0ce806700b2165c2ca854b0aae081c3c18141155e03bc556420780b22acc56b8ac302821d5470c8dee83ef082c56c41ed8ca6051a090c4d300ca04bc54c406b815600dc021806500d611f41198a9880d702ac021803707fe001c033806503da0e840fb862f04662a645688945033a095451683e507b20f9c57b8335028e2b64043800b84c20e8402c80011ace01ac37b81210712002c1038d8484ab08cc31783c704162b64329814708da339a105c03300ce2b4402c8011003e0984077865f159208bc2a5820283ef031c05a857883db018c06380b5087e261a055c043006e0ffc0038063073e0e744c580ab06c607b42808ce683db018c0fb854b12ee0cdc0328971033a0f1c02c81ed0413194421841f78102021c4ad83d9130907b6031806712f2074419b806512e206743b180c7018a018c2ab85c70baa2632055c037073e001c1ce8063070a262a01bc007008601a40318021002207b41048af113060ea457a80370a02140c21584251572339c191846d0d2a19fa01bc06900c6260c1d48af5055e18bc0328a95033a0fdc0338acd00b202ac12a8d670d6a165c29d854b158a00dc0e881f6815701a4031898300ca2a5415c849500d2018c4c183a915ea0abc3178065152a06741fb84dd00b2100c6b386871b221bb4278848f09221344233851f095213e4034806313060ea457a8065152a019c566802100221e0c0558129158a07441054403816a01a40088081010e020c5148aef154e05ec1ec80a6855f019c0348acd04c209ac56a831315c5095606380690102021c51481a715dd08260038021002211c41b580e581ca18b424741ed8466145c09741d98c7e18b42494007800e076406380b5087e04be076809c801b1474119400780d2018c003847112fa2b6c1cf8ade800f018c021806700ca01640f683ff055e2b7c4f68b3f181e0e840ce847d190a1aa42018bef04aa2ef401b806d0cd21bcc6a6812f0e8a001c006820907110abe02181ed03b2018c26e839f0c4a25f420182af0a4218ac24742af8dfe0abc31f41ed80c601a456d89e918ee0ea463d81ed08070084008836b01ca147c157c62b092507b6031806913d20abc0f641d980d218ec236844d0806076456d444d80c611b431d81d912f9100e31e8021002211b41b5863b099a196c1ea83db008601941cf8b3f18fa2e4c23e849b106900061308701080619a4000806c888311f43e743f988fa0f7641e858d107d03b606380b501d90df60cd8e0e8423199c6d841d98042004435341c189a60daa077c26103a208fc32f809906fa19dc6c8820c81db0f7421d40438cda010c28b851b018e02d434b843a81cb11c40774043838219b40ec806301da08440218a1313de28641cb862f01ca27f2021c1d90cda070407682110a1a1444021839700c6008400883f90df2279a077c0ef0dc10fe6031863f01de27fc0bcc62f024716e42cb40ef88e21bfa021c66d0a22143431f80ed0382018c0ec866d13da084450a862f0cca03b40e0806303b219b44f68211142a254423889fb066201944d0806713a202d402c801101de125408c82a5014e27144b6804303a202040918a0b094e26a42cc859d01d6285c0bc89d882470204198805907f60f343c78819076e048c220426d94160f344b6421180c60084008839d073227ec509847106d61bfc28886e081db070433681d900d2018c01080111406281428880ed07461be44fb40ed81da07040318069140a03be06380c309fd03b60e0806300d227a4503862f0cda281428989b700ca26740c78067139a24f402c854104da20fc3028db10ea21d3c66186470c8609ac15a83f91b0a359c00580ed01de36443a1855f042109b603181c100d201944ce8067139a27a43368a050a2626dc0c78a070c5e113c094826d1012018c03482d313d109b603181c100d201944ce8067139a07644f4866d140a144c4db818f140e18bc227848f08e227dc30486210e9e330c38b8481089a018c0348067139a11e4136864288f3018c0348065133a048c0ec806300d228142a0864307f211e22a0c06900c6021c0418a01094e269223cc06300d201944ce818f00ce27344f480591ace0a944e0804303a21952227c0590ee61e943cb86091b621d3c66187170c8e190c240826b056a0fe422786d2838319b40ec86e700d2019c03281c1074a0e9c1cd8479091213442348541195a30845a98513179e05040c787a50f2e1824310874f19861b14323454180d20194287851d0a362d545e881410f4a1e5c30486210e9e1c5c240844b0f3212a431f80c7016a0f4c21d447987360e941a680c7016a01a403284790a1e147428b851b16aa2f440a087930c7e0d6421d85bf0f3d11e60348065003a004435e8cad16a6144c08e8bcf054a05a40a0818f0ac6) (ReplayFast.packedGroup 6 0x1a8c5be8b8f161a2e64053818f07ca0f641f38b9d028e021c1f98b8b1afe098468f4037818e02d401b843e824f37446bf4037806e027628b8254806f002c0038143020605243bf80c302d200740348007001600dc3518161099205cc536809d01da29f41d38a890a1e18bc0be403782d202d400880a709a60952005c06900c6001c03289e9133a039c01b8127136e04f40c7812d1aaa1ab400581331406145c280806300d201944ce818f027a06f40b9825512d104ce280806300d201944ce818f01ce04f40968d550d5a1a6c37680c3016a007400881bd02d205cc0b58969134a029c05281610266170c24a863f0a2228141fb84f0836f140c336409782e6025a0abc0b500220924052412780d2018c032899d01ce055c09382331405049e031806900ca267418a89f30336019c4e6831f13ba098415a8127036e36143ae8081134a05ec4b441b7883e1084425415780c601a4032899d01ce072c093c06700d2018c4e68065133a030c05a834f039e281418f83150a3a06744ee89f31406098415a83f70ef6361201fc021002213440e0403780c601a401b8a030016001c032899d01ce27a40108011007e04a409e8127136e146428f8513140a06dc31f81570b8617041b6859700ed055e1fb806700d2018c4e6815704c209ac27541578412019c0348063139a031402c801f0d06359c6a38d910cfa275411682db0b3a166c5008a0902ae19044d282eb13e508260348063010a021c4ea859d140106de28f85190c5e1224104403f80c601a401b800b13d2001c08181b709a212243d286090416144450287a309da00fc3cc834d05fd082e0318069006e280c31f85bb0f1e109c3d141b7891e06dc317864909a6082632e807682f305cc1c740378016018c0348065133a001c28e89b7027a00dc0318069140e27a40bc87a50c521e8c2c2858905bd06de3c9806900c60084008878f06d60d544fb417980d2018c0358a06806f018c034800b0a3a26dc2be800700c601a4032899d027a105c4f4862f006e0eba005c06300d2002c4f4403f8b1a188436e83ac80170b642484007818e02d401f843f0016001c034806302f227a44f3839713d905e6003800b00ee00fc097413780d2018c4da89bb072e26da03bc06900c6010c4fb8a030746281a021c21b13fe0e5c50a403f8016001c02180c300d2019403180590a0205e40db82af049601dc4fb89b7133a260c28e8515033a280c09b83f712d2020401f83cf063e277413082090cbe176411a8a090b36275203bc24b00ca018c105899b136a11f428e8515043601dc09189fe8417018c105851d073226fc317851b04960ade31f84dd02f9082e198839707fe031c06280c300c6016410582371376067423e813712da0c7c4f082b70df60e242ab86d6856f02041308686855f06dc005800700d2018c4f489e713660e5c28e89ec84ab146c31f80c7016a0f8c21d41b7800e002c02184dd036e092c0da86390a4216ec19c424b803a004428b84d109aa0474105423780ca018c4cd83971341086e1ce86e28417018c222898682fb18e431e817d0a4101de031801d002218bc3248489131627fc413811d06b20d5426a883b00ee2062072c06500c6266c1cb8399134203944d141798016001c034806700c627344e489cb072e0e644e889d301cb145c28d862f02fa18fa005c179001603940ebc51b0a2e18fa072c233001705e407283a7074a002c003806918ee2bc465782a503ad081e0a081f7846e01b20ebc62f0da105e60bc80e5074a001c06380b500d21af42dd843a82f303941d383a5001601a4032817916ae32bc006856917a505f606380b50d31026611f809881cb002c003804300d201946358ae7168e06740728c9d07ee0ea4650862f02fa075c5e285190a3e18fc103806900ce305c3298c5304c207dc15b820c840f01a40338c1703a20a945f941f780d2019c60b826100b236446968d670a9e020461c8a7d049636820ebc06918d632843178ae709ba06dc247846f0c9a14820bec069193a0ea4650812f8c5e1242072c0c7016a10fc0348007001601945a3851d0ad22f12035c58d0f4500de37e87a50eae36c2005c00700d201941cd839f01ca002c03586bd006e2ce2035c39f0736010c003806500d611045a5406b8016146c03584d307420e6c003812f0c7e0e6c00383a1001614740728141179618bc332806a825f01945a7862f0cca18fa005c0e5073e0e6c003806502fa04bc005814104662d2a005c233001505f603486c2825f08cc57440e5800e0e6c1cf83a1008601ac072812188fa1e5a072c3ff018e02d4033806516722d2c4a38b25169e18bc3b987a5087e1e8c6d884d30a3a146c3ab874f162a198c0c982710aae1e5c23d847703ae18fc2d5821b0bc501ae003839b073e031c05a806500d610ec5a5406b8882010a01bc1410a3a2eda005c17d054a2fda003c043018e02d40328021002200dc005836b08e2001c035839f07422a74580847d087214743cb8141158101ae031802100220dac23880c7016a01944b88613131611f44c3843909120f72003c0070c5e15f4010801100160dac2388043006e0ffc06380b500ce019402c806b073e10ec54c8ad1128a067423e88190ef620fc41e8db10b5e1d5c15982e680d70044010800b00c60dac2388037008601944b8847d1032031c05a80630876)) (q (ReplayFast.packedGroup 6 0x67a0a8c4171a020542040c007001602cc055846d02fa02041b1863f0c5a0c8c0a8c39f0b2e169a040c08102a1067e008802106da024403185a70a9607b44d6825d136208fc3f684250fc505f6010801107ae16e41b64081800e002c05980ab01020e741fa839f018e019c031805900421404244817d0b4e274c4a085130b4a067423e883f0566286c0cf8391092a167c27889db0e460994341417d800e002c05980ab004211b4008817d06da151c0da417d81560d8c67d84f8824b0744130809901de19dc09286e4815700ec048839f00ce018c02c802100220dac37f83c702fa0f540ec81a70c5e1aa40cf89af135a13e428881ed137a02ac4d841a7873e1bfc010809102fa00441b583d503b2169c0cfc51f09f105f637f802100220dac20b80c3016a05f467184db0926073c31785a682fb0084008836b0dfe0faa007c02100220dac1e383f501ce018c02c89b90b4e021c19a86a9135a01040e8800f0e120ee20a8c00b02a2206423e866c82a31094213884a8267031c05a862f0ca610fc28b8146803b063c0738dc9003a036c3744009831e039c6bf82610cd236346a68d430e8a0dfc1bd8008825b144431f40b3800e040c3c1843d00c6002c03280b313320e7c00684628167001c3c1813f0166018c00381030f0610f4005850b072e00344f640b380c61e0c003813f020610f400689ed016600440108783000e04fc312854b06da1aa4236801f025a170c101412d8f06001c081843d0a2a019c0318783000e04fc4e48103087a019431f831d0592279415a85b6825700ec04080e7031e025c33b86731aaa195438082050255016e010801107ca05f200ec19d08fa04b2005c0c7016a01a4005801d00b604cc2c081508267002c034805b003a031c05a813318f60ea40a8ce0718ed04ce003806500d2016c59d80e7001604fc01a81510cd21a246f7813317d5054602d800b000e01940348b3b027e039c00e800d18ee067c2898c79033a0fdc0a881a7063231220d3c06900ce302c02c82610cf1067e005805b00d2001c00e8065167604fc0068c7700ce302c02c849d18f206741fb819f189209846bf86790cd1067e02d800b000e01940348b3b027e039c00e800d18ee127463c819d07ee0c640a8c06500d22cec0338c0b00b20b24632826b056a1de436941338d521174087405b80b6001c005801d063e01a4032800d0266108c3c1813f16a62ccc58f83151686067c51a815302a205ec0748b0c833f01940348067027e2c9c01a80b500b2020411f81a702d20d3c0f98b550d6a0fdc0cf41a7847e055c33b86b503e50546032806900ce2c9c130800d16a602d402c801102a605ec0a88b0d0d4a351c0418197070e1a0c21083f3050a2d4411783d90151054e06180b50022073c053851907ce06d20a8c06500d2019c5938261018e031402c801f02d205ec5868083032e1aac0a98151165e125416d81a7045a2d4411783f31a4107061f3836c82af08fc04a4133863e04cc09f8315026601a403381c11846317c0ab8c90838301a403383a918423174647815784c20df2099c06900ca2d4c1d48b5680b7002c003801d001a016c042c13f0f05016e034806505762d4a01bc037074a0e9c6574037993a0ea4650401d800e002c00e81030d161e0a00ec007001601a40338065028600dc00e808500b6063c5938b53036e35fc33786af0385016e0058007028601a40338065026630845a98c5d1afe09843ba805a8267002c0038143006a06dc0fb4085803a002c003803500d2019409981b7010a2cec0c78206810b04cc0db800b07520e94042801d000e050c01a815701ce063c62841b78a0206da0abc06900ca00840088b4716ae18bc1b881ec8267007401b800b000e01a4033806518ee30845a980e70626110c6e54085803a002c00381430efd016e0c780e7028600d402c86690cd619bc6a687011a5e1abc3a2810d037a117428084e50c9d007601b800b000e050c06180b500d2019c032801d002205a40b9816b00b630845a98a87173e063c052815f045e0b6c0428dbb048e2fec61f8def03a209941f84085803a030c0af82db00ca01a45a98067184207046bf8e0f0cd2323c6cb852f072a30fa02dc00702e605a4005814300d202d4033806500220e941d4813300b62cec5938a35168e2d5c05380a507ca18bc11781ed166607046bf8671070e0a0a02dc01d02d2030c003800b074a0ea4099815f02c205cc03480b500ce004402d8c0b14b2305c611862f0412029c05281ed07b20f9c6038c1f010e0fcc042815705d62f7460982630ebd0216104863f0c5e07b406380c304ae1aa42a5846719f613f4254405b831e001c0618169003a002c1d283a9026605840b58173028601a4042894314da29f4544862f041207b453281c11c1e29e4297805b14b908260108011099a05f6236836a810b030c00e81610016001c08180b50022029c05285c3010a36ec15684cd028d021604281c1016a004405380a50b86030c00e8161099a0e9403483d9094e327c31f850307ee05f4326877c810b070405a8011014e02942e180c3003a0584266818f02be050c034863f010a05f41fb841f07e610846558511109502160428087187a0bac7078c8c838301a400e826104d60994627852f185505f60c78143006a01646a4413382d605a40a18069016a019c03280590022) (q (ReplayFast.packedGroup 6 0x15ea080c5c70a5903b63a886208007098c001405b882e016a004c5bd001103ae1d0821a81cb03ac0ca40c78076058a060c267043902ce0a1874c812f133c04b40ab89b60fba04ec1a3026902662bf84e8807f06b401f409782ba12b2043c1cb018102162c786310ae615c413d82bf082205bc2a9808183ba084a03bc5ad0a7901b629585b90aa101ae22485a280c70a54178405d882a06cc27d40438b12010a02dc39f006d016645e80438b1a236a01fc10102e900860ef8202803f114425540118a6a00ba007c6050701003617a8310801700d403640098452095a003c5b30a7900060328063000202cc00580c3016a019c0108011001e001c00f89951322003419181cf0012268418f81690c1a265c673842308da264c31f82410a8e07044ae401f80ca031c05a802100220e7c1d0801f0872002458d8b6306d60db4191846d0d21007e06380b5087e0e6c1cf803f003e01940048b1b07ce0c8c31f403f818602d403284db007e073c58d403f80ca00341ed8b14803f031c05a843f07420e7c03280c3016a019c0048b2b16362d8c51c8423039e18bc0f68b2302d2090459b4007801e019400080b30016001c033803f006a0e7c0a1801f078e010c1198b2b1472049c04b4043803e010c02d83e10011010e06380b5087e0f1c0a1839f00ca031c061806700b2002459583e707b2051c5ac8b37010e0fec19a82611afe19a43778701076e064c24a84fb16c1007e0a183a1073e00d403280c7016a019c0108011087200245958b6306d60db4317846d0a76152c0f68b23166e07446f7866b0cea1acc00f81f5041e28e201fc063000201940078233134206dc3ea401f82e6055a007c0010016001c007801f073600d428b850f0a3614742808065018e02d431f809d01da2c545a68a330286064c70a8178803f003c00080b30016075c07680e4801f019403180010166002c004800f13421834317805d00160004004803f0369003e0058001001201940598007020600d41cf83a116c6003c58d841d0f05003e317806500ce2cac01f80210022108c28f8b2303a207b459b82610c7e151c1b68591078e0f9c2ab8a39041a36f404c400980ca08dc1cd839f169500060058069001e007c1cd839f000201ac00485650a26010c378400980d602cc005801f07360e7c1d0800f0002329431780671836001c09f80590012010c62b8ca30ca61434096406b8016007c003813f00d5000600680c7016a000421f401d89ae11d2000c007003e04fc3b9800b07420e6c00780b300ce0164280850f0002010c60e80090039010e003801f027e0484005400180ce01645e48bab179606741ff847d026600045d9401f801e001c059800b00c6007c09e8043010a01dc20b851d0a36143c28b808080ef001c00580b3001e007c09e8085026e146428f863f0016001c00f813d001e01dc0598043024502460bd80a6810326f44da8399056e0202042c4910087018c3178043082e003404083991369007e005801f00d70244248401f801e02cc0058063003e1e9431780430f2e143c23e89fd0732286200fc00f0016001c081806900ce187c035879704e2123c23e847f09a211d431085f10bea1d3c2bd8cc30579003e00380850166007c317857d001e0d341d886fd0eae36c43ee4041896e111c22f401f801e02cc00580070082007c09f8107015602040318125025e03b44dd84910a260fe45094125818e02d40318125064610fc4dd412f827e041c236863e820f018c010801106de0dac37f812f020e08f4314848e825f18b424981258a36147c4dd410780ce018c04081070aba274400689ae820f20c408385048157122422082688103018c50a800d137d007e005801f0102122404840818166007c314800b00420044040401f891e1e9400f849080830104280849100821404003813d0016024609082688083001c09e80b300160084008879d008218a42448081876a09c2020c007027a1e743d2848f003f007c005806900ce1e5c1b1827108fa11fc3cf85750b1617141c0401f801601a4033802100220dac244879704e21e9423e847f0aea17143218cc51a15003e003800f027a1e0a007c00b073a0fd41cf80b3003e003c020812f0b4d010606180b500c6008400881cf064601041b5836d08da18fc2a385c1015225ba020c315063e019c03184db0c7e0f9c1eb85bf12c225bc4b1896512d618bc2c8826103360ad404385570ec1003e00f800b073a0e7c059800700c600fc007851f010201044b740818c5e18fc02ec5470b2d01060e58152801f00fc1fa839f016a019c0318021002226bc2d3895f0c5e07b44d88261001e0db4054853b0a8e152c11789ad0c7e01040e8851103ea26f435b847d0ef60172007c063073e257c1ec8067135e169c31784170b2e3404007401f80160e7c20b80070166018c01d80ab08da020400f84890122169c4dc83cb024a34042cb412580c6019c4d78059004200441b6878f0a8e152c4d68125028e26c2048c46d0042004428f851301220db4348839d073e018c50785a5079611f440c40918122105c2dd8ce2803f11b40108011003e0544191831f0c7e0b540be836d078e170c3608385073a0e7c033806300b2274c4f18125138d05f61ce839f00ce018c02c85470a9a274c50789e3138e0f2c092415188da0e7c01080110b4e18bc0a8836d0a8e) (ReplayFast.packedGroup 6 0x4ec04e8c6f172631f40d88bbd06aa03a4641816b07ba042c347870682232b7c6c9811113d9002e56f807b13da002c088c143027e043e09d81a31779002e03d89ed006a002c088810f02d2039c0748b3f02622e4a005c68f0cde01ec00589ec86f316b41bc415f82be12ba0b2c0ff02c90496214812482a716cc0a94197873a0e12015c3bd0055000e0cb800283ef135c0fb42238996088a0d4c5b90719059e0d481668207185c081412b827a04aa105c60f041501062d98040834f13340d34347867a0d1c23a43839246139c495409181a60242183c051067e0f641b642ed8c6e31da13ac5ef0bee09d2134cdb90a8502862e182ed0142066a0f6c4a30c41054e2618152830f133c0ae818681fb17fc300891c81b309cc14780b7070502d62dc85f908a6115466a83af08d60aaa034c5b9075d017629185e50db2168a01fc27f036601740c28415007e0faa033c1ed12420d5c49c403f80ce0f9c02e8185060e00fc121861b01fa0a4c2fd406780ba061403383e9016a017426e837304d219242de84050c5e0cb2033c06900ce06cc13f84150486036430d83eb89fe057418843e985fa17142be8cc70fb9017626784d500b90f9e0d984b1011606142b684cf1b3d098e0a0818f0d9508263258208835b01a4131415f82be05940d684a887cb27ec1e589f887c704145a443e1802e00a408e43df880e0e421eec3fd085d03060ea85d701810f6e2de8372844b08940ff83b8877703d40b04133809a04ca18dc2a9167e0a6434e427585a20b72137c1ff0c7a0eec18d82aa80d7033413a826f00d50f5e1eb857f0b0a22f21ebc8bf0b12235a1eac5bb0b410f46014801504050d96112855284b716f4114825a8473045c11c400786b6001a00ec36500390cd619a80ae847307f41614231847229a452b823114c104fe59f8adf027e27b21ddc36106ce11cc12343b98b8215520f4c301052204a40f442b78be617c408c836b05560d3415b40278b7a0dc412b85c5004d05d608d817505850ede1e08352876b07f408d82aa8317170c0c5423f84fe149a11cc23f185e08e45f4423f847e08d45f143b1860a1cf21d6c43b075a10fc2e181b4875f14ac2aa43ad8876134c21f439f8ad615bc2fd439985a233ca0d7c1af02750e56029811c8727136c1f4438f85ea06ac1774389963a10b45d7400983e200221c3c0ff02bd0e161cf839713fd02f62de80bc8703170c669437d8be617dc2b840378afa0e8401b416d8d4605b21bdc39913950236046808b0d7d0d062f982a682ff131c393402b8056115c0bf8341095104862d6812086f3184418082f90cc10dc62de85310b450b16114822b040509ee26b8314821309ec08441e78bf615ec0f382c48687005c1a142c584f60b14109436f881e1cf414b82a6812f0f0404b410d81ce063c0864321809e0c82171c30105220b8a1b5c4d908e90d8e2f5848486b31804262872682db05b451440d981b217520b6cab902da2a9a15ec2bd0bc500ce019803d138d0bae2de81b4808b06ac175804483d707ac1e2406f806601ba1a7c5b10b5a23b2065c0b7019610ea172c29105c90d060d6815e84ef079413b82128673032409d43379c4e0cd614982d300a60aa216ac5b905a90cc61e0817e8647171c2c186c8862b16ec1b940478b8e0de418a873105fa1cec023431d878612a218ac1011af20262182c2d31a1d02be16980ae85e3184432c8d0c85cf06840af42df863a18fa16ac52b0b45007e265801e859314c40ed42bf8736329215ec4990c4108762fd84690555076e2de81da81df133c10e40878c9a021a030c06101dd021630b808482c717fc0b142bb80aa33fc08e42b985320aa215bc1f10a850ace2718d0c8293072c0a440e5827e11f4072426584020992157c509136615644be4125896a0492138c36108a611d2047c08f04e10a360398574850f09bc1164285852a0aa2031c31500c50a0e0d586da84e30cfc017426b819a08b2103c0b7040d085613d821484cf17f429f426599aa098408982a884c70cf4130c297053200ba12ec0510edd09564d1847d140d092e00087c8848f02fc1558297005d090608c82ac8317028c0c5423d884e32d207cc4d5060903de07b80f90bf508de18485c882b30564179423389aa06d204dc09b051a096210ec15d095d086e19e82dc841f162c2c388c0841713b4105420d8bfe041a105c44b1a09082616c8328840f02ec27f4205886a10cc06740118a6600420fbc35d08e907d602b836d005a080a0f9ce270ae505e622586150252137c0bc41ed86b60d6448d417982f212820ecc129090d05e60bc848282470d041b6404186b601040918542837709f408440858a5202120dbc4e3097a18140dd87210ee206dc688814505fa018a0e8c1dd0aed070e20b84dd0a0d07062948552830f060c0c380d3015106f62948392836f111c31141a788160eec1f4419f834a060a0cdc29b053a00ba06bc3ed01ae10fa086c10d1a6206f2092c4df024a32da0cac5770ae605f62098cf282f31c6439041758996114402b805308e9058e2da872682af173c39a412b80be04aa0a9c35b060505462928607199904de02780a68267035c05340a181420962097c6170af504b630784ed1af9049e2c3858b1135049638f8286820f16b408340ab869a02aa091c7150e6904862c385de820f161c29f410399e6)))) (q (q (ReplayFast.packedGroup 6 0x16f40aa859704ee0a320c7c64d1b51012624780d70c66063c45a82f711820c0414886cd0232161c1918db1198e08443a8874f0b8a173426e87310dbe330c15b81910326114400f822306d6051419f834d05d2150c13481d3043e047c36380310091064e47481931259064615984ed032223ac498819386e214c413b8d948323136417588e6831f24240c6c86f03d2249a06bc48f11e2063417b84d911c616f40da8490805718d439c802b01ae17d420683d4831b23c417c888482eb23ec0ba85ad04cd03b6076834f1269062e2e885d3019d03a60748154830f11bc1544179829605e20c0c4bb098e244a0bdc885098223da0bac885097623d20b9c173098e130448a4173912a12fc44840ef88ea029422a845303fa07e40174097812e03bc48b416b839612420b4c16902d60f2c1e48a6a82d731b41e78a6e8187030c13683c9079e25aa0b4ca7118fa0f346374167922204a44794123852a046409182c2820f17fc0a88107123212e449640db81b624320abc1ab033d048e366811909b20e040fe81f9024601ea0a9c3e1055501ee125807a816b092c05a40a1849602820a7c24b04dd053612583648287092c11240118496004209fc24b047d04ee12582648263092c11b411f84960982088c24b0409043e12582468217092c20d410584961382067c24b019d00be125802e81ff092c65c40fb849632fa079c0c703b503be2d985ad123503b62da85ad11dd03a6039857a81af16ec1e084cd01ae1ce203bc5870c6a0d6c07385e50bce055c03b40e782a603b206fc4db0629036e48485871215034647d858711f9025e2d785b31269011614480970bea0112032c24b02ea11440ae811900ca0cc40c34045899a0f041db8045095901e61258079063a00ba063c24b037d03161eb88c081870f944b340478afe011a060c64d1ad5029605282aa8167046411085f906d5029e26582fe814b17e423a409d823201fc1b5406582ba0274158806501dd02762fc807904560bd204accdb0b45016e02d8a15057e32ba047c5f70be617e42bb81bb06f9022e02b807c81130bdc17c888280b7016c0cb8a0680b32f2c5cd816b15d9010e021820f00b22362021c8e10086230a041c1a9058901ee65c847480f3116422b802e80df04141f18a37079e2d62004c281001101961e1819a80bf095450c403b845238e201ac0e1080a10341d6402b8e72070c144400b8326067458e40038a6e0f0c2d4400195be002c142802b02622e4c07480831a1e0ab415485ed053200046268dbb048a1cf45388c33181e075402f80031bfe04ea001c03b0532019411781fd04c20cbc32a8677018e043a000c2a9053200ac6878001035e31a2000c2a905320ab46878adf00160a140158131172600040378a7102e2000c619833909dd00061548299055a343c0058285005604c45c98adf03fa000409d80b7034633745de80b313d900ae005828515be2cfc01a80790112034c03d8c4d1a1e0ab4154804f00de04dc2fb81e1045e0924129802b18662e4c71089ed027e022c0608c0f042609f42d1408b84be31a468b8c0f03aa35fc163866880f701e40058dbb055901e61568adf14e200ec01a8b3f01ce002c1428079045e0aa414c82e7172605c403d407995be29c401d8035167e039c005808b189a0ec46078079063231a406d86931a5e042c0b88b930342023a03cc079027d022e01a800b050a0a0404581df09de0f1405c80c9039e1934193408f81e60aa2045ca7115be00d400582851866022c0b88b9305ce03fc154408b846a2b7c01d8b3f01ce01ee04a86770d1a042c70f813e80df002c027808b014900d656f8b3f177a04f40058285055a0aa401a8a710112013c04580a700562e4c0b58858806b063c09e80e7007605cc69a400b850a2b7c0b4807b05522ef414c800b167e04f401a8a71013a00ec0618c68806b388401a400b806a01ec1428e210016060201ac07b177a05a456f89ed006a050c0378c690186023c59f40c38322039c69a406f80f62ef456f89ed02860aa414c82ad050a01bc04ec1810312133c141407b81f601ea037c08b013a31346878d17181e0aa414c8285009e0224037832d0c7218ec325818303320a0c0d58c3306220754062827f04c2321c061822f03fe156c2cb8c848187013c03e80a906be0ef41c9409d849a349a045c28515be02e405b80d301a22ef44f680350286022c0b48d0f01be0c44634408b81a62ef456f80d113da050c01a828501162cfc0988b9301d205ac0c68d348117034c5de8adf01a227b40a18035016e063c56f80e7055203cc5c9816b1a6900ae1c3816501861334015826080f7023c09f806f85520a6415685f91a1e05a456f81cb038a04ec59f80e7013a2e4c045817b14e200ec085868d0d1e19dc33780fb13da01bc04a822f00f60dac24540fb9c3e0ab204ec2ad013a387c4f6409d95be039c1568d0f02d200d408586890d1e3534716866f013a31a40a786ab181e09dc619409d9afe345c607408f9a1e047c18d407b83c2015c0d6820318ee152c1d08c848017085c0b34001855a07f4000807b13d9000600082a9055a07f468782850bda09841978299022207e4005845d03fe2b7c01a809d18ee0e6c637808f067631f41e3818b02622e4c0878adf01d205ac0a6810b19061a2437783dc813b00d40008261065e0a640d680fb068a) (q (ReplayFast.packedGroup 6 0x21aa0b9c9d306f627320b5c14b02c70b64247415b85b20c1419a8293059e0b341f082030b1e0852064c73d1a2e0c9a05cc0b90192073a098c107052604c20acc1590aed003e149861b05960c3c149861b001d05661688ced073104fe058851d065903b608481350205009e30b802701da17dc14a82a31a2e01f400d8019026a04fc081405b8916146416f4037806e016a02ac05500ae0ab20aac155074a0ea45414155951a0e9c540415385a6023411d40e78bea17c407340e190c2234c45980e102522d5a070c8d306fe237a058c0e10161054626885490369033616982750c3a0872040c2a508ea0d1c2f885f505ba33cc0ca80cd0101012e2ed8d93009602920a7c471021d04de17681370d7627b200ec47106ba0072087c2d3021e0b0c11d414b8bb6364c1564143819a02ec67a83688247023414a82850286048a013c0af05260c3c013414585b202bc1498619061a0c3c29c800e828717dc29985350277002415441378b020e5c4f34135819a360a098c2a70552014c66f409b8a96026a093c29519de0a142a2812388d217ea088c1110559036619680d90651048609084c70972223a090c90f0976223204cc099110e12e4444411584e202941b3810e814304842ee81ff01420b841388367023d007600e82a88137026c15340f3813a1b341b080f28117090408c808b0139028605f8115077217dc1da401d8bf20072037c4c900dd001e30f800680c31b34050403d807a018205ac461016904862ee814e822b17740a140f3827603ca088c055093d041e35c82b90d3904161a585f10aed04066538cb10736286207fc5f9054207dc00ec2970012007408f40fb82520d8c3504097812e21ec17d889e81430464059836b0402028207bc07701ab093406a40db85f2036a055c607015503ce15382ad022e047a037c1c700dd03b615382a907a20e52075c29702a5039e0e880fa819f0c2c0e440c390fe131c46540ab8c12182c480406780ce095a051c0cd042502860fd80fe813f081c290409b86c20a5c0044037806e03ac4fb83a31405026626384bb11fd025e17c82f710ed01ee03d809189a21242043c0f7023901de0278053031101be279852080cf04dc12c4065805a00641014045815e0cd4101402b8526370a013c337001f0b3c14982c11bc604d2004c11b022a00ba003c0431b621d64392874f0e2e1d4400380ed117a007c2fe802711f623bc015892110e6011444d82fb001216ec0074045811a0194497820b125100ae30280e7123616ec34f8933097a172c0db8303125e0d340154027804e00ee2dd869f0921009e248800701da00ec133801f1b6222f4013887d098e22e2013c0ed011a0a543a88731004e17142cb848f04420adc08c806503e20524083804f0a6207ca01dc4910c6a007c6d88751000e22f401d804480bb030c0a0806e808b2284068887c8077023414a848f0442046403281490642013c0548207010d009e30281ed198e0a04093400f8e4e0d642608921001e24ca004c09702fe246a003c8c100ce36c43a888bd003e17f42d6800700121c9a007c64d0d61002625987570cc616f4004800f007622640da84c11261003e2de84b3036a05ca003c8bd0b5a019c6d8874f19861d5c33187510e62007c2de82290012001c007809f0076164444c8931004e0a540e486b1071e21c40e7831703722efa01dc229013e16f416480bd0b8a17442e9848d024204c41df828105de028417940278452027c2de86351262247c14a81c9036e0c0c1c78309020a24b41a681a70089003e00f8229117a16b40338db10eae198c03b82c9017a009c02e85c50c760484663800f05020bf426e803b05de0bcc09b804f05360a7405b807902c101de00f88bd1b62002445f40078c9a332c2de81b509a2001a02ec2290b5a0b2401385c50242331c14082fd00760bcc195804f012100263ab86630ea21cc42e3809900120482003c2290b7a05140e482fd0202017448f80071231019e00f8077117a36c43a880670bfa16b4393849109660baa03bc81501e5019e2488067003e22f46d886330ea21cc432682b70245019e6d88751117a007c03b89210c6a18cc1818067014602ac04d8936815705440f8825a80ef007c45e8db10ea21d5c331874f198601dc249409b817a026a03bc6330c0a15b4067818f0502048415e85c7082e026c31a8633123e01dc0558302819f15b417e830b0612084408084dd010e044404d8077923e01dc48c409b8b7a08a4164809b0ba2174c0988159019d05161148145059103ce0798229028b171468a81c8824f0bf40c7410d827a0432079c29504720ac40ad80f281af069468c81ce81a30bec0b140898706138c2768924809304a427682f0803f230c02180d1011222d4024848f0602063400f889b1b6208443a884dd0dbe0b940a2814b01ad007e2d6801e81b7052c25d8680803f182c31082110b961d4426e84b30dbe0b940a28497003e224c0c084c10b7606d449540d18112012424788f901a223ec2d68605110a05d42e584cb098e05ec0da85bb11e5022602188ab091e22d4024808881af007c49740898c16046426c86210ea21b7c6d1814502d6060a024c04901ae036c04482f91136225c09383230d9222642e2815481b7012406d848f1b621d64392888b05f623944318191120e344c273890483231344175415586e2) (ReplayFast.packedGroup 6 0x3416980150056124426880a505420094004402f8002004c26880a505420b640668036804b187429b85fa802b0004006801505a60b640e080070076005400082d9001a004c0a982d3017e1a7424880250c9a134418f840f0626051c052811b05420024008825102b2180c2de81c1008602c4018852106ea01cc26e802f11660e24466805d10c100be31087510e9e1c5c01780390712084401a8155006601040a0826310b6024c42e404196c60e945a74039913a21e445684c701a100be01788b0806b268c15a89d2805f23440ec885e804b000416c800d0026054c015849109a206d42de8024805717e4229800905550096006800105b2004c012811b01220292012c01500020b6400681c10086004c16980bf02a601ec01780ad00220a842fd8603004216ac31c863d09220094195817505fa00ac20b850f00f200c41ba80350c42233445488d51102234c46d84b905f617fc09640358eae1d3c37e86d50e2e0eac01a803906ae2174463820b118900e646880fb10bd00d64588357115900c608285990ae900ae01b852101c601cc1c580f10366042c2d440258922070402180110bf6180c28e8513039a071c01b807903160eec03985a900c6086404b802310c222cc45b88d511a60c041488048804718842e587510132048436f82e28043000416c8013092211bc0da4015801a003e00082d900d2165a006c00f00020b640098153054a01ec10082d3002a1a740fe804f00620064053829f08ba1244268808108ea17d401081770086001c3268501006e032c1ef851d0a1e05841958101001a09e411682db004600944c5896f1346017c4d589bf027a1002012c39b16ae2bd40b6810d17a5008e5a789ff19422bb45cd805901c900362d4827f0019008600082a500260b6424884d108ea17d4326815300f607f400c80a7063e05dc03580b10037027c147400f80020b64009859702a21242000c14b002600041568471000202bc010801b19de003c0bd806d003e0a9c14b85f70be617e424881770c9a04fc046803700e6008c27b807504d616a2011c64d0ae603640e381cd0315008600080eb001f0ab4009800f0b2e118404d8068801f004c156811b054e0a5c2fb85f30bf233bc057864b011a1224238846f00d20f6c1b985930036016c00780730ace16a411681eb01720822007c5f70bf20d2c2cc812e8003004c007802100ae000400d808300f90006009800100dd00860008013001e041c0d4802300de006c1e88065092205dc32684d100a6046c0438021018e011c32681a9008604fc01b80950081008e00081a9002607c432584890046009413d84370be617bc154811b08de0f6c1b9802100ca02b42d58047006e00ac06280348003003c00980010a96165c2c9804508da0f6a000c0130002165c2dc804c8003004c0078039008a164c295801b03f6080402d80b50c9616e41b984d1028601d41a583b304f610dc25986450c4e11bc0938001026e23040338071085222ea038c8f3122a240c448891102f2244a033c87310ca21b4434812510d5011632580c90a62185c2c78123091201940a1810301b2035c19380dd080900e6009800f045e16f40ff81f903fa0d442cb85930c9609ec1b98531017a185c09186450192119402d85fb08de059407485670696167c01c8e3902b6034c033403989ea10dc6dd8137011231c460889ef186a29cc5ca8ae1007205c4038400f80260c142388013008a036c19a81f10352010c0758065066e003c16e849102ee193426880ad036a04fc2d58037006a00aa075c01300df16f41a8806e81b70a4c2cb8595016a06f2022c293060a186423784690bf633a41ed852b008902361b78109064d001e00388c28037023400d4095806a059c5a040879b763692041c1fb06c2016a03ec05708e201f203fc5ff01b501be248802306e617cc0c3405b823e04ea029c07f08e901361a88490808f01cc0be85a88083001c43a4035990a31cc1e78a748057246c48c8047122d009e1d3839b17a62e8432b8a88802705ac247802701d602bc16c864b02f60a9c67782ad0222189c24585f90bee127c03480130032164c0158519039a071c1ed818b006a03b40398327050e16a201ac64b025e079c20783268057009c0bd82d9022201a42c982ad093e013400c848b02ee0a9c2fb85f90c4e33bc32580af0412056c13980ed0b8a159c01a85d101b20c441ed806f09660e4409b80fd02d2245c481891b11220de447940278056009c247829505b20a142458053023a05dc07a82bb01060bd2015c163091e009c142802b0a8a080431380868057009c2cb859305b214c430b828500a6021a013c027091e0b64011802505ae17cc2f782a900a600ac245811d02ee146467f83db03520f42015c64b05b208240ad80d9026a09142de8094804f123c325804100560b6419380270a92016a013c64b00560b641938593091614640e683db004d00ae18f80dd048a05fc2cb8131005505fe0ff817e80570c9418c80dd0916189c28c802b0c7e0f6c39e85b9080a164c298812f00e616a20bfc40505a90106020848f02b70b64325832c8083123c16c81310c96122c313804102b60362020c1770c4e0b64122857d03e216f40ff81fd036a075c2c9833b099214c41b880870ace0abc09b804082f70b641a0802282eb103c20c832a808321bc43388650082))) (q (ReplayFast.packedGroup 5 0x61431f85fb049e04fc0328521094a116a003c2d9051603040e58cef01f209446f48684800b0004001848b09b20b6407983db0115000e00080030922072c2b684d50182123c08c809d03120154119801d04a1000e01d8001091e046424881490c9a072c26c815300060184050811504020974054854d0a4202dc05d864509fd000e000848f0232136424881cb03060524326815305a608cc0028051060e0db41a18251031e055c001813903e9000e24781190b2e088416180070812088c12181990005001608c84d90166029c07780770642027c05440018026000416c80050122012a003c08f067a00d2002c00105b20b4c0048005001607ec003400b8016001400082d305b201b4003400b80160024016801700020b64009859703f6053a005c00500120a5c014800105b20b4c009800b001a07ec15281df003e029c17a80cf02c1003600082d30052005c0a982d9029a001a005c00105b200242cb81fb00d10016004800b03f600141a1800105b200ea002c0130016000416982d9001207ec2cb849109a2020402180370a1e040428e82a508ea039c0da80a703be078c0fc80290d3a03840558621000a0f4c1a94005806e077c0ee802d002e032c05683df06ee33f4002802b06660ff400c898b12de268c0b989bf079a04aa005c013000200240168017021e11c400082d9092205dc007800105b2002400b8153005205340218013005a043c010849105a61a7400682dd005e14742878101001600b416e804300521a7407085bd015618840658133005a0b74014869d01620054115859d03ca00ac1a4801912de283c4e38a0702e6278c1e6803c8033009c1cd85e8801b003c0008009002e054c014814d002600b4087802108d20b4c34e8297001a07941cf80370266000416c804305a616f400ac0b10462229c44e885b114a228c0948357169d00360098009052e003c000801702a600a40a68535043a180c016810f03de004c00082d300120b64234802108de089c10c85ab008600a4115859d012e057c01188d5116e236c459807f1101002600082d905a600340048006801b00540068057001200942de8202802b004c00082d3017e1a74006801505b20024021834d02a611c401282ab058603fc0198019006a086c01840358bee17cc0478195014605ba019c153055603fc16182d3017e1a741a682d9035a023c018c0e1005602ac310402b8eae1bf43a887310b5616f404b802b0d9e030c10688dc8057235c46c88c9047a2342004c00d002600041b0836702a60024087854d004b000416c8013092211b40da401582a60b642cb83670a960d84004810e801b000416c801302a6) (q (ReplayFast.packedGroup 2 0x2140a2800b01b1001e16c800d022e02bc003400d818213540e582ad01ee0522004c00100060b6400280c10ada044c08b800d015e0a4c16b80d5001200442c9400d8002045c001800505b20a2c060827309aa072c325800701aa06140d5863f049e0c44005c15d027e006a004c4890c96189c06084d50396) (ReplayFast.packedGroup 1 0x800301be0004001864b05b200140e584d501820a2c139800d022e002400381ff01aa04fc0c28521007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21914 : (runProg 6 (evenMask 217) (s21914,get4 s21914 0) p21914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h20 h28 h63 h64 h76 h84 h90 h94 h96 h100 h107 h108 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21914 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4344,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),Z6863,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1996 7),Z7555,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4919 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z7011,Z1182,Z1182⟩,⟨(R Z2210 u44 44),(R Z7757 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3385⟩,⟨⟨(R u65 Z431 65),(R Z5476 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),Z7165,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2454,Z3661⟩,⟨⟨(R Z699 u94 94),Z6740,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1776,Z7332,Z1776,Z1776⟩,Z2668,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4532,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1047 u53 53),Z6888,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2036,Z7613,Z2036,Z2036⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨Z292,(R (R (R Z5061 u20 20) u84 84) u100 100),Z292,Z292⟩,⟨(R u90 Z1317 90),Z7056,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2318 u61 61),Z7801,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3445⟩,⟨⟨Z496,(R (R Z5669 u100 100) u120 120),Z496,Z496⟩,⟨(R u96 Z1650 96),Z7209,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2504,Z3737⟩,⟨⟨(R u71 Z733 71),Z6759,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1828,Z7381,Z1828,Z1828⟩,(R (R u117 Z2766 117) u125 125),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4624,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1090,Z6921,Z1090,Z1090⟩,⟨(R (R Z2082 u100 100) u120 120),Z7673,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5135 u20 20) u84 84) u100 100) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z7080,Z1373,Z1373⟩,(R u62 Z2364 62),Z3505⟩,⟨⟨Z551,Z6021,Z551,Z551⟩,⟨(R u65 Z1694 65),(R Z7255 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2584,Z3833⟩,⟨⟨(R (R Z783 u8 8) u32 32),Z6799,(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨(R u117 Z1905 117),Z7455,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z2816 126),Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z6980,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u44 44),Z7718,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3333⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,(R Z7134 u28 28),Z1464,Z1464⟩,Z2403,Z3593⟩,⟨⟨Z647,Z6718,Z647,Z647⟩,⟨Z1746,Z7284,Z1746,Z1746⟩,Z2629,Z3873⟩,⟨⟨(R u65 Z845 65),Z6834,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,Z7506,Z1965,Z1965⟩,Z2901,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4362,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,Z6868,Z935,Z935⟩,⟨(R u71 Z2010 71),Z7582,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4958,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u32 32),Z7020,(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R (R Z1207 u8 8) u20 20) u32 32)⟩,⟨(R u108 Z2280 108),Z7770,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3412⟩,⟨⟨Z458,(R Z5526 u100 100),Z458,Z458⟩,⟨(R u96 Z1581 96),(R Z7178 u28 28),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2477 u44 44) u64 64),Z3670⟩,⟨⟨(R Z704 u94 94),Z6745,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1791,(R Z7343 u28 28),Z1791,Z1791⟩,Z2678,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4556 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z6894,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2044,Z7621,Z2044,Z2044⟩,(R u108 Z3107 108)⟩,⟨⟨Z296,(R (R Z5071 u20 20) u84 84),Z296,Z296⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z7062,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2342 u125 125),Z7818,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3469⟩,⟨⟨Z503,(R (R (R Z5677 u100 100) u107 107) u120 120),Z503,Z503⟩,⟨(R u96 (R Z1655 u94 94) 96),Z7221,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,(R u121 Z2535 121),Z3759⟩,⟨⟨(R u71 Z742 71),Z6774,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,Z7405,Z1837,Z1837⟩,(R (R u117 Z2771 117) u125 125),Z4056⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z6926,Z1108,Z1108⟩,⟨(R u57 Z2091 57),(R Z7690 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5142 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,Z7090,Z1388,Z1388⟩,(R u126 Z2377 126),Z3522⟩,⟨⟨Z605,Z6245,Z605,Z605⟩,⟨(R u65 Z1701 65),Z7266,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2599,Z3840⟩,⟨⟨(R u96 Z798 96),(R Z6808 u28 28),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1925,Z7465,Z1925,Z1925⟩,Z2831,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),Z6990,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2166 108),(R Z7736 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3351⟩,⟨⟨(R u1 Z392 1),(R Z5250 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1473 u61 61),Z7147,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u63 Z2409 63),Z3610⟩,⟨⟨Z652,Z6724,Z652,Z652⟩,⟨(R Z1759 u100 100),Z7295,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2651,Z3878⟩,⟨⟨(R u65 Z853 65),(R Z6841 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1971,Z7520,Z1971,Z1971⟩,(R u57 Z2945 57),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4486 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z6873,Z943,Z943⟩,⟨(R u71 Z2021 71),(R Z7594 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z247,(R Z4991 u100 100),Z247,Z247⟩,⟨(R u57 Z1248 57),Z7038,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z7780,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,Z3422⟩,⟨⟨(R Z466 u26 26),(R (R Z5654 u100 100) u107 107),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1605 u127 127),Z7183,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u108 Z2486 108),Z3707⟩,⟨⟨(R u7 Z713 7),Z6749,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7356 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R (R Z2713 u100 100) u120 120),(R Z4008 u76 76)⟩⟩,⟨⟨⟨Z35,Z4570,Z35,Z35⟩,⟨Z1077,Z6901,Z1077,Z1077⟩,⟨(R Z2054 u8 8),(R Z7646 u28 28),(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R Z3119 u122 122)⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5096 u20 20) u84 84),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1353,Z7070,Z1353,Z1353⟩,⟨(R Z2347 u125 125),Z7830,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3473⟩,⟨⟨Z519,(R Z5688 u100 100),Z519,Z519⟩,⟨(R u1 Z1663 1),Z7232,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2544 117) 121),Z3776⟩,⟨⟨(R u71 Z749 71),Z6782,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1844 u44 44),Z7428,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u62 Z2787 62),Z4080⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,Z6940,Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z7699,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,Z7102,Z1392,Z1392⟩,(R u126 Z2386 126),Z3547⟩,⟨⟨Z620,Z6469,Z620,Z620⟩,⟨Z1717,Z7272,Z1717,Z1717⟩,(R Z2608 u122 122),Z3859⟩,⟨⟨(R u1 Z814 1),Z6813,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z7471,Z1951,Z1951⟩,(R u117 Z2863 117),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4844 u76 76) u100 100),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u71 Z1161 71),(R Z6996 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2177 108),(R Z7745 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3357⟩,⟨⟨(R u1 Z405 1),(R Z5419 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7153,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2423,Z3627⟩,⟨⟨Z657,Z6731,Z657,Z657⟩,⟨Z1763,Z7301,Z1763,Z1763⟩,Z2660,Z3883⟩,⟨⟨Z864,(R Z6846 u28 28),Z864,Z864⟩,⟨Z1977,Z7533,Z1977,Z1977⟩,(R u121 Z2956 121),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4518 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z6881,Z1023,Z1023⟩,⟨Z2031,Z7606,Z2031,Z2031⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z270 u8 8),(R Z4997 u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7048,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2308,Z7786,Z2308,Z2308⟩,Z3428⟩,⟨⟨(R u90 Z485 90),(R Z5658 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u96 Z1640 96),Z7196,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u108 Z2493 108),Z3719⟩,⟨⟨(R u7 Z720 7),(R Z6754 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,Z7370,Z1821,Z1821⟩,(R u117 Z2748 117),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4594 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z6912,Z1082,Z1082⟩,⟨(R Z2078 u100 100),Z7660,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1361,Z7075,Z1361,Z1361⟩,(R u62 Z2356 62),Z3498⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5714 u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u1 Z1675 1),(R Z7249 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 (R u117 Z2551 117) 121),Z3826⟩,⟨⟨Z771,Z6787,Z771,Z771⟩,⟨(R Z1894 u53 53),(R Z7446 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 (R u117 Z2803 117) 126),Z4096⟩⟩,⟨⟨⟨Z88,(R (R (R Z4733 u20 20) u76 76) u84 84),Z88,Z88⟩,⟨(R Z1126 u94 94),Z6964,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),Z7709,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3325⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z7123,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u126 Z2393 126),Z3575⟩,⟨⟨Z628,Z6629,Z628,Z628⟩,⟨Z1726,Z7278,Z1726,Z1726⟩,Z2619,Z3863⟩,⟨⟨(R u1 Z827 1),Z6824,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1957,Z7478,Z1957,Z1957⟩,Z2888,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4906 u20 20) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1169 71),Z7002,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,(R Z7751 u28 28),Z2204,Z2204⟩,Z3376⟩,⟨⟨(R u65 Z422 65),(R Z5448 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1510 62),Z7160,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2450 u107 107) u127 127),Z3649⟩,⟨⟨Z677,Z6735,Z677,Z677⟩,⟨Z1768,Z7320,Z1768,Z1768⟩,Z2664,Z3915⟩,⟨⟨(R u90 Z895 90),Z6857,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1987 7),Z7546,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121),Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4348,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),Z6864,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),Z7558,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4925 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),Z7014,(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨(R Z2212 u44 44),(R Z7760 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3386⟩,⟨⟨Z440,(R Z5521 u100 100),Z440,Z440⟩,⟨(R u63 Z1569 63),Z7170,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2463,Z3663⟩,⟨⟨(R Z701 u94 94),Z6741,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1777,(R Z7333 u28 28),Z1777,Z1777⟩,Z2671,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4542 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u53 53),Z6889,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z2038,Z7616,Z2038,Z2038⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z293,(R (R Z5062 u20 20) u84 84),Z293,Z293⟩,⟨(R u90 Z1322 90),(R Z7058 u28 28),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2320 u61 61),Z7809,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3446⟩,⟨⟨Z497,(R (R Z5672 u100 100) u107 107),Z497,Z497⟩,⟨(R u96 Z1651 96),Z7210,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2507,Z3754⟩,⟨⟨(R u71 Z736 71),Z6762,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,Z7383,Z1830,Z1830⟩,(R (R u117 Z2767 117) u125 125),(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4628,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1092,(R Z6922 u28 28),Z1092,Z1092⟩,⟨Z2083,Z7675,Z2083,Z2083⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1377,Z7084,Z1377,Z1377⟩,(R u62 Z2365 62),Z3517⟩,⟨⟨Z557,Z6073,Z557,Z557⟩,⟨(R u65 Z1695 65),Z7258,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2586,Z3835⟩,⟨⟨(R (R Z784 u8 8) u32 32),Z6800,(R (R Z784 u8 8) u32 32),(R (R Z784 u8 8) u32 32)⟩,⟨(R u117 Z1914 117),Z7459,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z2818 126),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4814 u76 76) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z6983,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2161,Z7722,Z2161,Z2161⟩,Z3335⟩,⟨⟨Z386,(R Z5210 u100 100),Z386,Z386⟩,⟨(R Z1469 u61 61),Z7138,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u63 Z2404 63),Z3596⟩,⟨⟨Z649,Z6720,Z649,Z649⟩,⟨Z1755,Z7285,Z1755,Z1755⟩,Z2632,Z3874⟩,⟨⟨(R u65 Z847 65),Z6837,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1966,Z7510,Z1966,Z1966⟩,(R Z2904 u64 64),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4472 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z6869,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2012 71),(R Z7590 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4967 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1210 96),Z7026,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z7773,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,Z3413⟩,⟨⟨(R Z461 u26 26),(R (R Z5529 u100 100) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u96 Z1582 96),Z7180,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R Z2480 u44 44) u64 64),Z3682⟩,⟨⟨Z705,Z6746,Z705,Z705⟩,⟨Z1803,Z7346,Z1803,Z1803⟩,Z2680,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z6895,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2047,Z7636,Z2047,Z2047⟩,(R u108 Z3114 108)⟩,⟨⟨Z297,(R (R (R Z5090 u20 20) u84 84) u100 100),Z297,Z297⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z7065,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2344 u125 125),Z7820,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3470⟩,⟨⟨Z514,(R Z5680 u100 100),Z514,Z514⟩,⟨(R u96 (R Z1656 u94 94) 96),Z7222,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3762⟩,⟨⟨(R u71 Z745 71),Z6777,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1839 u44 44),Z7415,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2772,Z4064⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4662 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,Z6934,Z1112,Z1112⟩,⟨(R u57 Z2095 57),(R Z7691 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5143 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,Z7092,Z1389,Z1389⟩,(R u126 Z2380 126),Z3524⟩,⟨⟨Z609,Z6269,Z609,Z609⟩,⟨Z1706,Z7267,Z1706,Z1706⟩,Z2602,Z3841⟩,⟨⟨(R u96 Z800 96),Z6810,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1928,Z7466,Z1928,Z1928⟩,(R u63 Z2833 63),(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨Z156,(R (R Z4841 u76 76) u100 100),Z156,Z156⟩,⟨(R u7 Z1146 7),(R Z6993 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z7741 u28 28),Z2171,Z2171⟩,Z3352⟩,⟨⟨(R u1 Z398 1),(R Z5251 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z7149,Z1487,Z1487⟩,Z2412,Z3611⟩,⟨⟨Z653,Z6725,Z653,Z653⟩,⟨(R Z1760 u100 100),(R Z7297 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2655,Z3879⟩,⟨⟨(R u65 Z854 65),(R Z6842 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1974,(R Z7524 u28 28),Z1974,Z1974⟩,(R u57 Z2947 57),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4494 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z6875,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),Z7598,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z267,(R Z4994 u100 100),Z267,Z267⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z7043 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7782,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3424⟩,⟨⟨(R u90 Z472 90),(R Z5655 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u96 Z1637 96),(R Z7192 u28 28),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u108 Z2487 108),Z3708⟩,⟨⟨(R u7 Z714 7),Z6750,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7357 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4584,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1078,Z6909,Z1078,Z1078⟩,⟨Z2058,(R Z7647 u28 28),Z2058,Z2058⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z318 71),(R (R Z5100 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,Z7071,Z1355,Z1355⟩,⟨Z2348,Z7846,Z2348,Z2348⟩,Z3489⟩,⟨⟨(R Z540 u76 76),(R (R Z5690 u100 100) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1666 1),Z7241,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2547 121),Z3778⟩,⟨⟨(R u71 Z751 71),(R Z6783 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z7436,Z1871,Z1871⟩,(R u62 Z2789 62),Z4084⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4700 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,Z6950,Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z7705,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3319⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z7112,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R u126 Z2388 126),Z3550⟩,⟨⟨Z621,(R Z6545 u28 28),Z621,Z621⟩,⟨Z1720,Z7273,Z1720,Z1720⟩,(R Z2610 u122 122),Z3860⟩,⟨⟨(R u1 Z817 1),Z6816,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1953,Z7472,Z1953,Z1953⟩,(R u117 Z2864 117),(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z4846 u76 76) u100 100) u120 120),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u71 Z1163 71),(R Z6998 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,(R Z7746 u28 28),Z2180,Z2180⟩,Z3372⟩,⟨⟨(R u65 Z415 65),(R Z5443 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7155,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2431,Z3642⟩,⟨⟨Z663,Z6732,Z663,Z663⟩,⟨(R Z1764 u100 100),Z7308,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2661,(R Z3895 u76 76)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6849,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1981 7),Z7539,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2957 121),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4520 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z6883,Z1028,Z1028⟩,⟨Z2032,Z7607,Z2032,Z2032⟩,(R u121 Z3059 121)⟩,⟨⟨Z287,(R (R Z4999 u100 100) u120 120),Z287,Z287⟩,⟨(R u121 Z1279 121),Z7050,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,Z7797,Z2310,Z2310⟩,Z3430⟩,⟨⟨(R u90 Z486 90),(R (R Z5660 u100 100) u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u96 Z1641 96),Z7197,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u108 Z2497 108),Z3722⟩,⟨⟨(R u7 Z722 7),Z6756,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z7375,Z1822,Z1822⟩,(R u117 Z2749 117),(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4598 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1084,Z6918,Z1084,Z1084⟩,⟨(R (R Z2079 u100 100) u120 120),Z7661,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),Z7076,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2358 62),Z3500⟩,⟨⟨(R Z545 u107 107),Z5957,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1680,(R Z7250 u28 28),Z1680,Z1680⟩,Z2560,Z3827⟩,⟨⟨(R (R Z779 u8 8) u32 32),Z6788,(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨Z1899,(R Z7447 u28 28),Z1899,Z1899⟩,(R u126 (R u117 Z2806 117) 126),Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),Z6965,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2131 u107 107),Z7712,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3326⟩,⟨⟨(R u71 Z366 71),(R (R Z5181 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,(R Z7130 u28 28),Z1447,Z1447⟩,(R u126 Z2394 126),Z3579⟩,⟨⟨Z631,Z6713,Z631,Z631⟩,⟨Z1729,Z7280,Z1729,Z1729⟩,Z2620,Z3864⟩,⟨⟨(R u1 Z830 1),Z6827,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1961,Z7480,Z1961,Z1961⟩,Z2897,(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4907 u20 20) u84 84),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1172 71),Z7003,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2206,(R Z7752 u28 28),Z2206,Z2206⟩,Z3378⟩,⟨⟨(R u65 Z424 65),(R (R Z5451 u100 100) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),Z7161,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2451 u127 127),Z3651⟩,⟨⟨Z680,Z6737,Z680,Z680⟩,⟨Z1770,(R Z7322 u28 28),Z1770,Z1770⟩,Z2665,(R Z3939 u107 107)⟩,⟨⟨(R u90 Z899 90),Z6858,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1990 7),Z7547,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4336 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4352,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,Z6866,Z928,Z928⟩,⟨Z1998,Z7572,Z1998,Z1998⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4954 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1205 u8 8) u20 20),Z7016,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R Z2213 u44 44),(R Z7761 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3388⟩,⟨⟨Z447,(R (R Z5523 u100 100) u107 107),Z447,Z447⟩,⟨(R Z1574 u32 32),Z7173,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2469,Z3665⟩,⟨⟨(R Z702 u94 94),Z6742,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1779,Z7334,Z1779,Z1779⟩,Z2672,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u53 53),Z6890,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2041,Z7618,Z2041,Z2041⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z294,(R (R (R Z5064 u20 20) u84 84) u107 107),Z294,Z294⟩,⟨(R u90 Z1328 90),Z7059,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2334,Z7810,Z2334,Z2334⟩,Z3447⟩,⟨⟨Z499,(R (R Z5673 u100 100) u107 107),Z499,Z499⟩,⟨(R u96 Z1652 96),Z7219,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u57 Z2509 57),Z3756⟩,⟨⟨(R u71 Z739 71),Z6772,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,Z7385,Z1831,Z1831⟩,(R (R u117 Z2769 117) u125 125),(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4640 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z6923,Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z7676,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,Z7088,Z1378,Z1378⟩,(R u62 Z2367 62),Z3519⟩,⟨⟨Z599,Z6149,Z599,Z599⟩,⟨(R u65 Z1698 65),Z7259,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2590,Z3837⟩,⟨⟨(R u96 Z787 96),Z6801,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1919,Z7461,Z1919,Z1919⟩,Z2825,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4838 u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),Z6985,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2163 108),(R Z7734 u28 28),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3339⟩,⟨⟨Z387,(R Z5223 u100 100),Z387,Z387⟩,⟨(R Z1470 u61 61),Z7139,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2406,Z3608⟩,⟨⟨Z650,Z6722,Z650,Z650⟩,⟨Z1756,Z7290,Z1756,Z1756⟩,Z2633,Z3875⟩,⟨⟨(R u65 Z849 65),(R Z6839 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,Z7513,Z1968,Z1968⟩,(R u57 Z2939 57),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4478 u100 100) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z6871,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2013 71),(R Z7591 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4968,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1222 96),Z7029,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7776,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3415⟩,⟨⟨Z462,(R Z5530 u100 100),Z462,Z462⟩,⟨(R u96 Z1584 96),Z7181,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u108 Z2481 108),Z3689⟩,⟨⟨(R u7 Z707 7),Z6747,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7347,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2683,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z6896,Z1070,Z1070⟩,⟨(R Z2052 u8 8),Z7637,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u108 Z3116 108)⟩,⟨⟨Z298,(R (R Z5091 u20 20) u84 84),Z298,Z298⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z7068,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2345 u125 125),Z7824,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3471⟩,⟨⟨Z515,(R Z5682 u100 100),Z515,Z515⟩,⟨(R u96 (R Z1658 u94 94) 96),Z7224,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,(R u121 Z2541 121),Z3763⟩,⟨⟨(R u71 Z746 71),Z6779,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1842 u44 44),Z7417,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u62 Z2783 62),(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z6937,Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R Z7692 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5146 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z7100,Z1390,Z1390⟩,(R u126 Z2382 126),Z3545⟩,⟨⟨Z611,Z6377,Z611,Z611⟩,⟨Z1712,Z7269,Z1712,Z1712⟩,Z2605,Z3854⟩,⟨⟨(R u96 Z804 96),Z6811,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1931,Z7468,Z1931,Z1931⟩,(R u63 Z2834 63),(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4842 u76 76) u100 100),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u7 Z1148 7),(R Z6994 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2173 108),(R Z7742 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3353⟩,⟨⟨(R u1 Z401 1),(R Z5252 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1490,Z7150,Z1490,Z1490⟩,(R u63 Z2413 63),Z3613⟩,⟨⟨Z654,Z6726,Z654,Z654⟩,⟨(R Z1761 u100 100),Z7298,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2656,Z3880⟩,⟨⟨(R u65 Z856 65),(R Z6843 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,(R Z7525 u28 28),Z1975,Z1975⟩,(R (R u57 Z2948 57) u61 61),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4504 u100 100) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z6876,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z7599,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z268 u8 8),(R Z4995 u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z7046,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2295,Z7784,Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u90 Z476 90),(R Z5656 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u96 Z1638 96),Z7194,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2489,Z3713⟩,⟨⟨(R u7 Z716 7),Z6751,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),(R Z7359 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4590 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z6910,Z1079,Z1079⟩,⟨Z2071,(R Z7649 u28 28),Z2071,Z2071⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z7072 u28 28),Z1358,Z1358⟩,(R u62 Z2351 62),Z3491⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5695 u100 100) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1672 1),Z7242,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2548 121),Z3782⟩,⟨⟨Z754,Z6785,Z754,Z754⟩,⟨Z1876,Z7438,Z1876,Z1876⟩,(R u62 Z2790 62),(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4704,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),Z6953,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z7706,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R (R Z5170 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1424 90),Z7121,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u126 Z2390 126),Z3572⟩,⟨⟨Z623,Z6577,Z623,Z623⟩,⟨Z1723,Z7275,Z1723,Z1723⟩,(R Z2611 u122 122),Z3861⟩,⟨⟨(R u1 Z823 1),Z6822,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1955,Z7474,Z1955,Z1955⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4847 u76 76) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R Z6999 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),(R Z7748 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3373⟩,⟨⟨(R u65 Z418 65),(R Z5446 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7156,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2448 u107 107) u127 127),Z3644⟩,⟨⟨Z665,Z6733,Z665,Z665⟩,⟨Z1765,Z7309,Z1765,Z1765⟩,Z2662,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z6850,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1984 7),Z7540,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,Z6884,Z1044,Z1044⟩,⟨Z2033,Z7609,Z2033,Z2033⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z288,(R (R Z5058 u20 20) u84 84),Z288,Z288⟩,⟨(R u121 Z1280 121),Z7051,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2313,Z7798,Z2313,Z2313⟩,Z3441⟩,⟨⟨(R Z488 u76 76),(R Z5666 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1642 96),Z7200,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u108 Z2498 108),Z3733⟩,⟨⟨(R u7 Z723 7),Z6757,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,Z7377,Z1824,Z1824⟩,(R u117 Z2755 117),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4610 u107 107) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1086,Z6919,Z1086,Z1086⟩,⟨(R Z2080 u120 120),Z7667,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z7077,Z1370,Z1370⟩,(R u62 Z2360 62),Z3501⟩,⟨⟨Z547,Z6001,Z547,Z547⟩,⟨(R u65 Z1689 65),(R Z7251 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2581,Z3829⟩,⟨⟨(R Z780 u8 8),Z6790,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1902,(R Z7448 u28 28),Z1902,Z1902⟩,(R u126 (R u117 Z2807 117) 126),Z4102⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),Z6975,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,Z7713,Z2136,Z2136⟩,Z3327⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1455,(R Z7131 u28 28),Z1455,Z1455⟩,Z2401,Z3589⟩,⟨⟨Z635,Z6714,Z635,Z635⟩,⟨Z1743,Z7281,Z1743,Z1743⟩,Z2623,Z3866⟩,⟨⟨(R u65 Z840 65),Z6832,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1962,Z7494,Z1962,Z1962⟩,(R Z2899 u64 64),(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4909 u20 20) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1174 71),Z7009,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z7754 u28 28),Z2207,Z2207⟩,Z3382⟩,⟨⟨(R u65 Z427 65),(R Z5452 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z7162,Z1553,Z1553⟩,(R (R Z2452 u107 107) u127 127),Z3656⟩,⟨⟨Z689,(R Z6738 u28 28),Z689,Z689⟩,⟨Z1771,Z7325,Z1771,Z1771⟩,Z2666,Z3947⟩,⟨⟨(R u90 Z907 90),Z6860,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1992 7),Z7549,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62),Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4358 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,Z6867,Z932,Z932⟩,⟨(R u71 Z2007 71),Z7581,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4955,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1206 u8 8) u32 32),Z7017,(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨(R Z2214 u44 44),(R Z7762 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3390⟩,⟨⟨Z453,(R Z5525 u100 100),Z453,Z453⟩,⟨(R u96 Z1580 96),Z7176,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R Z2475 u44 44) u64 64),Z3666⟩,⟨⟨(R Z703 u94 94),Z6743,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1788,Z7337,Z1788,Z1788⟩,Z2677,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4554 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z6892,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2042,Z7620,Z2042,Z2042⟩,(R u108 Z3105 108)⟩,⟨⟨Z295,(R (R Z5067 u20 20) u84 84),Z295,Z295⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z7061,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2336,Z7815,Z2336,Z2336⟩,Z3458⟩,⟨⟨Z500,(R (R Z5674 u100 100) u107 107),Z500,Z500⟩,⟨(R u96 (R Z1654 u94 94) 96),Z7220,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,(R u57 Z2521 57),Z3757⟩,⟨⟨(R u71 Z740 71),Z6773,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1834,Z7387,Z1834,Z1834⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z6925,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z7677,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z329 71),(R (R Z5140 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,Z7089,Z1379,Z1379⟩,(R u62 Z2368 62),Z3521⟩,⟨⟨Z602,Z6201,Z602,Z602⟩,⟨(R u65 Z1700 65),Z7265,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2598,Z3839⟩,⟨⟨(R u96 Z794 96),Z6804,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1924,Z7463,Z1924,Z1924⟩,(R u63 Z2830 63),(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4839 u76 76) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),Z6986,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2164 108),(R Z7735 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3341⟩,⟨⟨(R u1 Z389 1),(R (R Z5249 u100 100) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u61 61),Z7145,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u63 Z2407 63),Z3609⟩,⟨⟨Z651,Z6723,Z651,Z651⟩,⟨Z1758,Z7294,Z1758,Z1758⟩,Z2645,Z3876⟩,⟨⟨(R u65 Z851 65),(R Z6840 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1969,Z7516,Z1969,Z1969⟩,(R u57 Z2940 57),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4484 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),Z6872,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2016 71),(R Z7592 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4971,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7037,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z7777,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,Z3417⟩,⟨⟨(R Z464 u26 26),Z5534,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u96 Z1585 96),Z7182,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u108 Z2485 108),Z3696⟩,⟨⟨(R u7 Z710 7),Z6748,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u100 100),(R Z7355 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2694,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4568,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,Z6898,Z1076,Z1076⟩,⟨(R Z2053 u8 8),Z7641,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u7 Z315 7),(R (R Z5094 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z7069,Z1341,Z1341⟩,⟨(R Z2346 u125 125),Z7825,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3472⟩,⟨⟨Z518,(R (R Z5684 u100 100) u120 120),Z518,Z518⟩,⟨Z1659,Z7231,Z1659,Z1659⟩,(R u121 Z2542 121),Z3775⟩,⟨⟨(R u71 Z748 71),Z6780,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1843 u44 44),Z7421,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u62 Z2786 62),(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4686,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z6939,Z1115,Z1115⟩,⟨(R u57 Z2099 57),Z7698,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3317⟩,⟨⟨(R u71 Z333 71),(R (R Z5149 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1391,Z7101,Z1391,Z1391⟩,(R u126 Z2384 126),Z3546⟩,⟨⟨Z615,Z6425,Z615,Z615⟩,⟨Z1713,Z7270,Z1713,Z1713⟩,(R Z2607 u122 122),Z3858⟩,⟨⟨(R Z806 u76 76),Z6812,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1937,Z7469,Z1937,Z1937⟩,(R u63 Z2842 63),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4843 u76 76) u100 100),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u71 Z1158 71),(R Z6995 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2175 108),(R Z7743 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3355⟩,⟨⟨(R u1 Z402 1),(R (R Z5255 u100 100) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7152,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u63 Z2415 63),Z3620⟩,⟨⟨Z655,Z6729,Z655,Z655⟩,⟨(R Z1762 u100 100),Z7300,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2659,Z3881⟩,⟨⟨Z859,(R Z6845 u28 28),Z859,Z859⟩,⟨Z1976,(R Z7526 u28 28),Z1976,Z1976⟩,(R u121 Z2955 121),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4516,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,Z6877,Z969,Z969⟩,⟨Z2030,Z7605,Z2030,Z2030⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z269 u8 8),(R Z4996 u100 100),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z7047,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2299,Z7785,Z2299,Z2299⟩,Z3427⟩,⟨⟨(R u90 Z483 90),(R Z5657 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u96 Z1639 96),Z7195,(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R u108 Z2491 108),Z3716⟩,⟨⟨(R u7 Z719 7),Z6753,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z7364,Z1819,Z1819⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4592 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1080,Z6911,Z1080,Z1080⟩,⟨(R (R Z2077 u100 100) u120 120),Z7654,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z5113 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1360,Z7073,Z1360,Z1360⟩,(R u62 Z2354 62),Z3495⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5699 u100 100) u120 120),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1674 1),Z7243,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 (R u117 Z2550 117) 121),Z3823⟩,⟨⟨Z758,Z6786,Z758,Z758⟩,⟨Z1893,(R Z7445 u28 28),Z1893,Z1893⟩,(R u62 Z2792 62),Z4092⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4724 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),Z6957,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z7707,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3323⟩,⟨⟨(R u71 Z364 71),(R (R Z5178 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1427 96),Z7122,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u126 Z2391 126),Z3574⟩,⟨⟨Z625,Z6617,Z625,Z625⟩,⟨Z1724,Z7276,Z1724,Z1724⟩,Z2613,Z3862⟩,⟨⟨(R u1 Z825 1),Z6823,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1956,Z7476,Z1956,Z1956⟩,Z2885,(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4904 u20 20) u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1167 71),Z7001,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,(R Z7749 u28 28),Z2200,Z2200⟩,Z3375⟩,⟨⟨(R u65 Z421 65),(R Z5447 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1509 62),Z7158,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2449 u107 107),Z3645⟩,⟨⟨Z676,Z6734,Z676,Z676⟩,⟨Z1766,Z7314,Z1766,Z1766⟩,Z2663,Z3914⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6856,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u7 Z1986 7),Z7541,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4528,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1046 u53 53),Z6886,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2035,Z7612,Z2035,Z2035⟩,Z3071⟩,⟨⟨Z289,(R (R Z5059 u20 20) u84 84),Z289,Z289⟩,⟨(R u90 Z1316 90),Z7055,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2316 u61 61),Z7800,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3443⟩,⟨⟨Z493,(R Z5667 u100 100),Z493,Z493⟩,⟨(R u96 Z1649 96),Z7208,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u108 Z2499 108),Z3735⟩,⟨⟨(R u7 Z725 7),Z6758,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z7378,Z1825,Z1825⟩,(R u117 Z2761 117),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4614 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z6920,Z1088,Z1088⟩,⟨(R (R Z2081 u100 100) u120 120),Z7668,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z7079,Z1372,Z1372⟩,(R u62 Z2362 62),Z3503⟩,⟨⟨Z548,Z6005,Z548,Z548⟩,⟨(R u65 Z1692 65),(R Z7252 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2582,Z3830⟩,⟨⟨(R (R Z782 u8 8) u32 32),Z6791,(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨(R u117 Z1903 117),(R Z7451 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z2815 126),(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z6976,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u44 44),Z7716,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3328⟩,⟨⟨(R u71 Z369 71),(R (R Z5185 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1461,(R Z7132 u28 28),Z1461,Z1461⟩,Z2402,Z3591⟩,⟨⟨Z646,Z6716,Z646,Z646⟩,⟨Z1744,Z7282,Z1744,Z1744⟩,Z2626,Z3868⟩,⟨⟨(R u65 Z843 65),Z6833,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z7495,Z1963,Z1963⟩,(R Z2900 u64 64),(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z4916 u20 20) u84 84),Z194,Z194⟩,⟨(R u71 Z1175 71),Z7010,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R Z7756 u28 28),Z2209,Z2209⟩,Z3384⟩,⟨⟨(R u65 Z430 65),Z5456,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1565,Z7164,Z1565,Z1565⟩,(R (R Z2453 u107 107) u127 127),Z3658⟩,⟨⟨Z696,Z6739,Z696,Z696⟩,⟨Z1773,Z7326,Z1773,Z1773⟩,Z2667,(R Z3974 u76 76)⟩,⟨⟨(R u90 Z908 90),Z6861,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1995 7),Z7552,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2970 57) 62),Z4342⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21914 ok21914)
