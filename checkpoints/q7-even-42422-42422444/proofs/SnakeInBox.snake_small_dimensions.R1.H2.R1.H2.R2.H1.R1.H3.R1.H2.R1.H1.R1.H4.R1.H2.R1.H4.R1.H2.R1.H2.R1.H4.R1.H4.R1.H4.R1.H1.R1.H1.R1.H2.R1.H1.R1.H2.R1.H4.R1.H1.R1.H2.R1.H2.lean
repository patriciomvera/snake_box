import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s37430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (node (lf 1876141) (lf 123159664394326) (lf 1876141) (lf 1876141)) (node (lf 927853687049044106) (lf 1008923977966157910) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1892553) (lf 891813891221798932) (lf 1892553) (lf 1892553))) (node (node (lf 1138699) (lf 12885426187) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1026906483659063324) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785941) (lf 9150639029324633423974) (lf 121510330785941) (lf 121510330785941)) (node (lf 13651122103079349665842) (lf 765699902952259616) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879587985) (lf 1053947873035026443) (lf 11879587985) (lf 11879587985)) (node (lf 1392794) (lf 900814489514475564) (lf 1392794) (lf 1392794)) (node (lf 9150593986187843240136) (lf 7231871349203642138632) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3318163) (lf 1071957878195994672) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 14362001448) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747322053) (lf 954875284074168384) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025179297) (lf 7010429357724455305228) (lf 123710025179297) (lf 123710025179297)) (lf 3522861))) (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 136354743648356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097415308) (lf 1117018065604640868) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407411962027) (lf 7305631311597431685142) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479126669) (lf 15435874315) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 100061598367784) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 7969624018563054534664) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 891800692518862880) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243008891726479364) (lf 13690945547) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819292319) (lf 9150539918246993887276) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 7231916385199915925512) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 972885284000301124) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (node (lf 47834058006599) (lf 8412679173491640680512) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789635) (lf 7305631306099873546252) (lf 15369789635) (lf 15369789635)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 8486276978811053899804) (lf 15772016811) (lf 15772016811)) (node (lf 16040714439) (lf 9150593983432754987092) (lf 16040714439) (lf 16040714439)) (node (lf 1941733) (lf 7305793441184017317910) (lf 1941733) (lf 1941733))) (node (node (lf 81605370723245044590002182) (lf 963856087935844363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1008922871206674472) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 8781316786604770230280) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130745) (lf 909828290939273254) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256777044238822162438) (lf 1035945571099918422) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 141300197695649) (lf 9150620983040286703660) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690001951) (lf 7305766411889671651336) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 8191327250706466537534) (lf 3293463) (lf 3293463))) (node (node (lf 53328528793629) (lf 117660629778496) (lf 53328528793629) (lf 53328528793629)) (node (lf 8486466157489772093574) (lf 112163608543304) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789637) (lf 7969885229540465754124) (lf 15369789637) (lf 15369789637)) (lf 3195211))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 15906250925) (lf 954875281658249244) (lf 15906250925) (lf 15906250925)) (node (lf 14295916739) (lf 1026943867054456922) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994831) (lf 7305793443383040573466) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187857) (lf 1053936877918584843) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 918834391084875820) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 7969687068957837836296) (lf 53332287332425) (lf 53332287332425)) (node (lf 7449862207) (lf 8191327237512327004198) (lf 7449862207) (lf 7449862207))) (node (node (lf 10671579283) (lf 109961632350236) (lf 10671579283) (lf 10671579283)) (node (lf 15235326147) (lf 8486457137089800208438) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 7969903241739952013320) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 972886377069412422) (lf 3162407) (lf 3162407))) (node (node (lf 8265006124671624773776) (lf 14228750420) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 110514274869385) (lf 1035937872303833160) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 7969714097152671875092) (lf 16040911015) (lf 16040911015)) (lf 3490135)))) (node (node (node (node (lf 548869) (lf 3506533) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 136353804124246) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 1117010369023246422) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16711983305) (lf 7969876226739257507860) (lf 16711983305) (lf 16711983305))) (node (node (lf 614411) (lf 1671179) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 8412724189696705167388) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 107759991914564) (lf 119311307415701) (lf 119311307415701)) (node (lf 16510632146) (lf 855785095008075808) (lf 16510632146) (lf 16510632146))) (node (node (lf 1812111379) (lf 954873081225707592) (lf 1812111379) (lf 1812111379)) (node (lf 4094009373) (lf 963882481986748460) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454570696) (lf 7969741112153366380552) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3514795) (lf 882802289357127728) (lf 3514795) (lf 3514795))) (node (node (lf 720662262378037388) (lf 15435874344) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853765) (lf 1026932878112227392) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942040) (lf 666609716033650700) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309873))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 162730472685576) (lf 774704900767809564) (lf 162730472685576) (lf 162730472685576)) (node (lf 6376005711) (lf 963886874530332756) (lf 6376005711) (lf 6376005711)) (node (lf 1071986469458690218) (lf 7305658333195195957270) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112711552835717) (lf 16643981319) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 112163608395816) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110882003) (lf 5903624711100845686792) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130775) (lf 1071944679627030560) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 125358016593931) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047702576) (lf 8486466138791496826924) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 7969786148149640167432) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 999907981276201030) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 109963377180726) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1026926274868363328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 7822239228152575868956) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 9150639019429028773972) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676909) (lf 7969885235038023893014) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 1026906483658555403) (lf 1433745) (lf 1433745)) (node (lf 65424633159703) (lf 1117010363385823272) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 6272568599774962565128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956054201) (lf 1071957877524906022) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118209782145171) (lf 128649974726663) (lf 118209782145171) (lf 118209782145171)) (node (lf 1153027620231119008) (lf 918844287360761910) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6376087583) (lf 7305793433487435923464) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 8191246189211708604484) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 126456722931776) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964805) (lf 1053954476413370440) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 972854491232206860) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 1368199) (lf 117656804573195) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1035940074951065628) (lf 1433647) (lf 1433647)) (node (lf 963886882651390098) (lf 1035953265466703962) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2105583) (lf 891797393983979546) (lf 2105583) (lf 2105583))) (node (node (lf 5435957261) (lf 963870384875814966) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675685179542) (lf 8412535047308448284716) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12691792317210438565960) (lf 6493974564656153624584) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 210014103650366) (lf 7969786166841337839658) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143888236557) (lf 10469720092) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1116992771199811638) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 999873890375827464) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 8781623065464292442182) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 15302492260) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 9150593976835685220424) (lf 14564270277) (lf 14564270277)) (node (lf 131407143526599) (lf 7453232284685629177876) (lf 131407143526599) (lf 131407143526599)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 15704342618) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 128656551526490) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030211084363) (lf 8781541973183208931348) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1663115) (lf 737291) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 8486529180390187106332) (lf 16040583343) (lf 16040583343)) (node (lf 972894631594852500) (lf 5903588682303826657288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 101165807829024) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1008916274136809479) (lf 10134659219) (lf 10134659219)) (node (lf 4228309039) (lf 1035940076024807468) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625001034) (lf 828755799051681800) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227913) (lf 7969903263730184568880) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489035404) (lf 105564659515436) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172896167502018) (lf 954868680159297600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214430691488) (lf 675616915288408076) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3162431))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1008892084880736284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1008922871206723668) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 828759098526138390) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 85764591550475) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 1008916274136809512) (lf 12953460909) (lf 12953460909)) (node (lf 135804653084887) (lf 828743704423596040) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 7305676356389798494246) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 136353133035527) (lf 14295474325) (lf 14295474325)) (node (lf 1441187618913386528) (lf 1026915279752085548) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832803997) (lf 882806691161735176) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 999917876880851032) (lf 3178773) (lf 3178773))) (node (node (lf 10671579287) (lf 12214550582) (lf 10671579287) (lf 10671579287)) (node (lf 118211393167559) (lf 8412724209487914467392) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 792710505600253964) (lf 1876069) (lf 1876069)) (lf 3211591))) (node (node (node (lf 1155205) (lf 3506557) (lf 1155205) (lf 1155205)) (node (lf 11068532865974057410602) (lf 864776896402423836) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12396644407632502259728) (lf 1053959967663145046) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 61030076833839) (lf 999881586957221910) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 117656804573224) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 128649974726696) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 7305586267904576503816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 893021) (lf 7969876236634862157862) (lf 893021) (lf 893021))) (node (node (lf 963870386419851398) (lf 1053965465221333003) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4765294659) (lf 9150485880549023481910) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 8191237149027105013768) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391773) (lf 972885277557784644) (lf 3391773) (lf 3391773))) (node (node (lf 123705863954589) (lf 116561655005256) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964745) (lf 8265096218100487585864) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219142) (lf 675621313334919188) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3293521))) (node (node (node (lf 9740205138888510980100) (lf 1105960) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 954848888949997596) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1117019159478976602) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105521) (lf 6272640670563140157472) (lf 2105521) (lf 2105521))) (node (node (lf 3288604689) (lf 900825487650652224) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 864785692495446060) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043093) (lf 7453205256490795139080) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105569) (lf 7969885246033140170794) (lf 2105569) (lf 2105569))) (node (node (lf 51129505521677) (lf 128653330300956) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042054213) (lf 9150611981338590085174) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 8781650052977196253192) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 1071975465952673872) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 117661971955796) (lf 1400995) (lf 1400995)) (node (lf 972888033719779464) (lf 963886882180743252) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805726941351) (lf 7305676346494193844244) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 128657893703776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 1053965471798083680) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13355929156955920744490) (lf 1071938082557263892) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 9887652990688889487364) (lf 15033524320) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622121) (lf 112161729118248) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775721031) (lf 7231754255613330292744) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 7969849211738563002400) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1117002667811340360) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 8265096202707324796972) (lf 12953575599) (lf 12953575599)) (node (lf 12765570287405265141786) (lf 7969759126551875895304) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 891817192172601406) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 117659287601196) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 8634031095177303195712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 7305604284502109274124) (lf 7181492323) (lf 7181492323)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 7895981168451274506268) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 1117009263874228308) (lf 13893198023) (lf 13893198023)) (node (lf 1941739) (lf 891813891356016662) (lf 1941739) (lf 1941739))) (node (node (lf 385035) (lf 112160655245323) (lf 385035) (lf 385035)) (node (lf 3691405347) (lf 125358016593960) (lf 3691405347) (lf 3691405347)) (node (lf 135804250415255) (lf 7453151213295266594824) (lf 135804250415255) (lf 135804250415255)) (node (lf 206716307161204) (lf 8781442903887011250214) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 30238650327059) (lf 116554273030155) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115691323553) (lf 8412724198492798189612) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 972878683709308936) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 882809985938522174) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 136351656640566) (lf 14966579351) (lf 14966579351)) (node (lf 127008023109831) (lf 9150620994035402981440) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603345246266892356) (lf 882782498147827724) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3342663))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 11879686315) (lf 8633941003393546321948) (lf 11879686315) (lf 11879686315)) (node (lf 6107603027) (lf 9150593984532266614870) (lf 6107603027) (lf 6107603027)) (node (lf 16040943847) (lf 7969714100451206758426) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433759) (lf 125351036780555) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1053965465221333032) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 8781325793804024987656) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105581) (lf 8191246172719034187814) (lf 2105581) (lf 2105581))) (node (node (lf 85232590831888008332066826) (lf 10469310492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 1117004869988712502) (lf 6644359235) (lf 6644359235)) (node (lf 123160269340830) (lf 7969885227341442498568) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211553) (lf 8781623064364780814404) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454609) (lf 125357748158536) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852041) (lf 8265105225299742343240) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007367) (lf 828750302298767380) (lf 15504007367) (lf 15504007367)) (lf 3424597))) (node (node (node (lf 900799099506311300) (lf 11543085067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 8265105201110486532124) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 9150612004428334268512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 747685504442744864) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 963875879145439243) (lf 10805715085) (lf 10805715085)) (node (lf 12819194011) (lf 8633941012189639344172) (lf 12819194011) (lf 12819194011)) (node (lf 123709622493385) (lf 8781370829800298774536) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 891813893100847152) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682651) (lf 12885426216) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111478853827) (lf 7822320312737077985344) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944727638820388896) (lf 6124985642184786214924) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326251)) (node (node (lf 15235113123) (lf 126458065109076) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1035944476218802260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892581) (lf 7305703368091958116372) (lf 1892581) (lf 1892581)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 1876101) (lf 125358687682646) (lf 1876101) (lf 1876101)) (node (lf 8634004080183119200394) (lf 1026938376475672662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16711999689) (lf 101165002522644) (lf 16711999689) (lf 16711999689))) (node (node (lf 106507) (lf 13422878792) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 1035913683048022044) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 666607519493423112) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 828759099197227040) (lf 2023651) (lf 2023651))) (node (node (lf 792721505079361672) (lf 112163608395783) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12752076954) (lf 8265042159511796252716) (lf 12752076954) (lf 12752076954)) (node (lf 1008925627905638600) (lf 7305658325498614562824) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326211) (lf 7305766433879904206896) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 737320) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840344261) (lf 963882483328925760) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490593) (lf 7231790286609372577804) (lf 141302345490593) (lf 141302345490593)) (lf 3178801))) (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 128658296356966) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 1053968770332967014) (lf 1695823) (lf 1695823)) (node (lf 131407411765419) (lf 720658409120333846) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552868493) (lf 15704342535) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 1008906378532012072) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426780905495) (lf 8781280757807751200776) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798647) (lf 8781541979780278698016) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 123158993305607) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144030826654) (lf 963864884297777196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 7305703361494888349704) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 909835988728627270) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 128654404042796) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 8634040102376557953088) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 720652911562194956) (lf 15369789603) (lf 15369789603)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 15771984035) (lf 8633850931400998748188) (lf 15771984035) (lf 15771984035)) (node (lf 16040845519) (lf 8486529211176512684116) (lf 16040845519) (lf 16040845519)) (node (lf 1941709) (lf 882787995705966614) (lf 1941709) (lf 1941709))) (node (node (lf 1187979) (lf 85767946993675) (lf 1187979) (lf 1187979)) (node (lf 34638307680279) (lf 1026937269984591912) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976533143) (lf 5682272789415183171592) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775325369) (lf 101166210482214) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256777044239291965446) (lf 1053959967663112203) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 141300197630113) (lf 9150638997438796218412) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510338127) (lf 855758701360300040) (lf 6510338127) (lf 6510338127)) (node (lf 3326231) (lf 7453376426261984362564) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293663) (lf 12885639232) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486466157489704943750) (lf 1008918480139583560) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 8781541968785162420236) (lf 15906676933) (lf 15906676933)) (lf 3244363))) (node (node (node (lf 581639) (lf 1105931) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 963882480913006620) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1035951066443415642) (lf 14295916691) (lf 14295916691)) (node (lf 1076488969238724782) (lf 882790194729222170) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 1116987274916986924) (lf 1140957193) (lf 1140957193)) (node (lf 855785096552431766) (lf 7822239236948668891180) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526963769429) (lf 8191047997842755108872) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014640652382) (lf 8781623047872106397734) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 711654513434574986) (lf 13691486236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 8412679167994082541622) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051161) (lf 8191264170624869285896) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211559) (lf 999907975236288582) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079184) (lf 14362968150) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564270279) (lf 1053952271081750600) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 828753600833699860) (lf 16577781959) (lf 16577781959)) (lf 3178841)))) (node (node (node (node (lf 548871) (lf 3539301) (lf 548871) (lf 548871)) (node (lf 56628003282983) (lf 15033172058) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849541) (lf 123158993305690) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040009) (lf 7453376399873705295892) (lf 2040009) (lf 2040009))) (node (node (lf 1155211) (lf 14228185172) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 8486511165991677591580) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 5460866824533992112136) (lf 121510330671253) (lf 121510330671253)) (node (lf 991349) (lf 882806692772347936) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 963880277192015879) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 112161729495084) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 8191102041038283653128) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3383707) (lf 7969876242132420296752) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084564) (lf 15704342568) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377247941) (lf 1035940077366984768) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764448) (lf 7969660049559096819724) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326257))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 162730942472200) (lf 112160655343644) (lf 162730942472200) (lf 162730942472200)) (node (lf 7449747535) (lf 8265105231896812109908) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469458493610) (lf 747680006884605974) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112711552966797) (lf 16644104312) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 954873077803057192) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 6124985639985762959368) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 8191327234213792120864) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 125358016913508) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047702560) (lf 8634040091381441675308) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305037) (lf 8191147077034557440008) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 999910180299456586) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 13691699254) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 1035933474257322048) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 7453232280287582666764) (lf 15772442819) (lf 15772442819)) (lf 3195205))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 33538393350157) (lf 819740900128636956) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396644407632502259728) (lf 1008923970718351446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906480301) (lf 8781541974282720559126) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 1053928081825431563) (lf 1695889) (lf 1695889)) (node (lf 11437260579116744491030) (lf 123151745499176) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061571222) (lf 6493929528659879837704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16711884985) (lf 7969849215037097885734) (lf 16711884985) (lf 16711884985))) (node (node (lf 118209782210711) (lf 128649974726667) (lf 118209782210711) (lf 118209782210711)) (node (lf 1153027620231053472) (lf 7822320307239519846454) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6376054863) (lf 7453367386077380771848) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 8781541999571487998020) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808796176) (lf 128655746220096) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 40136939708425) (lf 1117004871196672072) (lf 40136939708425) (lf 40136939708425)) (node (lf 56631493189671) (lf 8191327223218675843084) (lf 56631493189671) (lf 56631493189671)) (lf 3211601))) (node (node (node (lf 1630343) (lf 123154362793995) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 1053954473460580380) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1053967664244621402) (lf 1744981) (lf 1744981)) (node (lf 1958065) (lf 8781541976481743814682) (lf 1958065) (lf 1958065))) (node (node (lf 2214731785) (lf 100061598367755) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 9150404810258172526636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987498056) (lf 828750301493461000) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105593) (lf 999900283755282474) (lf 2105593) (lf 2105593))) (node (node (lf 33537319477275) (lf 123155772080156) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235375299) (lf 8412724203990356328502) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 1071931485487497224) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 8781650087062056714310) (lf 3326247) (lf 3326247))) (node (node (lf 3422871587) (lf 15436709990) (lf 3422871587) (lf 3422871587)) (node (lf 119310502109321) (lf 9150611991234194735176) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143526567) (lf 747678907372978196) (lf 131407143526567) (lf 131407143526567)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 16643981402) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 136353133035610) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076604459) (lf 909808493958610964) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 1138778) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 8634103132980131954716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990909030104334484) (lf 6124949611188743929864) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 991351) (lf 972878685319921696) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 1008916276754251848) (lf 10403094675) (lf 10403094675)) (node (lf 4228309023) (lf 1053954474534322220) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625000986) (lf 7231889363602151653384) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260681) (lf 972874282441506864) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 8265096213702441074752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 7969669056758351577100) (lf 1859683) (lf 1859683)) (lf 3244351))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 10994736874783114616842) (lf 1035913683047612444) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989319) (lf 1026937269984641108) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 7305703369191469744150) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980775231620) (lf 774704900767711243) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 1117002666804314152) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 7010429355525432049672) (lf 122610110881943) (lf 122610110881943)) (node (lf 1117028512710705334) (lf 7453250308979743342630) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295408773) (lf 136353133158520) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 1035922479141044268) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 891813890416492552) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 1071975470918910040) (lf 3195157) (lf 3195157))) (node (node (lf 12819095707) (lf 123157516910646) (lf 12819095707) (lf 12819095707)) (node (lf 127008023060679) (lf 8486511185782886891584) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418382426180) (lf 7969786150348663422988) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 8265006121918684200988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513262256791027728) (lf 1117010363385856086) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7449927759) (lf 828750302701420570) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302663) (lf 6040125451) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 136347495645224) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 675614716265152520) (lf 1777753) (lf 1777753)) (node (lf 892989) (lf 7453376409769309945894) (lf 892989) (lf 892989))) (node (node (lf 7896026205551422750854) (lf 1117015861950873696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 954875283403079734) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 8781532959386884407304) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490077) (lf 999906875724660804) (lf 3490077) (lf 3490077))) (node (node (lf 123708011454623) (lf 117661166649416) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933703852101) (lf 8412670170690432434248) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012121219110) (lf 828747003763834900) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 327691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 8265096193911231774748) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 1117021358502264922) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753462198448) (lf 828753601639006240) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 5436088337) (lf 112163071459335) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 8265006130714777223212) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509769) (lf 720650712538939400) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105537) (lf 8781623050071129653290) (lf 2105537) (lf 2105537))) (node (node (lf 85837127663781805736280076) (lf 136349911810076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953868501719538221060) (lf 9150620988537844842550) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 12986944728738600517712) (lf 5534689831825006821388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195179)) (node (node (lf 1859747) (lf 14227816532) (lf 1859747) (lf 1859747)) (node (lf 1663051) (lf 116561923489876) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 7969759133148945661972) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3506539) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 136354475212896) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062962225558880396) (lf 1117015866581385312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13355938164155175485482) (lf 8191327227616722354196) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9887652997286160605194) (lf 15301927012) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 35737416605737) (lf 94564040146984) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 7305541231908302716936) (lf 52232775720983) (lf 52232775720983)) (node (lf 974951) (lf 7305793446681575456800) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 116561923858516) (lf 14161240211) (lf 14161240211)) (node (lf 12953575583) (lf 8412670155297269645356) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 8191120055436793167880) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 972881985465417790) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 11543461932) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 9150539929242110165056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913024067) (lf 7969687071156861091852) (lf 6913024067) (lf 6913024067)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 774704903854850076) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 15906726117) (lf 101165136740374) (lf 15906726117) (lf 15906726117))) (node (node (lf 385055) (lf 954848891969896476) (lf 385055) (lf 385055)) (node (lf 3691405331) (lf 128656551526440) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631495) (lf 666607517010395144) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264583256) (lf 855785095410728998) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47832447049751) (lf 1026937269984591883) (lf 47832447049751) (lf 47832447049751)) (node (lf 141300197744801) (lf 8486511174787770613804) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510338139) (lf 999900281473581064) (lf 6510338139) (lf 6510338139)) (node (lf 3211543) (lf 7969876249829001691198) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (node (lf 7896134315035445444742) (lf 9150639008433912496192) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676963) (lf 7969876222341210996748) (lf 15906676963) (lf 15906676963)) (lf 3457353))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 11611234445) (lf 9150449837458353291292) (lf 11611234445) (lf 11611234445)) (node (lf 5704933395) (lf 8634103164865969160278) (lf 5704933395) (lf 5704933395)) (node (lf 16040943823) (lf 828753601236353050) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695903) (lf 900814492534374444) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 1117015860944044072) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 5903651732698609958920) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105565) (lf 8781541983078813581350) (lf 2105565) (lf 2105565))) (node (node (lf 10404368998033136959498) (lf 94568469331996) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13356277955) (lf 954863182601158710) (lf 13356277955) (lf 13356277955)) (node (lf 123160269275294) (lf 8191246156226359771144) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244321) (lf 909835981749305414) (lf 3244321) (lf 3244321))) (node (node (lf 864779649745649808) (lf 126457259802696) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12101460473106039078920) (lf 9150548940839411433544) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15504007335) (lf 7231844334202947633172) (lf 15504007335) (lf 15504007335)) (lf 3490133))) (node (node (node (lf 900799099506311300) (lf 12214919222) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 8412679153700431380508) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237843) (lf 9150621011627589025888) (lf 121510599237843) (lf 121510599237843)) (node (lf 974899) (lf 8191102054232423186464) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 105559156588555) (lf 11879456909) (lf 11879456909)) (node (lf 1556650) (lf 9150449846254446313516) (lf 1556650) (lf 1556650)) (node (lf 136904298930389) (lf 6272640657369000624136) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 909828291610361904) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 13422362664) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 900825484630753344) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212121) (lf 6272559594774731063308) (lf 123710025212121) (lf 123710025212121)) (lf 3391789)) (node (node (lf 1417379) (lf 128657088397396) (lf 1417379) (lf 1417379)) (node (lf 129206509478091) (lf 1053958874728317012) (lf 129206509478091) (lf 129206509478091)) (node (lf 16711999717) (lf 7453277320681902964756) (lf 16711999717) (lf 16711999717)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 125355869618308) (lf 126458199326806) (lf 125355869618308) (lf 125355869618308)) (node (lf 1053955576194228362) (lf 1035945575730430038) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2040037) (lf 7305793440084505690132) (lf 2040037) (lf 2040037))) (node (node (lf 221195) (lf 13422911560) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 1053928081825939484) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 101166210785318) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023635) (lf 7305703374689027883040) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 112163608911944) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 9150485875051465343020) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454570708) (lf 7453232278088559411208) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3350935) (lf 7969849220534656024624) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 15033172008) (lf 121506840682637) (lf 121506840682637)) (node (lf 112713432342661) (lf 112163071672384) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961569) (lf 7305577262904345001996) (lf 123709890961569) (lf 123709890961569)) (lf 3211569))) (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 136354877866086) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 1117019165116268646) (lf 5436465227) (lf 5436465227)) (node (lf 129207851638955) (lf 828753600967917590) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95118293049477) (lf 15704580202) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 112163071459368) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 5534689829625983565832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 909815091028377632) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243039678052057092) (lf 123158993305611) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1581121) (lf 8265105209906579554348) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 7453277314084833198088) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 108863999836230) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 136350985551916) (lf 6375596055) (lf 6375596055)) (node (lf 56630687883331) (lf 9150548936441364922432) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772475619) (lf 7969714092754625363980) (lf 15772475619) (lf 15772475619)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 9150359765465805717532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978770998051014) (lf 9150611997831264501844) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941677) (lf 7969876227838769135638) (lf 1941677) (lf 1941677))) (node (node (lf 1187975) (lf 1008892087498440732) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 1117009263874179112) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068439) (lf 5903633718300100444168) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018073) (lf 972878685722574886) (lf 17249018073) (lf 17249018073))) (node (node (lf 84023517546408279781031942) (lf 1117010364392734806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 869299194036617376) (lf 918839889314185270) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510338079) (lf 7969849198544423469064) (lf 6510338079) (lf 6510338079)) (node (lf 3162395) (lf 891820483728162884) (lf 3162395) (lf 3162395))) (node (node (lf 35736342732817) (lf 123158187999296) (lf 35736342732817) (lf 35736342732817)) (node (lf 1646665) (lf 1026932878649098312) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 909804095912099852) (lf 1941733) (lf 1941733)) (lf 3293515))) (node (node (node (lf 1122439) (lf 9060024331) (lf 1122439) (lf 1122439)) (node (lf 15906218125) (lf 1008918477186793500) (lf 15906218125) (lf 15906218125)) (node (lf 14430134467) (lf 1053965465221333082) (lf 14430134467) (lf 14430134467)) (node (lf 1958125) (lf 7969876230037792391194) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 864791188308672523) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974287311014) (lf 819749696221659180) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526426865737) (lf 6125039683181291503624) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640652350) (lf 828759099868315690) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1286173) (lf 116558702215196) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1008906378532306998) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051105) (lf 8781559980984648679432) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227943) (lf 1071965570347958342) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453062800) (lf 1671258) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119310502125705) (lf 1117002666804461640) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 7231871355800711905300) (lf 16577781927) (lf 16577781927)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 15301640282) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871749) (lf 125358016594010) (lf 130305886871749) (lf 130305886871749)) (node (lf 136354878750920) (lf 891794095449096212) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1269899) (lf 14362402902) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 8634085118581622439964) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217476) (lf 5534653800828964536328) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958565) (lf 891813892027105312) (lf 958565) (lf 958565))) (node (node (lf 3422740499) (lf 963880280480464968) (lf 3422740499) (lf 3422740499)) (node (lf 4362592311) (lf 1008918478260535340) (lf 4362592311) (lf 4362592311)) (node (lf 52233044189259) (lf 8781397851398063046664) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178761) (lf 891809488611885104) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084556) (lf 16643981352) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 1053954475876499520) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564941984) (lf 8191020978444014092300) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359031))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 954848888546983964) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8412679184486756958292) (lf 5302214727) (lf 5302214727)) (node (lf 1062978719843958954) (lf 8191102048734865047574) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 6346382602072256233604) (lf 16643981323) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 963880277192015912) (lf 12953460911) (lf 12953460911)) (node (lf 119311441748119) (lf 6272559592575707807752) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 8781623044573571514400) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 128656551526411) (lf 10537312389) (lf 10537312389)) (node (lf 11806208975238779502624) (lf 9150548925446248644652) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101304989) (lf 8781442887394336833544) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 118759604551760) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 116560447045686) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 1053947873035239488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 7969741114352389636108) (lf 15772442787) (lf 15772442787)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 9150404801462079504412) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513254010252492816) (lf 1026938369496268886) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1957999) (lf 909809593470238742) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 1116978478555529244) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 125351037190184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076770979996205891734) (lf 828744803935240200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315055288) (lf 7305793449980110340134) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 819742003734659206) (lf 1026943867054456843) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027619828400288) (lf 7896107283534492270646) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6376054815) (lf 882780299124572168) (lf 6376054815) (lf 6376054815)) (node (lf 3326235) (lf 909834882237677636) (lf 3326235) (lf 3326235))) (node (node (lf 10625756950164884652048) (lf 136352327729216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933703852103) (lf 7896161336625625464904) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 8781623033578455236620) (lf 61029808136231) (lf 61029808136231)) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 10470088732) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 1117004868243882012) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 1117018059967332442) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248936113) (lf 972862187813601306) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220062870) (lf 918839888643096620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 7231844327605877866504) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249018081) (lf 7305793452179133595690) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 8486511180285328752694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555800609) (lf 8191327221019652587528) (lf 53332555800609) (lf 53332555800609)) (node (lf 3424553) (lf 999910174259544138) (lf 3424553) (lf 3424553))) (node (node (lf 6644097059) (lf 15705145450) (lf 6644097059) (lf 6644097059)) (node (lf 13490495625) (lf 9150620998433449492552) (lf 13490495625) (lf 13490495625)) (node (lf 127008828350631) (lf 8781397857995132813332) (lf 127008828350631) (lf 127008828350631)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 125359358771296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 1026943874033811552) (lf 130305886822541) (lf 130305886822541)) (node (lf 13355938164705535475786) (lf 972858889278717972) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 80999653353768227677749252) (lf 15033491552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 8634112140179386712092) (lf 1450033) (lf 1450033)) (node (lf 990910679573102740) (lf 6272523563778688778248) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147495) (lf 999900283084193824) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1008916274136809483) (lf 14161191059) (lf 14161191059)) (node (lf 11732417495893667069982) (lf 1117004869317623852) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12765570287955624935450) (lf 7305676339897124077576) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293449) (lf 8191327243009885143088) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 13691617324) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 8412670166292385923136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 828747003226963980) (lf 6913040483) (lf 6913040483)) (lf 3277119))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 10994736874783047434250) (lf 1116978477548240924) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 1035944469373599828) (lf 7449731143) (lf 7449731143)) (node (lf 7315742765) (lf 792716003158392854) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 819740897712504843) (lf 253969) (lf 253969)) (node (lf 12953460881) (lf 13690945576) (lf 12953460881) (lf 12953460881)) (node (lf 135804250415303) (lf 7231790284410349322248) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 7969759143044550311974) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 136353133191288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389089) (lf 1053936877918961708) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008927826794610844) (lf 909828288926007304) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227925) (lf 1071978769453793374) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 125356540198966) (lf 14966579355) (lf 14966579355)) (node (lf 118211393151171) (lf 8634085138372831739968) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603345246266892386) (lf 972878683977744396) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3260743))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 11068532865973856059404) (lf 8412580074508629049372) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 8412724221582542372950) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 7231844337501482516506) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433735) (lf 123154362794024) (lf 1433735) (lf 1433735)) (node (lf 135802505339063) (lf 1026943867054456872) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 7969669054559328321544) (lf 53332287348821) (lf 53332287348821)) (node (lf 761917) (lf 891803991053746214) (lf 761917) (lf 761917))) (node (node (lf 1269787) (lf 1053967664244621323) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1008918478931623990) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340878) (lf 7453376393276635529224) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522845) (lf 1071964470836330564) (lf 3522845) (lf 3522845))) (node (node (lf 123705863938193) (lf 13422510152) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120437257) (lf 9150539933640156676168) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400238163494748198) (lf 7231817312605183361044) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375445))) (node (node (node (lf 9740205152083120300038) (lf 1138728) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243499) (lf 9150539909450900865052) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 8486529217773582450784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958547) (lf 7305658338692754096160) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 112163071459339) (lf 5436219409) (lf 5436219409)) (node (lf 16711688377) (lf 8412580083304722071596) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930391) (lf 7969714090555602108424) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248821441) (lf 855785096081817648) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 11543085096) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953940559313576148996) (lf 9150639002936354357302) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12986944728738600517664) (lf 5682263784414951669772) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244331)) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 1008922878454530132) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805189808295) (lf 8781415872393642328084) (lf 135805189808295) (lf 135805189808295)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 126459138850916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097464460) (lf 1035953272311824484) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307900334283) (lf 7305604289999667413014) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 86321394720901) (lf 15301959780) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055115281) (lf 1116987273641295912) (lf 26941055115281) (lf 26941055115281)) (node (lf 48934106488855) (lf 7453115184498247565320) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 882793493264105504) (lf 974935) (lf 974935))) (node (node (lf 945840594210685075) (lf 116561923440651) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106115691372703) (lf 8486457131592242069548) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321755) (lf 8781415865796572561416) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 891820490707484740) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 123156845821996) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 963875879414054976) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 8264916049926136627228) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 8486511196778003169364) (lf 16040714443) (lf 16040714443)) (node (lf 15906726093) (lf 972878684648833046) (lf 15906726093) (lf 15906726093))) (node (node (lf 647199) (lf 954848888546885643) (lf 647199) (lf 647199)) (node (lf 1515669) (lf 136353133035560) (lf 1515669) (lf 1515669)) (node (lf 122609976631447) (lf 7969660047360073564168) (lf 122609976631447) (lf 122609976631447)) (node (lf 206716307144792) (lf 882806693175001126) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10256632915856606773254) (lf 1053958868151468043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288670369) (lf 8634085127377715462188) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690001999) (lf 1071957875511640072) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 891817185193279550) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 13691781184) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 954875284611039304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789637) (lf 7453376395475658784780) (lf 15369789637) (lf 15369789637)) (lf 3490121))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 15906218155) (lf 918844285615931420) (lf 15906218155) (lf 15906218155)) (node (lf 6107619411) (lf 9150611998930776129622) (lf 6107619411) (lf 6107619411)) (node (lf 16040943791) (lf 7305658335394219212826) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695919) (lf 112161729896492) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 1117018059967332392) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 828747002958528520) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941725) (lf 7969903258232626429990) (lf 1941725) (lf 1941725))) (node (node (lf 10671595675) (lf 100066027552796) (lf 10671595675) (lf 10671595675)) (node (lf 13624713411) (lf 8265096208204882935862) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 8781541966586139164680) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277089) (lf 8191264204709729747014) (lf 3277089) (lf 3277089))) (node (node (lf 1008894837821505680) (lf 128656283091016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502125765) (lf 1008916274136957000) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 7305631310497920057364) (lf 16577847527) (lf 16577847527)) (lf 3359063))) (node (node (node (lf 109960357789828) (lf 12214255627) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449600047) (lf 8486466129995403804700) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 9150639026026098540640) (lf 119311307530389) (lf 119311307530389)) (node (lf 811091) (lf 8781397864592202580000) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 1008911878707740736) (lf 10805715081) (lf 10805715081)) (node (lf 1556634) (lf 918844286689673260) (lf 1556634) (lf 1556634)) (node (lf 136903762026697) (lf 6494001586253917896712) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 101166881570864) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 1671208) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840311491) (lf 8265042170506912530496) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212065) (lf 6493920523659648335884) (lf 123710025212065) (lf 123710025212065)) (lf 3440941)) (node (node (lf 1876131) (lf 136353669906516) (lf 1876131) (lf 1876131)) (node (lf 129206375243971) (lf 1117009269511618644) (lf 129206375243971) (lf 129206375243971)) (node (lf 15504023753) (lf 792714903646765076) (lf 15504023753) (lf 15504023753)) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 128657222615126) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 1053959974239944790) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1876169) (lf 882786896194338836) (lf 1876169) (lf 1876169))) (node (node (lf 352267) (lf 1671303) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1116978477548650524) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 1071953476190060592) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859795) (lf 792721500716531744) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 112163608395787) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 954875282731991084) (lf 4362575901) (lf 4362575901)) (node (lf 1117012018962530504) (lf 747672310303211528) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3449251) (lf 7305793455477668479024) (lf 3449251) (lf 3449251))) (node (node (lf 121506572181645) (lf 15301640232) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 1008918479602712640) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345441441) (lf 7453151215494289850380) (lf 141302345441441) (lf 141302345441441)) (lf 3244337))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 162730942472230) (lf 136355146301546) (lf 162730942472230) (lf 162730942472230)) (node (lf 5436465223) (lf 1117021364139524202) (lf 5436465223) (lf 5436465223)) (node (lf 1071986469458690250) (lf 7231871356900223533078) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 112710479093893) (lf 15704342539) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681310224) (lf 105559156588584) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151126) (lf 5682263782215928414216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 972865486348484640) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 125358016880740) (lf 10537312403) (lf 10537312403)) (node (lf 35738356162593) (lf 8412679162496524402732) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820701) (lf 792708306576998408) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 972886383511928902) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 105565330604086) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1008911876090445888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 6272640659568023879692) (lf 15504007363) (lf 15504007363)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 918834390011133980) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 9150621005030519259220) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 891795194960723990) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1035945568885194792) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 6124994647185017716744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018041) (lf 999900283486847014) (lf 17249018041) (lf 17249018041))) (node (node (lf 118208171532435) (lf 125351037190155) (lf 118208171532435) (lf 118208171532435)) (node (lf 1153027620231119024) (lf 864791190053584950) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6376087639) (lf 8191210127429340741640) (lf 6376087639) (lf 6376087639)) (node (lf 3195163) (lf 7969885260326791331908) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 1035940077903855688) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876165) (lf 8781559983183671934988) (lf 1876165) (lf 1876165)) (lf 3342667))) (node (node (node (lf 1237127) (lf 100064618266635) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 1026932875696308252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 1117015860944044122) (lf 14430134419) (lf 14430134419)) (node (lf 16040960177) (lf 7453376403172240179226) (lf 16040960177) (lf 16040960177))) (node (node (lf 3288473613) (lf 900819990092513334) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287310998) (lf 8264961094718503436332) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 66526963769417) (lf 6272613635771236352008) (lf 66526963769417) (lf 66526963769417)) (node (lf 210014640521278) (lf 7305703380186586021930) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143888236565) (lf 117658213859356) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1026920777310224438) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 972852292208951304) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 8191327255104513048646) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 15034056800) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 8634085142770878251080) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 7305658332095684329492) (lf 15503777959) (lf 15503777959)) (lf 3342681)))) (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 56628003266595) (lf 15435874394) (lf 56628003266595) (lf 56628003266595)) (node (lf 112713566560397) (lf 126457528238170) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 7969885233938512265236) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 1106010) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573217428) (lf 5682227753418909384712) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958549) (lf 909828290536620064) (lf 958549) (lf 958549))) (node (node (lf 5570224147) (lf 109960223211592) (lf 5570224147) (lf 5570224147)) (node (lf 4362592303) (lf 1026932876770050092) (lf 4362592303) (lf 4362592303)) (node (lf 52232909840411) (lf 6494019600652427411464) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7969885249331675054128) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 100067101294636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1117004870659801152) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564909216) (lf 8781316788803793485836) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424567))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 10994466657705893576714) (lf 85767947091996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 9150548947436481200212) (lf 6375989323) (lf 6375989323)) (node (lf 1071985919098699946) (lf 7969759134248457289750) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7526974222789667537028) (lf 16644137080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 109957203165224) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881991) (lf 6493920521460625080328) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 828755801064947750) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 128656551796842) (lf 117108525670533) (lf 117108525670533)) (node (lf 1441187619047604256) (lf 1008900880974168108) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832804045) (lf 855785093397463048) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 122058139484240) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 117659958689846) (lf 14966595743) (lf 14966595743)) (node (lf 118210990497987) (lf 1116998268757950528) (lf 118210990497987) (lf 118210990497987)) (node (lf 8634112179769926238370) (lf 8781397853597086302220) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 11068316686594672508940) (lf 918839887569354780) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1513262256791076880) (lf 1035945568885227606) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7449960551) (lf 972859988790345750) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433739) (lf 109960223064104) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503480342) (lf 126450683035688) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061472918) (lf 7231799291609604079624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958525) (lf 882796791798988838) (lf 958525) (lf 958525))) (node (node (lf 963857191810515078) (lf 1035951068658057312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 8265042165009354391606) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 7969876220142187741192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375389) (lf 7969903274725300846660) (lf 3375389) (lf 3375389))) (node (node (lf 10625756967207516225552) (lf 13691846728) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453641) (lf 954873078205808712) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854647335) (lf 7305586274501646270484) (lf 65427854647335) (lf 65427854647335)) (lf 3260753))) (node (node (node (lf 9740061023700435124228) (lf 10469212171) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 7896161312436369653788) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076869) (lf 1053968763756265562) (lf 51133264076869) (lf 51133264076869)) (node (lf 1941681) (lf 8191327230915257237530) (lf 1941681) (lf 1941681))) (node (node (lf 5435957257) (lf 1035927978913873974) (lf 5435957257) (lf 5435957257)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 7305631303900850290696) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249018049) (lf 891806190077001770) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 126454307012636) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 8781623031379431981064) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457321) (lf 999917870841004112) (lf 3457321) (lf 3457321))) (node (node (lf 1368227) (lf 16644669560) (lf 1368227) (lf 1368227)) (node (lf 14564270217) (lf 9150639012831959007304) (lf 14564270217) (lf 14564270217)) (node (lf 135805726941383) (lf 6494019607249497178132) (lf 135805726941383) (lf 135805726941383)) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 126458870415456) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062970472097464516) (lf 1035951073288568928) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13355938164705535475754) (lf 999880487445594132) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 9887580933094851559428) (lf 15033171979) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189365801) (lf 9150620974244193681436) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 828739306377019400) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7305766425083811184672) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 10403111059) (lf 10403111059)) (node (lf 12953575607) (lf 954857685043019820) (lf 12953575607) (lf 12953575607)) (node (lf 12765561280206010400794) (lf 7453250292487068925960) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326217) (lf 8781623053369664536624) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 8486457142587358347328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 7231817308207136849932) (lf 7181475939) (lf 7181475939)) (lf 3309887))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 918828892452913180) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 1053958868151517268) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 7969786155846221561878) (lf 7315693613) (lf 7315693613))) (node (node (lf 647185) (lf 864776894657298443) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 123158993305640) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441649815) (lf 7305577260705321746440) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264583256) (lf 828759099599880230) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 963886877550231636) (lf 1237015) (lf 1237015)) (node (lf 141300197744825) (lf 1116987273641672748) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 101164197216264) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 7305793463174249873470) (lf 3277077) (lf 3277077))) (node (node (lf 12819095703) (lf 128655075131446) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 9150593972437638709312) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603345245797105732) (lf 7305793435686459179020) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865974057410572) (lf 8486367050803601473564) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5839167571) (lf 8486511197877514797142) (lf 5839167571) (lf 5839167571)) (node (lf 13503516619794991923246) (lf 7305631313796454940698) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 123151745089547) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 1035951066443415592) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 8191029983444245594120) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711431637323710524) (lf 7969885243834116915238) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10404098780955983101962) (lf 1117018060974129252) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5570617411) (lf 1053954475205410870) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926440472734) (lf 891787498379329544) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178785) (lf 8191327254005001420868) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454621) (lf 123158724870216) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166948361) (lf 963880277460566088) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911075) (lf 7969687075554907602964) (lf 16040911075) (lf 16040911075)) (lf 3391829))) (node (node (node (lf 79174032212100) (lf 11543830572) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 963856088204754972) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 8634103170363527299168) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 7453232291282698944544) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 954868679756480523) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 8486367059599694495788) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043081) (lf 8191075019440519381000) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162371) (lf 882806693846089776) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 12214255656) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342723) (lf 918844288031850560) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944728738332016672) (lf 5903624713299868942348) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3309867)) (node (node (lf 15235080355) (lf 125358553464916) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 1026937276964044884) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870067985174806694) (lf 7231916391796985692180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 128658162139236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 1053967670821339236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411962059) (lf 828750302432985110) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293082253) (lf 15436144742) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416572945) (lf 112162400288808) (lf 35737416572945) (lf 35737416572945)) (node (lf 47834326425623) (lf 630578719991365640) (lf 47834326425623) (lf 47834326425623)) (node (lf 974903) (lf 7969876233336327274528) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 117661435084811) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 8634031084182186917932) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 828759097586614280) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 107764488208452) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 125355869110316) (lf 4228112411) (lf 4228112411)) (node (lf 47833655337027) (lf 8265105220901695832128) (lf 47833655337027) (lf 47833655337027)) (node (lf 15772459235) (lf 7231844329804901122060) (lf 15772459235) (lf 15772459235)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 8412490002516081475612) (lf 15772000427) (lf 15772000427)) (node (lf 14966972615) (lf 8634085149367948017748) (lf 14966972615) (lf 14966972615)) (node (lf 15906726061) (lf 7969849206241004863510) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 963856091224653852) (lf 647215) (lf 647215)) (node (lf 1507476) (lf 116554273030184) (lf 1507476) (lf 1507476)) (node (lf 118211661586583) (lf 8191020976244990836744) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130777) (lf 891813892429758502) (lf 16712130777) (lf 16712130777))) (node (node (lf 10256777031044682629126) (lf 1026938369496236043) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 141300197695665) (lf 9150593961442522431532) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338135) (lf 7231979435594699227144) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 972881979022901310) (lf 3277079) (lf 3277079))) (node (node (lf 35736342749213) (lf 116561118134336) (lf 35736342749213) (lf 35736342749213)) (node (lf 8486466154191170060422) (lf 963882483865796680) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876195) (lf 891789697402585100) (lf 1876195) (lf 1876195)) (lf 3162443))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 11879686285) (lf 8265042150715703230492) (lf 11879686285) (lf 11879686285)) (node (lf 14430150867) (lf 9150621006130030886998) (lf 14430150867) (lf 14430150867)) (node (lf 16040911055) (lf 7305703371390492999706) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 1008900880973791243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322647) (lf 1117021358502264872) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 7305604282303086018568) (lf 66526426882121) (lf 66526426882121)) (node (lf 17181802716) (lf 972868784883367974) (lf 17181802716) (lf 17181802716))) (node (node (lf 10537361555) (lf 105563585773596) (lf 10537361555) (lf 10537361555)) (node (lf 14161584323) (lf 8412670160794827784246) (lf 14161584323) (lf 14161584323)) (node (lf 122609909481630) (lf 909801896888844296) (lf 122609909481630) (lf 122609909481630)) (node (lf 3326241) (lf 8781560015069509140550) (lf 3326241) (lf 3326241))) (node (node (lf 1008911880453079196) (lf 136352864600136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512069) (lf 1026930672914874440) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 720657309608706068) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 109960827576452) (lf 12886007872) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 1008892084881145884) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785989) (lf 9150621013826612281444) (lf 121510330785989) (lf 121510330785989)) (node (lf 679987) (lf 7305676353091263610912) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 1026926274868150283) (lf 11879456905) (lf 11879456905)) (node (lf 12752076954) (lf 7822320301741961707564) (lf 12752076954) (lf 12752076954)) (node (lf 136904298930377) (lf 828753600028393480) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 972878686393663536) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 14227767336) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182403) (lf 9150485886046581620800) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345490649) (lf 828743704692031500) (lf 141302345490649) (lf 141302345490649)) (lf 3457325)) (node (node (lf 1417349) (lf 14362034262) (lf 1417349) (lf 1417349)) (node (lf 129206509461699) (lf 117661435117654) (lf 129206509461699) (lf 129206509461699)) (node (lf 2040039) (lf 8781442893991406600212) (lf 2040039) (lf 2040039)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p37430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x304835813e8f6703043928729108620cc38687b321f301c400483a68813024420450f780d20a0406f50f587aa112a878c19f010a43c2879c8590dc51da61638768a1e3042c877c2c7211943968728408a1db00ec04c50e9884a01741aa90e8a1d70174874c3cf0751438e87180c0a1cf210c3e4844ca1cb00a406f50e38e521c44039472f8e5e030237ec8330df94386244850aa1bf017409f50dd8582087286dc725018140fe81f8214a1b304c4249482d909620b434050d78ac211423c3c7110f0d435681b8074a1a703ac112826d0ed141d619382a6a0a315ac228476980ba41d43f987690426004c0039050a0eb017438a874120e941a683482168f2b208c3ca50d1848e0ada867d06d0e91433608882bea1971fcc3bb50c98332430e2b590c2a18f1f2422850c580ce06e4259814e8f5b20cc3d647b98f321ee23b0c76101811c9e39380c0a18710a47cdc0c108a23e6c39250c1a1520cc20e5d0910395417e0f7905ea17f0174071809500e242f6388871ca177147422e85390a2540c60349030845f021c11750b9a13e089c3b7883ca13f1a2c84f50b7860a0a6c19850b580ba03ac0cb81cb027a42ce836875aa1630194024902ca15f1f4c3cc8722a15b1ddc3f98720a15703ec12f82b6a10f022c07d825f210d42a641c879e8e031c043e950a785020872852c6b921471b5c41b884b10911dbe414876ea143031c06990708e131c243ed5031850240c284fc6930d71427642c87eb90961faa41cc83b10711cb639680c0a137047c15f46bb8d161a4c35d84590a3e20dc23a87d790961f5a84cc1d70695425e34e853f0dcd40d607c90348e671ccc422870ea12b110c2ad504180ce06dc820477190861dc27efc04b1fbd424e0f485cd04311d964198764a1231d6c388c8330e21422e03082252115423e07b8076a11b017c060906b028901e60248078a11700f4037471b908a1c6a844d03905453e4637388558dae3e4442a50478b6a1a048238800a10f01440565085908a1dca834d0690ec941ee0eb834ca0c7018483d47618e4a210c38c47058f721c0606087050e5d1be63b087690df21c0438687b720c5420e39480c0a0c7418c039508181820ea4394907f90661eca83ec7690fe61eda83dc1e9042941e60c081daa0ef042c833507580de001409e507382ea0afa838c04900ed41be83580c0a0cf419c060506d90661cf2835c73d20d320cc39450678e563f2c09e506581da030439682a50f131c043c4506380120ea281ac08b030240d239cc8430e7141860379037818240dc386505f851a01a4168821c8e97208c3a5504da09a1d8282ec19d0279416e14682e8a0b3210c3b04747908a1d1a3d7c8430f5d415e3ab81cca0ab031c15b50538222053239fc73f10461d9a828c13d00de413e39c904d90861c32825c1cb0eb304843ac9049908a1cca823c85710553eee0488fbaa08b1c043b4504390b220564258814a0830b4c0a6503f8ed20304380872ca07b0fac03e503b83d2084a81cc0c10f0640de4218724a06b013c056503380d20a34818c1ef043901f6032807ca05f01a414681ef043d3dfe34986e51efe1ada816c0fd00ed40ae21f855e9f031a4c7c050298702409e297848ca04b13c4366502383ee1a22384c709107d02860508420a0431a5435b470b906a1c2c42a901f8d261b9a383c8390e0e1e7c194501d8ce60a54194501b8d420e8c25250198d560bc436650178daa0caa80acfbf006d1e6e3cd90138e162154806501183e20144102500f88be13c4804500d8d3e1b9a805c45f0a624026098848e8f1b215c3c650078c861b7a417c82f0d011f6641d87d8a00b015410250038faa1fa642b87e8a0031fa442b88349fff040415b4ffd83ae16427fdc4a50faa1f7642b87dc9ff30d2c7fbc2b5055a037a7fac6650dbd3fce01880330b5d3fc614382449fdf15cc41c883b0ff50b3634f830d05993fb634784d708ae11ca7f5c01f00660e4a7f4c1f106013f9e17e83011fcb023c0f8828904893f8e26184bb02393f8603280ff00ed3f6e36d85291fb53f7e03283ef00f93f7636d852b1fb7077c0ee81ad068d133e1b184ce9fb3024421c836308113f5e06380cb0ab53f5621f81b90986155a3c8c8430f213f4e06580db03b93f4603583bd0d5a0eea03cc06501fa01e27e7c009000a000421383cd093a0e9c09f8fcd8f6a3f2e411873e9f9301ac21c8fc7877a3f162ec85e30d113f0e06880d7006d3f0636b8805107621327dfc1f30d113ef6035843907753eee21d84089f731aa42aa4fb78d96142a7dac44301bd3ece295841c9f631a0c34384ca9f5f06bc2ab4fad835607727d5c0fd1f53019403b4fa781fa01941f580789f4b044409a4fa38a5610820f2c0c501a607820efc1e5018e077a7d0c64b0dbd3e7e03280ff00f53e7603283ed00f53e6e42187c8899f024421c84008993133c34284c88ab306bc0ed81dd0dea15f436f45558ab2036c2aa4f9988ca119c7ca4f978dae0ca4424884b0f393e5610181fd006d3e4e29986de9f23215c4234f8f8d161ae42da8f8d906e200e42588029f17094436b877f1052213a7c4c64b1f0f14ac36f4f858a3a144a7c1c68b0d2617dc3268f818d721b947bfc8351efb215c42a4f7b8236058a7bcc68b0d321aea7bbc46108c600da7bac51d0a7211742884f73841a089a35bc68b0d6d) (ReplayFast.packedGroup 6 0x10a43ff51bb80ce06dc06f51b980760f548dbc071236b42f404b51b387b201c48d8c717235f1f4c22851ad816214cc32191a8a35706e40a651a98ce21b7a8d3c63d0c59461631c9184a34b410400f8fa8a0af1ce482b51a38a3a20aa88ac0672229468606c81daa33f14bc36f519d833e055a8cdc2c10645466618d80de9f6b06ec7da519789de117c81451958ae2112a8c9c351074d464632d80dea31f125c0a7518d8cae1e643b5518ba1e20e5a8c4c2df0d113ed61488fb4a30f10fc26183c0a30b167c3165183a092048a8c0c6390c5945fe84881cca2fb10fc1dd517b8376157a8bcc3ed00f945de297848ea2eb092488e51738d960bda8b8c571039945be1ef83ba84cb099436f516d86b60e4a8b5c035072945863ff872f0e1a1ee48b051698b7e08128b3c3d900e945967df8204a2c71b2c283516180e600241d3515f827e1ce4398515d8942051289ec7ff20ad35962118429084e10ac6b18d551aca06ec035913c8eb31d640e6515b827e433c0ac5159896605428abc2491f5632728aac0ed211601bc01d8d86854303b41358087049200ec1505153864a0c8a8a8c4970b920f0a8a7c71100e54536220914b86b60ef286dc0ed07b2436a8a4c04b1f5144a63ff9128a28f0d441d44dc581ce03d46e251458f4a1b5a8a1c35b07be0e5a8a0c63d0dbd44fe7e085b2a27b0a4406f513b8b8e0e5a89cc35b072d447604a90ad0461441e36b87a5065543d629581e0a1e30d841af8688a1db01441328415016143ae0d087fea1bf01bc827905ca1b710ac22650d385220c8a85fc0491f51424e42687fd0ae541f6828814ea0eb01bc838c7150f120a9a834c04f0302441a828c6b105c940fe83e83a88e5301a4394476181061d82816c061207d3f7603090689f8f01ac7e34705885a1c1237cc0630df13f261b18fc89fb703bc87a485788524142429c26f20e9214613c90f0909f018c849484b810642fa424c5331fb921162988fda9087065c88e483b80d640b2419c19721bd20be0cb90d29053109c8754827810643b2039c05d00e501be02e806e80e30174038407580ba01d22dbc68d0b6d055e042815684270184109409981060262118c08704610566042815882b702140ad43a980c60ea204ac08301290fde04483f6874f018c1d343ad80c60eb21d5c063075508660308218842b018410a421780c2085a0a2c05f028904fe02f813e8283017c0a0414380be050a09ec05f02790fd604483f4812f020c04b409b8106026a23bc68f08ed11e6347847888eb1a3c23a4235810e08d21fcc08907f11ae634586b88d7b1a2c35e44738d1e11ca119c087046516e634685b88b671a342d945b58d1a16d2412c06720e1208e41d882e8fbf20ec3ef478f90761e3a3b6c83b0ed9201641d8804903f212c424477b90961dea3a8c84b0ea11cd641987348fff210c86d46f790861bda3dfc843103d1e9e42187be8f4b1e9c3d247818f4e1e023aac7a70ea91ff63ff87fc8fe31ffc3f847e18ffe1f823edc7ff0fb51ef63ff87bc8ea71ffc3a9481990522062408c82910211eee41487ba900f20a4403470390ae1c0a409c8571025203642b880c8f331e6441347f58f321fd23f3c7990fcd1f4e3cc87d28fe71fcc41247e590461f923aec8230eb91bee42286fa8f5721143d546d790a61b5a426c8510dad212642486d6908f211c36b4831909e1b5a415c84d0dad1a0641886808e0720ac34040198e06006237fc6ff00311bee37d80188def1bdc00c5137833e09d418a41cb80ba06540768225007a059c0e5503b80c240ea82ec10b00be4172853c069214d403e298900ea04b1aa48124ff1811e3fc2200c091080102ce04580b28163022c058421d80d20872201c0910805101e0488406844301a4110421f80d2087a111c069044509160478244877b01ac1de414d80ce05320a8c06702a1054e0338152815f022c05740ad811602b20a7c067029d01ee032807a9ef702347bd4163811a058a1dfc06b077d0f0603583c0877701ac1dd4fbd86c63ef27cfc04b1f3d3e9e0268fa68397072c03751358356414e0339052a26716ac01b477f90521dfa845c0ed211544c633486dea20f03e404580af015a077489781da8eef1bd47c3477380ce06ac0a642a184621dcc3bb88450fe61e1439082a1012a0c94883473d80ce06ac39e512f8dea3e22896c64b082d44ae2e38394a2531f2422751278b0e1b7a892c1af0b020772891c58103bd0f0e03583c2a24306bc2af4793a0da1e4a88fc63f04cd1e5e3f98796964714fc59147c78f321f1a3a2c8430e894476083813ca23700cc1cc5119822600da88bc1ef051e442e034910aa22b06ac06f511383de0812888c3b30999443e14586628e570194025807a81831cac060508f808e01948474fab80963eaa86ec04b1fc11bf600c86fd012940b61f3807a8dfb1bf438e4077804e008403b47618ec2026239ec14d003e40b203fc04d00fd1cde41187368e530174060805d0e5220cc39e90dd027944362c084cca217178410f5109810e4232873c7af0e191c9606090e70e491c1602e80890e0a43a2883c16503b5441624b855ea16742cc0e75103867a078a880c68b1f0141a683480c0a07709cc81d47c1908a1f0287fc08f04fe037a202c091080943f602e80c10e4a210c3868073000e40fa87dc2b301bd43e602e90f8a0d7)) (q (ReplayFast.packedGroup 6 0x371631a864f103e216468e41f98d1207e41804dc39eea137429c87f98fd61fe42ba4dbd810e09ac3964daf83de087a6d5c5810ab9369e1ad91c09b27040419e82b69acb10c41aa85cd0759357e2e683aa9a5b042c8354d25811210bc3ff4d1d8d361b9268cc1011a2f06b406f4d0d8a56103436f4d05820206bc06f4cfd9e420f547964cfb88820f0266cc6390c4d33262cb8f8e995b3e3435c4ca3860a0caa64ec46509820d9c3444c9580ce4a92493c52d09da117c804484b8b2e16ca399c05923151bf694e80df011a0c0230ec90506e2249a00cc01905ed13ae3458f79060a428a00cd25f0d5206b40f186ed03b614b436f84f50d6a158424b8301011a05540ba817702be1dcc19180d501ba09a414682830522006426684c908aa1a1c232845f0bee04842048fab0dfa13ac6918d0f19fa34b469285cd0c26288a275c4c90a6e0c2c24b8db10c3a1ccc01e84eb1e2e3ba43098f1089d713ac1e887e787b23c32275c4eb0fce01c2399cdfb1bfe184c6f746fd835a078c29b832305220a0c14682690ac2076c0b2830b0c3a1bf46d8884b0e663b747598ed31bd2328c6d54733844a1ccc8aa81e90e1a1dc482c822f20c609246de484b8d6a32543098cad044a32747088dc31eca3da401e824907b2212a64eccc91ee237341e7803b193933261e884eb0fce01d2656cee31bda3b6c6d78ca387a200f464ec249109532563998da71d623ad401d8355085a0f44649cdc7074d1cce35a87331dde37c477883d919251cce11286b50e663bcc6fa83d11927325484547338b9a262237ecc930e661bf468e8cfb1a2a173432189ea8dfb017c0448613194635746868cc101ce0104124835503d2041c37e4c939a2e357c6b291571aaa35846828dc5079a477c94947339992184c66c461d942226dc80689fb0a3e08ce84e8512824318bc31e840080331aa40f184f50dda1dcc0ed852d0dbe1ad42b08165092e162425d8689091e17642dd8367077a0f141f383df1f7e00dc2d780390c1e187431e80191b62324c64e8233020e04843998070846732b46c982331c5d32b664a8e26993b32746c582331be532766f28c9589d61f9e3f38716992736c46498dfd1bee46e46be4c9380e21c3c38990490fca048427581071c6d006600c8caf1a5247146904019995a34648568c9f193a46fc64a8c8d19263264044835307ee017c08381e90f8e0062856c233238a344a119c0e7049202548568232995b322c6568cab01ce07a48ba4d19994234246b78d191ac2039c02082490c2644726f2c0ed00de01c411283d71bc9389e01e80ed00e2422c1eb8e26a54b01ac26442cf81f23622165c2cb0cf60b3a951c3d907aa39128dfc425237d4a860ce810b02ad4a7e3fe884ca53b023c14480dea5373f6426792998c7a18a294bc28d04394a56083810b1ae941ae02f906aa19f041c0b6819d02ae433c09f529383d208ba948c059006d4a3e2d3928d8d5e1a22945c2af0c96028c133528981ba032c10f802100f54a1e2579285887e0f0292cc43924b141be0cb906f02854a0e30b830b250308b417d527f89da13cc1c9426384c603ec058527d862e0bea93dc5330156064293ccf7d0dc549de1068ebaa4eb16542da527388ae135423a526d901a2002823c45724d91b3e36986cf0b2a411a938c57524df1ff442f526d89aa425c23a87d910b549ae37786dea4d314a436f52678a521232932c2b10699498e1c08494a4c3044c0b1525f835a49761448322a4b718e436f525986c60ef21cdc6450dbd0e461c880230735495e37586dea4ab014c207835d0725494e3ed884ca4a31bb436f524f8a7614742ba524d906e427a908c6332421492e3eb88030b6619f423945198a8e1462924c6410dbd491e32686e2a48b0e2c24952438d621342920c6b105cd48fe22f8490a47b0e1c24a523b8dea162291cc6f10b2148de41888190c3148d622f848ea46708fc18052318de21b7a917c59f0c4d48b618582fca4571fe42b952298a7614523fdd2050ff5489e3ed9225907e1ada911c6f30dbd48861b785b2a43f04bc249520d8a4a483290ec4e308e60dbc21050fb855643ea8ffc51f23fd486e854832aa43308fc3145217a1461ada90ac23f05f5484e0f88244a42302240439202a41f20e440b520d810a020c183920b838e05ca904d0bb240f1fb4902c8390d6d480e2cb8618a4031bd436f51ff88b2145a8fec0610f6e41fc82291fba106003c10a51f9811603e406f51f786b60f741dd51f580a602ba3d8c71b0f6136c607780e301da36c28f9c3a921ce01ca8f8c43f035212ec7bd81d50aad47be1378327062947b62d28626a3d709bc193872d0f2e0c528f4c52d0321479e01f83cb0752371e87380709b7b371c2e68dbc8b1f192c20f458b8b1e1b6c2c551e581fe3e760268f9ca3c706c40a651e183460b1c09e51dfa35e1de2899c35b098645f288ec27303d244727b6c0e9008602627aec04b07de01ea333c6670dbd3d6e2d691328bdf17bc21484331eb517be7b684271eb917a60198115078617a42f78688a3bb16bc34451db8116063a8ecc5310dbd475e16d91d586ce0d9434451d38f720e9a8e8d0850469473e2958416a09b413410a434386861b7a8e6c45f0919472e19f86dea3930a0c0808339056d471e1f2807aa38b11c44f051c3887e0f0a8e0c3df077946fe2158dc6a37b) (q (ReplayFast.packedGroup 6 0xf14175806b1156221c35e8837106a200c7be8d711136491428585c71e8d491622f852f248935c6972889f1ae21934979c6930dc54b962ca85b69ae301ac03486ad0bee164c2d285b30c6622922b7cd4707aa0f643b1844708920bac45586bd106e20d441f87d71efa1ff42b785750a4614944458d65826221b22b7c863023e125c035806900ce016c2b78479111635942448e411d9a407c163827920dd359624b806b00d2019c7248ed7260a1a4435893230dcd351e3b18d469ac709ec1368d5d0cd6348a6a3c06500d64bf46ad4d1b8c9602ac2104d0b866a078a671c3410dbd1d8e2248447079a0f3c97986f30cd20f1436c876299af0c8c6a2476385d6035c069806900ce019402d80290ab635b46858cd71ae209ec2e6876319c602140ce872f0f721e6432b860f0812358c6b284970a111d8e06b80d30ab60bac284806500d2342c6b885cd00d6019c3b18d471a36134435886ad11dd346e035806900ce1a1434385f705da23ba3b1c0d300ca01a46858d710b9a09ec06b80d500d6019c01482f90646346c16086b103d24b0c26887630d0e4b9431484091ac54bce1e383cf01ae034c03292f30ab63542992c53121b14c5606b802926294c861aa83f4a5e70f14990932525e534b60ce8d2ca64b0bac28552f3879a4bca990c3cd26424bca991c05b058e09e4433906ea6430f1498e9320994f323c6548c8b02d2329a647cc8f192205b466d4c8f82de059c647531d8052006c32185c307294c563218639080523a6431906a85d70bac47486cb263a0f1498a84f1264617fc97653238d960194362806b1a664c3c97d9321890a1b7a98ac3c500d60194014801b26424c546995321878a0194014801b079e0f1c9858d30a63f4c3c699531d8c16220a98dc5230ae947ce00b800723e54c6601f807106ea1eac38753178c6e16e298ac3cf07aa18141cb8f1ca62301ac9889313879e0f54702531180d6019465accb7078e32d2987c3cf07aa3c72985c605072d4c0e38687af074d4c063d88096a5d300a400d85c3072d192632486de91d34bf473d930111d201a49748ee0a60323a417592f3a5fa3b6603580651ada0f3c7b34cf788ae11ca474c06b00d239ec47486ef05ea1b346fa92fd0d4e4c1c44692f32606127476c48e991d233dc17583d91cf64ba698088829cf71aac17892e899ef0bac06980c500ca078c44a857125fa33da474c2eb01a603140f18e7b11d2182c9854e7b80d239ec2b88894a3cf0d448f3530d80d601a403283cd07b2340a3c3c78705450bae97e82eaa61722549838883260a1384445530986160bb2983c8951106136c446530580d6019c22f84cc91d3035c06986a90ab90bae1758f6f00ce23a4728530380d2019c71693018c064bce43892f310f523a603588e9093a3d8a474c06705d623a24a0c06711d301ac264888c91a32504474820d11a14bfe10c873f02894bf606b80d30ab53cbe31d84029a8f019c0328cd7058e351a175c60b25fa1afc36584d300d2019c014801b1e5e13c444a888311161a6c29185730fee3df4373830b05d621ec302887111360e5c10683711d793cbe06980d70aba1b2c79752fd8bfe227a97dc643110d4be6186900d25ef0ca497ac7a510c14bce106889ea5e314c42998392a5df096415b52ed913e220c1d1888ca5d7089443852e980d2019c17452e780d6019469982251df14b9684292e38c2608d2970cfa90042087287cc7130f6a0f3c87c51ef833247ba37cc6f904294b7e1a883c9074d4b7613d8214a31b112c8a7d14f0f99011e023918ca07b013481e47c3804600a401780351eee12423d6c7ad0f854b6e7e183bca5b311041de52d78bce36ba96ac0db0196078a969c0cb0192198a968c40f259f0d7420047c587ee195c3f987c4a59b02b47c980b0a597143c0ad52c980be069439652c7866a0bea962c0f902ee02b21b5c46506d61a22961c2730431456e0ce810b02ce456a8c6c0f700f50a7603185cd0112184c0f4829d231a085214ec29d0ef308c43bc87990cad0a7614e8f719ee2195a960d21b0d79187e344843d0c3e0dac20152bf829e0bb295ec069043e00b406f52bb906e200c2d952b988be4ade3588688a56b012403e52b388c20e52958c37110954abe296858ca55b06b494e524b86e2492a823c523208d4aae36e818d0316013c05852a98d62131a953c51d0a76144288dc01f22354a9631b83050536095a94fc30d1945497e32785d2a09b3abc76086131d913bd682680729c6338c475b82c71de9494e29586f5228113de27b8df4a3bf4a7c2ba51c589ea37d28e0c8370d7146fe09a82bea2eb1f6c23946818fb61a028abc5330839455632686e49ba737646e981691afd447627c848c9c5f022c04782b11c5d444636e8266a15b022c04685310262063a771c08b011a3b8a851c6ad2221402629484ed24693dc63f9872c9de70a543394ef18122022c20e4ee98b2e16d2771c52d03ae0632769c82b1d6b20e435e492b8122023c31a863712553ace22c84749d6300ac00e81349c6f175c3444e2f8c8a099a713c8190c2d215642a86e4925724bc8c2892a9bff14ec2894dfb807601c485e88269bef1c2423a4df58d521b326f9d25308e537c634592169b4b05b46d24def850e07d410f4deda09e04f26f4cde503de17e41024de5850236ba6e6c6770cfa12926e3c43f1f8d) (ReplayFast.packedGroup 6 0x19465d4357821e35c42198cb11a960f141e78ce307160d5c2b08fb686af019465c838b06ae019c65281a5078a016c89480e901e6322c65484131f6e161c9244cb981060224645840f1971338e6b883cf00ca352c0878067194a128421983c50052006c1cb8ce3090a01941ab8067194a069406b805b263a373c65480f3089e1f2469287ff1972020c9688c8a9b9f4cb4276888c99c7352c014801b078a0e5c2428cb11ae201941e7810f01a603142b0856b0c8632a467181e29ae332c41e28d4b021e034c062806b0052006c7008e0d1b9e15842b58ddd03c63edc1a08485249235c26e7c06b00ca32dc6f380671b9e069421480ef00b6382c8944df98fa6113a6f3c06900d6379c136827b1bf219ac7084e0b81ae01ac04180891b0a4b447054e019962352c1e28029003612241c985bb8b761bc470047098e121af2701c06b00ce1a1c34184d09c03438436485ba9963352c0358065261a12246588e01079e380a986c3c51cad49e634b86b6a2071c242394d4b99560af46a5506381aa034c37a83229daf10cc02d81a5094221a4707c0ed044a09b43ff906b0e1a00140374dcd878a4c1a6a5c06b1a96373470783d91c1937361e883cf1c29352e0358065268a32da655c06b1956173e2e783d119830f3c79645cf9e4e0a761ec8f24821f0f1408785cf053a37346a583cf07960f4476b8cc11ea13b5e6e68d4b0b9e0a7476b4f8183d240b276bc6f107a20f2c1e783c51a263d426a5c10f0b9e0a746e686f100d6352c1ec82bd1e49352e03583c51ec20f546a58f469c2f09cc8314dcd853a173c08783c500d6019470b8d591aae0f4c6e68d489c2f01941e28e171ace0f1c6e68d4e9d671bc46894e1780ca0f141e683c91a9a37363788d4a9acb1c2c84f4d4b9982344e98e86de998300a400d848b195f14ac1c94cab80d601946998d39079a34da30ec66f0dbd16ee2448d12853b32ac2e7810f078a0194014801b19820a746b483c71aa212241c9861d0de24cda14ec10f0b9e32ac66083c50b0215ec2bf85bb078e0a7403480650052006c6578d009a27187499b429d8dbe109c03380650c3a333c67681970539246e2138065053b246c68982730cca4c543378d531a960a74690491b81aa009c32286390489187624492e88b7732ac03285cf1a6e16ec27683588b770194365857f0af60f1428386df096212a497486891a9a16ec321861d123533066558cc1021d342e28f8eb29983019403582bd1a6532ae0878cab07aa0dbc03582bd265132ae2e7810f195615fc1e2806b0052006c6608caf261e3c7a660c2bd021d32fe74883cf1d1932ce74d83cf1d3932be24483970726191c99b4cab80d632ac15e8f2899570f141e78f530912395a641c6b724f220d24abc6b105d923561638f3c8e0701ac0348ed7261a3b52087c10f0b9f359444a410f821e01ac0328cb71c1a0f641ea93110b9e01ac7078e010d9622ac381888b111e427c28f88370fae11e2381d0090716223444d86970d6e20dc41a88030fba37342db45cfa622172e1e2849f8052006c895410f9aca043c44a41ed844a2352087c3c5021e0f2c1e781ed1c2e0d6606b80d30abd0b262fc92ec83db4024995410f80ca043c0f682eb09ea4d120f6c10f00ca32fc6b280652686125c03283c5197a12a425881ed201215ec2bf934083db019465883c512a632ec988842705920d640f685c90b8e18320f6c86b03da253a1acc0d3018a019407980f51952440c65742c980ce019465280d3018a068c0cb8cb31a1632a20f6c06500d232ac0338ca51906016c1628e371981043e0328cbf1aca0f1408782eb260e142465e410f80ca01a46558067194a32c406b805b268e32a40cb9349197a32ec9888427078e03cc365810f0746127c25181ed06ae0b24041808919164b4465c435780ca01a4655827b04da33043358cae8593065c060872d0eba411416441ed80ca32f465886cb00d232ac64181ed03d6200441a85c70b6e1adc4ab42c9832e086416082f7064a073a0f5c1ed03d61c0a087c06500d232ac0338ca51906016c4348945058a0b2413c82c72106423483f8015021a043c1d685cf0b964d2a164c06519063e02162c5cd04f6420c83f83ad002a0d641ab908d05920b149a5c6b70e0620d29a4c49d11194d1e2c09345997a4d0e1e68cbaa68332ec98892e90dbd4cfe3da907f1f96420c006813e9acb15846b2533d8ab6132299dc5970c6616d299cc6bd11554bf63438683099935966b292fca66f009400d8f9302691ef635e83db0f7a20fa97ec0650ade4bf46b453358cde46a2999c5950b65377e13c87689acb377c15e8d64a65b488c9984ddf8ade01ac6ef8e0ca07314bc91a4ddf8ade0f14034806700b600a400d802707960f446e88deb1c0e385499684850b8e0e5410282470c961b7c37986710cd24cc46fe8e191bbe03b4112826d054610d40cb886520714cc6069932f818a078a996c3c507964cae72b8e069acb15bc701856f05d6359445584e71e5935962b783c505d6134c28588ab0d7a20fc3fe85730a4a3592994cf25264f0f2c78f4e578052006c89d4d998b8e097c1024d479a8e395c0b68da09a8f05bc0b38d988adf15bc6a383d9078a0bac06b80d30a12157476c53239e6e214473053058b861b7a6b8c6df0c860e522b7cd470ade35c2972c8650ffd35c61ea83d90ec6)))) (q (q (ReplayFast.packedGroup 6 0x2242128e5f211609b481b47e18d2e12943f09224923724dc4624471a17a422a1acc06b00ca043c699835908e233bc48d8d570ac20194035806719a2065c083813f20da1d6c069802501e607340b281671281246e032806b00ce33440878d3306b211c46778197020e04fc836875b1aae03cc49b81cd02ca05bc48d8c9a926f15ac2b7491b80ca01ac062801b015a091c49b891b1a2924de032806b00ce33440cb8107027e1cec84280691a0609cc949473182de1cc248dc0c50036096c0564869810e07a437d473181ca025a238c06b00ca11c46ac806719a2041c4348d5726620194035806719a20cd46a081a300d2340c19e8d2304da0b1c39880f512364234428808319be05dc64d491b80ca01ac06b80d30852156c6ad486980ca01ac0338cd1020e11c46ac87310a5a075c2c385811aae356c48d8869126e1874691493780ca01ac0338cd1034a10a40348d0301aa034c13680f5211a0b0416383231a81246e035806508e235640338cd10b02356c0d28d570852161c083873103ae14b40348d03018a246c66f8085126e187469180f510a242346a082c1003124de032806b00d2358c681491b80ca01ac6ab816500d2340c02d817719361b7c041804101d2025c33787191a4609b43ff473180d201ac0328d0300ce334406980c5224a076c6ad833d066a06946918d411aae09b407a82c708524234433895710d111c6032806b078a034c06280290036134c398846b08e213946a483931236251449b852b03b92516032806b01a60094657894182c6337a49bd2e90dbe0d040f285830dda32544a2491b878a1cc42358029003601ac03284711a920e4c974806719a2041c299891b126e047c0c8493789a61b7c1a089370a6e250249bc0d3018a01ac0328d5b0b06078a48dc3c50052006c1c9853325d201a403580651a06019c6689255015635546ab8089084a46a4691826d01ea41ac0cb819d19de4b1466f473180ca01ac269811f01a600943988c9b1236337c0b1817f111648d4446491b80ca01ac0338cd1023e1cc464d84d3020e035c062801b033a04fc39d8747123602bc056864b195e32e46a58937092a4b446aa92cb0dbe356c2c18fae9a97192c035806709921b7c1a0858303c932e603580650826355c1e98d48995f01940358cef02ce21b248dc4d3023e222c446853124691cc6032806b00ce3344083873119be06748af8cae8e630104032806b00ce334408380691a060354069802502c6059409187310e6a1ce438e91e1027e350405a819705f202546778d15048e09246c98d2286b30194035806719a2125c48d8d5909360d646ad4caf808205b40914ca98052006c2948cae92370194035891b092e34cc65485290de232de97d86de99530f148b1494f8936136c26f82eb12a5246e1e2849700d601949838d590a120bac44a8539111d0d5e28585090a5e0a8622f8492821f0a841ab806b00ca043c6998d31078e34da087c3570542246c087806b00ca32dc6ee894f1952355a4a7c357054236dc6a586cb078a32e4087853700d6019c48d85090a1611f426886ad1bce32dc6ee806900ca37f41e3856b1a02354c2e6894e9bfb01a40328d071ad6173444f4de781ae035433186392261377603580651ae333b467983c719dd32de15083571b6e352c069891b018a07741e281311f6d246e15083571a96043c069806b00ce019402d85611ae2379c6ee891b19de334465b9127034a355c83484291936020c074866f1a4637ae13691289237377403380651bd6333c67681a5224e246c6a64deb86a20f1c2198ddd01a6019402d8db71ba233cc0d284a1224e41a464f866f1a4e37ac3dc83ad0b9a19946b54deb810609b4073872e99bb0be466e4de785420d5c0878ddd037a14dc6584d0f84da343a6eec025003614a429681351b6d37460338065199e373e1e38cd29b6f01949888cba9a1f09cc6874d7185420d5c035806900ca16ee6818d01078e341a150c2a107aa16ec0358f25057a3832671d17f00dd32e6012801b090e04d4296850a994b48c4996445b8d5a1342150c5bb06ae352c08783c500d63c747028ca508b63a6c2c285870dbe01ac0348ecd0cde3c1c112806b00d23b3406a80d3018a006c013866f0c72190c3228665262a3c1c12280b11e963d0c7768db703d2184c150445b80d63c743658f45085238140338e410a6e06f422d84970a0e121c658c6f10b1932960358f450d9610a407783c50a12125c6528cb3195315ac44a4ca580d601a476680671c82034c06281e303ba0cd40ba932288ef1eec455883d0d79116e44681a509a6158427a84ed1156222c35e88370fae11dc22d8459027e153c3fa87428b770f3c1e583571c0e0f3c1e58357057a3c7a1abc3c50052006c89583c51962352c2dd83568ec3019c032819b034a33121abc35700ca32ec0878d7106ae1d8465284a1034a14ac2198069266a32a46c4840f1bd637f465c8e12995310cc2958ca5034a4cd46548dfc994b019c6e8476186ae35c408780670ec212846e8476186ae043c6b884331962352c0348067194a37446f581a50ec23624209840f082a384c8d48dfd1973022402d8e0e8ec30f1401d80e3195237f43378cb9239601a46f580d5018a016c15b866b048e386413d8760997312147db4ca981c600ec0348deb00b6006c013826d0ec2091c2e38204994b) (ReplayFast.packedGroup 6 0x35c069806b00ce4cf22e7c09503da0f241e680651a9a043c24e811f078a173c455888d0052006c804930a8b9f02540f6810f093a047c272888d2012222a0f6c09500ca07b42138d6683db019408781ed19ea01a468485cf05820b1c6a2806519ea02541e28d67078e24dc6a788951952418c2c845cf90c6065c032810700b61c8483380f31acd07b604a810f078a01946b383c7084e353c39087631952173c3f381ed020e019402d813d20ce1cec0418089000641246508d61081e1d623f3c06501ea4cd469441ed878a019404a8d67078e353c3b18ca9021e047c06b80d3034a3b640f692308b9f019404a8d670246043c08384270b9e01a468480d501a60b041638cd68ec7048c04a80651ace043c08384270b9e4cc2390c06900ca3424136827b1a5219ac6b745cf80d20194684805b067a0cd46948d4504da03d416381a310c6419a0f6d2e9246a157a091c095021e019c032801b004e07b466681071a6e0f1c2138d310ec6069425087e71a3e048c0208d99192d048e03281ed078a043c0338ccd1a6e02541e38d310ec61284390873b2092173c72b806500ce3334083811f01a60314235812302ca0774421d00911191f9e0328067199a01a467f826d01ea23a23b1c5cf03da019404a8d37195601a40338d3b0b021d8c17589530fce23b4171830b1ac91f9e175895300ca019c666806919fe0b1c6b247218b9e07b403280951a6e32ac0878067199a041c0348cff23c2097c69d85810ec60bac6b289528b9f07b40328d37012a109c0878067199a041c0348cff01aa034c02d8ceb10c6065c07989370b9e41b48f088431a5e0b0439080c10eba454c0e7472180ca01a467f820910e1173e0328067199a065c0348cff00b61d6c84181cd04f209cc0b38d2f19ba3442209c0290036104c65741ed812a0f3c08783c500d601a400d802703da32ac9948ec321163bf472b85c7090a081413091a883db173c0f6470386761b7a2e7c10f012a0f3c0338e3b020e1c3c824803d078a1dc22b7cf351e56184c77543598942223212fc1a5045f128409f41ed812a0f2c1e78f1e812b01ac1ac822f012a4c3c7924095878a025412f81ed0b0e161468941ed86b208bc035810f00ce38e479280ef00d23afc02d81ed1e520694214856f1df22354136908b25ca1c322b7c22f06b2043c033806b1c72041c1e2809504be3c9407781ed1e520694214856f01a6031419c931d03c205942e7813f092e1c0c24291a88e0700a400d83970c0a14022e7c359045e01ac1e2810f007a019c71c81070e764124091846b1cad15be033806b1c7201a475f805b05c63c6413c82c710ce419a0f6c22f00d602540338e3904be3c9426980691d7e14dc175856f12a607b42e7830b058e0b8c47645cf80d63be40de8f19067223f419790a90d7907b61ac806b045e3c9429b856f00d207b475f425f86b201ac2e7822f812a0d64035822f0e42097c3f38f0e84bf1c8412f810f0e060d623acc0c50052006c057839302ca2502381c759020e00f41e2870321161c3c82487719cae11ac092475980d6019c72483d91c8d1c8604a825f0a7b0f14150c0290036395c2e38485072a190c652425f812a0d64087811f078a034c062806b04be1b2c29e8fb703ba142429882a08a7b0d64035809504be16142c38cb6845f19bc117833d0ce214f499885850c3914f61e2806b0052006c895825f84be0f641eb8f4484bf3d1c1ea8f60845f0cf48d480d3018a14cc87a409586b2043c035853d1d1a1d64742809504be031400d91ad01590256035803d1b42038c11787210e3a0254123806b00ce38840348e7501aa031415b82ef066621ec1638e968e4308bc03580671c42041c01e83c50e6a048c2358e571d360f54750422f80d636840338e21020e01a473a80d5018a351c3908e97034609e416391e10e821e5c18a8325056e091c12c822f1cfd1c8606a80c500d60ccc17c8e7f21a208be034806b1cea07a413980e3045e432c39088268eb30d6429e806b00d24bac73a453d821e0d64035806900ce03ac3b887590a7a02f40cb8e291c8e38cc49b908b1bf21c5a29ec359021e03ac01e83c500d601a403389451daa391c786810721160894136870d19c61ce42b08833129e3d84432853c928b0d6408780eb007a0f14035806900ce0f5449b81cd0eb61c4439a8cb9211638a44a28ecc997301ac0338f071c66251672b8107128311ac09148d580d601a49738ebe8eb3235449b835907aa25043b8810f01d600f41e28945020e065c3ac49378ac224da4a2c06b00ce00a400d8e4125e24cd246ac9410ee20d64087806b00d2019c7928ed51c8e041c4a283250666235485a4945823e25141e280d5018a0adc32286cb235214b4298850a928b01ac1e280d5018a00a400d8f610cde0f5c15b91a91e8a49ec298839292831dc4436453d832e041c075803d00b61c3438787130e721ffc824875d1066048c0e6849708d6158429e82eb0a011dc61ac810f01d603140358067003605940b781671282391c6df8e69032e02b4123908700ce01ac72380691daa3c344a2908b044a1da43868f3d0ee20be49498eee928300940b280d3021e0d641ea8163128132be2428392928b01ac136827904e63c0c17c8ee69283059c0b280eb00d60314034806700b6006c6a38e5d1c3a398405781970826103c20a8e672352)) (q (ReplayFast.packedGroup 6 0x123a466c9f30a422592462c1010b1522ee35886af077d21c618082591fcd21ae35884c305d1219e25d902a90870f648ca47e780923e923dec2590f77171c3b8c1f104091d8634490f10eb316a401b46ff8d26320a37dc6f30ce51b261a983f48b97177c96c45c38c4610222bbc1f51fe114f60d580f920f1128e21d855a890b045c82044778c7a16ac1fe862688e3191415b446d82f2058a209c10103b6078c15b83a18a5a0d66378839a859306dc19142c58d061a1c81182a18502087a0f6c053015907ae07f8f5c824b1cac03e80cb00460eea091c6950b2a4aec35c410f8b9a4b7204ac067012a0494087812307a20f3c727412380ce019466a83cd19a5043e0338065024a02541e2810f0246331415081ea82470f141e7806703d60a84711410f83da019c0928095021e01a4091803d079e0b1416483591c56364499a873108e238d21acc52f078a395c0f542c9858a0f14164841303d50b2607583cf00ce035c069806900b607ac7158415081e46a47268e35011210b4136908b0e1a1ffc0cd855b1ca10b161e28029003644ac0f54123837a07b40928095021e047c1e2806700ca00a400d8123191a05bc16281eb19a60e4c48d848503210b16087812500ce01940918c8d02de06f40f6811f041e246c669420f8a660642091c065024a019c0348cc703da048c04a83c503d6334c2098427126e1b2c99a8953199609b443580f3037a016c8948761033235920f6c125012a0f140f5931d012a04942e581eb80ce37441e583cf1c85049604a806b03da04940f583cb079e083c1648cb30b023d4c0d282c48593083c0f6809503d60f2c1e7812500d23b3c087805b032e0e841628f091ea619bc2bd8758841f07b4091809503d60f3c09286cb021e00f4269811f078a0b24285933908be20fc24987fd041e0d621edc52f09250b162b0810f03d602541e581ed09a6041c08f84330942097c44688430e8613d444587f51156153c16286bc86830f1c6b441eb824a07b40918095021e0f140f582c91f6e047c06980c500ca009400d845f092614c429781dd10da058c0578c8e85930d0428441eb83da048c0f586cb115507ae09281ed09a60254087811f078a01ac03486b503d6223497685070942128c29484930d6e1a1434388350bee3df492341eb83da134c0878095023e402444586bd106e1f5c0f583c70aed07ae0f684d30d7a20f43dd8835021e047c804888b0d16218c083809500d2019402d83db06a2011423686931a0e3df40f586ff1f96097c8f086e6824b07b4269812306de0b2436588ab0f7a07b409186cb021e11dc0cb8107078a00f429e85090a16125c235813f0e764124092453d878a32a47594477878a00a400d85c30b9e07b409186cb05920dbc269853d08ee0f6a29ec1ed090a043c04a86fb0a7a07b22e7c5f9072d170e0f681230d960b241b784d3012a043c08f83c511564bb444f84970d2a1adc41b883d107e1f5c3dd87fd07b600f41ac8843111615de447849f8a3e1164239435989a6041c44a850b0aee11ac2bc85cf04bd0d061ac82ea858b20dc28f845905890b261e281ed012a00a400d8341126e225424f839524fe0b2224fc1ed02461b2c0878341126e03cc0cb8095084e041c1e2849f0716141c24b813f1bf21d0a24fc10f068207b409186cb11560f1449b889501e6065c04a8427079e134c08f802900360e5c42184a30d6e20f43b7886300b621c41158deb04510d0604a8427079e0f140f6810f0246047c03480650036009c2e186c90682339464886cb08264cd4284850b19d209b424f840f082a49146788355040a183436f825b0b9219a46738cf90c261f121a0c0d3018a00a400d81dd06821dc41c98395090a4c123b8c5331a251b262e18095078a07b465486c90b0e344a364c3c50052006c8958065079e324420a85cb878a32a491845c383da4c342e184850b96024c1e2931d0839170e0f6810f012a048c9868485078a041c2e187710b960e2c07480930106109c1e783c500d2019c032801b004e1b7c3648509092e0d04672933519d209b43799173040a0b043588267211a0bb40ce82f919b50d061a093308ee3035c014801b081a3cbc1ca45c383da4c340148485078a006c3b883950b8648c23b8c6f11a191c1e38386bc8e6f065c078906a8e6b0ccc19143a1832e03ac083908b044a09b438687110e72416441983a3074247ea37dc3c507960f3c083806b19661bec6d180e3007a006c01385c70ee2081439a82470e3a209a37dc0691cf200f4062877121da1cdc8d4871321163a1a107c1ed078a083c2428e56841f146c04a83cf079607b42698123021e0f1406980250d96083c299852f02c61404731849722b6059c46688bb0d7a116488142c58fae11ca107c1ed024602541e583cf0d9601a4767819701d6146c087803d020e0f1406b805b00520b1429884010a023d3424b8089085a0d54419906b0e761d0c37d87b9041e0eb2162c1ed024602541e583cf0d9632240348ecf032e03ac269810f018a016c00d80af1b72020c0b788c5119a1af441f87fd0ae610cc2508e0f058a3c243358f548eb315fc36f41ed878a1d6404a81ed079e0f441e58f5119521f9c99a8f128fcf01a49758ede8ec705bc0b38d9a8eb31c8404a81ed079e0f4406b80d3111a12842ab8f6e8b9f14948c1873a83db07b42e78dcd0e43) (q (ReplayFast.packedGroup 6 0x91299ecfc3019a156a83bc05f20ed4ce62cc864f2506347299bcc270c6a2c525cec53f17394bde32092568dcb4bdc37253358a8e4bca998c5110a8e2e7a996c45f09e21232940c5990c9e427c88088370616205494086168a1b427c6fc88351efa14348fd532b88820eea958c6471f25186628e88470fd220c440c853b1a8e4a9c0aa867d0cf218647c8822d25614ca629f84dd0dfd4c8e0aa8516a57f0bec17e857702ba057c95f42538efa1e7c1948331061606f417d8191045a024c129531d8a46147461b512ba4fa0c5c895531b8a4a29aa98ac35d080d39a622f8e688fbf1f7c3f64f53809e02b26b4cf531ec60f2c6b453118a4a14745424f0f8a763c3a986c51d18194c2e18690969cd313c473453079826147460d530596d20c345d752fb8d5e16a434452f1809e03ec05652ed8a8e14ec62c52eba5d6319c2908a8ea5d714742928a86a5d315dc17d421b8d0e1a1410d51a5a34a044c18052e78a5e029c1c68420a5cb0c0417e828904894b765b5851d16cd4b4632192cb8a5e488a962cec3044a34da961cb870a3a2e1295dc51d145d294e528851d14a5086e10d85f6a5630c2c17f4c558a8e3152957c36f09254a4e246836f195949fe7c686b6a4f7015c1ca50f9991e43e28c6c68b1da5404e35686889df318cc8c6456d863e0bea2b1c30d0aca15b42b1879b8f360caa2b2c30d1ef23be441a8565202549ce60a852514cd49be5c38525149d499629d87ed10b6351c923d01f24870554916523785363e5a918cc3b129e2c626fecb170a3a2c62539c6451bf929c6538851d0a4229ca538cc310a4a29c2779c64d1de53fbe7f786bc995b18cc656884aa45f06f46515043a1f2410c8fd522b8c6e207a8bac3711abe45d440452298a5a418a53fc52714fd028629980a09eab3d5435b5227894241aa912c51f1819487e1b88bc8a43b147c2918c64a41713841b8847294ff147c2918a7ea40701641cb517f8fd620548ff917f0c3547ee327869b0dc547ce22c8df2a3c7138c8e2c69323830c1490b51b9860a21328d6c51f0a46302a8bfc22d22fd4696180902b02c5463631a8af4a30714ac2c4517f82aa0c02406c80d1069458e2ca86951f1d457e326839d0ba1456e35782e89c4714fc71151538202468415b4df38d1e37ca895c57705c9449e18582faa24b13947bc511d8d2a1ae288cc64d0ce5441e02880b2a20713642718c54961f18cc58750f98b32193c30a50f5862e0bf2868cc1f0c6e2c4a587c635161d239e04a88e6a183014405750bd838e441a85ac30d06550cb63aa87a5038e0c1c18082fb02aa0c2c905832d01260a54133508b8c663052842c633184141e67c686bca0df10f433950698a7e477a831c16306014126319881ea06f116422b8c4ca0570c8417d500385f640060d981629fe3165c3198fed9f8216d27dbc4df13b13d5641b87eb1ee93d3606584089e87071c50a4f358d5a17da797c4e713b13cae06d83229e3f071c4b847fb8ff615d278ec091091a123c1ae91189e1f14fc6264f038a5e0e3490f4efd902e20144254919812a2462478c09511e13be61868e0a9b431a5c6d04eef8fd648aa776c15503193bae1c18d029dcf0c2c3734ed988ca00da759d0c10d6d3a6e31992029d2f05548ff4e878d3e0c343724e7f8a6620dc3eb921c905b166434a882d238139a635484c69ccf1f6c4044e059c0a216a5f3c4e309ca2f9a731c2e71cc306c408b816299af3dd48018cd6991f1a4c64788169cbf055417e4e5d8a7614fc6144bcd89ba139c5e64e3388b24a9c3498e329cb300dc72bc4670d11315e2a38c569ca3193c27386fe9c9b193c37f4e4988ce05249214e3b8a76359271cc0f50e4933f667e8d389c6b1fa43fb4e33a0021ae2715c0d903c51c2e38586b68c371664327861a9c5314fc2ba4e23a12e49bc98d4e2186e23fb270ec4ff0b11386e91384729c3301642104e13870a1082708c1c71c17486c7bc4e059072427a700c1a901bd37f615886fa9bf3207c9264deb80be41ba6f3c5971ba1377627084e317dd37463498f8e921302544844da38d1a368a6e6c20d21712f6e27084e309aa2f6a6dcc4e109aa274a6dbc4dd13e136ae0d481e09b4718cc6d14da59bc238542b58e1a9b47165c91b4da189ba485a6cdc0ef23191f1621887c4908703bc42145c3887a170a6ccc0ef21f1364e07e872a9b2303ac0e645e9888217a2382c0ef0e0921a603088689ac706849654d5f8c664ac26aac4351abd354e07480969a330a0c68c4d4b835e36aa28cc45d0a31351e28e92289a3703a48dc4d1581e6215a429c0f110a5213e13b884e9a2714a488e47bd80b21ef2364c4250d91128e0da84a29a1b06d40b14721a0121c82398c0410e61340e2998d1a99d31bcc9324ce58356053a671c6331095337e186900c99bb06ec8694cd78a4649ca669c11723c5332e07f91a4998f03fc41d482781c6209a65cc63b245d0b162ed82c4996f1bb48e24caf836a3dea655c5cd0df132a614580de994b10fc25791f6992f0be41a54c9189f21622647c8390d7132360eb92ae991307bc10e4c8389de12324a7c63724e9251614082228f671ecc0018011192525060f7822082430484314493781da1be248dd04f00e1006619a80188df347cc37c48fd888606ec2ad48ed83d24b0a474c96512c213944b947638ec6369472c48d58a52) (ReplayFast.packedGroup 6 0x439604890e4a1a318c47c990d0a04305540c54fc189e248d2777d2710dcd37ce6f98e518dde0bd47f382bf02fa05d436f866f069937ce2868ddd1be627a2726c29b04a137ce2868ddd161e39347288eef201e14744ca89e1060a182c22c89cf09c20dc46f94eef8d1a14ec28e89e3132a1a74182934724863e4274bc131057d39466ee89e49c9b37744de4e278cf23e126eec533190137160af808d02621d842494d2b8a4637f2591c53b1645321e29d853f13fd2e7629d8b9c9903190c92b4c338b2e185a0fcc1f925c9212e7e0884a84ab0954605c78110152fd6291851d18652f9e1b891f297c320c42cb8e26979f08342e947df8fbe129a2abc43b0aad2ef65d4830516612eee2988131092a2ed602c8b41a1e20e52587cb0f21a12cf673385b8963b0a2c1224b178996133421f855a96074da44e84aff8a6e359256fd36b13ad2b6631a91b8958b1a5c904490588ca3e52416c79d216d1f5623283af06d919ee34591c48a1b181c28645a388761012286c5a314221f542d1850d120a20b433d8c18905b410c37992b117f51f562d1850d0c0a19ec61345a38a1a168c3ea882d0cf6302a416c67b120a4d7441684e70d261adc41b8835102a3df499c85f9181d20b65e784e3160218d434986b7106e20d440a8f7d267217e45f047d58b461814509461988ca1a222d1c50d0c3219ec4828bf30b462fd49a7869313ae1394902881710b64ce42fc8c168b471a4c1018c2f120a14ec82193650faa139c7f3815512121adc2d18837106a1fac40a8f7d0a2642ec99c845517e2404c5fc47d5920a410c5de46198a1a186433dc6f325611866302890517e6306c4828bfd266e17e47f381551bfe1fbc3f8881910be4ce4612450d8c0a241430c867b18822c6461f8c3117261a2c31a83050bf230f428690f88cf7186430291c10c8e14cc33d8c7d176a319459e869317ce0c1490286bd15b21e7c3f6883705361f5c194849f06160dbc56f82fc8cf7186430291c10cf62cbc63386350bf24a04631467b8a3e1a3c32385330faa1a4c2fc867b15e62df45d9863509ca481440b885b267119ee22c851f0d1e2b1431a8b03167613948108837105a45fc9a0867a958b147c3478ac509ca2d045814ac58d26147c6f89205060a205c42d933916751f5659f8bb70c6a0c1442385f91efa204c99c8c7a8c33241430c89fb0c3218148e089050faa30e45e78b1709ce18d42fc86bd23c630d23eac51d120a14ec3ea85f915fe18d45628be91c9a2e5a57fcaff1ca22c72562c68b158a139c57f8b41860a37e2562c68b0dfe3b4c327830516391f569588b9b164218d418293730cd219c432791fb158a216414d8c87103d186630291c10c321f545084adf960a105a3eac4591bba148c95885330a76410c5f78b43177617e43388c8115be1a6c14d8b41093e1f547be87e90dce2f969218dfe968314ec323836f0842105c02383f31fce3bbc25183d51a55186630291c10c322d0431a899a96831864291868f17ca13845a085f90d7a3b4c41b8835102a3df499c8bab060a2cca5a0cb37175e0c1442385f9102637146384b0587e63a5a30cc6470a6614ec82186190c6a2c1427085f9168247ec42c87d722fe4d0424f50438a76148c34984e3240a1fb442d92471bfd186629d86470a664dbc27085f920862d0430c830517711866291868f0c3247cc9a0c3f306de105a821d1fb208621641f987d72682105a9b7c53b0a461a3c5bf8b05060a211c7be91fb26dd4706302890517e64dc49a791c118822c6461f8b930d160c1442388131b8a17e461e51c18d1e4dc49a7890517e618145e18c1b170e2c3434984e523814dc64828bf30c0a4dc49b28bbd17022ff4583868b09ce47129b9c5f9188d4dc64828bf30c0a1a3c9b88ddd26e631cc9ae8bad238a2cd29b9cddd26e620dc35e8c26a6e324145f9860526e24d743478be509c22e1460991c516154dc64828bf30c0a4dc42709373106e1af44f753738fd637fc0aa8fe6a6e32f2c5bb8afd0d26138c31a83051be14dbe2fc8beca3c720dc41a88151efa4ce25f2c68f17ca2c048f18b7aa6db0bc415f536b89ae28029b4c4db13e14d061b7849ea5f30b4417d525d8602497417e528385364be2879c81f21e546b60f893409b8b3714327859925052fce8d68bf29ddf14ec77792a6a6cf193437d4ff982ba05e47fc536597f618d4583536388b23e129b0c18b031e03e40584bf397ea14745f9535f8b3a4a329aecc110c6a2c2a6ffc4591bfd4d3e60c86351619168e2d185a1269d386e27184e513ad19ee33f867b1c354d6e356855b0976110c2fb53598a46147c6334be997d22e4a9a9c29b06512fa62738b7897b72d742728b4e97ab148c28f8ba697a3286c4ef84e113f9220e04a8882979b2f445ed8bcd17a92f465e8935317d14d5e28e8c3897a330ac62084df17a14d4e26c84e517b130be046802d25c92fa65f484d718b12f5661784db17a9436687a831702ba053c1714905a1b20e3c1c3837f071614c409891db03fa4d3c04a8904a5ef142424650d9a1b214c497b50d98a624d4c22f90d8a6ab4d0c17e81ad03154d4e30385310a1204c424a42ff811a023c17f535189ba139c4e9534f806e4d360af92e4a697275c26f8a00a693032c2ab51db811a476a9a3c8470fd242ec4f153458a3a27929a1c18b031e03e40f1534184fe))))) (q (q (q (ReplayFast.packedGroup 6 0x14b42b0816524a21bb427a860b0cde19941c885910b1215447f3840502ea05dc3ac8bfb243e3d647858dbb1c123d447a7843101ea010404b90af089d1d667f381550c160e445a9825309ea14b437692510d5216242a885370b22075433785ff0c1632dc587917f0ac2406400c877318fa0bec774822d03e2200410282450fd2204c0118269242230cc74d83bd0862133422a8e450eb2147c2894e459e163cec7688f511c8a03d403081a322512d4e129852d0dda13d42c881d7037a2c3c80c8ee910161e945c08b07253e2d4a728ce67093d2f9e29b858a8fb33b4c3ec89ee977f13fc91c47d99ca23f9c0aa8b0f13ca182c3ec8bf10a3e2e0c5848be7177d1f662a3845d13c2147c3ec4c0b9816095a769c6431be7094c6d0c6f118b314b436f4be7860a2f9a5e0c0cb0abd208e609851f17f91f6628987ed0fb2127c1b889ce8eb30dc45e045658a3e3182286c531091d094e2868253142a094c2868a1f04a614342b28c590eb24b4498647598aca3164298875904a6143409888231b42371626e8a02904704c415f853108be208c2498f03040a07c417d92c7066e064420a8f929b431a4c78786b7106a20fc7be87fd0dce15d418581bd05f640440c84c7da0664ba262cc50d04a61d6433aca0d208627da2b2c2530a1a159428e8a0c8acb159433a845f0a621434098849300b2316495c81f30409316633a8131255d19d63ac82530a1a19d46f98635231a2ba627189f68acb1d64129850d0aca2ba4368851d189a1a4c26e86b7106e20d440a8f7d2672425c634830b0d5e4afa574c75904a614345748635164e2cc4591869309ba491a574cae90a621d64129850d02624d540aa8c5918fa280a574c75904a614346e28ae90c6a2c6c5938b3108ae1a4c591907895d31a2c76986759b422ef41829043163515963ac82530a1a19d436a92dd0a3a2ea42b28c4c8ceb1d64129850d1fce055462c86751df218d45748b2716620c34119467598fa31345d0867516c537ce58d90431661371688184dd185936865ca9043175131f63458da098b32ef45628ba1060a2c9a3acc2531be6143451046758a761a7c66f830d10b23e443f586751f09159626e85648b4f1ab434485a70eb130be3218381082d16ce97d8036894f1f747be845d0a8e129c37381372611094e1298a190b662dbe3498eb49687151c81049538d323ad2418c37b0925208e22f9235092613bc402c059072a1f7e01a82048b67094c6f9883102623f9c633853118fa165c4a98b43185e201462c92ed0d3a1f7c2698495091e0dbc02c85b31eee20040f88f7d1dce0bea3efc2531be631f45a188311fce201463381550fbe4c1c9a78bb7106204c47f38df304a605546338c7d168620143ef86d50a622cfc9bb8ada900b04c4298859712a6117c249836f00b216cc4008f7d10264ce463d86ad1b891f7e4188531026237cc63e8597167e2d0c3468c5925da117434e87df046620142898bb70fda436441182c316dd4a063568760a48f117483cd0210d6d41ce22c9021906e20d43f58f7d248e144a7f8d02121753ad62cb86331f1d332607987248e171a4c3854c73a0f216d258fc523157d2b6684b8eb510b5094e1298831163e410c8398a1084a7143409885311fce055456c825319921474349853b26e24a047f8845f246a13bc249805918e54a0631892229fe33f9c0aa8ac51bce281a664cff10d264a0431b8cc8a6e7124c99bc36f0b71332650886931fe24cda129cad902623f9c0aa82bf1be6143412986930a6204c46645283860a4a0a9b8c4610926123c1b7837b09a62c3c35b883710061fac2d9867d0a25332617b9371158a26645628a070c6e3322129cad9026214c47f8869304a64a069a68b3484a71a4c35b88390c6e4a045d68ad1060a0a6c12952818c6e4a029b8c45f26e12b1626e8ac4a55f0afc6f982f69fe3134c91a8ba589ba27fa56ccba515b131ce9a78394974b37cc96889ee95b331cc6f98131057e289c29d851d1be62d0c7f381550a621a3428685970b6a3fc440087e92176144c5d2845526e52016346830515b220ac3f888050a26338c22a92aea6f313bc91a4c73826237cc9b58c73166e2ebc5a1853115a64dde14d825326eb2014774537385ee4dc624986b126df01648b24ba5974a0c14596536b975e0c1459b53698d264d363199336a0e718cc2719280963f27ec4188597163e37427cbd0731fcd20c62868df3144237cc7cb8831269e306a418cdf31f2e31f459f8b43269a1a345db830526b2319c60d8ad9106214cc3f888071fce338c0aa836f23fe0fcc3218416a1b345fc86c4be58a76148c7be87e917ca40327cbcdf31f2e4d3c4f7535d88ca169c8094f97a69a37cc4d28df3144e148c6f98b430d1a4d741828ad90fe2284c6ff815505fa0c2c7cb829b13194d96232928ea6bb37cc4e64b438c6e18cc5a151b98a4614ec6ff909d2019436693e831705de15dc8dc86b121b14d3e3799242a69b37cc4fe5347a15e112a6fbcdf70d793bf677e8c32a5034a0435e4b1f8c6e18cc58f53378d6e4a067c68ee8a4e3136450052438c863e4a904c2f7057d4516182914519451f7e3ef8512a3e70dc45e14e679cce338a8f1c2f11d2d47161868328a3830c2c1194df39bba37cc4f351b9a5d20b92119c69d08ba151c11986e6a2ff00c49a64c018a8e300287cc54719bd) (ReplayFast.packedGroup 6 0x6140bf82bf05fa0804199905f06160c6c96680cb0df6156c326850b22022f4460d8da51dce2d2a5acce9f1da2353c7858e09039639922f7c42f0bdd2d2e78a8d6d1cde3aac0e58ee096334b4c37d42318c2608c2575c6870c8218a48c2865b15cf0da420048db8c82171c46d85310262124c24a845f1b421422478c2e905ca06dc0a748db8c823684478820111b523c60c0818502ee4d5246dc6411b4223c45e886411b42094c2cf88f1179a080c045909f106e1dec46d80b1018a031c482925d02f64822571cbdb09ce2b9a482c905256d236e0fe86411b42094c2cf82030116024c95886690c5211dc11688db1f2a057c95748f1840219046d085c70bf2022c129859f169605540af817f02ee05ec36f86710cd218a465c822d1bde0be41f99259094623c448c8f9508ee0da40238093171e2a7c5718aeb060a306c58c879d10b24d4c6518b731e662aca58cc3050ef61fac1278d4705362b4a571cb8f061a2d6254fc50b256e4662478c253197249641f982bf0b3e022c04986bd106e1dec46d8f9508ee0da435e88410f4a20dc3bd8839106a011c04982db153e23c46b28ae324ca2c2c182935319463ccc5574ae38d7a20dc3f58ae3165e47fc58c4ae38d7a21043d2830526a62ada54fcb8717022e145f28b4491e30c345718305049e0a6c54f42db8d122fcc35e88370fd64adc16d8e3f1a3a2e9c5c984591d31236e46d8f2911e20c1483c4b4b8c8236845a58181030a4d525a5c6411b42094c18082fd051242ac2fc8def0616011c92389191696193433492b10dd24bd495f4905990e241295fcb8f257e0c1458a52bf934a4d4c4c652478c823684129830105fa0a2485585f91bde0c2c02386bd10821e949238b4b231319348804b4b83fa167c10186411b42022c65c92af01621d6433982c10db6142c0c58127057a3e545a5836923114abe29984771f0a062a923c8db1e5223c490fc30526a52dce373900d16e53bfe69c8eff044a3b125e0c0c71781208e34e88229e830a3410f4f058522198a59fc43f07792bae5908aeb167e46e459b4ecb894234b2756c4d309922f3274cd2a7266138fe160850b1c7e3d043708eac9c7f3b2c7828d451d3220bc71f52179312193c4c5507da0fa0b8a8cccb9f1e833aac7a083271e2945fe28584c8a08f14cc1fe84169e6715ac78683271e72350c1e58f3c9e1b349c78483cb1e1932fe65f8cea9e2f3c6c79886e11e653ab67568f17064e4402202d06f08092d46555904715612d2e71e8d391dfe3b144178e9295cf2d2c5a784e316a12b8e5738ae320862b928abcf95024e0afa881c6130f8943660cb906aa1a30d6c96d5097a6a24d2a83cc29b049d40a6174901b82321a227c2c127006d3d3e06d83bc895b12e425686889e5302544674e5d851e087a707c9d109c6275a6dcc0611c1d314e29f8c52985739746154d1d9a3a427c5c74d1d906e1fac6a38b84990f1ac472b4c7b88ba151c80d4c318a623ddc01b8129091d255e47e855b0aaa06e44ab46e98dd23474638853b18f52fa6055915696ff2fa45bf8b9b09c22eda5f4cbe909ca138c5be4b738d362dca615cc2b0a8e30c25cfcc871416151c5004b039b722c0a5cecb9d173d1ece03187b29e0714b49284ef9822a1a222c7c5330b1d3ba610682cc9dcf14ec6094b9f96fa2e9c5d98b9f0a8e0e8c7944e059c0a4bca74dc30d1efd399e18c91989ca327cc26c89fe9c8b27ec26c8a06986730cc4fe4e43861a4402720c99709ca264a667c9fb09ca277263ec4e513e1317e1b8884a9867277c26b8a089777484c17d4ba39c86333c1e78e40965b13348d584c6965714b41c09029092a118459586d90842105c0c08fbb0b152cae29685910b1206047dd841891b7025446d4927a1620fc2411c69b18bd1d6606480c7064518562cb8614889f113c129892702623f9c0ae875903ae4b444114759889e04c47f3815d02aa094c493852d0de2490c5878b2d0eb2208c0de8ba311aa12543428059257e444c1858b2a9747113c0988253124e3f9c0ae86f124862cb441181bd0eb22c3c29684f91776094c09882bf1fce05544938685257e0c2c1688b2b8d7a31cc41a88410b2e1e945d1832b19461b5459a823316552e8e5d184a717592cb622782530de2490c587852d02623f9c0ae89270eb2478c41181bd165a235424a868506de16e440587a5257e0c2c5c78ca313492cb622781310eb2094c3789243161e14b427c8b2d177720142494b2d84a6249c0988fe702ba1bc4921882323c6055434292bf06162e3c5968c26904714b40c8805110452cb62cb81bd0b6a202c3d28ca306562cb459b86d50465208e296819101622f0465844a78d3a129a3acc2530de2490c09882bf0eb223543428bbb0c160bda3ecc13124111d6627d82f6889f1d643ec82530dea113c86c92431046094c6088b5708b2147c619482384a61bd44114c338dea1a6464686b70a6e40825c6c69926991d6622787d90eb230ca589c51f18211d6612986f1248643445898b8d0d1a0c143498759182130ce12986f11047490c5fd48138a6e337a3ecd369089d1d6628f9216889f1f64769844f184e1d643ec8ed3089e204c4118bcb06e23942411c7d91da6113c509481384a61f64769844f1046204c5a9c1d70a5a13cc91c4813961e1a3458a8b8f060a4dd441547598fb23b4c4fe844f84a6)) (q (ReplayFast.packedGroup 6 0x2b629a5c5290de232426fbc45709b237da99fc6950c9e1b8a998c43b080142d618390b4a65f26742718996a64314bc2105309a0de196c31342078616081c172530790222172976c64d14e54ba623384cca5bf0bbc15f52dd85621bcc1a552cd80b206325f0c68d17c14afe3229222a563019c17e8117006d24de13689368483090411b8252a55f07740ed852b06854aa607a844ca50305ec0b150e380ba438a3c5c5e71b4d0a8e07a82a3089a1f4c3c55247884e127496f522f885a0d541d34d918ad2066c6c8522b822e34328aec1a522b9486e2cf8628a4333b141638f1aa3d703b403951a98e2601c28ccc5a51ecd41e683c82eaa3130fcc313490d812a2432898c6230805440e44a90798a7e2232833c52309c61fea82ac53b20e53ffe03580691d7e12847634feb80d2019c34182e89edf03b4075832e9ecf18fc90c4e1d8be639726e1c52b1c3936662138d98991b14746e145ef8a6e17ba1ffc63907fd163e055858e8c2b18cc30a4c2f8a5e30ba53fc6f5191929c653f8a7099cb04446724f5980be419a7abc19923d5106e02f933e8833106c36e84189e67065c0c24c9387aa00fc03847678ece1c4c0378007042920ce6cc83cf1f9620cc00a8005192534b60428d2c9e5b012c80a4f298d1a48aa157c68d103d0aa615782a901bd3c8602b8feb02693c5e024807a9e23200c2dc4ee780ae0e4a76ed21b0d713a661428d049caf071c29285749c5714ec8064dc1888a3cd42aa441f8116024420f4d1da4b2105a651c14918a7133459f84ca973b05241744b73885e143c990491985aa1a22489c35522052426342811c90471a4c41145f18be21a22374c1d723d100a610080288c330324715438fa5da314c633437d806e057c17e436d88ca0db2164c6b10c31011e17e81ad24b900a62fc802909a61ba43208047026248d46d0838f1232025448984dd1219011e01486411b422f445ce80290dd2011c129890916e60df4732893305912426484809509c6244a5cec0290c822e746d08bd0973b19046d080291c3627825b9c64108412d2e22f9280805300a4471c6411b4100a60148b730dd2011c098818f032206a499785f9071f1ba409891db11c60dfc0238191031e2dcc0d4838f03fa455c7ca8f771862045c17b850925aa1ac41de855b09a1238e1bf849308c63e521bfc37f08c2124a1ffc6590c510b6e3568e568053094c01489190bf224cc0238b730dd20b6c28582031cca190436f82c911c619c4334842119722e3c92c83ff18363ab47738f571ede3c547b3829b078e2aca471c37d11c524ce046808f0601238e1c9835d0cd232e216dce6511c624cc16d82c8926719042108b1485b70df458a42c98406167c3208037048644c4314402984a617e4014418d81222d2a014c6e90c82011c01485c7084100a62cf86410dd21b7c334862916e624cc02385c70a1632e40148e650406090465c925907e637bc04786bd10821e9441a8f7d0b3e3e541ff83690d123a6475682c90d6601f465182db06160be416a901f031a48bc5ce42db97e61af442087a50d160bf478b815505b634740de8305066242dc6fc824d1b9237041e38aa89947328c79082d51e750b262cf890505913ab62ad84a31d5706ec17e42c989920b2478b82bd0ee6064274cccb907e61af441c8b0b24ca2c32732c15f024e063a704c5230af1347668e8b869b6b030c06782b699473d5c3708f5898b3037462c4ae384fe0a1431449338dd219048d446e995c624cc0bc8b730a5a14cc36d8db5037a19042fc86730c9a2e3c58a922d0dd24bd46514ae38bf22dcc36d852d15c636d4320893325aa19cc9698e2b0cc536d6296893316e6040471f81e297cb08345d54ae3926605e45b986db0c820bf4180830b04823ffc8c48672953f013403e493397ca2dcc29685330a621b6c023816504a6382454f8203057e01f40be82fd0602090457183210ab6023c1858e090c8219cc081864d253a46ec0358ead1efe24ca571c50b0c82171c339864d1b6a2dfc5718bd09c870c2c8804aeb8362053a54fc6db17ca14b41298e09008e390c101807d057a2bac0c482fb011a057412088830206037a16dca9f05b62e3a721cb7305ed2b8e7218ae29c7f036482a4be596e614b402382530b3e3e7c5f28283056e030c0628759120a2bac8ab8e3f0a5a14c45e6850b008e05941ae8db59e4234e47968d1b1b692bae2cf8533057a0b540c4868905f22baa5f2c52d0a622dcc29982531f3e167c023816505f6023c0f8827f056e031406380cb0ab6399417e815f02fa00dc15f82f7120a2f9471f4e6f93be275c4e8904313a92f965e6850b06ba2e7c5f24e658046100471fc66b1971316606582b696e719043798c590de619048ec8b729aa7010c6a94b738de6190436f8b7302f2060c6e582be9c13190432d906f1971372e19a82fc9b4b156c9544b7384022dca5f2cdcb1ada3d5c68d8f6e97b73b746b082251e212dce12986f3008e2dcc8c28cb90cb62f6c15e866b06992f6e04786f303120be44418ff896e7142c2cf85330de617e45b982bd024e0d241a6831906360ad45ed80298052035c2004bdb81223e541ff86fc96e714cc2678189057e05740af84a305de053426486b30d120da42344b4b86ba00da46dc13f001a1ffa0c2c107027d011e46d86f3064a011c3209223269e36841018531030e) (q (ReplayFast.packedGroup 6 0x514624b84a12869513e2618d8ca89b417c6bf48db8f9a1f2483688daa8970f9c395544987ce179c94483bca88f007404880c31b0e01ec6c483e7232a3612a22c06501fe037aa21c19904de1ffaa20c08704ea420aa1ecd7f05ae35e2948d0f1252150ee6bf82d71ae54656a1c80f300c6109404491951afa4e3ca1d87cd2106066c0cb81951b1a35cc6ba811727fe43146c55195a87a36348f28d8301fe03cc21281eb1f52362c00f91950f9a41fc9179247092e35cca1fc1b9029d50f607984250ad6112c3e6907f245e12640f58d8aa87741fc91784972876065c0ca8d7315d635d2a1dd38f00c6022421280f30ffe1f247ef80f327fe362a9c7c26904d609b41388d7b1af24e3c6c75439878e360c02683c500f950de1998d7ea86b054c6b954338856363aa18c2f91af550be0d68412a85b0cf46bf473d80ca43dc87f8d790e7a35eaa15cd4b1b193e9e077807290430f3c1e683c71916362c7d38d828f7f188c3314541841e35e40f780f50f7e1f24410907f0fe610d403183cf08a215042e48def1b5e35ec1468dbd1b02068c6b98221207f0b5c6bf4541879e10d441490e9075640fc6c385411f7636323bcc2770ef14bbe13f92ee86d310ec1b45429a6fe509e1688d7e9f03021c7c054259af6508e17c8d748fa33624107c27b0b9a10d407a941f19163f7c7d58d8b1aee4ffc1e687cd0fa241fc3f983a90756195c1a78355207e12643078d871b1a10ec1078402a843173421a907f0eca0ea400b810ea83f03d413d8225079e32aaa0ec4271b11506e307865683cf09b4030902d0e5a42240f381e90fe6091c6bd865705f2183c9725419890a35fa954cd77020606647da8d809deb000c0078ef4a4570f8403d47698ed235ca107c1bd032e06546b98d75041e48aa8e8d1d11b02067c0d18d751ae648ac0ea84a2a3a310ec05a80bb1e0a183c311844d1af647443e54fbb884e3eec3df87c925513eee13884270cae183c7dd83a920fe505e3e692a89f770d3c7dd5415803235fa81fc01104e203d421380630e49389e6f78d7a9b7f0c9c6c04ccb836e05442598d8b079a3622427d3e71e0900660c9884f1aee1dcc08b81511aea067c6c083350eb20062427c19519a635d239ecf9f078a47946c183e71b0a36fc2e68351207e47946c180ff010e09ec03085cd109e10d41a882c10e7a35dc6bf8ccb1b021cac1e283a91c4e3622955c3bb098644363708d8c9ea344342684e378bba38da70dc3df0b95383e32192aa9a9f383c6a783cf1ea1383e1e383cb1acd2f465e88e0f1c36504e27389f4a82325944b584e312e5503e15f8dd380aa04d26cacd951ba5503625a84ab0d11502e25d84c1204517562ca85d4a8134cbc4d254078d62132aa02c533082d453e077914f26a538762208e1d0be600d41e154038bee1832a00c197093a050a9ffc42723294ff60838f58a7f710ac8d953f980b20e626fdc0e31bf54fde9f9844ca7eb4d4c30993f38f961f041fb53f18582213a8d9c0ef23654fbe857844ca7db41ac20d93eb802a0e9a9f4c30103660bea9f3c62106014f964c28979038e25629c9c1712549102e2059392921f14ec48753e38a4e2fe29f0c45f20254f7622b84d908e949a632393dc9baf1bc493447638ec6375a9efc4f924714f76297838b083d4f6e27c88d4a7b3022c047911ea7af192c7c953d588ba144a9e9c2011b694606048808f23014f460b481cca79f12241cb53cda0fe0ea2713c7b91c4d498e27e9262a797496420e4ba78c8a495a529ca530a4a14845d34c97992e099a988c43d08014616047809123092a369888a8d0a4231929e4c2bf00aa4eca9e3c3090a4a207a9e2d0dd06993e367c685b6a7870fec31353c1866a33729dfc7af0fc5439e873922ea77b08fc93e47a98f5e1ea2980c0e9260248ba89fc595227d4eee0778c92909718cc42553b98d323b729dbc4e3142d4ed635782eca76708fc1218204979f1a8c5e753b1895e3ef21b4c36908114ebe17282e9036e40a495c814ea2d700848b553ad81fa0772785c3d51e154eae297838b09194ea664380369d33110c74c4eab836a3aaa9d3c0ed274d3ae613b827304d63ae29d3c0f101ea33ca662c19d032a33129d2c53b25e549fe29681628f5b0d4c1fb87ad06e9357e6af84e524fd4e76804852909da4e6602b848c9ff733dc22b8ffa87ff16941ff4d95a73a4e646ca53a3801203bc03987170fa610ac95453a18a62124a641c45f19054e7e32c91eca73b05bc6ca539b8d0a0b92655c4351955395607180729c4f0664079872e8dc714ec7be87e91c4e1b8a6f0c52f0929367e3478527103d365e0dc855e82db365c0b681671b3d365e6cb816f1ca9376e011807a9baf362c6eb81691bc137566ea81691bb536566ce81671b294e660b68e52a72f00bc1ca5395821604fa9c9c43b259d4e460cc870aa71f07d488542a584d60a929c6c5db0d114e2e24e84e8a71300ec0384b4d8d321a5c5a65383803e4e0a9c3c033003e18f431d8394a70b00cc0b14dbf885610d46df538380660e52859c197216604f29c0c6ed0b2145c60799170a6ff07d4143821ca1430444850814c95d7045c575537d88720d8c1e1537ba2264dde1778055057d4dd68fe83a926e3004400b902ca32b0f348ca521b8c76486a9aac28f04451e1e076878700e54d4e212844ca6a314948ef4ad989ba) (ReplayFast.packedGroup 6 0x10d413b808708360eac696c5cd1bca35e21d5c08704ee10d420d80631bb61cb4822872f0f720f3c03b9485075635cc24b8de51af24fc40a8441b80c6376c39690450e5e1ee41e780770b9220a4a4283ab002e35cc24b815105820864a1e423184ee08c2117c41b074d054e1178023198e35f49c78fab1aee03c41b18d8701120d6c6c18365006601dc6c48419084a3f7c6c5857107a6112c48187c90ffe065c6b9918709864a3c0a9422f887e064e1dd80b989763f1a03bc077191602e41e2947a80ef02e41e28d891bb608bc6c280771af2036c1ec83d51b16360c6d391f7194a17242ef8497096e36346c78d73085e09eca308d2d1b0206cc6ba40b99b12376c1178d8500ee35e405c842b085210946c78d8d1b0e06e40dd81b506c635cc6c08d75058e064c645905d1f961c4c48dce1b0363324c6c141939b1202e42128d87085236341178d850326362c1f293b0832701dc6bc8d89017210a46c681bb1b0206e46b981af1aee06d494a8ddb0ae247843a1810b8fa6114a05ccd89032651cc6bb80b91b0206dc0d981bb1ae64a546c6810b1b16126c09f948b0e85042e48d943a817336246ed810b1236322c05c94731aee01dc6bc8061032609e40d88d730372430c6c641b180ee35e40308d891bb602e40c9827921061d94163821900263d6205ccd891bb608bc6c280771af2036c04480850172361c6ba8363036206cc0da8d731b023634a30849709360eec1f28d8a923736246ed80771af251a40428003001a35d40d881b31ae6360448d91e0a9171f4c68a546980ee35e4a458d8f291a09b4a34548da916363c6c48ddb021601dc6bc819321fa0894a34548b9b12376c1178d8500ee35e4030819301b609ec8418711192601c46c18039000a0d6c1ef85c70776450c1ca8497207241aca41c4b71ae551ce6c48ddb00ee35e40c981ab035206b4a398d72a90335f4970c66b1b1d376e07780f325c1042e2e4822f1b0a042c64583e71bb550060f8904f84b209126edc22f1b0a036c0638ddb0779042ea0080771af209e4108820b1b02413c08554018b9208bc6c280db280251de6d38d82a803362403b8d7900c2064c01f8c9328ee1c3410687390ffe02140068d75027a06c46b9422f9b1201dc6bc8061032608bc6b981b7036206e40d58d811aea36346bb8279010a03cca008c8b079e430aa3ec07100120ea2a00d40128f5464e1e39192a80336241178d73036235d4042819300ee35e403081ab1aee03cc0db8d8104f206e46c683c5218508be6c4842700ee35e40c994011aee03cc11784a11b1a06ec0da94739b0235d494a8279058e51f2a1dd43b191508be6c494011aee109c0798833191608bc6c5943b818e3d72a00cd89084e01dc6bc8fab035206bc0d68c8b1aea36346c080ef09422142117cd89084e01dc6bc849d045e35dc7d581a9035a322c6ba8d8101de2142117cd8901e651cc03b8d79280208bca1d442f886610bc6c2547b818e1caa217c437085e363c6c383630b95413e8278074a8ef01dc6bc8061032641840428d75036206cc3b48d80a8770b1c6c0542981e203b4970cd771f56322a117c193036e06cc0dd8d73252a08bc6c6410b836e06cca3d8d7280ef01dc81f948080ef042c03b4729a84e3602085d4810582042c6c78d73018e03649708d850e52172410f8021006a522c03d52e181b24b5a86fc5e7043d01de6b9807721bd042ea4680c700423ea408580771ae5437e6bb81ad1b0206bc6c6810b291a51b2085cd77035a06a40fa830280ef01dc6c781ef291901de64580eb0326521ca418077000600147ac8271021651dc6be407780ee520c075819321be01bc0068deca1bf017403b819301d6520c86f90611aea09f40d98d8080ef031c06c942925c250eca4880772851524606c821d0042031c7d4942880ef01dc2e485e10bce363c6c28729818e3e746c182c11f5635dc6c4843506a203cc1e38729075236043da81b303763f2c94a915d1b1901de06380d900ee087aa47c4351b1d522e7d58d7707de3e74a248d8b1b0636146c494011f9a491aa14c0d91b5e17846c7948b0bc2363c2f38d85086a322ca4094291b1a06ec0d7810b1aed50a66c284a11b1e17240c982c102861d0c3dc9485075a01b400880151eb209f413b94291b01523606c910aa91735cc0db8d8103724432a44c5290925521e2158d88a90b12841d554838582520606c8c88a8ff0f3c6c44729832609f421a8729094236340da8d75252a51f60428f588e53106c6f58087002235ec1d685c91bdd042e64580eb1b0203640f792d71b5e36142f08d8f04fa10d40858728a8f741746ba47299aea06d4886410b821602140c980d90e5151e6160821ca8ef0c84818547588820f0aa14d4291af551ce9ff87d30e8544560809114a8e310941a983f6a8df44346c7546d8dc2363aa35c6e11b0151a63358d7ca8cf0a442e58441005e037aa32c28f1b1e037406c86e128c7157c6c643b79b1e10ac07a85c904d2037424b83b3076e35cc02f81a328c235e414385ed1af636f43f986570c264a6c6c354618346017c16392ff210642343b2801304314bfe006800f25fd4aae146820f1af10ede1db92aaa8bf1ab406e84cd076e3f1aa2ec07b1915516e3968797058247baa2cc197033235cc16e8d80a8af413c0a150d78fa6435c2ae545586663372a29c14d1ae5)))) (q (q (ReplayFast.packedGroup 6 0x51da16fd48700c250a40cf80c1022e35d40428119017600cc3968789208a0b7c6c083f919163eac4298d7687f3067c03081171aea021405d908301820374019807707f236142e694211fba0f4416091591b150fe626183c3077617241e290fc85bf03741448d7b03d2043c1fc8d84833f030406e80c9022e35d408c80bb0066009401580b5034206540cf8d8d1aee36047da8fab1a320a346c78c8b1afa35e411283f91b0a32ac1e88d8b0966365a060c1171aea0464019904f0182361416f81a11b1a0fe62618fc507850b7e015802500ee413c06f8ccb1aee0b3c16f8d8f222a35f421593fb01c248b46c083f91af2045c6ba80850f0a079a665c2df1b1e521c6654785818236143c28d87209e045c6ba8085017600cc2e4937d077a12dc7f18da707ce362c6c68d831b1209dc6454ccb822e35d40ca8085017600ac0128077209e037c07083f91af2018439787d3018236143c28d870066332c2e4937d077a3f8c1e28d8d1a2a3622665c3f91af2018408b8d75010a02ec015802500ee413c06f80e10e5a1fcc3c28d8705be363c019941b0811030616f8d8f27f600ac0128077209e037c070922d1b020fe46bc8061022e35d404280bb020a173421a93751aee06540608ccb23fa40b43a58d8d002e0eb42a3815aa6eb03847d582cf104232ac645478585be363c218802b004a01dc82780df01c20fe46bc8061022e35d404280bb020a1e146c293751fc64fcc6c6537585be363c218802b004a01dc82780df01c20fe46bc81171aea02ec082941928c51e1616f8d8f07f235e42e6937485bf045c08c942d05be4f9c34442dfa09e01dc08b922d1b0250b4a1c8d8727f600ac01280df01c235d405d810505be0c8c1928ff71afa0a9c3c287471ac63634262917aa873188c180542da09e48b46c081191c6e3c129bad3fb0056009403b904f01be03849168d8107f235e408b8d750176041421694191b1a332c0ca8d771f560b3c41086f91915332e0428fdd26ea0b04665541980c202149f953fb8056009403b904f01be48b46c083f91af2046401993fb1b0a3f1c1f38c8b044a50629fdc02b004a01dc82780df245a36041fc8d7927f6363c3e894199afa35fc16983330eb14fee1fc8d79209e046471b93fb1af6198c33586231afa36246c3822519163eac8ca8d76a7f7045c1168300a09f045c995904f06014fce0d080c10e96358a827d22d1b02413c6bf801985a60062827c42307f235e403081171aea021405d80c10e5a1d2c3f993f11b1e4fcc21c8d850b9a1f446be941b0062413a9f9c1171aea021405d842307f235e403080c10e964fc46c7908320fe032c082801f1b0e358c6c6843f1b0a36242e6835521d20ea464583c500f54fc60828443087a17c46c653cda83a36129c6c4291b114cae6ed8d88a45b045c91643f9a07e0fe22fac5ed0bea1a22885c07702a21d26356938c8e5300c410f43f98062087205dc0bb04d200c41fc821c8be3358c6c343f981760fe46c7827d0e5117ae1e7943919150fe605d82690062442a05fc5eb0be102ee1348025005600c403b8d7904da09cc6be8d7b279a02ec87d8244817735e41398d7b04f2360417c80330056009400f93cd04f6363c0188621017636348bd84671cb2131408e40bb9af209cc6bd827b1b1e188c6c3860f04f2360417c8d7504da35f403b802b04d24f34a228c8b004a34646bb8d89017e02ec08280330ad6143c6b187490e9a1c443e387f507f2153c0048355092e361499583c508254f366bc827b1b1e10f46c384411b0a0d542218d8d04e635ec1368d7d04f2360405f810505f235d42878d630e9a1f1c1fc860f10e14aa60d3801905a6360294dc3c50ace10a46ed91aea52b496464585670852376c1ef8d831926417638b87d31fb5389e0d281a1034e35cc6ba94191b012f8e03b814e84ef01742b384291bb61ffc3e48fda83ef389ca058d8d03ee50346c585671b1e07d46bd8035004209dc1de878b078a360c94d87018856361c82e861306a64fca13bcd8f1af609dc0438ddb019610e41d88d870c5e184ca2e85498ace10ac02e83d917c611442a487009c4f00d41e1937d28ea0efc6c38d8f087e36342118e26a187066c8614e2787c60f9c1ef8d8b1916360c2b383531fb61f2c3e083f703e238763098d7a8437086c97d42c58346017c6ed9295058a1c3438887af0e72050c09e8497001a00548f58d8f1c3a361421388292882172471342c59bb6324c6c190f100e20f141e783d91b0a362c16285e7281a0efa94ac1a300be376c0018009000a04f43a1906d1bca1ee42e488291b0a17cc6c791eb885609f484151e1844a47aa696cd851a5a36141a88427078a0ea483f87cd1a29461e6c18d8506a2109c0318091078a376c03b843b0cd6363c8c38d7723c2019407f944521ee43fc1418d791af636042e68199279a51028f0c66b1b1e36146c18c8b23c234b62e48d2ca3c3109c6ed91e6a30f01dc7d5810107e21604a1681e29b7f376c6df93ff1b0936fe1e28dbf1a2a36326dfcd830ae20f9c6df8c8b1b1e00fc9fd4dbf878a15c40de8ddb088201ac14a83e70bbe369c64581031b06324c38987170eba1f4c82e809125523ed46df81cea0bb376c6c384250895331e2208077050a511400e8cc6883701dc39a441381d601c21d5c3ab034e066c6c08d77286e0a0c03b84128757) (q (ReplayFast.packedGroup 6 0x10f42218d871b1a362416fc355094217ac1d3415782aa0c040608d7300ee055448481171b1e35f40a08157016e35e41638d8105be3634015802501be50a40ce80bb010a017c15087270e8e041496986230be10b7e01580250066007c018884f1cb245ea150cd7d0282045c6c78155016a3614012802b00ee108c21680df1b0e50e49694157816a3614a0e8d7d02ae3604a1481171b1e03046b9819d010a02d46c280bb020a423424b84a11b1a110c8bd4157828250a408b8d8f016e35e40608d73033a021405a8d8500be02ec012802b00ee055c39388510e8e125c2508d8d27e2079e5e080de82af02d49e64141a852045c6c780b71af203046b980b51b0a0a441458d811af60b1ca0e8140822f02dc6bc80b51b0a079c08b80b71af203046b982831b020b1c9958156822f4cac05a8d85016e35e408b81e78fa235f208bc0c11ae602dc6bc81571afe0b1c6c081170835055e05a8d85086a03046b9819d017602140828f58822f02d46c28435018235cc0ce808501760414160932b1eb102de01880b7022e50a41508d7c822f055405b81570062079c143828d050235ec6c08d7d022e05020f3c0b70e51055e05a8d85018200940158077084610d42198d8f1b1a0a3c06f8145823a119c5e040b7806202dc1469427043902de99585c90bb6178405b80b51b0a363c21a80c102aa24246b9819d010a017c05d8105003e009401580310e5e42343dc8497094212746c68d8b028a35f485381eb1b124a341738c8b1eee1b2c87485071b0e0fa48c341458b9236042f08d8f0bb602dc05a8d85086a02d46c280c11ae602140ce81050176423424e8d8b0942363402f872d0f2e1c9c3a38f57062a055c6bb832502ca448a0a0c0b51b0a03046b98085033a041405d908d093a362c2508d8d00be1cb43cb87270e8e467489b81651eae0c948918d76816f02d46c28d8f086a03046b9819d010a017c05d8105006600c403b82c105be35f4a14821d26fe1c9c39780dd0e8e1ee409084091b0e0d546b183ad220a363205ac3f9191605042e480b7018235cc05d8033004a00ac2fa8d79058e36040a280b5034a065c0ce8d8d1aee35d421f811b05f234646bd8d7d03d2089410a90590e1a1e1403a4145818235cc05b85f51af235fc1638d8107f2322c0a281410b920b0405d80770e82079c3b3c7351af9079e0608d7307f2322c0a281410b9202ec0828033285208940f384410ece3f2c09f849707760f1477a90fc83cf02eca148145028217241fc8c8b044a3e046bd80c11ae602dc1638d811b1e079c04294228e830a0c1448d7d1af650a41128f808beb179c0a043f987ce007c03e42179b1210a46c641458282362421585df1b1d05066c4803302820ef41e28ddb042e322c0a280bd07be360c64983e58e2e1f4c22643039bb611320a2c03302820f0c06082171916376c24b8d73020a04fc0a28fcb08561c4c48d8d8e842f00cc0a083f8828b00cc0a083bd078a0f0c24b80c11ae602ec082813f20d63f2c00191a8828303046b980bb020a108c21f84391b1a361c6c481a50112376c8358d891bb603046b9805f084610fc6c681a5017610e46c380890ffe1c34019849709360efc6c583dd07ca360c6498c8a816f02dc21f8d8d018235cc21181a51b12376c08280bb0872361c0448f58816f362401980b7077a17241dd80bb1bb6085c6c684af1b16054c645830302820f646be87411f96051482287131af201c40038218860700cc05b83bb042e36342578d8b017605043a08fcb208a0f6438981b110a635e210bcddb006602dc1de85c90776119c24b80c11ae602ec08281a50852423497f85f51af102de10b8fcb0e2632ac64580b71af205146be8d89036350a4649878b1b050516018814505020c0a05bccab1916085c7e587130e8241141e280bb10a606c46be80b7028932ae10b87430fa63eac1f083e51aee36246c58dbf1afa0514663943283630f7c0d88d88907720ec0394853844a478441dc0070425085e1e280c11ae6214c6c08cab016a02f40d28197028a36346bb8d7d1f56322c41d8d79044a050410b8d88828303046b98105092e050210bc0bb006601dc1e185c9042e435c3b5483b851a20ea655c0c11ae6041409e4853818235cc08281a3027905160608d7300be02ec082803310a60a04141827f1af236046bd81a3010e051499590828e7f1cfc4764853818235cc05d810500660094015807701be51140708101191635dc0cb813d1eb23f2c04280030e2635d4038811b0f0920ee015802500ee037c0608d73006206940cb819d1b1a35dc6ba91f10bea087a181d4871b1e17cc10f42df850200c4a3c419f887e1104a374145a0da1d940a2915111d9054621f84391b1a143c6c34119a11a045e1608220821f078c6bb40c18182043c6c7828b022e0a44181410f8182043c6be8117050609fc181410f821e35e46bf811900620b5c8858220821f0304064801f021e08943e88c8b10763612087d429033e030406e81171aea021405d803305be363421b810f19161f446c281510b920fe61f383bc82a33eac6bb806128521cb43c48f811af60a244298d80821f067c03081171aea021405d908320fe1cb4822807707f236142e6810f1fba005c16083ad092e05421fcc19f022e35d404280bb0182037408c803307f21e161e28fc687f343f487185c9007e) (ReplayFast.packedGroup 6 0x1cf21f7cfab1aee361c8ca83ef1b090ea618a8d7d1f5635dca2380770836363c1d483151afa47946c180ff1f5635dc696872a883710f4142944487f302d45f143ef862a35f41d4c0ff28950c5618a8d8507ce1cac092807d019612fc0118fc6862b0c546c1804d809a45e218ac351078e109c6bf8fab1aee02d403b814f029a410424b82c11b020e9c3da879523dd08be0cb849d045d083e21383c7228d079e1f7842703d640f40f38d7d1b0641fc1e3941683cf109c395903d00fa03246c18021078e0d4410f85c9075102ee6c28d7904da018c6ed8423019602d403b820f1b1e10f42218d871b1a02241aa85eb01761cb43ff9083208a1c3483f83a728a212641608d8b10763d7464540bb816a01dc0cd81a51aee35cc7d580bb191648bc3db87b9208a1c5c0f3883a854307dc86f41b185be10fc6be82a10786125c261940b1ae606c4386873906290eb66ed828d050e0a3c6c08d7b1b1e068c04391ea862b088410f82c1051a050c0d18d8085430a846c583d91bb600d41a783631b0e10946f78e5d1af64fd46c742a187c64a1a13acd7f04ea35f41508d8884eb09d4043945901d60b04034805d016a516c0f78423075a106c03883151b0601641fc441b884601a405a8039007e360c1fcc18d0f16361c2168d84875b1c343c891ee862b0f141e583d7085e36146c58d8d0bce4a1a16fc9451b120b166bf82a185820b5c16882d91ae60b146c04281844a50a4388807483cf0b040a64145a852114209ccd83007e0f64112914f1b0e1c5c3e987150f121c3439c83d9044a09b4a148077087249649be8da7092e360c94d8d8d098635cc0a08d81054e0c9409c81452336050a0a2c0bd060504e601f870d20b21c3c1ec822504da50a402e8289052235ec6c78087207610ac3ff93a3027221a20a0cd7303461da208ccd8b07a2417c4a08d8105ae35cc24e81a327d9045e256814e81830d6c70d40bb816a01dc8c740b78336349205ac0b51b0a50746c480b7050235da05bc2a1265602d46c28fab1042322c05b87b90e2e01d205bc0b51b0a04646bc8821005600940f38d8f022e363474c8d7d05423eac64589370b9203046b980bb00be02dc0a0932b028a458403b844301be48bc1d38d87002e4742150c1e71b1e04646bc81171b1a009401582811aee3eac74c8c8b044a35f2140c1e71b1e051499580b7018235cc05d810521b1079e99580b7016a36140608d73003e079c6be8d89050235dc4198fe119150a060a081171b1a00940f38d7d1b1202dc0608d73023235e499580bb016a36142e694611b0200ac6828339104210ec62c8d551b0e1edc3f982591c3a195a0f3c0b51b0a04640abc7d11af1050605b81191af202d46c280c11ae602ec99581411b1e1734a308d81050635f49558d88828302dc08c8d79018235cc05d810505220a2c6c08d7b03460b1c88440b7a65602d46c280c11ae612746c58497023235e408b8d8d004a00ac05b8197034635dc6c08fab0b0205046458d8f02ae3624a0f8d7d1a0a0ce496a415781ba352a05bc1191af202d46c282811b0202dc14182911afa1f446c740b7892e079c0608d73023235e40ab8d7f05820a046c080b51b0a12746c5805f017601dc8418711054202dc3b3822505bd02de08c8d79016e35d405d8f8128610a8610683a300ea0b7a0abc0c11ae6125c05d810502ad0a060608d73092e04646bc80bb020a0b1c0abc1571b1e05147ac415782ae04646bc80b51b0a03046b9805f017617340f3908320fe1d943e882191afa005c1d48d89079e437464541e7822e3634012802b00ee02246c3843b03cd055e08b8d8d00ee03742af41198232055c1468d81016e35d408d874928c9046608b8d8d02ae0a1c6bd808701760a046be9429018235cc1468d8103460374082803100ee441408c4157816e35d408d8031043a087c2ed928c8283110c6a541178062045c6bc8141051a51e40a080c11ae6069405a8d85094202dc6ba80bb020a4cac8468087286105069958d81016a361408280c11ae605040d284a1017642340a2946c8283045c6bc82c1018202d429b80b71aea046c0188221043a116ca324117818235cc0a082c7022e36020a0c0b51b0a05046c785cd018235cc0d284a10176041499592ff2119045e08b8d7d016a36140a08d8f0b9a055c03b82c10e6a35fa0abc0b51b0a03046b9810504fe0a0c6bd8d81058e1cfc8ae414182820516019814482834cac0a04117818235cc0d280b51b0a128405d81052852045c6458fab1aee41ac0438d7b016e35d405a8d85018235cc08282f91b020b1c8ae879323dd045ea1480c11ae6069405a8d85094202ec0198225022e17346c78141028b021c0448d7b0b86361a0a0c0c11ae602ec0d280b51b0a1284082906a822f47f49b883ac816f02d46c280c11ae6017c05d8085033a02dc6bc81171afa055ca1485c90282363425084330e5e1ee4a4283ad078a005c1a8902d1b06089454f8c8a828300ac08b8d7d0282009403b94290542037c060815502890b7e7ef8c8a822f045c6c780b71af203046b9819d010a02d46c280bb020a4cac6c484271afe3b2c7ac8d8d05820b1ca2a8d808543045c6c780c11ae6067404280b51b0a017c05d8423087a110c3978d871b1a36243dc82de82af045c6c780c11ae6067404280b51b0a017c05d8d7d28520a8439787b902ae))) (q (ReplayFast.packedGroup 6 0x1dc1188151077a4a7406f83bb1b020a2c1db41518eca0044645805d021e50a408c81171af209b405d8d850872361c04487270e8e089421f8d8d1a4a1e0c153832501ba07a46bd8077033e360419182c105f2084c6ba801302a2056a0cfc0bb033e36120f4cd89023202ec6c2810f022e35e4136801119160894a14805d010e07a47c08dbd210617248658711045e360c1ad823124b24b646c392e31b1d08c60088c8b021e045c6bc83c5050108be01f83d51f4d04666c4938d1b1a043c08b8d7904da50a40088c8b044a04640a08d8101763614035842b084a363c6c380911f69085e2ef8cfa823302ec6c280b500ee053c2618216817736241ce810f022e35e4136801119160894a148077283e02ec1e784271b1e04646bd808f0516037c0338d73046221941174119822e35e40088c8b021e0894136842728520f3c37c85c9283e363c1ce80bb03d204646c08f050502183c3ba8234846302d403b819d032e35d46bb86690cca11b436f422f80ba435208cc1171af207a404384270022322c1e7810f04da0894a14805d016a01dc08c908322c21d9424b83a904250466213801119160f3c08781171af209b411280b500ee068c6b9811904261dac82c870d23c200240a7849723a504660d183aa822f043c0088c8b046209a41478287051a363c6bd8d811b1210ac1178d85079e150408b85c90cae1b843098d8d1f76361a08bc0111916043ca14823104d20a3c6c782871af60a346c08d89045e361414a81170856021c03b894104ea35dc6bf81190d96183432086fb0ce6161c0f1422f822e362411882871af60a3c6c780dd021e50a40088c8b0f16179c6c19259045e361a08bc23104d20a1c6bd81ef1b12021c0678069016a09dc6c28117050a179494842778022322c2f382770362363208bcd830022322c6bf8231051e363c1438d7b051a36041e28d890856037402e839d06a20fc408b894104ea0b5c6bb8d73075a41fc1d38497094250aa08bc0111916017405a80770b92176c414811720fe0eb46b9428580d202d46bf81ef12820b6494842319b12043c0088c8b00ee08c46c284271b5e17242f08d8f04e235fc2a0905f19120b5c32b8d811ae6183c37081a31b1a1c146c3843b21c908c62f382a10bce01dc22092bc821f00446458d7d0462043c6bc85e705bd043e6c48d7d046201ac03b841b021e10ac2128d8f1b0e0a1404880de821f35f49708d7d021e0fbc6bd82731b12376c0088c8b00ba10b404390830eca23b4160841b046201ac05a80770816361c04880df050610be6c082c728a5102e6be810f07de35ec1398d891bb60044645805d081610b620d83ef1af607a46bf8d7d046201ac0878077017a0bec141833301be19ac15b80911b1e091c6c386130ef1106e1f78d7b04e600446458d7f1b12376c6be8231021e0174211843f087211046c68d871b1e102c95481a51ae5102e30980871ee10fbe0088c8b1afe36246ed8d7d046201ac02e807721fe4bbc3de843f0872110419e83331b0636346c38d8f1aee36041ea808904f6432218ac03f07aa453a118cd85021e00446458d891bb60f3c2138231062a361a1d5c2c1282a35ca1d4c2c1058e50d2118c23100ee024487b8d791b0a043c6bf83a905623fdc19980270036019c6c082051ae60b1c2fc82ef11dd0ea63358d8f1b1219bc33886df0022322c9778d7b075636342138ddb021e102c8f38d828463361408780111916108c118866b1b1e36241d48d87087636341d592ef1af50ea60088c8b079e376c18ad0e920fe1f3422642318562043c3358d8f1b12316411882211af108c60088c8b04f635fc19e83331aee36040cc87051b0e10ec88642219bca40c42fc937a83ef0f3c7d3410f9b1208849778ddb044219ac6c781f71af217346c285c9021e49646c38431011209ec0088c8b1af607a4309822f1b060d6c6d383bf167e037462c8d8d08e2091c31582310a92432c6c592c9290508be21883d506a64fd2087c3c503ee35e4110866b1b1e09ec1f183df1b12360c117807700d643fc6bd8d8b021e024406f828305f5043e6c480770e0215842b8810e844307dc6bc85c900ee19ac1568d8f1b1209ec2e68d8500d608841e283e307be362c6c1822f21fe037c6bd82fb01221c0419c85711aed08be21f84391b1a361c0448276844301dc110843f045d09de1ef8d8307c6362c0088c8b1c4e09da117cd8d286e51aa110c06b01be00bc1de41f78b9237920f3d023043d055ea278d7282a709c4841401182a6363c0088d8507ce172c011807c80230ea46be938f1b12376c7d58d77062a35cc0088fdf1b1500462138197079a12740fb801127d9054e1d48d7d271e36246ed8fab1aee0c546b9819700be10ac0a98d8502ae362c9ff849d11b5055e6c28d8903ce055a0fbc3cd045d054e6c4842b0c9a0ea46be938f1bb60c546b983e703ee35e40a98087011202146bd8d871aea3ef492c84970b92518417c8d8082a70f9c11081531b1908866c48ddb08560c546b9805f075235f49c78fab1aee065c2b5912883ef0f9c6c485e728924a240fb836707820b2411043a99f5635dca2383ef0752363a1f7cd891f5635dc03b8cc7083636148ca8d8687533e7c8f28d831b123eac6bb83e71b0a34b48ca8d8d230e361a18acd891f5635dc03b83151afa03fca2383ef08360ea46c78d8d0876) (q (ReplayFast.packedGroup 6 0x3840088c8b000e0064006806f059e10a421580131b1a363c6bc81411afe4f046c0400d807235f40088c8b044a00346bc406f802200e4081800e801b00340034039800e521c9704019800e50746c280bd002e35cc00780e10196004464582c11b1210ac2128d8f1b0e0d8c2ef8e1b0786360c24b94571925004ea0e8d850022322c214842b1b1a363c2f981b0801b07bc00780c9043e4b5c2f0948f1b09001e0068007289a35e2003c013001e038401c8d7d00320c948388013001e03840088c8b00de02d40018006803300e46be8013001a005c6b9800f0022322c00c8007033a06940cb8d751b1a35dc16780b50e1a1c5c82c87d300ee3614a0f8d8f19ba0b0481d943080ef003c00b8d73032e35dc1678303001e005c6b981971aee0b3c0d28d8d0022322c1ea83d900ee360a05ac00f002e35cc0cb8d77059e06946c680e10022322c64980751b0620841ec8d8500ef32946c54007807235f400980171ae6003c07080cb0022322c02e87ff210641846dc870d0eca001c24b8075042a0f141d185c90782361201cc013001a006400b8d73001e04046bb81971b1203840658011191601743ff90610e1a001401f807522ce41ac6c183cf1b16125c8fb8d848027003400b8d73001e03840658011191601741128d7d020236246bb819700321ffc841870d20fe324c0098d83001200147ac906b041a125c4148d8506b645ba00cc087010a5092009c00f01c2032c06280c30022322c05a8c9300e2360c1ec83cf0b8e01646c58d852286369c5a591f6801b005c6b9800f01c2032c0088c8b00ba36040d1800d1afa362401c8d79058e004a006c00d0022322c03b8225003207bc6bc4077801e03840088c8b002e35cc6c081a30072377c6bc4039801a07bc00780c90439006600780c90022322c112821d1af100366c080191af200e40068d83016a021c6bd81f50112361c00780c52599003601c800d00060b0400b8d730346003c0708011191636241ea8ded00e100e600b8d730346003c07080c90022322c02e908320fe362401c8d8325ae36bc6c285c9041d00e600780c5018602d46bf82d90071006616080171ae636040d1800f01c2032c0088c8b00ba377c1128d7d1b12004e00c87ff21063d643868765000a004c64980710432360c1e785c91b4e361200cc00f1b12005c6b980e10022322c043800d1af604f43de8fcb1b061c4c6494017821e35e405d81170032003c00b81011aee03840088c8b00ba35fc1698d81033209e43ff808700ee35ea08bcd8907f2109c214944f1b0901de0088c8b001e005c0808d771b1203843de8d83192619ac38b8d8f0fa6521c03b88431b1502ee08b80bb1af1045e0078017020235dc1fc81171b0a130c6c6819b1b1210a425b8d8b0ae2004464583d9118a0064070805d023205141d98ab1169e245409d414595ae2db4450813b84121ffa08cc00f002e04046bb8d8907f2045c6c284b71b1615c426188c51b1a00640708011191601742e492951b0e02dc10582111545045e00c87af002e36241fc84970022322c1e78d5525c102ee818801680330fe400780111916005c00c8d7905be1ab43868d8901c2031406180b51926360c01cc1ef252100663f187c90e1a003c00b81011aee36241fc849701c200446458d7f00ee362c1ec85710826324c27480391b0611ac3de85c71af6450c1398d85084e1ecc00c82fa80ef003c00b81011aee36241fc8011191612dc2598d851b1a0f3c68a401787f2005c6c284b71b160044645807707b2362203bc3f9002e36142618d8d096e362c0088c8b1afa043c6bc800f01c20a043e68d890852159c228401787f2125c03b870d0f5e02ec6be810f1af209b40088c8b001e089482c80b51b12040c21383a7002e084c160877281770044a3f8c8a80ef02d403b814d0022322c6be810f1af208941fc8497001e038406280c3016a0b0435880bb1b1a12f42598d8b07a201cc01f8fbf2522360a05dc26d0022322c112800f086602ec0cd8d77059e20840fb88530012474c3b540bb801e03840088c8b00ba36241e780ba821f02d403b903f029902ee8b0800303ed003e05d8d85001e043c21f8e271b19043e05d8d850022322c08781171af2089400781511ae6068c6c0807700d64a746bd8119028a1c3482c903b027626020a8c11907f1051608c8d89017636140088c8b021e045c6bc8225285208bc03a8d83078a04e61ad83ba8233362405d8d8500d60044645810f022e35e4112942900ee05446c0929d1af604642e48e1720b21c3409c84b722ce362a09cc0770176361403581190766003c6b9819d034a35d46c6808d097612bca2f80de8233003c6c480bb1b0a0044645810f022e35e41129429023235cc0d28d8d095e362c1ec80751b4e04e208ccd89023202ec6c281171af2043c0088c8b096e130c6c58d8d07b2159c14087cd0289054600780bb1b0a068c0d38156801f362408c80bb1b0a01ac08781171af209b40088c8b044a50a405a807703d235ec0a88d83007e0f5411790e30e1a022400790591b0e084c21c82c1253a10ba0a8c1e91af6023c6c4811901763614035810f022e35e4136801119160894a14805d00ee0d6c0a890830112361c21c929d01be3604145819f0b920edc77a83c51f79067e05d8d850112361c21c8da682a307a46bd808f1b1202ec6c2806b021e) (ReplayFast.packedGroup 6 0x19c03281e5117e387c7468e7319d60c1c76b8eb28387070c6df84e30ac221fc06980c500d601a4033806510c6078c43d8e1f1d1a39cc67586991ef20b1c8338841086606943d28db9065d070e6df84e310fe07240e1887b1ef220dc41a87d71efa1e3484d887b0a46220c1e2887f01aa034c035806508ea19fc1918cdf1d0e150c18682cd1a5e09ec3d98f189b7f138c291927908ae20dc3eb909b08e933367ff8e2495ff01ac0338065199a12846994917a43238f2473caff1929233e73d887f01aa034c305832311ce17fc186809500d2245c93b88ce91cf182c4734dbd804a006c781813489ab071c26a4db7a136342a648c5291921365e29485889b1f13fc1754d8d80d2019c9da82f69b1714a49ef4d8984860c026c3c5251be1361629884948163032c0584d838c263bea6c0c08d1c0135fe37886729afb021483b40b78ad602da6bdcbc10b1535e697e82c88d1f1a343478c449aef109422590af013135d627c8d738a5212526b1cf77092510d61a8843485930b249d4443580c610d48404d59884e10ac2128f5e9aaf110c2af4d55885611426a7c591035e162266dc6ed09ea1622493c927247110f609d843d1ecd33167bd86889987331466d8197198508f631f85ad047a18a2039c073169600f40034d4d847e447a6a5d2290b19352634590a49a8b10f489847b197c21ec47b64d2d810a43aa695c49b10c102de21280f3016e431a645cc8b1f6134965fe852714d934662158e389a2f3f344304cdd810e09ac8414ccba12e277a16fc3050c6e0a6c16f41ed883a07b420b4b15984218dc58a4cc78bca17da5eec69b0a761b9a425c68d1095297e52f852117b932ae1ad8b3e995300dc2d692b897d300749cb47ad884a1eb2384c70917d1329619590a9213d324e0a4811c99172cfc97e479b861a1e6a640c6b120b6490263ec45f24cd317e29290bc989f071c9a84c41942a18cc50c482190422862619c639160a51d431344a588ba151c25248658a5e401a3fbc19510c9166634d85988e5b1cb43fb4c0b81e64ffa5f4c5232415175634a85d497c718e4984444f8b62113a595c4f916552f86213919297af096c80848318a5e20c25d2c52f24c52db632191ce969f038c9c44b4b807639525a1c6ed1b85106e0c0841a885b05d42164b058c724e7a581c45f27392b9e3798ff886d71ac41b54adf80ca3cb2551c43b1d59255e221895693f32e9450947658eca30ca4a2c5611a5524de3198efc9237147c6ff491586b60d94249490997ae14fc5ee48ef9f7a1072476c6270c5a1104654486980aa4052432c0e527a121860ce939490a706d4089817d02c5214614586232425213e34282e8841f083c6a783d1079a0f246a6420f841e213c1eb83d31aad213e7a283d91a91083e1078f4690774c7c79248338a5213ec3768588851b1bc48c14223851a088a410cf1f13951cd627887348ff319148ec47f7a7ae094a3e8c53f0ef11f1e1b88ffa8f6f14c46414779838e1de23cbc6f50a5a16423cac52d1ff91e4e7de912c8f230ecc356845f098d1e2e3458df88f0b16545e747838de214ac2c6477999be4bd485a420f841e3d82109c6f304251dd635684cc8b33166492f476b83364e423b4cae70d111d9e30380288ecb1d9426f8c7c8ecb274426c89d28e9b2c0c56f89f48e97015c9e747498b3a404a3a0c4cd02222cb239fc2e705d20a340f3473da6fe0bec180828d03660c8a39ac45f246a123402b839500660d841ad84c7099a06e495c814c8e5b18f47c947298dde0bd427b44d589aa388a393c5930cee4554314470590c21b9a380c4dd24f11be6379925a8cdb109c4194667832e07322fac66d0ccd17ce3198c5e8be30404957444789ce111c2a18fee8bd717849aa4277887609da2f2d1d50775170e0108031026916ce06491a08ad3015c8c54557886615a424c83a7277e13a22a4c4cf07e115066c89091082507de0fb84272605144602a8051031d11c608a8ed888db15442c5445ba21e3c1417d4431a51e16ca217c6eb204910b608981a902c5106e07c840b809e02ba1fcd1d5077d0fbe378925a876f15d471a8510875b147429d87f90a250eae28e853b0dc61fdc2ba43a98c8a383a1aec031003e0812181c04b00f90b7e60585b485b314bc64042cf8c861bc47c342c58c663042153c63317c10a8632c9198851f19748c842878db61082142d24103fe052401b428185de4b7c1a382e500aa37a213bc35d081109d627984c884e74edc4fc4269989e14fc6314235843e286c4fe84d5141108c60da8556843f087c93889f4843f138c6db421993c2279c27189ee842b036410f421385620d1a108cd6d1ade1b846a2420f9a9e0f546ac4209835207720fac45f275507a61c08de0836311745a141a782aa47020cfc63d0c4d06660af830104b606220abc683047e04ec582830082a70c3490f41518d0a04c499b93a0828b14c497b4141860a3ca209dc63f047e18b208cc0371eee0dec9d041178c7a192c129410fa6b24d5c62040bb8db61b6420b40b58c962fa203bc429034e1ffa037c2911a2d00e60899280803303c40a940178092471a009c42901d2143c0ac874d0e961f1c38f83f50012025a008c6db0321003e07991bc801b0fec31e91ec800f001c0068d7904da09eca40400d800e0044645944d1b0209bc6be8d89058a40c2003c017001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec96a889a9ffb03e41334ff983fa21da1bfc53102620dfc247846310fd3fde325919e95eb0c2457a4fef8a4230327f5c30d1c23139c7084fe3853647127f0c0d906362eea7eec4e513ed3f36088943e9f77124400d85290a113ed6666858a9bfb018405b4945928a37f428f8b2e9f4f3be409a419180a201540c84ca388ce328a7ccc87709193e5634182ec9f0f14846074f859d5a124a7c1d3e50af22612651c6b11945285e4b781c7142d3e0686082669ef321fc2d088ce9eef14fc72b4c8b8b42322a7b8d25908313a6674c8a02947f0c141838a3e9edf3fcc6434ae995d228527b0c23f224d0a8e18782a29ebf14740d84f5d806a008c1024c5598aa31827adcce505c53d5e177937b05c93bd677a82e89e8f147c55a4f45818e4d22796cfe704a63dea024c04909253c7e43b928c985730ac9794f1d86ba11a278cc31f0642037a77ac2d3219a053a44fcef5113d3ab60998eac90c7218c17e4efd80b6064277dc6870bda134277ad399091d31f658184ed072a31f2627c307189d3bce31b90689cc70c5c73190f49db3503c2e18ed782922bfa765c52103613ab609580369d3313644fb4e7b8a4e147c5404e6785fa396657582ec9cab19347bf4e4384de01da71ec11105d138e67438ef3238938d61838d9e9c4f11942d34e23822604d270ec87700d102ee1fe80ba8e4f0c2c3934e1b917e0bea70bc64d1c85383e182878a9c0707fc919815f109d380629b8df98a5237e26ffc4ed18f937e627685889bdb0c247944de98a5e496a5ecc6f10a561642484c9090a76151c5ec4ddf8dea42623cbc1d70f2d163e299858e8f671ecc8f64ddb9cc20bb26e1d1d51f8d36fe5a48bc7041a2aa26dec2b50ce5331e663886c866f1fe419b4db98a4a35226c7c05910ed363628d925a866f14c419b4d81992a3f9a6bcc45f0b4d358e43b848e9a77124c697c46308c234160ff8cf783f600da2f0c5e10bae4eba666c0cb01b6076a131c19100a6098a08cc5310156063c0af91db03fe07ec08c4cc789a623560988d8511aa01649594025804a0bb2654c687198d32561ae81628037006c6b14c318036360257fc01b1af10b2600d82c895cf006c6544869803621a2476c01b11d90a1600d828488e3006c23845a78036169a218c01b08610a3e00d828e921f006ca33490d80364a42482c01b259901be00d806e8233006c08c42a980360aa2473c01b1d310df600d837c831b006c0c648d18036455a467c01b120922fe00d8e669157006c61848a580362b9a44fc01b1e391d8600d87609137006c9564895803643fa447c01b1a091bf600d86fc911b006c87d488b803647e2443c01b1f69220e00d8ff690ff006c7ca487b80363e6206fc01b01bd00de00d803690ef006c7bb486d8a5a0e841f7844e90c72bac173484f84c23d9a3d9cfbd0bed163e055858f031e0fcc9914777960a1832390c6991a911c0612182fa8a9b098434442eb838e275a130c01b1eb5025604f8d4c80d30dec8134065867250ba02dc01b025a3e12013c111029d009680d814e8037016c03282f500ca006c0128027196e2432013c09500ca0bac44a890f004b019473d801b00ca153401284ff1b1e016c03286ef09ee440a012c05b00ca1bbc27b860300d22344762401b8036125c032802509f6009a012c49700ca0094013d0791129009602d80650dde1b3434280270037006c44a80650a7e0baa00dc05b004a006c13081d7237d19fe1e58ece8a9b1534269806505d614dc64a91028a9b016c03282f509a6016c03286ef004a006c366868504c2075c15f8135004f14a493385c7004d098602d80650dde0afc13086dd0a5236f206bc35106e5034e2948506815f191c3bb406b8dea41ea032c8830cfe0194297888680cb22ac06980af112a1c0441b87d709ba125c33f851b00d6019444585050a9a33da069c8ab015e225406b80d3111a223c2ad8c9509de410c445467f8c0e009e02d86f30036009c1cd82048a9b0dbc1f8426180b6006c01382610dbd11d66758d3b0ad634da130c34d04c211d219bd25b04a5035619b86de818b190c91140af80b61bd42a6839b00b6180453982b101ae0354062801b0a5a14ac0578d4d0cc51536303801b004e08122a5c6951a9111d69248204865f0f2c75041e58f4a487a0e4c6f12491016e441860b00b6220c035806911560bdc84f88351efa072480f853703ca22343588c951c0613cc7c18895111e2f7444f41c980b622ac0e4889b213e20d47be8837102a200c1858d8d113e0bec4a78877047e2294166c63326710796455909f106a3df480f8547111d072630388828387109c1d340678262361202dc88300d6016c445806709f214a40e189271ae9070e441805b11160e04443406780b6222c441887f00d6019c44a81c309de117c3908c9525fa4adc098853710f61de443641c380b6222c74b88cf115622544468701107e1ff426e869710fe21b40e381c91cad016e46788ab110621fc03480670386016c18582e3061a21ea02dc46b004a006c8df8895059a223426c927910821e9441a8f7d03ca218c034806700b60594197901f1efe2bfc2a6854b1ede44f413d8ccc865f14dc38542cd89e6239a0f2d09b09b249e441b88410fae1e9480b93dc8387070c033806905c60c2c7f5884f256e2b6444641c980d6079474680671c3e128443f806b00d2) (ReplayFast.packedGroup 6 0x267c31990810e410ece53c8521189509fe10083b304fe1a640fb8e9b1dd61ae441a88411efa1e9462083071f6e18c42bc4fb7860e1a6435c88371c6a23346a44c419882258a775c1f704fe0ecc74d82cf13793a6e35a941115d218cc71883070e42149429389f49c6326fc27189c4876708041d949539f6e280a1d9c3b312a627a4620c6f11f1127064a989c68767080413f869903ee134c4e08d8708be0ecc71883071d361c843198f2f18813a6e28d9293208938c64b584e712c10ece34c919708ea0ecc18390711a910ece8cb84750d321ae441a8f7d106e20544b68cad06de0ecc99c896e9b0f37143198b89060e3524292852114152e264b584dd12cd270626989c5138e139c26e89bb138218cc34c86b9195a20dc41a836f102a3df41d9933913912d7618693b89573278c26f89ce88eb18cc4f4427f87421a6435a81f70fb2080475a8ae883ef11d44db84750d6a0bdc34c86b710821e944e5898b03ee268c14d921f06162d845dd82fb05fa09fc6698e3083ef11d435a82f70d321adc41b87d71572426c35a82f708ea07dc34c86b7106e1f5c74b8ab993f60afc08f8d0b142107de17b882103be07da2bcc6f11c7111d623a89a712ee1af441b88410ef61e9455c898f060a18d414d90b7231a15e44ae817104ad2ae623a89a70af225741838ab9040226d255cc95d0c8a18cc8c68b5d2022375c4d9457988ea1ad49b48767136913ae775802888eb1a6435b88410f4a20d47be84eb1712361c23a8579060e28a637886411c7115e637882010d321adc42087a521be28a418286350e42146c92444759b0e2ae435a82f709d62e2410086990d6e20dc0ef90d908ea142c74d8e9288eb1a6435b830703be21043d2883f0ffa1ad417b90e31fc626744ca8993038e395c292838b0a6e15e41818e8b07aa11d2871c6990d6e21043d293e5216943665c48d8709d6080434c86b710821e9486c90df82a6256a86cc6990d6e21043d293e5253e28a26c3c6b505ee13ac5c48201171a13ac5c482011b0e435e3208dd6a1ab08342cc4b8d83fa0afc5c692e49b0f1a646c3895e9d37071c4ce89f50c6a38d26c3d0a9132218d46c34b8d8406388a5c4c4eb0d6a00a455cc60709d71ad417b8b8d1d3613ac34c86b710821e9415f82cf00aa1dc417d830b1712267c90f8ab889d72e342758e9b1abe28fc35a82f7057e271c02a8e0b0ee2449a74dc6990d6a2e3435b88370fae0bdc3228e9b1bae0afc08f90d513ed3a6e5c684eb0d6a0bdc0ef8d5f03ef3a4c3228247057e07fc7ef8ceb16c239cc74d85050a1604d424b83e907c6044c7458e8d1d2221c401f835103ee08947414e9b890e122436f8e8b0ce23a4401f8e8307aa1e1e112878696c340cc9bf82fa89d71ad45c682f716c23a6c1298e970d321adc41b87d7057e37cc167811f0c622bd42758b1b1a162cc274dcb8d16c2434c74d50d59a16283274dc6b505ee07fc15f81fb024e3a6c0c6cd03031a02d274dc1ff0d6a0bdc49981fb202a0afc093811f0d321adc41b87d721aa11942d390d71a163a6c63450d79d36310a86ac2bf023e27dc57a93dd1405434e35a87d896c32e344e34b5d8a4a46325adcb5d16c22f745ad48138de2204c6fc50cd837a1e0a6c3cd871389432e2d9888a9df718d49e3416180560582645c59d191536f63218dbc9c0724cc70141198262046273fc6831df5355607a8d54894b1a74252422185620882336c0eb0cd90dfe856837e8d1f1a2c347483188c220c2291c5231cfd0cb6292832c8e6b1aa439a43b78a3a0eda46dc05f11b534661388d18a1931a1c9ad48a5926622920fbc3cf03ed09e60789442801f066c00741a184f25182009c1a100250bfe17f92b09e8720843198d5f92da3d0c4e346799abe19e48ba50bd937e13944dd4b9596360c145ca50af95f242a64af830913212be6182830712b528de51b8a4f06122bb251bc305060e28da521ca4315f20c2452c4a43860a0c1c5214ca98d0a32a2852c4df140d426e3228dd6a1334c3460a4b4183fe2d02848d0611a25420e49982bf025635e2614c2bd26e509de7ec827709a129be537852118514206290899aa0f714846a44c3fa43a30fa83cc4d30b2208d283bcbf5187530fe98e8c3ea0e314944f3506994d614846085067a6363062830c38906f23ab443b93daa0b7123482d849487670ecc356845f0e8248fa82dc4611d5941667d593c48b1f0dbc2c750558daa4152544ca8906122ce2827c309133d405e29490169b8b371450a4a558a622952822ca150a4a25b273dce7b13ed3fe6095846110fd3fbe1c381312742080c7fc4e9b8c9e3a6a3c8c4ef0f21299e7f78a66a07f28ac2908ab4a07b4f8c534503b936a0c344e3502d89de48fa3c3c26d0f0d3c3e0d990d286470bec9f4832298ab3c3c62a42418d6a0bda0aec2fd05f6057412080dea04719147c0501b911a09649f4416185f60bf411b816101bd315e233814702c2047257bc4cb07ba134257ad22517ed09a6134853b18ad1e5637884f90f2a1f6252ac13126f128fe51f8af514a9295e57b8a41060a295a57bc30706122bda80bc6ad076613bc22f874126f1405602d82be837706ec0db84c8a027291c2928b54a02326b4293895c8ac71b542b14fff956e14945154587857e0d746e9433b86360bea0c7c1c7216d062e0af837d031e0c040c5809f0b0e)) (q (ReplayFast.packedGroup 6 0x19fe71b86fa8b87425c699424b849637c228bc5171a0e0f5c767451787b20f4c68042218606088428b85c305de0bd419e87bd0cb2372c0d48cc48b870afc28b86f3044218e408f85c300aa04d40158033169a0d1c18581ad0df6196472e85e9051e0764281867f2276083a5a6c2b11a71145e37982211aa20bd4283851706960c2c5a6864d0cb619641e0860d0b8e083c88089de969b088428b87bd8c721bea28bc2211aa20bd43b2850705de1bcc92d851b056219ac1998d5b0f7a0bf40aa8e6f19720fcc7de820f13aa277c4e884590a2e2d349034e6f85fa141c306835d160a34347de858b041e39ba6adc3ff243618326a8cce9057e34e62e18055040a04d430285f90b7e044c77c90f50d65330e31c86590df533063b88d10997b3c9c6608d3882cf3afc1e78ec2808b330c66a8cbd1a5233d46708107008a03c40b3904a8cff1d3433f43419aa20d046ad4ed192123cc2688c6290c5602441304b1d85ea1bbc1a649af855a0ccc12282fa922f429c94b834a8bbb015c1cb422186063b4448b85dd04421b7432086431eba0e444d789b7841e273a4d7c3bb1a223f4a110c9b70bba26bc1108ed10df63b5430681fd163a4b1a775cfd31c8e198a76ac2210df617742fc8e3706ba3d7423449b78bba26dc3208586936f245c2ee89af0de608841a392230df6146c4db82be955b171c10749b78eca047c02a85c3026a1f7c10285e9041e17e48178eff155926be17a8ed48bbb3b4410081ff135e183453985dd0bae3e9c15f83351c6e0bf40d48f7a935f19140ff8201122e088476882f50bfe488c15f813500660efc1cb8a73041e4b4c42489ce922f3b44283850305ea161495f8eea84433b44158833d067219bc1108be705c63bac76a8765122e488c28d898f937226dc4ae89af131d3bae2838ed58c0a161a768ced11daa0bd47758f011fce3f8496f8f2f198b183435985bf19893cbe2fc8c9481db09b40764f0b9e163c4a780c6f30696080430683190de60d2c18d8a730cbe38dc37e8f7b02063bd612d83009dd73b4419982ad28020bea772c9dd12c2264c4ef89af861226ba76ac2bd1da333a45c685869b07360c6844df780aa3efc34488690b420812556caad155637dc5594d839da20f5476f4bf597ea3a423efc5c70fbd184e6c182250c25360e7728d831e012d461068bc68cff3bfc5a840ed81da089483a45bb8cfe16ea3efc7df072d3b36019802302693a6e3b189628bcb178c2f24e47819203640ee4e2184b246b26cfc6af05ca0c743578ef49937177c107467f8cfe0f541e78ecc8cff19fc76a4c999932327c1e38c9a96a32d445564d239a420f1c69141cf81d6073a6c3c3d50796391a688c43f247520ee41d8d11264e34da699ca1b09b6282214ec29d1a6e0f34699429d87a20a7269ecead057d34d602c91429a234c3c1e38d3099c7022c048841897eb0f5474545f38d1a17ca5f3c2bf00aa3e925aec5ed05d12cf61b88b3d1c4113fe29484ff08be4de4354932d07be1d02406c80d0d7128c65ff852114c528b67c38a68924f14a424a92670de24d2c4938d4f10cd28a626f8a02939728bc28f8a2c8c2b200c40a8ce3268218524e0ca8b0a42318a291ca310a422b2a280c5011d89115e22b85228b1f342c24f811f0b1d26be31a918c935b2e0424f8b84934f487c56648e383622ef2453c25b0831159683b8bf50ac9184e69a8d3d0c263442451c0ef00e1204e9be83f08e4308ec2bcc30127d24982237cd7503ef07ec83041f583ea26dc0fa81f709a61a644e586b9106a21047be87a508de27ec2718a190af225c485a8cdf037a2f9a2bcc1f503ee11bc4fd84e30d32272c35c88410f4a20d47be88a3114e05941868e8719be10dc2bc91c5277203c4138819b227915e60fa81f708de27ec2718a1913960c141d089a288df11bc34c81f513961ae441a8f7d0d6a1f6440989cb12e21a6435c88410f4a208485a446f8d3207d44e586b9106a3df450390f9142109fe1838b5c83eb07dc13f81f516de26d44d684e50af107d613f81f709a611bc39081f513551c86237827f03ee26bc26f85798c0e26a2237c27f134e26d4869895d060e1a4c3198d490a4226c213fc1f709a61a2c34c827f0af21c844e08af90d7220dc41a8f7d08de238c31a8d491452312e293851f12d128a631a89e112ca4f1c62589f491c71a6435c88410f4a20d47be8af914524cba237c6990d7220dc57c8e9b11c618d46a48e7b195a11bc16789e091c7256c4cf89970c66367a390c27f04a6238c0fb827f13821a6435c88371006361c77583050c6a1c84237851f19c62832775ced31329361e2bc86990d7220dc401933b13ed27062bc81f7217a09fc4c88635213e20dc41a88151efa4ce44e485fd1381312e66f853705192ae635a86070ec915e613f81f709a615e46258eeb15f22ae40fa8d87188318d44ca4ab989a6310455c8de1a4d24eac1c58ff91bc1310657c84d3070e3cbc31a87210a36123491e811508c23104934887e9e5f266426e8995059e2672775cc4b04fe1a644c8895f215218d483d89c2989715e40fb84d306fd15e613f869903ee134c4e086b9106e200c2bc845f18963bac8cb902706de338c79782cf14293bae57c8b0f1b0f31043904c4b89a6402a2bcc1f704fe270486990af0d32361c2bc86350e420b3c620c96314f314844f2457992b6) (q (ReplayFast.packedGroup 6 0x2f6a18acaab15662abc55883151c65072e70a8ea71dbe3c4c0e58e6c81db34a46848d611ada33d46b3826d1bf901161078d830b96496422080331e0a41048d382f916b20114785803f01d917ae05982f50c861bcc30682ef01620b3c43286df0a1617ac31d86fb0cfe177c2338773099206bc864463b85ea02cc16786f310ca142c32186df0c1a02c41a586fb0cfe177c1b6c8fd08ce4104264421d8b3e18ec47640b38ed217142e385bf03fa080c10e80b303b202c419a81d30dea24cc18c92010ab2161437d828f080a0db42e584410066443c914436d89920db417f476985ea183449980b11a0202c410e80b305ea18344c782ef06ba1dcc5b0876887972d3466283cb07aa3cf25a6cf391a7e0f3c79b498f8d5a1bd42ef85d90ce6503434486dd097648ea3b4c0b105ea183435681d91ea21a1c5a692010ab2161426440b3816224cc3b4820303fa0804059831905de087437a834b20660c2c17a85c70b8a480428d8ca702061bec4438f050b161104269898f139d2d265a88b48931f16ec4c78b6c994f16fc37a8be3020622fa618c3d7194d1da6058893305ea18343b481fb03fe191465d86fa8ed302c410e82f50ed21bd41a5893306ba441c7f28103117e036c2a88d4a936f07f418cc59d0f79087618c8933016208747238fd31862080c0fe85bf0b8a1ef44db4c3192660bd4058860d186234060fd81ff14e632ee2eb87bc9863484c96349b78cc61bea33fc6dd0cfd08764db821d0de614d49244b6d9862263210ec9b70402080c2e285c70b7e07f418c82bd12660bd417780b1003648fc36d851b09a650341a5821d27c20c2c77286fb0b7619347bf8b6d1579263e4c7820d13d530c690b910096db2894106898e936f0af417a86f3069626dc2858bd116da14d41cd4b6d86ba441c8008e9a936f02c417a860d0d5a24cc4db938322d624324dbc0b108be0bd4379860d057a124c36e8e370ce50c6618c82f501621da431d853524451ef616d8e27006d1da630686ad160a16943798be30ed112e692c92d919710c66058845f136e167c34486910402080c05982ef122e0af417a84970b8e1bcc9248be3247e146c269940d096212e418c43aba626381c1e58e0c8633250418c81bd066a391c3de8dcb258e30c432681550352058c42880e1020a0eac4eb89d513be14ec3fd43ab974616ec1d58b6d044a3c3465ac3d5079e3c1a5b6c341193217bc0d2808316da348c136908d058e331469f4b6d9e1a350c13790ee8dfb32d465d43ab930a0eac4c143198de60d2c18c831b02061bf24dbc0b1122e0bd430649178b4a4f8248ac643018219ca3e1c033072d178e4c684e7130902c618180b08903393c9518cd4844318741c88be922d604c46c7848e816302c424085e30c0a02c411084810bc61f0c6ee83908f870bd474b45e38442141c28492d100520e844024481816208842f184808c3b14c429983908bc70bd43028ddd057e04c41c8448181621bcc11084810052178c0988d01091d178e110802901621bcc8038390890302c411085310a6600a41c840b1844212042f1861d01620bd42ff8e97250a29fc28140b19f7a08842838509215a04c448a81d716da34ec374819101620eea30ec5e30de6120411087c305ea3a5c281861d00d51f0e37982210a0e142401490ad02624e840eb8d3b0d0a1a1c0c886df22262d322f1c6f30902496c110839b0f2e094a240c2210a6214b42818481044215be30280288903120415f8481044214cc2988127025a060c6748f5d040a11a47df89b70bc60efa240c2210a620bd43068481041e17642f185df0d1247545398f1c8903088429989ce843b245c723821c8443120449982f504420af43e1856e9a03118402c8cbd90ca0e523e1c1fd0b8e080c65e456f89021bcc17a82210ade1f0c1cd82210ade4b4440247c38c1a14bc23f8d01100915be24082f50c1a0af437982210ade1424294835924b634cc249456f89020af449982ef04421f0c24884630ade3414699cfe71fc23dea2f5c6dd03de17aa2b7c6870d0a0ffc9bf856e8bd7429c2f586fa9a0338dc5394ccb86121e2a662cd41078e350a65ec8771f7512061818480908b43d418b87b395d60b8a14ec29d197915be31c86590f6512062b782210de6496c240848b057d1206110856f0de6496c68082bf026604ac2408845198a24cc6fb8ccb0bf21aca665c60d0ee20ffa662c6391bae142415f81330b86332c2fc8cc51a0f3ef467d8cb89997444c66548458de6211492d4d01844215bc379886524b617fc30288451eba0efc4db925b090e0afa422c2b119d2211407c8d4c99a34dfc2f5921a969b1994a01416782ce33fa2b7c56f169a088486b8bc99fc236025d1cba31b0e2f22665cd9f0c192f266e78cd08adf15bc28485c31792171c3799249169a146c67e8ee4998b15541078ed0979315bc3068b4d1eba08843798865057e101c0999113040a1dc45e4834d085a3f9a5e4c1f3005a0ad4337866b244612047df85e31b82386a2b7c5ff0de62d341108bc90d9a18143428f5d05b20afc1df8133072a1dc42468fb9080e083c484856e97932d3411086bf198a18141028133057d15be2b7866b25a6211458e456f8ade2f22662cfbf08fa0afa2e1c5c319952d36110909b169a2c66158864519d2084c0d68b1903b92d360ff81fb04420ac471788770c8a) (ReplayFast.packedGroup 6 0x114379806d069a0afc129818324b5016e4998f5d00da011415f805b03e604b43b8866b0cde18a4129406d81da1bd402280b100da4b7c9bb81ad069a07e43588f8904020874a078be708ce3d44108873e843b2d046ff41f981da1bd402281ad068e02c403686b126ee4b7c0fc82e903de0ab47a0859d27c23e9a0fcc0b10d624ddc5f3845f1bfe4ae47df85c1040906b6058806d0d6203b437a8045035a0ce40e981f9050237fc7c48201168106b603680ed0dea01140588349063a06b40fcc6b126ee4b7ca078fa717ce00ac1748de50b3a39fc2c38551055101b607686f5008a02c465b821d068e0d340ec81d303f20ad4156864500d90ad692486410b0a15f4339890f09910ab60768045059e02c44028dff0b0d087607682cf0dea011405882b1056a24cc15681d3110607e42a88df90b0e49242c284c9099e0872156c0ed058e080c81880b1008a0ac449982ad059e125c5f382bf136e04d47908033171a12e441d8aa916923afc7618e2519fe19b473942c7856203b405880450b0e0ab637a81ad89da14a42c840ed835a03b402280c50bfe0ab41588ce9109203e46a68b18855b02c430286ef204a161a0d6c0ed008a02c40d692df26ee0ab410086f31c5e219430686b104220cf2156c0b1035a4ddc96f80ed008a1ac419f845f02563efc6fb9269040906b60768045055a1bcc32182c7122a0d341a381ad062a496418c890f0ce50c6607c8418862b011415f80b1008a03b416386f3069a0c64285913500aa0d1c35683151f623e9a1abc61320990b1e02282bf058e0ac407682ad06324bc402a92590fbe1062163c045057e0114158893301621ab418c8356855b0c64076804501621bcc156834d068e0c5416382be862b190c37988fd0ce50ab602282bf008a0c64076864312660db434180b1056a1bcc28582ad0ab20d240dd888308760c521b6c045063224cc15880b106af161c43d8df70d1204442858c8a86334b4407642119f4e2f9c5ae40ed81da011405886050de6409410882b10b0d084602282bf008a03b42ff80b10d522c7472386f3068e06b47e9888b0c0a409437983470b0e015458c864514e6099c7d382f927cd03b602280b101da0ac410892df26ee1ac418c833f8a162f9c2c38c8b1f4d0cf62858ed886331ac422f92b91f7e45a2163d13522fd08762c3821d17190ab62858be70991084607682110a6a0b1a108c0ed01620ac449986f3008a117c15680db057e01540959053210637dc3418211076a34f49308fe88423084418a84450992121c2fa431581b6110c9308cd910e1084621d821109910ab60768045055a0ad449980df0de60c541a481a905f90c5607682b5126622fa163c66f24450846243821084c7145c6c140ed808a1bcc05880ed0a160afc02a848721060846924860c81db1bcc0228347069a06b40ee80c31fa6391c05880ed25be4ddc35882111f4a052416e845f275e21a41b38da484231ac417481ef25ae2bfa0fcd135057d03b63798045068e03b481985c703f208444e782218342145c1128d3707a634c2108c5e3155107e677f8cfd155103b602280ec834306840fc83d707b23c220fccd2707a634820d0cf0b1a5103b63798347069a06b403686450c723602036c2bf00aa02c437d860d0bae1ab48418fa6808b01149a7804505ea00a4036833d008a03b430e8391239604c413140ed80da011449980b101da04260d08a7e81db01b417782f501620114057850b05620d741568c8912660ad4199860d0cd61ab41ab868701da17da036c04500da0bd4014406d808a01b41c880b1044213b404ec6f3066d01b6022806d05ea02c4057850b1bbe1bd40eb852d0b1a12a4258855107de0e84022893305ea02c445f81f90206057c04e85a70c1902be22f932480db011417a87970c1a330c379806d015e0d2a076c3b902b902be17e825302f20e6a036c2f50c1a330c022879700da177c539825280db0bd4379860d198602c4022879704a60e6c539836d0cfd004e0848012808b0114199833f12660bd417780b1210e01b410181fd0b8e0c640768865015e1064285821119a60bf2108d25915461322076c04505ea02c4499806d03fa080c18c85bf0b8e0bbc8188333052a03b4269940d095a084455482c70d7a277a163c83d0ede2d2411342118b760f2c5d182c7135503b602280b112660cf4076858b0343154c2a8888281db0af4058806d0b8e48fc02285c50a6a472a036c04505de40c484382bd06660cfc17a80b1092e18342e482b10cde19ac911835d0a3603b443282cf0a162f441ab84550d0e3cd469a84bb097e10641f9821100da275c4ea89df1c662742036cd83090210440368315058e06844d98447137110464c3898512fe1c244c640ed85620d74335860d0d5a40c419e880501da072c2fb85a90b4a26ba076d23f06ae1a1c0768f3486af1ab434485d916590c5679f83d51e75072e2ec940c81db14d425d858a81670d6c7e84045816224cc2f582bd016617142e3820103fa080c17a80af06320d5c02286fb01da3eb42ac80ad1ee21322076c0f90832214496340458bd602cc17a80b11266080c0fe83190de649241778941057a49140578bd10b8e0d5c2df85c5040216c4192834b0df60a4447e804501da02b420c925920de46ec26440ed91fa040c96984110c1e469c17c8b5901da00fc0e583150f5a)))) (q (q (ReplayFast.packedGroup 6 0x16c45e445238702249a0f2c31303ca043431e80450c02494c36a86d3213e20d47be8837100620e429183090ac6267445c85930b6922e69d2864d0c4e17561f992648ac7427c086925303ca1b4c36a80450c02148c184899a8a4720dc40185230ac614ec810867d0b69158e51e894f1515148e51d894f150510d69d28aef254d0b1e2918525257507960f2909f106e0434062851b1e520b1c189ca730c9a3d8488042c7821a031429789971336410c4ce41e5a4a604360f282c703ea1a4c84f88351efa043414fc7271f1d043616381f503ca3d84880864d23321b4c84f883d0ede0b1c0fa81e51ec244046b28437048e0c4c2a2810d053e2a9447988f5168a2e2c1068655044e4194114429f838e3292086cd650a8a2b6484f88350f1a20f43b79101086e291c45c8a2b14d2293c7b9820d0caa3ba414f82cb021a41aa189d09f106a1e3441e88110ede16c416381f503ca3d848808d65086e26b44928ab714ca2d5460b8b871ee6083432a93b91dd20a7c2ea82cb037e043491342c78ac60b1c36991630daa16c402283c503ca07fc0fd89ad0d26427c7c78837107e164c33e859710061ff4497892d18322d5c61185b90f7a301c56c93290a7e137418883130ae615d421a87e08ac7079416386d30d26427c6618f8e858f16c44d682c70d5a146c37c8ca6858f011430085b1135a079484f897d107a204431882b10de6158c4d586f30562427c41a8f7d0c620b1c5fc8c0e8ac72d5460b859522322f3a163c83d102216549768bce83cb16c44d68a99164228dc30986ad20260b1c937909f0ac621040f28b0c994f379c8334b218b622c744d68b21062a1e2c8b18ca696431b4c8b18cc4953328ac7ff8a991642332a661c8351efa1c9a65ac30905011c9e31f9215047e1c9a5c6c60114452aee5c69214935b331c55d81f5135a1a4c6618f8e96830dc45a049ad8da607d431f86f1213e20d44208f7d0f4a3d84880864d19b226b43008e390ce62e2c55282951b9926b642087a5106a3df441b87d70da607d431f8dd70de238e45bb8cb517020dc44d64cd98da61bc480e8b44998f2aec0fa8315146e1e2c28d83ee998b2c441848a6895772aec8b180450c0227aa55dc0450c66184c7178a730c02193434986b9107a2044880830b25ba2d645ab8c230f0a2aea5acc1d316b1330e2c98cc0924f13e44934cc1847e48cc09d93e9270915e615f93c90af132ee51f878a996b2e042728b768f5b37fc3d692b8996741c44b147738a520fba144c63901b20a243b94ca7982e14945344ca38066328a645c6f31b7904262d5810880d31184034418b8062062a644c2cf198d317e28f90728bc31abc2f04c4b81e6430a624c2b1204523561bf88d480cb0a0c0324c47833a35f2384c4e30e1130f630e8c338a762c2a21ac0f3086904ee09d843d0801281e50c84dd140d2fe688c93a497eb180454846ad8d5a352210cc6b504312f6e8938d6497370f7c2644b8d86164d9c7bf4315862a2652462cbc111892db6358814908ce2c5a5b0c1490e7d2c960748d7695df19348c44a3995de28e45928b231cad11b6666846c96bb49f487a8def16b91e5e18b927d0aee1e5a5aece6105c513664f084d913c52d6e37a86fb0b22353c5acc1d9051d2d466ed82fc969b1ad43b34b499bde4be25a0c4e5093d2c8631b8a98963b180402245498a9230cc1f8427384e6463258cd0f1136d2bfe14d87068a97176497e42738a9609ca487c90f13492bee84790dd04cd2ad687893f8817f02fc72e4ab3a4b24b643154ab19ef6398426548dd91ba2632557c30718bd2aae7b9876d0fd929169be8a4494b74b942b78f7a948b51d431549cb86024fa464a49b79f7e47724d9c51126c123364668ab6935f1e54022498fa10a309a155c645055619ca495c607008924560fd8d3c921f267426e899891bb261426e8980919b147455a4883939614842938abe90cb0d7466048539e1a32d4691416d847e15e2003c16d1baa001a424c6290c5616ac2004813809e04d23d9c1331c3a3ab23d6c59324411e5e3d982fc8ee70a3c31443c3825604cc01b90f107851da68b1903c8ddf2fe428f8c0e8d5b19dc140467f9026105a31dc459185902ee4998ead0c7a02ea317c99d0a4a256a30ec6371619184e31b899486732e6c1828b2085d70bac19c8afa8bd71a3489f45a9a5ca15bc930433985d60ce2197cd7119660f5419745a78c86161e1c093208adf036412293e884eb0ebc13a4559972a2ef48218b39060a2ec229accd324ba06dc17e4517a2c6295a258ceab10a64972223c4890875111692c914d0c4d0ad615a897288873a7c75383d519e90b1e163926e88773b342ee441189a647342e143c382663e621b6c51f0a4e29da1a6cc0f22c630321a2c0dd1e550cfe624864f188d0cf619e83cd07b2357219ecd6b07a23d9219cc30714890c765fb8637160d0c6649588dc862b18dc4f442eb86120c1452d42c7861a404a15aca1b038e2732156d181051e3442154c2eb13750a063468fec81770dec05d919e843b2fd4675421187860fc20fcc441087218ba0d6cc4b119904b67ad834482130ff48d340b196b630f47158c3480db0c6c17e406b89960f8c26840458606011202dd1d50999011603680b100b60114771810900d5016e036804500b61bcc1cd8ce903060afa076c1fb2029016e036856f00b6) (ReplayFast.packedGroup 6 0x201c3d2883d213e263485b89cc83772fcc0dd831d962a16d4140880126d60ce43f4891b183506ee5f98c730d2606ec31b8c3d0ff507565108bf303aa156413941d5863a303482181ba83a3057400886011bde182c3b8805100aa012c02c802303e214b46ba86e923d20fbc2888337242616bc7cb815501ba0bdc0e886b106920bb20e8c52d07de1bc48908e670b121a44269886d15ea2c3c0e88b950aee07545de45778fda481461041d5a06e144c60e8c21240a205c42d85472672316a0e8caf51a9230820aec607002102e68e4867280230574014877100a2057405c825303a200a43b880550c1a3d742d28b05008a100462c8be325aa00420e8c0b904a618e40e889ad0ee107460ae80288173057405c8643135a00a43b840b982ba00a429681f1011e1dc401180511dfa14b43b88055066e023c0ea81d101720a2c1479212866f0be44d940b98ee201540258059004615dc29b85811ae602e46d08639066e484c10780dd03250cde0ae8639089e2f4c5f58bdf18be1af205cc77100b201542bb85811ae607440ea80510dd2012c01186f102ba1d942a888950ce618e405c820f0d1e0cdc5e545778de214b492d877100a20154374804b00b214b40ae822d0aee14440aa861d09a6113c30b948916061a147338c148c2f134c6108af50a0e2c3c60a86b105da12b425b8593231a1af45ca8bbd106e11643f588150a26307c5e28b1f0c2d30560fa8c208c3b1bc424ac52d0b110cde587909f199e390485e8837060a200c40f933b15e906ee30e8c1482bb18143b880550046007c9b6849502ba032406380cb24264f242ff8337077a053467a415d80aa0114011808f25de4db43758253057e18e42ff83370ce61b2c32d92d9051e06ec0ae44958ee201549b680450096016401186eb0a5a496c90982bf01ba17fc36583bd0b12083c24a4cf59fae1b2c2644ce989ba3d520f2c6f10a56190c0f2867293a313e40f4490992fe138c4c246c3897a13147df426580a209941024435906e20d43f58f7d086912862128fda84bf1ce43d784a108664fac12f40eb807e01c49dd80eb1cf1135602282f70bfe0cda24ac53719e90fe6258858b085a011a19bc933008a0bdc67486eb057a13546ee83f90ff214c4402849509f60cda1fcc4d519d2011417b83f90d86242428143f9808a0bdc26a8ddd19d20e4418183f9008a0bdc26a8ddd139d242678183a10c720d747ae8469136d135602282f70d96011417b8ce909aa0b6469382bd09aa011417b83031ae60fe4022890913ae25844d4877913751356674804505ee135402c86c123151356181804505ee34d41fc89d712c227444d489bb13a60c3426a4d358606011417b83f91a670b3c4e74d27a70645ac360890c9a4b4a147da83c09a4715ac4eb4d218a6234ea689c6ed1f111f0e00f87c29a0b0bec14183229a0314ac8a04cf592f6264c4d49283137533ae2b7816325c90fe610786c107f133a6022860505ed336600f918a809301ec7ce80488b430afc02a81fd0b42233a663c6ab04292d866f78f4105f50d061a08d688b431a1c2d086b116c200da1a0c341079e0f547a44ca79ffa3e025cec6b11739158e29584f91922158c6a78ca70abd2d7671f8c590abd2d6e34d8eee963f1b841e54adb9a4a2b26140859518492ade0f78ab6953b0bac9f2868d15b62c7c54e88dd1de62b225a2c6af1689293e3588a4e86934adc25684bf07e10b8e1718ce506912c7e56d852514692b0618b88f196ba1abc73143438c7214a427c8d8b06862d6a10ac0d9057e07ec10a482390462b0428f8aca9047147458f47978146040a06cc35d11e240bc6d782e701b2053a10ac2151e8238f4478421585ce0b9410a80268dfb44ac358879687570eac37e46e790461b9a662c3fb2809330e09783892741329e31e80cb07f607b2649ca010a3a27fa5eac64f21e52f3e0a48ae6972745dc1ca8490971b14bc20b4b5792b214844c14a778a4a147426e8a76968b456c08888f091eb2f5447a47a98f52035a590c46719252bbe047808b04cd2aee2328036956f39746f28672850b1ac40fd82bf1d9a2f9c142902f05d12a9622083f095330dc45c04a6981b2036c3314a4f862e0b92515c10d10ca08640fa86b5016a0ff40488a2a947b18f49738a3d06f9291e31e83fd06ee5012432c219021a07d431e85b11f2626b43348864947b18f41bd904694570bdc07649ad8a66029c70c49ab8a66029c709492f87fa00da47acb910a3a2e4a10cc0450d6a043437982190a5a075c4d78b5324b61a4c83c86b7106e200c167834da67627b210cc10d013a0d34086934f04310d36086809d008a04349a788f50c72180434986b7106e20d440187eb1efa0d3449782b1157524be31b85b1063a2c2c821861c869b16c42da92750b2619f460b8435069923d6086934f0de61a4c84f934d106a3df412982b10c8a23d41628bf9183123d60228693269a427c41b880324ea2e323eac3fd06ee16ac3ea48b98702019a455c06911551c061d883f088ef11dc94c8243006d0c6e18d91810c7a22fc14793c286fb1c041be46158c6e0a02086c615021a07d435a816d2411185635a810d03ea16c44e582f72791164611f83228ac714ac1c08c9109f2344c6ba859106d240d420c41e58c9a1852086c56303ca0434897804514e61934300910106163bac96e456383ca)) (q (ReplayFast.packedGroup 6 0x4b62bb831724fa092c35892df05de37bc710812c849749f418b82ef1bde0b92117c591242a0a4470141d980220ffa05cc45f179e501a039c2f10d5601140378603042901be3948044808f1bc42c4806f00e64064022852d0b160fe402382bf1cc206a426a8f7b0d52132a039c22900e6277c037c66b0de2162436e858b0a5a01bc305860700e6365c1468a210b663334300860b0cc6181c05c823f194d02e617580b880df1bc4146858b03a601bc49981d9051e181c30582ef0c021c046cb822f07e2110422d422f956a446c9fc86b3029a09d2037c7010de216242968d97051a162c3358607057e015411781d9068e04d4758806f22362a92117c2bf085a180430383012792333422d42298de2365c146858b078a08bc6c983c50722185c114422f878a1bc42c48d97051a162c6c9820104061a3c1c987df0b7e083c10b88cf078a083c2e58033008a0bdc29691be80e701cc2c5828d0de2162429686dd1b2e1934335822f008a181c300824b021a24cc74c8b5922020c2c126804b13950936653910f05fa110473084c884971bc41778317068d08be37885890dba19ac296828d0b1608bc1258ca705f64fa418091a513963dec15f85bf1231092e37885890a5a07c4145808f00e61ad46cb858b049609140ff8ccd08b618042eb87bd0ec9092e04786590c4208fc025860d119e1d92117c6b505ee0fe415f40738cd61bc42c4852d051a1ad46cb858b00e60f146c98393045216fc2e3820f042e172c46783391d9a0afa114c3c50722326c30640738de21624296828d222e162c19b851b1b2e19342b082290c0e1a4434986ff0e0201cc6e48edf1e26359c01d8787049a092a039c4290e0e36c422887cd0e222d2c039822f1b76015488d81348d23445c38086e90d211c067d5858a8dd31bc42c4852d051a445c2c583370ac21c1c6d886e90b160a3437885890a5a0cdc2b087071b621c02383cd29194235b43b48d0884531bc42c4852d051a445c2c583370ac2364c35e883d0ede2aa434887071a5208a46508d6d0ed3039c1368061010610a422887c91a5a1ffc67081a51cc23352383c58b0de21624296828d1b261a4419b85611b621c1c374c2251b661ba478a47078b160a3437885890a5a0cdc6d88d930d221584380cee11b5a1ba621486e188a21f34367c711169d1a4676f8f13044a359a1c9c01d005e0e4c2e5820e8d1f185c30ec5c70721185e10782170b9637d4354803308ca132c0d591d702990476343811c8c271d6c8368861092e15522bbd27d048624cc3098b6105de15dc9e446138b4a1abc9de8933062e0bbc7ab868910f6218a2d7c31705de23c22bbc59f05de233c4224559806600d46f98cea8a93403c8f184d51d2d145e17884d48a232d24733450d8a5a0fba1a4c23f20c50ce602282f6866f03e4860431b97da193c5f742c382220a1e878886884e71b6414342359fae1322108c305246d05760ae81bb0d5e05742d8821104a618046444211826242b40fd8d2103fe21dc1b7850d09a61a242c9819083ab19a47fa41d1926610c20ddc21903e906467c686bc82bb0ffc11f80108097181c0ae804b13d10626606854718050576008804b045a16c43b8805900aa18040c48927205a182c659819126ee05740dd86370d5a2a7431b868d1f160a6c4e641bb99661a342d88315121e20ac42688390ffa28e493c89a4832332cc2d8810d162a2694086897306122b220c4c04b002216c430081890c16043458a8adb134a0c2453641898022012c2d886010c161dc49bb815d0312184c3b486ac831316c405ccb1515b5012e008822d0c86181c3b8801f070a01540288fa30832169c21083f310a21b6c28d860b0c0219cc3478def052a38843128aa3009602e40c48c8b06364b7c10c82fd19a626940aa86371f160c245268a8f14ea2a5c51a869f041a46e429d84590d9e0b0c7164189852a38fc0b182fd061605740c489a50c6e3e2a0c4c2730c6e502435e870710724994579415d8da6145c17540b9852a007c05c886526ee38fc0b182fd06160574369851682bb09cc31b94090e0e2bc205ccc71166e2a1c058c5950c6e32d2025c2950096322c18d92df05fa055419c869315d21adc41b883510061fac7be8a0d23fe14540588c3b0dc24e92058d1ff01622f74918404b947e38fc0b182fd061628846af8ae92582271a008c0110096190c4d686070ee1012e0e882530c720574008860b0c021dc402880552792012c288818905fa1b6c28d8531037a0c2c19a868f017219340ea9101162a269419b914510022ebc5db8bb91efa2f72025c15d0022074412993c90c1618046f7877100aa012c02c802302aa0be40c886db0a3614c40bc81bb25be0d2c4528295046a084419c86bd106e1fac1a490b90a92083463a8c691236310a2a4cb6716aa410c5af4349959a2b548218ac2867331146368add18fe31e45b88aab1235084610c8b1504220cda11ac4d30e0208d2108c8010fd2084219bd27518490c766388b69041a2b4a108cc131836246c5fe41bb82aa4f2430586011bde06ec17b86b103aa0bb41a48593063a1a4c18a8f8e8377182c28282f715d63e542a4419182aa18e4305860100aa012c02c8023244606440dd821127421a1472c82f68423182c300850525aa08420ddd37905ee1ac40de82f705da0d242c981d50376502431b85b51016) (q (ReplayFast.packedGroup 6 0x17413c83928033002c762802719fe014c6d480f91ce63b0c2b880fb1d6e0004348801901d61c4c38b875d0fa635542508ec91d820d8c37f80bd039e0c941938ebb0eb221ac2ef91c280a701dc75e80c30196000406480531ce6223c75b802719fe002c76286911d862d3c6fd870d0e2e091c12487a70fa63abc86d92131d92183c31194711d8101de06180cb000203240298e73111e3adc0138cff0d2201dc6fd40b7884a3b02029c02719fe00ec34884130e1e1c6c0804027818e03dc07e8da91ce6009c0b2816f02d218846f1402781ee36a476180271d7a002c76280fd1ce615c434880e11aa6042c3914027804e3afc00080cb06b60f840c940279d86109c07e8e7301ee36a40058ec50d22031c60587cd0f9641fc38d87311bc6014c00483a7092e1274013405381ee36a407e81011ce5002e7ef805300163afc00080cb018e02dc73985810ab502de6d48cff1d86109c34880e1069e018c3e680b70895040607080c70e621a3c04b40ff884e1132029c00b00021a4407080f719fe006475e805301fe01c401e8de307d2122430e80a30fbd03fe761800b1d7e109c34880e107c9018e24b84b30cda389200cc0f719fe3afc34880e1007e01c438687170e221f4c76187af17c2125c07c8e7301f63adc21380630d2203849a984511d8215841188e5b010a065400c8cdd1d920da4757400b8002032c00540b78ac23d12005c4af07c6179494240019d86032c76380010ace3b140058ebf07c6026c10b83c119523f1204dc3e3096a12ac6e1400b80163b1a03bc24704923abc02c87ba8017002c76080c70192032c761856b1ce6222c6d4808301fa33fc02e81011d6e1a4403b824704923abc4288ec90a8a346203bc0c70192032c761856b1ce6222c6d480fd19fe10a434880e127de209a005cec30ad639cc0808eb7018e0324065888b1b5203f467f84290d220d5400588270e3a1c6483f87a7245e14e41fa400b9d861a4407080c9048e092475792130c1e4fda000cec31d8e10a434880011d7e02dc6d4809b1ce603f40808cff1d6e00ec03b8ec100162c9414b8d9a80ef03f467f81011d6e01dc76184290d22038422587cb0e361594413409b8106018c7618691189601dc76184290e0e33fc07f8eb704de09ac75d8eaf0dfe1f2c3e0871b0136100c760409b81c203243119213048e0be4394809a80ef3b2403b8eb701fe33fc0808e730d223b0c68a87cd069f1a4436740778106018c76184290d2203841388d5518961f2c3e48e730e3601dc69680fd1d76396c67f803b088102de0008ebf1d8e0d3c76080f91ce603ec75b80631d863b1c214869101c2112c05b87cb04de09ac3e08ebb1d5e100e5b98700869f3b0c214869101c2114407c8e7301ee33fc761869101c21f3483f800f01f63adc07b8cff1d86032c138826b1d923abc31184eb08060d3c41485c908b513ae07d8eb704d63abc13887691d910006763800109d63b041b1872d1b5203ec75b827104d63b247578d450ed3028c428472d9d8e00042758ec10e0e33fc07f8eb704e209ac7648eaf0c463f62383cec308521a4407091b10e0d1ca60b48e5a8e0f1a445a744eb9d8610a434886ff0f9a1f2c38887c10e0e3adc07d80ff09d636a2383cec304de09c41358ebb1d923abc35986c90a1e1c0617c8e5a80033b0c7638429000236a407b80f90dfe33fc7398ec30d220384007c05d0f9a1f24388800f000601c237fc6911d86038422840019d863b1c214869101c2020c0008e2500be06947cd400181063b0c763842901c2032c06480c3000239cc07e911519fe017437f8d2d00ee396c75d8cff00763adc34880e1169e1c3c38d84408d67030475e400b99fe00ec02e8eb701063b0c214869101c22c9422582490f923abc69680771cb60be475d400181063b0c76384290d22032435984970dfe1e9c007805d0002002c67f80ff1d6e1c047608b2507ee091c124860f24263aba380c05d19fe0f9c7de46ff8d223b0c07090c68d673b1c0cd80831d8610a434880e11f3606f4348805d19fe0f9c4858911096e162a348cec301960f143488ec507b20f4c1e68cff1d7a3afc07f80f701fa0d6c0608eb71b5239cc1dd8ec90ae209c437f8ec703363f1c35984bf00be389237fcec30d223b141ec8cff01fe3adc1e68ebf07a63af40608ec904e210ac1e280cb06b60eec24b80fd1ce615c407b8da90106038406391331c4a017c0cb86e9227a1a3e3478de28d673b0c214808301c244a2348c69101961acc75e8da7039647da374c16f20ae3cca359cec307aa3f7c67f4691878a3b0c0b38ebf078e2a7c75e43698c460da471b92d28d1f05940b48621a4c2396a30bcd0d1cb517d66fd8565848e09244288eae804f009c71244eb969e33fa220c09904920be475743f993ea071c4b243938f92210a1a3c42701de112c3e6907f0e2251f219bcddd0ecd043e5f98a71021e1bac396410f9046043c84f88410f4a20dc3bd834711ea0cdc36886d50536487c1c8c30b05f608b4128434797e6190c1a3892b0ac90d1e28d834724d6043a1a3c51b0d263ad437c8c3e866f2fcc4a28a710a3606360558e6503fe07ec0c642eb8c0a13aa156c531026234ea13ac8fd154618aa04ac23f0c7207fc13a8e0327d2098415685f5012909d60af8ef51cc9093632589ab0319092e29c851d109a477c3f881bd1fe1) (ReplayFast.packedGroup 6 0x3abc1528eb680bb4eec38787ab0e1a1d1439c803f00ba01ec1e28049023e32144b2886f12d6346c6d4804f026a388c0828e5b027a056435280fb19ad03de0978ebd27761c4c3ae8e7301e6012400081651a3636a40bd81871cb606540e6856b1d8e000c07b8504825f0fa403d406d9d8601ec03680d787d23af2036c06d216233fa036c0010186077c0ee81a900d9030e0b28181025d01ee024800100f63af40618f1719fe035c7398503092e3b0c9dd870d0f5e1ce45f08ebf096e3894430816f9cb605d410440d7818601ec75e80d702de3b0a06bc0d7008a064e154896081f71e9c1a994710d920dd41b986f70b2e116468582b90d01035e0008f1719fe035c03d8ebd02ca3b0c07d812f9a3636a207dc1bd000205ec0c380f78752495a06bc0c30092142a061cec500922f4406186eb1be9030e76280490e9901ee061804900f61d3476240c38092140c03dc07b003233fc761807b01ae3afc1e780c31ce6000c6918ec68187035c75f84971b323f2c07783cf084e03dc02b8049018604d43dc81810e2e2d3c6d4407b892e035c75f80011d8a01ec67f83d1025e3f2c761842701f603bc73980c320fe1ee43e6871708962d3c2b38da91d8e06040d7804503c1030e06b8ebf00ae0124000922f074e3b04004925500e236a438780c30e36396c04b886102ca056e7d28e2481f7109c1e88c0b0f9a41fc38883a70012104a03dc057000201ea07bc0d70092045408880f701f63b1426686a917a104be6cc8ec281f703dc02487c30a161aa42de8ef881ef01240888e2501ae3afc02b80f70a063b1207bc001093a274c1e880fa81af015c024913901ae396c07b80e1020a0444712812f0b3a0b6c77c86a7179a1402097c19d06b649641df8b3f1d82125c76388610a1e1cec3a3815a81f30444712819d022a0d6c2de8fc71f8a3f2477c8423087e0efc7608ec31d8e125c25a850f10c23b143a185670fea153a070ceb100ae038489c40f78092015c1ad913901ee00b401585f925b503de024805722720d6c46840d78092035a070c35b10fd035e02b9139011a044c1ad88d100ae04d2061c175008a36aa024cec301ae3b1407c80c30092275a05ec49709360eec21f8ec6809302f475f80f706b6120c76180e119fe035c76280f90092389406180010ae2159c7398ec7087e06bc59f83bb1fa2125c0978e5b10c23f2c3898b4f1b5206040ee412f80ae0234089876081ef038467f8ec301ae3b1407c80bd1d7e012471280c308d63af49dd870d0e7203dc2b8834f1ce6125c1b040f7a7761c5c3e987130fca13a425084970461038607c80011e2d030e00083d307b23af467f805700f5012607c80d71d8a3b0c00080c307a60f6475e8cff0906122c02440c381ae3b1476180f9017a3afc7ea8ec70ace275a05ec0f901ae3b14761846b00020f34097849708be0dac08881930ae2159c7398ec700f206bc0709135098a33fc6d481dd052e00ec07b81651d7a030c05e8ec086d704bc24b80d71d8a3b0c07c80011c4a002c1b4cf1719fd002e6cc800b1f9639cc1b0c86106bf10b472d419381ae3b1476183cd01f2275a097c0d71d8a3b0c1e680f904f2274a07cc0d71d8a3b0c23583c501f204bc75e835f1d7e09e414b81931b510d7e1f38cff27761c5c3e9834f09423b049be85df1d9210ac7ed419381ae04bc75e80f9078a3b14761846b03263afc1f38cff27761c4c3f284e9069f15c42b38e731d8e0b0e21f8fae832704bc75e83c501ae3b14761846b073a2f841f887b50fca13a42b885671ce63b1c0d78181275904be07c83c501ae3b14761846b07020de41f683df19fe3afc0978da9083639cc2b88279140104be5a787170fa604bc24e8e2519ca302c739412f969e1c4c3f280f709d23b042b393311d8d03e61e280d71d8a3b0c2358001092e465c07c8ebf058604bc09487b71f3a0de467f8d990fca13a42b88e73083636a407b8ec10122064a161c0d701f23afc8cb8497078a3b14761846b0002102c6d482971d7a0fb467f8d990fca13a42b885671ce63b1c0d781dc852f2f8402187a881f3465c1e28ec308d60f9c1ef8cff1d7a00fc9dd84cf0e1e3b043d580f884f3126424e8ec704d73f3471241938802101c99880db15ce414c26440d79d8611ac00084891d7a064c06b8249a17e33fa06bc16f007e4eec38787ab01ae0f8c75f42319f7a3b020c9cec309123af40b7846b0002275c78b8cff007e4eec386870f0e721eac06b83731d7e00541a98ec11f7a4ec424b84b71d8e151409f8e2482df00041e383d51d7e005c67f4101800242fa07ed43f1d8d03ee03d8cfe81f30d4c1b940f787a2439c5a740eba16239ca070c0450a7903261af8361256d030e24b836b06b63b049808ebe817b02444344063885610a476488e71d8d014e0008fa8807b4d1c6a94027a9161d7a00cc3eb2569002e24e866c800712bc0318ebe80033b0c00080531b52006475e80bd000610ac21384251d923afc76084bb0982103c30f400380a636a40058ec5004e33fc07c8e731d8615c48d980bd092e006475e80531b5203e4739802719fe000476180c3007a378c0018ec901923afc3368e25098a12f416140c980321aca001c0050012000c05e849700163b140298da901f239cc761857101f63adc000869104e2355439b87cd1c4a41fc26183a71d7d02f65e0800080ef))))) (q (q (q (ReplayFast.packedGroup 6 0x15840808cff01de112a007c0191d8a0f3483f800f245d0026004803b19fd002676180091b52009c00ac0191d8a0f645a787170fa61c4c3ae80e30016000c2b0844b085210ac2128ec71d923b0468680910bea396c75b87f700c639ca004c0191d8a002c0008f530816103c7618ec1084a00ec67f80ef07b200543e687cb0e221f0403880750012421c12d83f701820d5a01dc057000248aa013c35b00323b1400081050222044c7128e5b033a009c6d483df017a04fc3a187d3002a01fc67f401580163b0c000840b00323b14001856101de0f6400a402786b60f7c0888e250226396c0ce810500323b140018561017a04fc8368fcb0eb61c4c3fb8e7300f233fc5a783d91d85006600580030032009c01d803d1d7a015c244835b01c244e4773852b0c8e23bc9e5859d05b500f6761803b0032000485f8cff002e10a42128ec727623b0201dc001000642fc67f80271b5200ec0718561078a01c40368ec2804f3b0c00180010016102c2958f530032009c27c84ed09121e4a013c0030002002c205852b1ea642fc67f80271d7a005c2148ec70afe3e82013c00b009e00641ad83dd01c20e5c08980f91cb500660008003217e33fc2b08ebf00323b0c0b3842701de005c75e8027068e112c2e487cd0e222d3c6d484150a56171c928860c804f005c75e80ef0016000c2b0800123ea1b846d440199d7e3b0c00090bf19fe109c06b801780061584085400b800615840b2800b1b52013c0c0817b1ce6396c0ca80171d7a3b0c07981cd0eb61c449dd805319fd005e0058da9000600048768da0802b103c05b844a801705940058ebd002a33fc00b8e730032396c0468ec300920f140b383d906b63b14468874a8033005c04980030a5a3bb200bc01519fe00ec0b281751cb6005c7128ce5000a3b0c67f83d902ce12dc7624017802e33fc01d80e30e32025a00bc745254100560758ec30006002c75e80170002006476281650ac2009c75f83cd084e00544128e24802b065c333849d002a1d5a013c0572455005e0748ec28017002c07180e501d633fa005c16500061584000800b1d8a009c00b8f171d863afc1e284270079009e0b2804319fd002e0b280010016389401380439a363b0a013c82519fd002e0058497093a126c75f8ec7087e000c02181650ac2025c38f875d0cce4484739400b80860594005871f012d002e0b280030ac23f2c3ae88610cce396c0ba8e72800b2d3c07191b480073b0c0018ec501863af402b80051d8e009c2b88e73035e002c088913519ca1ac436190f100ef3f0c2ad400b9c4a3b0c0018ec501863af403d80c91d7e12741f6800b19fd009e0028ec701863af4761807b004e03dc7128077084e0f7c75f40f7822244d467288990d6212f41434077800a3b1c01380031d8a01dc24b849d05863afa03bc02701923afc03b819d06bd03260618ebd07be01ea03bc0031d8a3b0c03d83c51f9e00543868077114633fa03bd0b1004f030c75e80031d8a3b0c03d83c5000239cc01383e1104a3afc712849d084e065c00a87c9181500563d78739074e005409f40279d8639cc0028ec701863af402b80031d8a01ec1e28cff004e01dc07b8da880ef03cc000808b1ea6102c2078ec10112109422587cd0f961c443e0841300120fdc843825b209a3adc44380771d75009e67f8ec31ce6001476380031d8a01ec1e28165009236a40bd8e5b032a45c401386131c490126079803b236d009e0b28cff000a3b1c0018ec51d8605ec72d819522e21d747ea8ebf1b32003e24b8278800b000c7628ec300f600040078165000a38944128cff0092009c7394049800201240028e250222003c0018ec51d86159c0618ebd00ae05d40c191350356339472d889901923de483e81e314160e64381850f081a3b02013c3c5004e3642002c00f02ca3b0c0018ec500f60f140d2849b027a33fc07f8739025e04fc73980050a8104f60018ec5093604dc76185670a6e030c75e813d00f5003e76180031d8a159c29b80c31d7a015c03d8049001e39cc7d28e25093604bc07f8cff027b0f842648a0081ff0f1407f412f8e7234ac1af40ff81de10a42b390c6801f3b0c0018ec50ace14dc0618ebd00f6003c712849b1736280207bc0491c461ca44b5400f9d86000c762856700f60f14000882519fe34540cd80f30f9a1f3c00787110eba2d3c03a81cf1b520a648438eb68187000c7628ec300f60f1400080f71d8e159c21480c31ce603fc712882519fe042e82e93ba81ff066c07984290ace126c07f8e5b1a5646bc3a140ff822603fc0b1844b03661f3446d8ebb20da0c440a140ff82ca05ec01e8da8818700040b780f71d8e000c7628ec30186389424d807b1a5601747e58ebf0e264eec1f38cfe818700040d58825018503de07b8e732162000407b8e73035e3b0c061ccff0186077207bc0f701f7040467f40f79d86000c762857101e601ec1e293bb00db042c38b40039d86000403680030491017668b8be0800704bc75e8e7301e601ec1e293bb0e2e1f4c07b800310ae3b1a001c00304d601247668ebd27761c343d7807b0006141402e8be11d7e180c8e1405d832e3af49dd87170fa603cc269807b078a017407f8da901f6114a07fc00327761c5c3e980f3078a03fc0b48ebf1cb610fc0da855c81f7071c75e93bb0e2a1e2407980011ea6091c1008bd7210e) (ReplayFast.packedGroup 6 0xf144d283090c0e2884346909323be3e44879842b01e6070413e8724817b181c51040978a7e1a744238f910fd20c2c72f90ba8127181c04b84ef1406024c26986bd1ebe283204bc097017a30bc1f9809309a61af441f87fd107213e427792d1173e49940614097817a0e0404b84f91a06094a05ec09709a61af405bc83710060d3204bc0970c72024c26986bd107e1ff441b87eb09f213bc05b852f185e3bc41f98b9f0e160c2c51e9215017a3dd4061c9c31cae25a205ec967192637b44cc40b7812e16c404984ef09a6278c4de8ad90616485418a8995268a19ea049c4d309f213bc5009279017a02dc3038a15018614bc2d38093141603144e288351efa20dc3bd8985254a4cd44ce864d1ecd030e27c89e6817b13e405b8607142a13bc500869709a61a1c2c985ad0b561adc41b8803113216dc4f3836f1d5a0f6a05bc4f9016e181c50a40b789f228642778a010d2e134c9a640978aee086203fc78524da4cca03ccfa3211e19fa024c0b70de201e4303860500fe02f406480490186181c86b85bf012e034c495820103ea41a4667918d0632233a069c0450402290a04bc097019202f406186070de2011432082010d161b7c28d86bd106e3104857881e812f01e405b8096819318143b340c38c0a02f44f740c18c9e43549838e86812f134c2c5407f8b1a034c2c5407980fe01242fc8a690c821bc4339860500fe02dc2fc804914d206e40da80c30c0e4a1403c80c1017a168c0648a25157a30246f28bcb07463a8c7b28edb1cd6392c6ac80f304160834623407f818617e430392850c0a01e406080bd0c821bc45e08d5701ae03245128c0901b215ec5e583a31eca3da404b83d300fe3d2a06cc359009224ac06186410de22d742fc80d714d219ca06bcd570ce5030e495804900f2035c2a985510b7e38840618d0481af154402485f90de2190422d867280f308040248607008a19043788db50bf201e433940c18182193432086f10ce6181c02293d28183030406b85f91bc9035e06080bd01b2032449586050c0e00a406b85f9144a01242d180b70ac2038464e8b3e81c3193400085cd1e4a3a347918d59171e02240798c27126229b432881bf2251036637885f90c0e4a1406b80c10192181451280bd00920c6c60483a3249214a42bd833f09ae3c9a06bc0c1019224ac30286f10bf2181c02480d9250a035c2bd924881af035c18d40d98c821bc42fc860705ee03642bd86de81b3328c7bc40d79f3e2ab2064c607040201240228c5903ea38fc2df80c3919e157a060c6f10c9a190433940bd8a56072205bc92b0c821bc40e485850afa011c339852d0402454a04bc33d1ed101e606780d10cc501263788d010c0e02dc55485c70de2025c32086730c9a18142fc860700f202dc4e9869d1b42080402285b11796427c41a8f7d017a297484f88410f4a20f4408876f12062ddc4838bc70536487c85b8e05009208ac18781c518964c6478440bda66a2c0205bc6050c0e01e405b80d307dd02de04b86f10c8219cc04b86f100f2167c5f1918504522f042af81b5110e0bf204bc6f10b3e19ac90d80790c0e0114302864115c608fc36f82b70a52141c462407b85363aca03cc92b03fa46142cf82030f7a2d84467860700f601e417e8097060101e6303807b0b3e461446782030c821bc436f85291b42398403c84c9099e011c65c40978c0e1d641a2889b0e56162c2e38607013645cc41d8dbf000101ee8c2859f119e011432086f10dbe1814258920880f3388c8b982be80eb0e2c1c0860c80e347ec983859880df21241a2921480db10840568f4d1719018e2a38ba880bb11642c740538d2a20342e94049874a166c2e84043a3aa131a01fc261051100ee9778d04807314ac9284027997a480a00cc9410001005e17986ab008a17fc037860901b100563058044801f165430a400b860a0a6c18686e4800b18dc41b883d1082200c3bd876f0f4a4c5c12b822b216e00fc0b88004801300ac0188ed6800703340da811d006d000615f800300160064004800f1d7e000471281111d86005c3f38cff002a204c6d440178a5237fc2468ce50b1606e443340019d86040467f80010226396c0078ebf00123af400b93bb08561c3476487390bd2125c430400180123af400c8ec50002009c1e283d706d1009e01c8e5b007603ec73980091d7a006400580030ac2000401387130eba1fdc6d4808b009e3d4c2058135007b01a448a403b8016000c000803d1d8e160c76190b119fe005401d8da8807b00e472d80191d8a00046958fcb0e2609240048ebd27763b0a01dcf531f12102a01cc42d007200642c580028073002400c800b000632bc9338dd2804f00fc209400f80123af400c8ec50016000c2b083c9001e11ac294848d022a009c712849d27161f8c39c825f10c2185c76340278006003c29480090032123408a8dff08d63af41a88ec507923394739855701f9003e005800f1b52013c0ad800100323b140048ebd07920e7424e802713a642fc1f8402780323b1424e8137001e36a41ce80091d7a000c26485530072396c02e8ec2801f3b0c00c8ec500123af41e480030ac2000421380e9002e112c67f87cd104a41fc9238e2480133b0c0048ebf00323b140058001079a009c3e68711001e3b0401d8da9169e092201dc40f0815009e0048ebf00323b141e684270006)) (q (ReplayFast.packedGroup 6 0x1dec9c982ae81cb36c407a80e7193d02f605e81771999035e294906120b501ee07c863300f6080409e407b926604d409f80f90c6618c492680e50d16183c4cf807b0ab2410c0fe820301ae265a09ac13501f104fe07c86330d6a04fc3b389e8827f1584307825301f218cc175813d941a14ec84f8e051072184493241358c6604d4620413792d20c1c4e140f9a49a200c99d924d01ca1ad407c899f0ece493407280f9133e1a2c2b0862f103e24ac85740f981f204d610089e881f31a4c100909f01f225b46dc8307138e283482a92d113ed03e610081190ce90396072868b0c6a091c2b0860f04a604d440f80f9215d04d62b0860f04a61a2c28e807a81cb1a2c77d82470ac2183c072825312b90396307909f107a20440dd81f50d163bec1238561008a025486a825312de17f44b6407b92d23bec4cd403d93fe14844b34005800a276402480e513be01144dd803d135200a44b0819304fd00f604a8045137603944ef803d13ba00144ec859f009222140148201119e064c57c89930b861a4c03d40e581ca001609a800513be04f409b800513be00f44ee86390b2a04fc36983070b6a258440092151e063df418589d517ba275a09fc00513be00f44ee8137064a16c44e78ddd1a26275c0c989d50a761e6c4d482f10af104de00289df0dd600f44ee89930bfe0c1431b89db0b2a363414040058b621ad484f8095000a264c01e89dd05421832002c305000900f601e81370c9e04f62ff89da826f01144dd803d0dd604dc18389612486273a09bcd3313ae04f401e86eb0736146c09b89d90c661a341538847045a0c040aa86e313a904f6022813713b21a3409e8d3313ad04f604a89bb1326183c2b0825312c2064c77d882c826f181401e4135808a26ea01ec03d13be00a45b789d8807b25844ef8045007a26ec183909f0d2620dc42087a5139e04d419882cf032504d602289bb060e0a5414d89930402276431981e51b72275a08ec68508be045628b86cc8223182c27d88d5207d02564be8095059e261204ac9830222263409b8987213e20e441b803d0a6604f434688750a3a20ac794863312ea02544c5411192fa1bac921803d822217fc088803d110604f409b8987131a1e2c31b863312ea0a844c54111807a220c09e8137130e2624088898d0d2a427c3c588350c6218dc7be897d12ea0b3c4c28909022a1bcc1588bf9130504564c28137130e427c42087a5107e1ff409e878b0c6e25644bc811527ca3e0c72b8edd0662150c1514111931200f44bf8137130e1bac305897b008a0dc408886ab05e2406410a80c309ea077c9f28e8a822304dc4c3803d12fe0dc4441813d0bd6212c31b898b01c625d201ec03d12f604440228115059e25f208ac6b5213e20fc3fe89850bc604d2088c137131a047408a842f022104564c68977023a00f4022897912f6256409b8987085e17fc4c08989061a04544c293e50a4a14fc26d8b5a823b00f4022897905e204742ff898b131225dc3518137130e18cc09e868d061a193c5ab8854807b00f4305898c807b00f45ab8137130e1ad408682ef213e20fc3fe897d232e148c4c088dd130a4f94714403d8c1626345ab8093213e20dc09e8137130e21d47948975007a25f209ec137130e1b4c09e814312fe024c09f898d213e20dc401815912b2043418385af12f1056699b80668287050c4be40f985de03e20a1c13f131a427c167898320aa261209fc60b027b04dc4c3897b008a25e41838959027a15244bf8371060a25d436a86d31e2221642dc8b3d101226043ed813f26da25dc18689831c560e844c2413f826e261c1b8811f057a11e465b84e1130904f60228979060e25644bd86d50da604dc4c3898d213e260c41b81b110061f5c4c08b4112fe14c474b845f185104de0248605026e178c303897a826f263435e883f0ffa26143038029008a04d69f2924f130504be34b86b7107e1ff471493290a7e1dac32a8653199215ca08ec6eb1bd225f208ac6ed092e0c9408a888312fa13ec6cb811d17b104564be81150746182c4bd4115864a1a8424b8115023a2d0c146883312f6134c4bf83711ff6151c4c1411d999a448208ac52b177e4e043c1897b09a613ec29b87c712fd04462ff810b85e2331a082c5a10b3a233a080c45f1f7e0f0a05ec1a90179002e34f800a81ff0f1c14b40fd9266386a004c01f001103ee34b8ce881f315dc37e40cf819e0a22006c661001903de015818a81e7134c110405b88ca016a077c41117a103ae02c87de818b0b9417381ef018a0bfa072c60513b1038e37585910cba0aaa070c2230001036614a8d4c80bb1f5c3f5805c81af0e2c29788771f09034e1c0919709f2158c1398f53206a35ea062cb6105ba0b849b28862800b20dc14d80051e51030e3558732817b05dc865409d82aa48ca049c4fd09de024c50484f9143622bc26983e9017a14c47f78131144234843468a13134a18dc1258305013a273205ec09309fa030c06289a50c6e02f2062c0c309fa024c4b984ef141213e450d853f09a60804510863313de289c2978c2f0df20fcc50989cd08ba071c1db40c3812613f427c92eb12e613bc5048a1b0a7e1a7426980c3040228843468c4f139a284c22e8097018a0c2c777816b0465031617e92dd02aa06f41d640c3812613f427c92eb12e613bc5048a1b0a7e1a7445688a909a6) (q (ReplayFast.packedGroup 6 0x31c009816301aa033405940d5808648fc9c1808f08be000c05f9009018e004c0a640cd868a0bf2009c0db259e02cc669808d03560bdc6ca8dd91d223a546ce8e5300263a3a059c4c90166132a063d009017e023c0018497018e06e40d781b505ee02346ec8d9d1ca6433c70f40c78086402422f855b087e031c3ba860c818f000c021923f270646aa05fc08f000602fc205875904b60bea05fc0032411023e0988043008a000c2988fc10fb1023615a810d1abd01fe03f844307a6056a045cff70086192439a407f811e33b2021c043070e13bc001845f14aa01fc01580cd029a022c457810d113901fe30081fb00860de475693790db61b7415f845f212229541c3836f232e000c04689b70d520bdc15886730c9a4b4c5348c4903ba08b41a5830b00fe440455e407fa20228944c78c21126e01fc5ba408d847e07ec02183791d5a4de436e82bf08be42441c4803709de29548cb80030172023417b8a73017e031c62440bf8d062c5c66993e6811b4de436e8379232e02e427783df25fa39a40a39331212a18aa045c6a909fe2c5a021c4ef000637fc641902d0dba1b6c0458aef011a010c17b8915075e0fc48a490a10469023664186dd01162bbc81686db09de0af448a9059075e0fc2045c2b1000640b464186db00860bdc12c90dd03f6465c64186dd09de0fc41d783b10cd634f442481f51269010e15e84f6801324cc09180368007000c100800900861ac422f8fbf09de2c64851814900ef24cc486404389de1ac422f8dff205a01547df8077136e0ebc0218fd722920fc203bc4ef08be428c3c8928f0292052c03b407d8de61fe2004c20100fa0024306407d83fe0404045807d057a2e7203ed2b90d62117c7df928f00fa3fdc045810102920bb4325852f173a035407b83030b26080400480032012124c05f81df029200ac32585c90d6209dc046841d210e028c78c83b90cbe05d40bb81291d523a047528ea104f6244a0bbccf919e233bc6738d0f122504a60948e85079e00120bace711cee39d473e8eb9122504a6112809481ef00ac297812901ee22aa045c07d0c9614bc7788d7880fb117c94786b10402000c1ca807d092604ac322808a811b0ad46af8f431ba101f622f928f00061ac436e807d0256022e434808d10e22bba03ec53108be4a3c100839518fa0404004923f09a601f404581d1008a077c358802b029202fc17691110616406c1dc8e490a6e1c2c0bb832f13bd022e04590c108623f5c7e28e488203176c95c40bf8d62052459082f905d9002600480bf0b824ae2004c0091f8213c435889330201002605f84f100061ac422f86db0a62409495c90f1136e1ac47e285db0a9600248208b50817f13c499686db20310246048892e817318a4988862c811f110c1ec815a800718fc358845f03fe4adc2d6859f0b5602e4804808f017e05245908003094642549d9862a8173117c95b85ab0b5a24cc756408f88be4adc2d5859f122e07fc31f808f0056392405c84ef02df4ecc559408f88be07fc31f86b10a9a023c9ec866b1a2102fe99e854c817b0fa40a4846702ea2c843588af7036a02f48048b6c817b052423390a302ea2c840c08f6f003e00c401582c90d6205bc0c1817b15ee06d488d863d22ca02fc2f880bc817f06d4446863d036a1e5c06f8f1904720bb413380bf081e18aa05ec63d017a077c7d98625223d060e1f083eb25d1060600f8031005605c20bdd2df02eb05d40a486b102f60f7c974417b87d205d20bbc70b056905d60198175025617720bac46702921ac40ba8c81173a1d240f3417588ce05d49af8ca282eb0bc402490e082e31704164416f87624ba455d84cc824707c48018fe881f303e40b7938322d6048a07cc45f01f22cb2091c12321a103e62338033003e03e491f416f88be48fc2668cab099505ae2e387328247007c0118f4f0299001e0038c310ec503e634485bd172501e62d285df099e189a033d08b183100f601e84d30d6a019c091807901f237141bf82011712243c31a8cca81f3012403c812300ce00f407c878b14520014291847481f3048c514800500ce14a401e84d302d6427c0b78b2b026203e42478bbd08aa062481040f981f242b40fb416f947e24cc06b872108dd05ae0918a29000a019c0b581d303ae36049a58d5714e505ae5148d8b000901e603c80668247019c5b78079940e4294002852313d9019e7228ab916de3a6201ec12302de01e4269803d13da278c34b80671959048e03c84d3007a019c0b5803d00f205bc595800509be1b44091815d140905be03c84d302d600f40b78b2b06fe254a0b7c07909a600f41bf89e880cf0dbc033407989b205bc0b5851b09a61ad474c87650c8e0e0c2fe807882df2dbc722403d82de00f434b86b9106e200c0b8933b12e105c62908a110d2e3ad20b7c4d302de05c40ba8a7b1bc228c20bac1710a422ffc6f08c4c82e30db4537416f82d6134c26f816f0a42394453c8de10a4627620b7c1ad12c637844b6416b82d6425c0b784d3021e22e44f3416f8d6a14744fc416b973e29dc1d984df14be3814546864f0c0227020b4d3c91c41059e22f874082b7110c67983d71d390566178860b09e213520a1c95b1322071c4ce413f87f226fa09ec05921e2009a026c04d256a48fa09ac6eb27ad03e685682ac81eb1aa4878856905b249ea073c3050c6e) (ReplayFast.packedGroup 6 0x22b442f8e87047e193401c806e81d302fc05d8085011203a445b88c31a8e03ec3f788b5103203de45680bf04020bc446485792422232a074c8ad017e02ec042808901d20c1c47d8d470fde206407f8901242a05b4185936d01ee239207fc8ad0176022404392110c3603fc47f40e98176220429288ad017e02140448087241a071c3a787530fd21e8c6a380e904020bc44a385791b46252a074c0e9065503fe2fd88a0817f02fc45640fb861a03de04280891a8e427471540e9861a23aa06cc5ff114102fe6ee888881770054456402b805600cc48a835c8147028c51282f126da1aac02a86050dd6182c08580c5203204f47ef842f205e0ba425b8be71bba20ec3058bc68147028c05d80bf0616036205fc0a3017e02ec880864d0c8237cc008921a81b3004417d40bba13e27ac05180bf03fa2d8410188410f4a04b452b80bb1266191c06c86b1020a3de40b882bd0292315c59082ed061635941958537142e2ac4724852b09e6347206cc0a310821e9441b877b025a295c05d80d9148228cc53e829b243e0c2c17d822d04a21b440d88a8281b3028c05f883f0ffa02ec06c804901ee0a6c59480e9167503de5638ad701d313747bb40d990821e9409680a314ae02ec1988049142d028e4f58201143a427c42087a5106a3df4349864b017624cc074823f0e4e4854815856d06164404326862b1f1e0fec36980df0652028c06c40e9944603a405d863301ee25ba074c9eb01cf14cc0c640bf934202fc50e82cf013102fe60e80bb213e02fc41b880301f6301407387ad01322c42073c6ef02822c4205fd09f106e200c05d8497017e03a407381b10a8e1b443778a2d1aca3a5c60e830b02a2144207dc637162103a605f909f017604b40748a5701ce20dc3bd81b113961b44290822d1482393451940e9817e125c84f88351efa20dc3f580bb01ce4cd42a3864d1aca0c2c17d82fd1bde055473385190d060fcc0cf8ed281cf21043d288370ef62ccc5678c6905360c1490f8637072102fe84f80e70c9602fc055811901d230d422b82cf18c503a608c81b1059e043a05fd09f017e2a447658c68817f125c073909f106a3df405d86b501d248542bc82d5059e02fa074c0e90c6603dc54181b1059e147454540f78d260c1c3c58db9059e2702074cc6f1d962a52073cc1d213e20dc40180e72676308a073c497213e20d47be86b5242a0c2c3738547181d02ee09689c88167026451580b3161a30cc04c8219145602cc57086990d7220d47be8cdf15d902ce08680b3013a28ac0dd82190b621ad400980bb028a4e0c8b58905047e18fc90a92331e1e18aa05dc68708c204ea059c09d1456043c05989f523e62d545e1912509ca20dc40187d708e619f42db40b3813a28ac04c80b301aa2bf2059c0b306e21c2433e84e3032102ce51581bb021a086404c80ba813b086407380b3145602640748aed145606ec10c809d170903a60738a2b04322e1a04ec09d158902ce10c80b301ce28ac5c140e781661a4c35c88351efa026451580d5161a2b849858b08817708bc58340b3843228ac04c80b3170e2bb40218b8109c61af45c2853b18bd02ce0868a550166026451580bb01ab04340dd8219045d02ee5708b07061a138c619870a816718045158b55061a0264491892504321ad460b911d1aca440442084370caa1e948b186d306523294078819b2112083417b8018814f137435e853f106a1f74994870b04fa129407d8c7b073e1f1204cc0a7011b026404685b10166427c41b80d501762e24073814126d22a32073d36914b102ee12380bb12c6272c5eb85a68177091c35a850912c624cc29789cb0486416c05d838d1ac50356059810d0d26026431b92b90b263e3a059c099048e16c435a893304a6031c05940cd85220482063ca551d2e02bc17b880506f60e341ae8ae6817f09a4373830b0a2102ce31b809922c6091c0ae801104d22f6a04cc099014f086412385b126ee1dc493e409981320c1471880a701321af441b8803060a253c3008bb3172e41545d540a7821e18dc35a80a71c1e2dfa053c6370d7a20dc4018099060a4da498b8c730b2619f40538b7b16fa41545bc40a7906e043c31b924b153227d45cc8b910c7a10d204cc693021e18dc6a440918a6618f4a028421014e0242046c165021a0c2431b82470b621ab4292808d008a4b7c177937b1ba2043c28d810d22c619dc35c8837100616e41b78c83168a2702046c3090c6e1ab484f883710821e941638a5300bf039c85b4041a4e632ea009d09b0026023c0ef401380060bdc009909b011e000c0464013817e3674009808f0086000c24b82471d22010402f8e8d079a1ec474984471d15017e74880e901060264745821d1eda0f4c38c8e931e2e12dc25781eb0eb2387c74a8e831d12017c721409986b649ea020c9d9021a2f2a009c4970006010c047900900260bdc0ef808d1bb202fc6ce80b31d1a031c74783550082091c74880e901321c7483f81c3060632fa063c003011e4024009808d03be0bdc05f80b31d1a3674021849708d6031c9c180cc818f000c0479009002602340ef82f7017e02cc7468d9d092e11ac06380cd9d1603fc74840c7a59e4c5406d83488167023c80481df092e091c25b84af1c3e3a540d28dd91b3a010474880e901321c7483681848027402405f808f0086000c22f923f2706)))) (q (q (ReplayFast.packedGroup 6 0x1dc011801f06b608045eb808316321f0c1ca83b90a5e23ba011c933012e080466c4007800e00d4017803300460d8c1b28367004a475416484310d560f0406e80cb01b60bec031824504021832031c63911d90096003836706ca0d8c0118033005e00d401291d5059210c43558cfb057e18341008cb9005216a2012c2d523a9001e003802501960ef40e583ba804b001c26980d9004a0114499830b05e20e741908f19087210fc03283bf0a0e14247e285f9160a14a484d84551fce32c47bd81bd191201e451086970d721f8403192c10daa238a03ccc5d17422c9c18292c080cb0ee4a0685bf0c19001e012832101b2009416988bb01a2001c6e384ca800f0344233845f0976125c06c85cb004a0b4c168893305e20b041818f7904c6001c36c86dd0c8a19bc31c858903422f4403282530101001e06c82f10c1a0ee401282d1008a03dc18182630976125c2e582d311760b0400386db0ce21bc407781a100ca020430c81e3111602849a1807905f2099c1294065807209b4240807f274e20bc6f58d67085635ba003c045060624cc339828300ca2234855858b000e07641294007808a2ac4857800681ef0af406c40e9856a02366af808d0285034606c804512660bc47de83bb077e45f409280cb1f8a17e458280f70b860af406880e881ef01142c586f1092a076a074c1e300fe01c40748253033211a2074c10f1042357c33c813e81a336146b9846302c63cb47f48096804b22ec06883bb077e036c2f385d90049034645d80d1096e12ac17680f7077a03740f340d181b20bc407480d107721834651887e81d303a41de40f7896e50342f693b481d33f1425f85e72769001e18582f1008a48fc00388e9012a01c44ad8aff12bd036645d80d901d218341df83bd01a20412074c8bb0dd617fc80c83bf096e12ac39f40d99f8a17642f390292736456c0db84bf029d031e3ac803a817f05a417d40bb9386071c50540b1858a49d4607409783fe21da045c2f50bfe0062042c085086e10a47b240859ec610ac7b5408384ba1dc2038c9ef00e2288419b892b139a020c4d28071144227bc1678a1b142614ec04a8973056a42dc3d187fd1cae134c6f0860717a1020e0388201144101c64f782cf1436284c29d80850d1a01c404189a501ce0a844b98a270c662c744e68aaf060e1de41858847012e26e417e87e914120554001936313f9020e03889ef059e021404a8083163a2732041c6370d1a020c18286d680e327bc1678085144a01c44e6808b134a003e182800e811701c44e68a250d361a344f782cf1436284c29d80850c86039c4b983070116289c3198bd48117485411f830b065a1c12038c095144a27bc1678a1b142614ec042934f025a25cc4dc820d00e2289c05889a514e608fc32d928b01f902263268848810b4bac042810e810f43544078811102a217499c408593de039c09889ef010a01144e68767144202544d2808310164cec4a78a2703b22892042c09303d1020e31b830505361e943c083910651020619a81de80eb0bdc0004039807220dc05f406f9b4202ca01cc0bf01d201d406c88351efa1fac3bd8751017602140448083010e00e40378305049e0a6c4698d4711ad01be05d88df241a22ca01cc08b01760c9401c86b5010201bc00880c705f60c2c80f8c5501322c8c46f40e981b21dcc045407581b207ec07b82bf0116485418588351efa03a403a8039040202ec19286b50026407c4908547123d01d6045808103fe21dc34485a500721ad403a83da81d30b5407440f7811604c40b640538c9a014a074c0bb064a090401c40d981b224743f58085011224e46a382cf13e903663f58085011247fc448408b81d224b406c808b007103a606c8039011600e406c82cf013223844a880bb01d21af441b8751241a039c46540e9807202ec19281f5007a138c001893c81b300e405d80d9213e20dc3a889550092254490680c91195036601c8c8f01b2228407485f9125103a601c80d9114217e49268643010a02243f5894723fe351c49d8dd71299036604480870c3502ee05d80bfa13e00e205dc881125620dc40a87eb1072011437980390102021404480bf043202ec4a391ff24ca24ec1a1894c817f49f487a937705de4b7c3b8816917ae09742168c968177011401c80850112021c10c894712aa47fc93285190c3624ec4a6893f202e2282045d09f241e4842037cb4d007302ec440806f007221e2037c87300de0a6c1838083010e093c3bf87a10116054c43e408b915a1aac03783070106021c17886050bfe228404586370b2a09542da408b8106021c46c829b049e1df43bf876d0f42089c103832880df02fc45880bb116e00e445988ad010618142ff88c91142165416f403981d2225c037863f115a00e4444406f915a1bb403780850112020c04380d9103a206c3aa87f101ee012407d852123fe146428a853701160c1c6d18173219a24a2045c8ad0dda02ec47b808b11f103ee05d8089010e23ec4a383071b46146c7d0892081ef0214044894b0a4247fc28c8515127a38044a140d9915a022404380f70c36036207bc2cf125901be07480bf118e03ec3f7881900de232c9088049119101be05f80e9118e03ec3f788190fe203dc03740fb915a1bb405f88c3010a02248ff8519117a2304045c529011501be05f88b50c7e03a446380bb116e) (q (ReplayFast.packedGroup 6 0x1145b49305175e002c94181530fa2071c21b838f0f3e1e8c3c787fd1826006461c80571c1211242fc8a25063a3ba432a82cb0576007a00cc02b0c0a17e492282bd063a0062015c693001e24cc02985b1021a427c2d7883510823df43d2802b00be18fc90a823f0e4e0c2c190831f22022bec3268f8f0c56022c0ef809707f6037c15987968117022c1678b8481170ca414a8d7e80bf014c086909f106e200c004805f0da249d4043c601014501d606989d080bf014c84f8837001e3ca44cd402b80a6043484f88410f4a20dc40185af00564cec59a8a8515a2017c5d6402b80a6043484f88351efa20dc40a8009078a21042d7800f0056028c1668a8512922eb43228087151a319419681c7004a37bc652807518a1021e6eb82cf186e0b1471a402b80a600ac086407586161ac45a8405380a60024022873d00ea008c5b34075808a0024002800f009217e403a8aa7145e2b2c7f58aa080eb080484f88410f4a01d45258b4715ca063c5b240758402003c043807505360c3451d8e11165d01d635a80751755021e84f88410f4a42e48e28be480a7181c50640358e4e014c539400f8116003c4b48309060e00d46368ba916620c4c01a808b159a1b4c6358969060e2ea42d78b67010e2c746344035806a003c038403592d20c1c045810d006a15e456080d9175900d608682ef026d005e349829e801f17fc007801515060c1c5d5400f802a03a404586d50da6005c5288a81001e28ec01a8a4b010e038c5424017802a03a43698307002e00d45a3808701c62eb2074caa7060e28ba045c08b040228ec182892b14a1022e1008309060e24ac57840178d6a17fc0748309060e2cdc54d8af1002e022c1068ae481d32ccc1848a8281b3427c41b88032676036454083070b5e2ea206cc6d3213e20d47be8837102a183c10081fd2672296c9af80a280e708040398071016f0bbc109830b25da440204bc31503fe24cc3188097242a08fc1858d65220214dc326862b109e03a42678e48812f02dc84f40339966025c34186af01b21e2c0768033146d03b684f88351efa20dc40a8803014649d4072d339143d00ce90a823f02760c84019906281b303640728cc10629025e06c8009012e03942bc86010a220c2c074cb9f1ac90396659909f107e1ff401e80671e8615d492782c518a9025e00489331966036484f883710061e2c07280e9267616d4521859303f6025c34440e9a13e20d47be8c55143e4cfc3008c1c81cb002484f8837100615e4300851101460c2c93a8c551ac9038660686371615036635a801308be0346358916526de0154816800880c300c412190031b11008e16081f50d6a0bdc2bc400d8f321fcc006802300c20b2a061c0491b42272a057c0f50a2d02961e98004813f2ba404c932e810b1a3431b82108107027c05292151e3248cc21e815f04c1020601e844e80f3011400481f4804b13740124075841a01d203bc4e5282501964cf8635143d01760878c6100ba27d2031c4d10a05007e0d2801e80af139c2708c3880730a2c83787be806b182c004402f801206ec31c80091b420432016c607001100ae3008008804f1724186820d01c23c6a012c039025d008e01c92c8803f00e4835400d80721cba004c005000f008c15e8039000e00341818023004e009401583ab003e0bc416082cf0de2375c36f85070af616141a0832f0336002488b866b0bae19642dd8853080a12b413693a70bde4ff45d14009800e0094013802b00461bc436f857b05e2375c2838e49003e4d746d082cf009219cc01681ff001100b60228c591c7e100464a87771fcd00ae00f80230606009c0128561001a001c16086d90dba0124332866f04360eac429826501ca00ac16b905f17460f2c083802d0b020cbc19390b2805b00e413781a3020e0d047ac8433010900ae003800d004a0c0c00f80490dba1b6401182f10cca086c132866f10a60394322835d07de009c0158045058217dc2dd86872912141c24b802f09a200b41698bba805f0eac2b08581218a0cbc5d18197105e1ba464c402d8b1a13442d982d300220a4a00fc023004a0bc400f402b8d0a1ac4a448506804f0c0c0068007041d00960068007004a0c0c107402580460bc400680070a12142c00192b9008a142428580af03be0c0c19785bf01d1008e006800700430c0c41d401f80921832006c01f0bf2007c003802505e20af402c86af21e205ac5da8021001a14bc1678669043608140118d62804b016435790f102d61784015821b001a00da011c0030a11008602c8026803f171c30682f10dd6030c8128cc6801b01640168be9040a14bc3258ef0800f001c010800d0b5a009412181f8801b0084499835b117601dc00f9387004611146438f1f027200348b64023a70e007c1ad85a50b3e05ba010c35b1176008c01080770ade4b9408d815f0d12170464a402180460d6c45d8025019610e40f9868900420efc95c80ea804300842fc918b22d611fc3218df303d90096010835b077a0eec97d845f0b9d008e1ad88bb004a032c1de83bb03f6000c03b80230e923362012c35b1176009406d83212056058411d8076804b0d6c0178933117600941808035040207ec02c890d0f860e5408d800317260b3c284403586020d6c4998057022633da017c93305e24db410080ed122a10ea012c933046e037c1ad88bb0476) (ReplayFast.packedGroup 6 0x1246718d030c96105c20c80a9210e1b6c30086b1059e192c00786730d0e16b41308e5d0292255c0354049803e0074515804912660ddc1c280e7017a33da024c01f059e006c10f801f06de427c41b87d7000e127c02483f3059e006c41a8f7d009e1934615404f803a0dbc84f88371006192c31385930b6d0126167801f003627d4003909f106e1fac7ba89f0803b007410c85b1009e0264379801f25be0bbc9bd835d009214dc6b2830b20a20b8a027c01d0de608642d892df26ee0bbc9bd835d0ee2013c31c8d110c9a293c880830b05c5013e5b789a280930bbc37a8a7f1922503a00ec01d0132013c08786d1213e20e4024868b000e014c028404f8b620074059804f00be001c046909f107e1ff4927809f09ce001400d803280bf007404c899c809f007404c899d00be001c00e8933009e427c04c85b1062a14ec71d8c5f061628f44cb405f80921e2a027c01d213e20dc04c80490d16013c82489a2809f0074129810f00a6427c41b88032676419a00ec0490b62007402f800700c207d4769909f161e20dc40187ad009e4cec5fd40618a1a007202fc01d0a5a0fbc04040538036007a00ec0530b6200740f889ca80a7427c41b8803059e265431b927500a626fc0a0903d00af180400f4053a13e20dc40185b924ea01243458371103e0014300903c80a3468c586404f8a3e1e2a024c0490da6007c8b18086809b13cc1f840498b621ad40dd82f7057e4f247ae8055040a07cc19182fb01ba033200ec01f09f2035c00e8204808f48540d39232805f15f42c2804714e500a61fe88a70211008e10783f10009007e004801e8037182c011802f02620e0408b80a10a5e107c014849310621a1c2318049003610840558253198a0df46c48477117e3c3a024c117135500be01180290f29008e1c0802309f2274403a80690c9600ba011c643232e15540148023071e4b2c17b82b503be3a52017c1330a5e107c75680610e4201b2011c029013a001c8cb8c2f25a20fcc30380231abe2dac6468b62805300a43258587211e0e048cb852f005e024c33f402f8052192c2c380a90a5e0e0420f8d3b005e34bc246402f825611f42184029805e00a402485a7185e1024065805104a602b2024c02f0c861562017c02f070218f42c3804d07b6013c024812b1a21013601786872532012629781d4805f00bc29783810c7a107c2c3824300a2006a017c3810a5e18f420b841f07fa090c7564029965601d2013c6870591008635d8006803f007c03c86b5004e33442e385f90052011400282f7004100a602485c7000a341c25c9259076a32e404d866b247e0af495a8cfd01e6178a013c04d004e007c35a80050d261ae441b8835107e1f5c7be87fd00520124017807713ea001c29d8e5719be2922026c027008a001434989bf09ca1adc41b87d7005f00142728db7000d009e35a8338803f002c01780b280170114005800d804626d2005c0450d6a1f640058045000a3f7435e88351efa07d44da89c71d0e008c182864d1c06267a005c045000a3f7435a86bd10821e9441a878d1efa0bdc0fa860f136a40ec4e38023201a3dfc7058329012a10dc138876b01e218e46d0800d0a16009c32b40078016001c4e1400b8016011200bc83b0009001e00b8605000e2832005c60b002d001e00b805700160f1400389b08017025402680c11422007c160800b064a08ba026ca0f0bfe005a00fc0170dd6007c28d805324b62a6c0268b3480a7007c28d80170dd6002c02981530f3a200c92d82530a36005c375925b0bfe0b3c05840578c160012029c01f002e014c1678f4702222afa029c01f002e002c08781311d2e403c4668ba50a2d007e186868d003e266c1088094809b17fc0608b32803f005c0058637133604d44f24017809a01c400f801703ea18e4037800a802f01c434980171d6a005c0298635048e183c038909f10821e9400f800b1be6094c320864317522ef4004878b159a2bd485b81bd1b15014e029801700e2427c41b880304024cec5064053802e183c0058253059e2c2a00bc053002e01c400f800b00ae2eb461b8b351be60c14318864316261e2a02bc00b00a6005c038909f106e007c34586391b42043c3b3899b01322ef440f80e10012007c038800b0c72368404c8ba91266427c42087a51356291c1be830b134d014e00b8071001614c4026805307de02644cd405380e2427c41b88030016113c59a8253007a18dc3d6404d80161d9c5064017802e039c0054017840201c4005801718d6014c70b8e02802f01c4100804d213e20d47be801718210136038804d0c9a44041858053242a0b12029d21518d50136005804d1c0631aa026c00b1c060b1200fc071009a08649bb801e809b2834064800a80570ac495f823f1a9a05fc180401f85de04b418b86af0189006600484d4801f07ec164400b801e182c005400f805601c2005c02b00e2002c506800f003227cc04a81ad000a01144e185f3142200244d8830d010a038c4cd401980320114004800500161bac00f815909aa0474026805303be25a405d807f0d824dba029c00909aa37fc0579008803f17fc3758045000a4094181801f09f6349414e401f808a077c2aa896901762e7c74a4019912627940ff81fb10ee00648bb8159057d00663d986c51fed002e100802b0c0a012459b8a8715a6319c30380050012))) (q (ReplayFast.packedGroup 6 0x72000c007057e006c00086eb000a004416c800f1009001621d80eb27ae1872000c01b003e0114004873d00020c0c04a8eff000a089469880a52589001668f80051ded007e0228009018e02fa00ac48902d50046003860b002a122c00882be802b001c36d811d0029004600386c10021006e3028006802b123400d8013000e1b6c36686ab0d4e000c36e80150606008c10b83c1003b19cc065803a80370af424840138c16001a008c00700061b6c08a400f974e001a006cfe7001a15bc0b1400d8062048a001c0070c1617fc27880030d52003c0b3845f00220d6c006914a8023003c99686db057a4092007c0110bfe003a008c4f1247e1814354845f00864dba007c4f1207248fc30286a9000603e2006c0db20a6314a001c02d08be000c068400b897612a4011400587ae0012003c0710d6a00343b3800f000e00340058013003624cc31c835d00220bec19183450eb20a44067803f109216b402c80908037002c31c800d269e24cc37c835d1eba004419d80b906021a1c341817902fe2b7c081828f0df5004e007800d0016004c37c801105f60c04199817d057d004e007800d0022001c682400f800e0034005802b045d001e006800b0a1a002c31c801f001a002c007909f106e1fac0098011213e21043d288370fd6003c0058577003e003404a830105f605540af830b000e440432686290c56344434383f3198647fc58d921f137d004e499823f010648cc003902b1a9a05540af888d0cb610f411e884f0c561a1c1268cc307e642648ff85150a7627d2006c00d003a02dc00d800d003a07fc100800b0c72427c41e8811003e015c0078021213624cc0519215047e33042bc82610d2a0b5416986870b26446c57d80131d32002c00f800d213e20f4408801b0c72008400e893300ae028c11f8695040215e490a82d505a633043438593213607fc130911b15f6004c91981550616003c00386f1156e20dc3f58835004a47fc1f98e550c55004e2798013099a457c4244025894e30b2010c01b003a08040058639001a427c41b87eb003e003c90a823f198248cc019857905aa0b4c13a868702aa01ac012401d801618e400d800d003e00749bb86071eba1dc410285ad01710076013801b003e181c18a801c80370b3c00f801b001a427c42087a5012a003c017860715d200a44fa8b390042357c85b8bb08053003c00f801b0c0e27dc007801f0036181c574909f107e1ff40108d5f005100be006800f003e006c1008ae9016e357c50a909f107e1ff4014d24f000d004e1d8804c801b004c007800d005200bc04a8037041a447441a8f7d006a002a01bc00f136900be0078057143900a60078027142a00a400f801b001e19d2014c315001e009c84f883724e61e2c544899f001e1a2c9e3896c804f007c00586390096030a012c007021e315428993d50c75007600780408017004c00f8027003a0094005800f00362c3c533878a804f0094005800f179228fa00ec00b001e007400f909f106e20d440a8f7d004e2a4c99c8bf4804f003c012904f001600740078e7b0f150076012801c80434b7c08f8020804b003c50f80270de2427c1ac8f890a36001c0d88025003e00a435883590c8a1bc40058601156e3dbc5a8830b0642440493f864d10e235fa014c35903ea00bc5398e1725b9009e03d800f142900960078c0280170094378800f0d6a490c84f8007004e002c0fa8b53135e29fc57a85370362317c6164027804a14b41ac801f213e20d47be8837102a37cc318800f0c020394051402584a60094013800f213e4264003800f0a7606c462f8bf7011e300a013c007213e02d441c85d4804b094c007909f106e009c08c802500b9009e033800f213e20d47be8837102a31dc99c805718e9009600784d3007a402c574401d801e0192009c607003d003e0098027001e0074014808f0c8a057403e8b831716427c41a8f7d1bae2e1c29f933f170e23cc00392c3014e0092014c10d001e007400980731379004e013801d213600a419281f5213e20d47be8837102a003c01385b10d6a007400980391aca00dc166803302ba09a201cc00f004e16c435a801d064a004c84f88370fd6200c18582fd02aa4cec6038c192176001a01bcc0715b23062014c325001e009c2d886b5003a004c31f823f242a48cc1858d652202193411e8f670c561a1c01480071c763002014c529113e13e400f4027803a035401380370052007400f909f106e200c99d8645001e2fec01c89f507de001c28d8047242a08fc5f8830b09e611b404491008073009c01b89bf001e00a453083070d2616c42b080971b7100de01b8029213e20dc401801d003e4cec3f5800f0b6201245358a6507de146c0038cc1242a48cc0238c5f02ae15e434384850072298a024d09f106e200c99d800f13da427c41b8527003a007c3f5800f0b62001c66092152466011c62f81570af21a1c24289e3007314dc0354029803a00a400783a113ce00de82180068053003c4f04027816e0072007cb6f059e003c00f801b000e27ec8218a18801f003c024801f003a0b3c00d86b50a0a00a430080270c9600dc12d8273083200e43394037948a2bec1f840278c96437412c83f107fe2912007c01f0092338c00e8d031456003c00d87d503f6180414286b1059e07fc15e8027006e052459084a300d5003e00e801f1456) (q (ReplayFast.packedGroup 3 0x1b1449980030a9200140049249000e000436582bf0d7e0054362839b24b63d741298017196e0efa004c05502fa14b47f484710a05001600380010d960afc00181270a92002402285350d7e1b1449986891f7e21a42df900523aa0e6c1d084b100c5000e00380010d960afc02a86bf0d8a01140048003000a1a248b280e307363fcc2438dd2800b1a1c23e8fa68007001c36582bf00aa1afc36285c50b7e1b7c344847b1f4d000602280090a6a001c00080190d82016c00183030bfe314c233816b000a1b743228639001a002c66d8252800b001c00086c10032000c02d816b0d8e0c0c01180070bfe011400483bd0b96) (ReplayFast.packedGroup 0 0x4c00385ff000e0c0c00086cb057e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37430 : (runProg 6 (evenMask 217) (s37430,get4 s37430 0) p37430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h38 h63 h64 h76 h82 h84 h90 h93 h94 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z4869 u12 12) u76 76),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1919 u109 109),(R Z5718 u38 38),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7130 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z194,(R (R Z3999 u12 12) u76 76),Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z5030 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2169,Z5864,Z2169,Z2169⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7429 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4455,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5250 u109 109),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2289,Z6810,Z2289,Z2289⟩,⟨Z3326,(R Z7696 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z689,(R (R (R Z4759 u12 12) u76 76) u84 84),Z689,Z689⟩,⟨Z1749,(R Z5598 u38 38),Z1749,Z1749⟩,⟨Z2487,Z6892,Z2487,Z2487⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z4892 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1976 u104 104),(R Z5741 u38 38),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2758,Z7195,Z2758,Z2758⟩⟩,⟨⟨Z288,(R (R Z4031 u12 12) u76 76),Z288,Z288⟩,⟨Z1203,(R (R Z5094 u84 84) u109 109),Z1203,Z1203⟩,⟨Z2207,Z6727,Z2207,Z2207⟩,⟨(R u57 Z3032 57),(R Z7469 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4523 u38 38) u109 109),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u93 Z1591 93),Z5275,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 Z2358 62),Z6831,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,(R Z7744 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4779 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1770,Z5619,Z1770,Z1770⟩,⟨(R u121 Z2541 121),Z6939,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1064 93),Z4932,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2022 71),Z5772,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7265,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4087,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5150 u84 84),Z1341,Z1341⟩,⟨Z2232,Z6747,Z2232,Z2232⟩,⟨(R u116 Z3106 116),(R Z7591 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z517 u12 12),Z4602,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1651,Z5305,Z1651,Z1651⟩,⟨Z2408,Z6849,Z2408,Z2408⟩,⟨Z3428,Z7791,Z3428,Z3428⟩⟩,⟨⟨Z762,(R (R Z4829 u12 12) u76 76),Z762,Z762⟩,⟨Z1816,(R (R Z5655 u38 38) u109 109),Z1816,Z1816⟩,⟨(R u82 Z2596 82),Z7018,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1115 82),(R Z5002 u38 38),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2117 121),(R Z5817 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2863,Z7370,Z2863,Z2863⟩⟩,⟨⟨Z334,Z4239,Z334,Z334⟩,⟨Z1387,(R Z5211 u38 38),Z1387,Z1387⟩,⟨Z2253,Z6775,Z2253,Z2253⟩,⟨(R u63 Z3231 63),Z7627,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4739 u12 12) u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1695 65),Z5468,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6870,Z2454,Z2454⟩,⟨Z3498,(R Z7823 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z808,(R (R (R Z4849 u12 12) u38 38) u76 76),Z808,Z808⟩,⟨Z1848,(R Z5682 u109 109),Z1848,Z1848⟩,⟨(R u116 Z2646 116),Z7078,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R (R Z4874 u12 12) u76 76),Z922,Z922⟩,⟨(R Z1923 u109 109),(R Z5723 u38 38),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u116 Z2706 116),Z7148,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4007 u12 12) u38 38) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5036,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z6609 u104 104),Z2177,Z2177⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7444 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4474,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1520 62),(R Z5259 u38 38),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2293 u76 76),Z6814,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3337,(R Z7707 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1753,(R Z5602 u38 38),Z1753,Z1753⟩,⟨(R Z2501 u104 104),(R Z6896 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z4904 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z5753 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2767 u125 125),Z7220,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z292,(R (R Z4041 u12 12) u76 76),Z292,Z292⟩,⟨Z1210,(R (R Z5127 u38 38) u84 84),Z1210,Z1210⟩,⟨Z2216,Z6733,Z2216,Z2216⟩,⟨(R u121 Z3047 121),(R Z7482 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,(R Z4531 u38 38),Z473,Z473⟩,⟨(R (R Z1628 u28 28) u64 64),Z5280,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z6835,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,(R Z7751 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4801 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z5626 u109 109),Z1788,Z1788⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z4956,Z1079,Z1079⟩,⟨Z2048,Z5784,Z2048,Z2048⟩,⟨(R u126 Z2816 126),Z7274,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4099,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1361,(R Z5163 u84 84),Z1361,Z1361⟩,⟨Z2237,Z6752,Z2237,Z2237⟩,⟨Z3116,(R Z7596 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z535,(R Z4633 u109 109),Z535,Z535⟩,⟨(R Z1655 u94 94),(R Z5443 u38 38),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2417 63),Z6856,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3445,Z7800,Z3445,Z3445⟩⟩,⟨⟨Z778,(R (R Z4833 u12 12) u76 76),Z778,Z778⟩,⟨Z1820,(R Z5659 u38 38),Z1820,Z1820⟩,⟨Z2613,(R Z7027 u104 104),Z2613,Z2613⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z5007 u38 38),Z1129,Z1129⟩,⟨(R Z2131 u109 109),(R Z5823 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7378 u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4334,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1391 u89 89),Z5216,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R Z2264 u12 12),Z6782,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7639,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,(R (R (R Z4743 u12 12) u76 76) u109 109),Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z5486 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,(R Z6875 u104 104),Z2461,Z2461⟩,⟨Z3505,Z7829,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4853 u12 12) u38 38) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1858 116),Z5691,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2651,Z7101,Z2651,Z2651⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R (R Z4879 u12 12) u76 76) u109 109),Z935,Z935⟩,⟨Z1959,(R (R Z5728 u38 38) u109 109),Z1959,Z1959⟩,⟨Z2722,Z7157,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4019 u12 12) u76 76) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),Z5042,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u122 122),Z6716,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3018,(R (R Z7448 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),Z4485,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1571 63),(R Z5263 u38 38),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2316 u61 61),(R Z6819 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3353,Z7719,Z3353,Z3353⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4771 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1759,(R Z5609 u109 109),Z1759,Z1759⟩,⟨(R Z2506 u104 104),(R Z6912 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z4914 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5761 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2772,(R Z7238 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z296,(R Z4051 u84 84),Z296,Z296⟩,⟨(R u120 Z1223 120),(R Z5131 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2221,(R Z6738 u28 28),Z2221,Z2221⟩,⟨(R u121 Z3060 121),Z7571,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4545 u38 38),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5286 u109 109),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R Z6840 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3412,(R Z7763 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1796,Z5632,Z1796,Z1796⟩,⟨Z2560,(R Z6987 u104 104),Z2560,Z2560⟩,Z3644⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3878,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1098 u18 18),(R Z4983 u109 109),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2055 u56 56),(R Z5792 u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2838,(R Z7284 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),(R Z4154 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R (R Z5168 u84 84) u109 109),Z1372,Z1372⟩,⟨Z2241,Z6757,Z2241,Z2241⟩,⟨(R u62 Z3191 62),Z7608,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z544 u76 76),Z4659,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1663 1),Z5452,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z6860,Z2432,Z2432⟩,⟨Z3452,(R Z7808 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z788,(R (R Z4839 u12 12) u76 76),Z788,Z788⟩,⟨Z1827,Z5665,Z1827,Z1827⟩,⟨(R Z2634 u52 52),(R Z7048 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3694⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5013 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z5830 u109 109),Z2151,Z2151⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7411,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4422,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1424 90),(R Z5239 u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2271,Z6787,Z2271,Z2271⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7669,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z667,(R (R Z4747 u12 12) u76 76),Z667,Z667⟩,⟨Z1726,Z5497,Z1726,Z1726⟩,⟨Z2472,Z6882,Z2472,Z2472⟩,⟨Z3517,(R Z7845 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4859 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1866 u104 104),(R Z5708 u38 38),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2657,Z7111,Z2657,Z2657⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R Z4885 u12 12) u76 76),Z943,Z943⟩,⟨(R Z1972 u104 104),(R Z5734 u38 38),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2744 u61 61),(R Z7166 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4024 u12 12) u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1187,(R (R Z5062 u38 38) u84 84),Z1187,Z1187⟩,⟨Z2194,Z6723,Z2194,Z2194⟩,⟨(R u57 Z3022 57),Z7457,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1581 93),Z5270,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2321 u61 61),Z6825,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,(R Z7734 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4775 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z5613,Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z6925,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨Z1053,Z4928,Z1053,Z1053⟩,⟨(R u71 Z2016 71),(R Z5766 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7250 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4079 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1250 57),(R (R Z5142 u38 38) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2225,Z6742,Z2225,Z2225⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7587,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z505,(R Z4559 u109 109),Z505,Z505⟩,⟨Z1640,Z5292,Z1640,Z1640⟩,⟨Z2402,(R Z6844 u28 28),Z2402,Z2402⟩,⟨Z3422,(R Z7771 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4811 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1808,Z5645,Z1808,Z1808⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7011 u104 104),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3882,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1103 82),Z4987,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u57 Z2089 57),Z5800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2852 120),Z7303,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4167 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R Z5174 u84 84),Z1376,Z1376⟩,⟨Z2245,Z6763,Z2245,Z2245⟩,⟨(R u126 Z3201 126),Z7615,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z621,(R (R (R Z4733 u12 12) u76 76) u84 84),Z621,Z621⟩,⟨(R u1 Z1675 1),(R Z5462 u38 38),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6865,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3470,Z7814,Z3470,Z3470⟩⟩,⟨⟨Z804,(R (R Z4843 u12 12) u76 76),Z804,Z804⟩,⟨Z1836,Z5673,Z1836,Z1836⟩,⟨(R u116 Z2642 116),(R Z7072 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3710⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3983 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),Z5022,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,Z5841,Z2162,Z2162⟩,⟨(R u57 Z2940 57),(R Z7418 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4435,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1487 93),Z5243,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2279,Z6792,Z2279,Z2279⟩,⟨Z3318,(R Z7690 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z682,(R (R (R Z4755 u12 12) u76 76) u84 84),Z682,Z682⟩,⟨Z1740,Z5588,Z1740,Z1740⟩,⟨(R Z2480 u64 64),Z6888,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3525⟩,⟨⟨(R u65 Z856 65),(R (R Z4863 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5712 u38 38),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7121,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z4870 u12 12) u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1920,(R Z5719 u38 38),Z1920,Z1920⟩,⟨(R u116 Z2700 116),(R (R Z7132 u28 28) u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4002 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5031 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z5957,Z2171,Z2171⟩,⟨(R u121 Z2955 121),(R Z7434 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4469 u38 38),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5251,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R Z2290 u76 76),Z6811,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3327,Z7698,Z3327,Z3327⟩⟩,⟨⟨Z691,(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),Z691,Z691⟩,⟨Z1750,(R Z5599 u38 38),Z1750,Z1750⟩,⟨Z2490,Z6893,Z2490,Z2490⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R (R Z4894 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,(R Z5743 u38 38),Z1977,Z1977⟩,⟨Z2761,(R Z7197 u104 104),Z2761,Z2761⟩⟩,⟨⟨Z289,(R (R Z4033 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1205 u56 56),(R Z5095 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2209,Z6730,Z2209,Z2209⟩,⟨(R u57 Z3033 57),Z7473,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4525 u38 38),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1604 u127 127),(R Z5277 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2360 62),Z6832,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R Z7748 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4780 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,Z5621,Z1773,Z1773⟩,⟨(R u121 Z2542 121),(R Z6941 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1067 93),Z4933,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2023 71),Z5774,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7267 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4091 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1353,(R Z5151 u84 84),Z1353,Z1353⟩,⟨Z2233,Z6748,Z2233,Z2233⟩,⟨Z3107,(R (R Z7592 u28 28) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R Z518 u12 12),Z4607,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1652,Z5308,Z1652,Z1652⟩,⟨(R u63 Z2409 63),(R Z6851 u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3430,Z7797,Z3430,Z3430⟩⟩,⟨⟨Z768,(R (R (R Z4830 u12 12) u76 76) u109 109),Z768,Z768⟩,⟨Z1817,(R Z5656 u38 38),Z1817,Z1817⟩,⟨(R u116 Z2598 116),Z7021,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3895 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5003 u38 38),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R Z5818 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2877 u127 127),(R Z7372 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4248,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1388 u89 89),Z5212,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2254,Z6776,Z2254,Z2254⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7629,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4740 u12 12) u38 38) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1698 65),Z5475,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2455,Z6871,Z2455,Z2455⟩,⟨Z3500,(R Z7824 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4850 u12 12) u38 38) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u116 Z1852 116),(R Z5683 u109 109),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2647 116),(R Z7097 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3783,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,(R (R (R Z4876 u12 12) u76 76) u109 109),Z924,Z924⟩,⟨Z1955,(R (R Z5725 u38 38) u109 109),Z1955,Z1955⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7152,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4010 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),Z5037,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7445 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4477,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R (R Z5260 u38 38) u109 109),Z1553,Z1553⟩,⟨(R Z2294 u76 76),Z6815,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3341,Z7708,Z3341,Z3341⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4764 u12 12) u76 76) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1755,(R Z5603 u38 38),Z1755,Z1755⟩,⟨(R Z2502 u104 104),Z6897,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z4910 u38 38) u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z5754,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2769 u125 125),(R Z7222 u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z293,(R (R Z4042 u12 12) u76 76),Z293,Z293⟩,⟨(R u120 Z1212 120),(R Z5128 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2217,Z6735,Z2217,Z2217⟩,⟨(R u121 Z3048 121),Z7483,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4532 u38 38),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5281,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),Z6836,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,(R Z7756 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4802 u12 12) u38 38) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R Z5627 u109 109),Z1790,Z1790⟩,⟨(R u121 Z2550 121),Z6965,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3875,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1090,(R Z4958 u109 109),Z1090,Z1090⟩,⟨(R Z2052 u38 38),(R Z5789 u109 109),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z2818 126),Z7277,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4107,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1362 u28 28),(R (R Z5165 u84 84) u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2238,Z6753,Z2238,Z2238⟩,⟨(R u116 Z3117 116),Z7601,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z538,(R Z4635 u109 109),Z538,Z538⟩,⟨(R Z1656 u94 94),Z5444,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u63 Z2418 63),Z6857,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3446,Z7802,Z3446,Z3446⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4834 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1822,(R Z5661 u38 38),Z1822,Z1822⟩,⟨Z2629,Z7031,Z2629,Z2629⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5008 u38 38),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5824 u109 109),Z2136,Z2136⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7382,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4339 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1392,Z5220,Z1392,Z1392⟩,⟨(R Z2267 u12 12),(R Z6783 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7649 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z655,(R (R Z4744 u12 12) u76 76),Z655,Z655⟩,⟨(R u65 Z1704 65),Z5488,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,(R Z6877 u104 104),Z2463,Z2463⟩,⟨Z3506,Z7831,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4854 u12 12) u38 38) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1859,Z5696,Z1859,Z1859⟩,⟨Z2652,(R Z7102 u104 104),Z2652,Z2652⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R (R Z4881 u12 12) u76 76) u109 109),Z938,Z938⟩,⟨Z1968,(R (R Z5730 u38 38) u109 109),Z1968,Z1968⟩,⟨Z2735,(R Z7158 u104 104),Z2735,Z2735⟩⟩,⟨⟨Z247,(R (R (R Z4020 u12 12) u76 76) u109 109),Z247,Z247⟩,⟨Z1177,Z5043,Z1177,Z1177⟩,⟨(R Z2187 u122 122),Z6718,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7449 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4486,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1572 63),(R Z5264 u38 38),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2318 u61 61),Z6821,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3355,(R Z7723 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z705,(R (R Z4772 u12 12) u76 76),Z705,Z705⟩,⟨Z1760,Z5610,Z1760,Z1760⟩,⟨Z2507,Z6913,Z2507,Z2507⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1047 u29 29),(R Z4916 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1995 7),(R Z5762 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2777 62),Z7241,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z298,Z4055,Z298,Z298⟩,⟨(R u120 Z1224 120),(R Z5136 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2222,Z6739,Z2222,Z2222⟩,⟨(R Z3069 u127 127),Z7572,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4546 u38 38),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1637,(R Z5287 u109 109),Z1637,Z1637⟩,⟨(R u126 Z2394 126),(R Z6841 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,(R Z7765 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4806 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1799,Z5633,Z1799,Z1799⟩,⟨(R Z2581 u52 52),Z6988,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,Z4984,Z1100,Z1100⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5794 u109 109),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u63 Z2842 63),(R Z7297 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4159 u84 84) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R (R Z5170 u84 84) u109 109),Z1373,Z1373⟩,⟨Z2242,(R Z6759 u104 104),Z2242,Z2242⟩,⟨(R u62 Z3192 62),Z7612,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z545,Z4666,Z545,Z545⟩,⟨(R u1 Z1666 1),(R Z5454 u38 38),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,Z6862,Z2434,Z2434⟩,⟨Z3456,(R Z7809 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z794,(R (R Z4840 u12 12) u76 76),Z794,Z794⟩,⟨Z1829,Z5666,Z1829,Z1829⟩,⟨(R Z2635 u52 52),(R Z7058 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨Z164,(R (R (R Z3979 u12 12) u76 76) u84 84),Z164,Z164⟩,⟨(R u7 Z1141 7),Z5014,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,(R Z5833 u109 109),Z2157,Z2157⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z7413 u28 28),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4425 u38 38),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,Z5240,Z1427,Z1427⟩,⟨Z2273,(R Z6788 u104 104),Z2273,Z2273⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7684,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z676,(R (R Z4749 u12 12) u76 76),Z676,Z676⟩,⟨(R Z1734 u38 38),Z5501,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2475 u64 64),Z6884,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3519⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1871,(R (R Z5709 u38 38) u109 109),Z1871,Z1871⟩,⟨Z2658,Z7114,Z2658,Z2658⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3808,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R (R Z4887 u12 12) u76 76),Z958,Z958⟩,⟨(R Z1973 u104 104),(R Z5736 u38 38),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2745 u61 61),Z7167,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4026 u12 12) u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1193,(R (R Z5065 u84 84) u109 109),Z1193,Z1193⟩,⟨Z2196,Z6724,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7461,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4514 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1582 93),Z5271,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2348,Z6826,Z2348,Z2348⟩,⟨Z3373,(R Z7737 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,Z5615,Z1764,Z1764⟩,⟨(R u57 Z2521 57),Z6928,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1054 93),(R Z4929 u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2803 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4082,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1251 57),(R (R Z5144 u38 38) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2226,(R Z6743 u104 104),Z2226,Z2226⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7588 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z512,Z4567,Z512,Z512⟩,⟨Z1642,Z5293,Z1642,Z1642⟩,⟨(R u63 Z2404 63),(R Z6845 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3424,Z7772,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4826 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1813,Z5648,Z1813,Z1813⟩,⟨(R u116 Z2587 116),Z7012,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3656⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R u82 Z1108 82),Z4989,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u57 Z2093 57),Z5803,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 Z2854 120),(R Z7322 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4206,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R Z5176 u84 84),Z1377,Z1377⟩,⟨Z2247,Z6764,Z2247,Z2247⟩,⟨(R u126 Z3202 126),Z7617,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4734 u12 12) u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1689 65),(R Z5465 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6866,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3471,(R Z7818 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4844 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1844 u52 52),Z5678,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2643 116),Z7074,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3713⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z3990 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),Z5023,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2163,Z5845,Z2163,Z2163⟩,⟨(R u57 Z2941 57),Z7420,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4439 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5245,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2280,Z6806,Z2280,Z2280⟩,⟨Z3319,(R Z7691 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z683,(R (R (R Z4756 u12 12) u76 76) u84 84),Z683,Z683⟩,⟨Z1743,(R Z5590 u109 109),Z1743,Z1743⟩,⟨Z2481,Z6889,Z2481,Z2481⟩,Z3528⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z4864 u12 12) u76 76),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1900,(R Z5713 u38 38),Z1900,Z1900⟩,⟨(R u116 Z2694 116),Z7122,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z4871 u12 12) u76 76),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z1921 u109 109),(R Z5720 u38 38),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7145,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4004 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5032 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,(R Z6409 u28 28),Z2173,Z2173⟩,⟨(R u121 Z2956 121),Z7437,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4470 u38 38),Z387,Z387⟩,⟨(R u62 Z1515 62),Z5256,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2291 u76 76),Z6812,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3328,Z7701,Z3328,Z3328⟩⟩,⟨⟨Z693,(R (R (R Z4761 u12 12) u76 76) u84 84),Z693,Z693⟩,⟨Z1751,(R (R Z5600 u38 38) u109 109),Z1751,Z1751⟩,⟨Z2493,Z6894,Z2493,Z2493⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R (R Z4896 u12 12) u76 76),Z976,Z976⟩,⟨(R u7 Z1981 7),(R Z5745 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2764,(R Z7217 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z290,(R (R Z4034 u12 12) u76 76),Z290,Z290⟩,⟨(R Z1206 u56 56),(R (R Z5116 u38 38) u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2210,Z6731,Z2210,Z2210⟩,⟨(R u57 Z3034 57),(R Z7474 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4527 u38 38),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1606,Z5278,Z1606,Z1606⟩,⟨(R u62 Z2364 62),Z6833,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,(R (R Z7749 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4782 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1779,Z5623,Z1779,Z1779⟩,⟨(R u121 Z2544 121),Z6942,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,Z4935,Z1072,Z1072⟩,⟨(R Z2024 u104 104),Z5777,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7268,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4094,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,(R Z5155 u84 84),Z1355,Z1355⟩,⟨Z2234,Z6749,Z2234,Z2234⟩,⟨(R u116 Z3114 116),(R Z7593 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z519,Z4614,Z519,Z519⟩,⟨(R Z1653 u94 94),(R Z5432 u38 38),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u63 Z2411 63),Z6852,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3441,(R Z7798 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z772,(R (R Z4831 u12 12) u76 76),Z772,Z772⟩,⟨Z1818,(R Z5657 u38 38),Z1818,Z1818⟩,⟨(R u116 (R u82 Z2599 82) 116),(R Z7022 u104 104),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5005 u38 38),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2123 121),(R Z5819 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7373,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4319,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u89 89),(R Z5214 u109 109),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2256,Z6780,Z2256,Z2256⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7633 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4741 u12 12) u76 76),Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5481 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2458,Z6873,Z2458,Z2458⟩,⟨Z3501,(R Z7826 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R (R Z4851 u12 12) u38 38) u76 76) u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1853,(R Z5685 u109 109),Z1853,Z1853⟩,⟨(R u116 Z2648 116),Z7099,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R (R Z4877 u12 12) u76 76) u109 109),Z926,Z926⟩,⟨Z1956,(R (R Z5726 u38 38) u109 109),Z1956,Z1956⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7153 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4014 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),Z5038,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u122 122),Z6714,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),Z4478,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u63 Z1560 63),(R Z5261 u38 38),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2297,Z6817,Z2297,Z2297⟩,⟨Z3351,(R Z7713 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,(R Z5604 u38 38),Z1756,Z1756⟩,⟨(R Z2504 u104 104),Z6898,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z4911 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2770 u125 125),Z7224,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z294,(R (R Z4043 u12 12) u76 76),Z294,Z294⟩,⟨(R u120 Z1217 120),(R Z5129 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2219,Z6736,Z2219,Z2219⟩,⟨(R u121 Z3058 121),Z7485,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4539 u38 38),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1630 u64 64),Z5283,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 Z2390 126),Z6838,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,(R (R Z7759 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4803 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,(R Z5628 u109 109),Z1791,Z1791⟩,⟨(R u121 Z2551 121),Z6967,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1092,Z4964,Z1092,Z1092⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5790 u109 109),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2825,(R Z7278 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),Z4114,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R Z5166 u84 84) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2239,(R Z6754 u28 28),Z2239,Z2239⟩,⟨(R Z3120 u122 122),Z7605,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z540 u76 76),Z4651,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1658 u94 94),Z5445,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 Z2420 63),(R Z6858 u104 104),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3449,(R Z7803 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4836 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1823,Z5663,Z1823,Z1823⟩,⟨Z2632,Z7033,Z2632,Z2632⟩,Z3691⟩⟩,⟨⟨⟨Z160,(R (R Z3974 u12 12) u76 76),Z160,Z160⟩,⟨(R u7 Z1135 7),(R Z5010 u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,(R Z5826 u109 109),Z2145,Z2145⟩,⟨(R u120 Z2913 120),(R Z7388 u104 104),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1393 u89 89),(R Z5236 u38 38),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2269,Z6785,Z2269,Z2269⟩,⟨(R u126 Z3302 126),Z7660,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z657,(R (R Z4745 u12 12) u76 76),Z657,Z657⟩,⟨Z1706,Z5489,Z1706,Z1706⟩,⟨Z2467,Z6878,Z2467,Z2467⟩,⟨Z3510,(R Z7834 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4855 u12 12) u38 38) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1860 116),Z5700,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2655,Z7106,Z2655,Z2655⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z4883 u12 12) u76 76),Z940,Z940⟩,⟨Z1969,(R Z5732 u38 38),Z1969,Z1969⟩,⟨(R Z2740 u61 61),(R Z7163 u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z268,(R (R Z4022 u12 12) u76 76),Z268,Z268⟩,⟨Z1182,Z5047,Z1182,Z1182⟩,⟨(R Z2188 u122 122),Z6719,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3020 57),(R Z7450 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4487,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1574 u29 29),(R Z5266 u38 38),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2319 u61 61),Z6822,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3357,Z7727,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4773 u12 12) u38 38) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨(R u57 Z2509 57),(R Z6922 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u29 29),(R Z4919 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1996 7),(R Z5763 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2781 62),(R Z7243 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4063,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5140 u38 38) u84 84) u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2223,Z6740,Z2223,Z2223⟩,⟨Z3071,Z7574,Z3071,Z3071⟩⟩,⟨⟨(R Z488 u76 76),(R Z4548 u38 38),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1638,(R Z5288 u109 109),Z1638,Z1638⟩,⟨(R Z2396 u109 109),(R Z6842 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3415,(R Z7767 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4807 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1802,Z5634,Z1802,Z1802⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6997 u28 28),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3880,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1101 u18 18),Z4985,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2083,Z5796,Z2083,Z2083⟩,⟨(R u63 Z2843 63),Z7299,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4162 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1374,(R Z5172 u84 84),Z1374,Z1374⟩,⟨Z2243,Z6760,Z2243,Z2243⟩,⟨(R u62 Z3193 62),(R Z7613 u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z5457 u38 38),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6863,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3458,(R Z7811 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z799,(R (R (R Z4841 u12 12) u76 76) u109 109),Z799,Z799⟩,⟨Z1831,Z5670,Z1831,Z1831⟩,⟨(R Z2637 u52 52),Z7060,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3707⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1143 7),Z5019,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,Z5838,Z2159,Z2159⟩,⟨(R u57 Z2936 57),Z7416,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4427 u38 38),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1433 90),Z5241,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2274,Z6789,Z2274,Z2274⟩,⟨(R u126 Z3306 126),(R Z7688 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,(R (R (R Z4751 u12 12) u76 76) u84 84),Z679,Z679⟩,⟨(R Z1735 u38 38),Z5504,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2477 u64 64),Z6885,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3521⟩,⟨⟨(R u65 Z849 65),(R (R Z4861 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u38 38),(R Z5710 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2659,Z7117,Z2659,Z2659⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R (R Z4889 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1974 u104 104),(R Z5738 u38 38),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2751,Z7181,Z2751,Z2751⟩⟩,⟨⟨Z284,(R (R Z4028 u12 12) u76 76),Z284,Z284⟩,⟨Z1194,(R Z5071 u84 84),Z1194,Z1194⟩,⟨Z2198,Z6725,Z2198,Z2198⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7463 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4515 u38 38),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1585,Z5272,Z1585,Z1585⟩,⟨(R u62 Z2351 62),Z6828,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R Z7741 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4777 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5617 u109 109),Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,Z4930,Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z5769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2806 126),(R Z7253 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4083,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5146 u38 38) u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2228,Z6744,Z2228,Z2228⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7589 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4575,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1649,Z5294,Z1649,Z1649⟩,⟨Z2406,(R Z6847 u28 28),Z2406,Z2406⟩,⟨Z3425,(R Z7777 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z758,(R (R (R Z4827 u12 12) u38 38) u76 76),Z758,Z758⟩,⟨Z1814,(R Z5653 u38 38),Z1814,Z1814⟩,⟨(R u116 Z2589 116),Z7016,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1109 82),(R Z4991 u38 38),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u57 Z2095 57),Z5805,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2855 120),Z7325,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4212 u38 38),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R Z5181 u84 84),Z1384,Z1384⟩,⟨Z2248,(R Z6769 u28 28),Z2248,Z2248⟩,⟨(R u126 Z3207 126),Z7619,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4736 u12 12) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1692 65),Z5466,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u127 127),Z6868,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3472,Z7820,Z3472,Z3472⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4845 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1846,(R Z5680 u109 109),Z1846,Z1846⟩,⟨(R u116 Z2644 116),Z7075,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3991 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5024,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z5848,Z2166,Z2166⟩,⟨(R u57 Z2945 57),Z7422,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4442,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5247 u38 38),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2282,Z6807,Z2282,Z2282⟩,⟨Z3321,(R (R Z7692 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z685,(R (R (R (R Z4757 u12 12) u38 38) u76 76) u84 84),Z685,Z685⟩,⟨Z1744,Z5591,Z1744,Z1744⟩,⟨Z2484,Z6890,Z2484,Z2484⟩,Z3530⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z4866 u12 12) u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1903,(R Z5715 u38 38),Z1903,Z1903⟩,⟨(R u116 Z2695 116),(R Z7123 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4872 u12 12) u76 76),Z917,Z917⟩,⟨(R Z1922 u109 109),(R Z5721 u38 38),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7147 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4006 u12 12) u38 38) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5034 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z6529,Z2175,Z2175⟩,⟨(R u121 Z2961 121),(R Z7439 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4471 u38 38),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1516 62),(R Z5258 u38 38),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2292 u76 76),(R Z6813 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3333,Z7705,Z3333,Z3333⟩⟩,⟨⟨Z696,(R (R (R Z4762 u12 12) u76 76) u84 84),Z696,Z696⟩,⟨Z1752,(R Z5601 u38 38),Z1752,Z1752⟩,⟨Z2499,Z6895,Z2499,Z2499⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z4899 u12 12) u76 76),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5748 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2766 u125 125),Z7219,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z291,(R (R Z4035 u12 12) u76 76),Z291,Z291⟩,⟨(R Z1207 u56 56),(R (R Z5119 u84 84) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2212,Z6732,Z2212,Z2212⟩,⟨(R u121 Z3046 121),(R Z7479 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4530 u38 38),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1614,Z5279,Z1614,Z1614⟩,⟨(R u62 Z2367 62),(R Z6834 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,(R Z7750 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4800 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z5625 u109 109),Z1787,Z1787⟩,⟨(R u121 Z2547 121),Z6959,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z4955 u38 38),Z1076,Z1076⟩,⟨Z2035,Z5781,Z2035,Z2035⟩,⟨(R u126 Z2815 126),(R Z7273 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R Z5160 u84 84),Z1358,Z1358⟩,⟨Z2236,Z6751,Z2236,Z2236⟩,⟨(R u116 Z3115 116),(R Z7594 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z532,(R Z4627 u109 109),Z532,Z532⟩,⟨(R Z1654 u94 94),(R Z5435 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2413 63),Z6853,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3443,Z7799,Z3443,Z3443⟩⟩,⟨⟨Z774,(R (R Z4832 u12 12) u76 76),Z774,Z774⟩,⟨Z1819,(R Z5658 u38 38),Z1819,Z1819⟩,⟨(R u116 (R u82 Z2602 82) 116),Z7026,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5006 u38 38),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5821 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2908 120),Z7377,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4322,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1390 u89 89),Z5215,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2259,Z6781,Z2259,Z2259⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7636,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4742 u12 12) u76 76),Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5482 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,(R Z6874 u104 104),Z2459,Z2459⟩,⟨Z3503,Z7827,Z3503,Z3503⟩⟩,⟨⟨Z811,(R (R (R Z4852 u12 12) u38 38) u76 76),Z811,Z811⟩,⟨(R u116 Z1854 116),Z5689,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2649 116),Z7100,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z930,(R (R (R Z4878 u12 12) u76 76) u109 109),Z930,Z930⟩,⟨Z1957,(R (R Z5727 u38 38) u109 109),Z1957,Z1957⟩,⟨Z2719,Z7154,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4018 u12 12) u76 76) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u122 122),Z6715,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7447 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4482 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u63 Z1562 63),(R Z5262 u38 38),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2310,Z6818,Z2310,Z2310⟩,⟨Z3352,Z7714,Z3352,Z3352⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4769 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R Z5606 u38 38),Z1758,Z1758⟩,⟨(R Z2505 u104 104),Z6900,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u29 29),(R (R Z4913 u84 84) u109 109),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),Z5759,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2771 u125 125),Z7234,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z295,(R (R Z4044 u12 12) u76 76),Z295,Z295⟩,⟨Z1222,(R (R Z5130 u84 84) u109 109),Z1222,Z1222⟩,⟨Z2220,Z6737,Z2220,Z2220⟩,⟨(R u121 Z3059 121),(R Z7568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,(R Z4540 u38 38),Z484,Z484⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5285 u109 109),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R Z6839 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,(R (R Z7760 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4804 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1793,(R Z5630 u109 109),Z1793,Z1793⟩,⟨Z2556,Z6970,Z2556,Z2556⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u18 18),(R Z4980 u38 38),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5791 u109 109),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u63 Z2836 63),(R Z7283 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4142 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),(R (R Z5167 u84 84) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2240,Z6756,Z2240,Z2240⟩,⟨(R u62 Z3190 62),(R Z7607 u104 104),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z541 u76 76),Z4654,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1659,Z5447,Z1659,Z1659⟩,⟨Z2423,Z6859,Z2423,Z2423⟩,⟨Z3451,Z7804,Z3451,Z3451⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4838 u12 12) u38 38) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1825,(R Z5664 u109 109),Z1825,Z1825⟩,⟨Z2633,Z7046,Z2633,Z2633⟩,Z3692⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3975 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),Z5012,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2147,(R Z5828 u109 109),Z2147,Z2147⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7392,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4350,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1421 90),Z5238,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2270,Z6786,Z2270,Z2270⟩,⟨(R u126 Z3303 126),(R Z7668 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z663,(R (R Z4746 u12 12) u76 76),Z663,Z663⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨Z2469,Z6880,Z2469,Z2469⟩,⟨Z3512,(R Z7843 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4857 u12 12) u38 38) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u116 Z1864 116),Z5703,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2656,Z7107,Z2656,Z2656⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R (R Z4884 u12 12) u76 76),Z942,Z942⟩,⟨(R Z1971 u104 104),(R Z5733 u38 38),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2741 u61 61),(R Z7164 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4023 u12 12) u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1183,Z5049,Z1183,Z1183⟩,⟨Z2189,(R Z6721 u28 28),Z2189,Z2189⟩,⟨(R u57 Z3021 57),Z7454,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1580 93),(R Z5269 u109 109),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2320 u61 61),Z6823,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3359,Z7729,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4774 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨(R u57 Z2512 57),Z6924,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1051 93),(R Z4926 u38 38),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1997 7),(R Z5764 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),Z7244,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4071,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R (R Z5141 u38 38) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2224,Z6741,Z2224,Z2224⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7578 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z493,Z4554,Z493,Z493⟩,⟨Z1639,(R Z5290 u109 109),Z1639,Z1639⟩,⟨Z2401,(R (R Z6843 u28 28) u104 104),Z2401,Z2401⟩,⟨Z3417,Z7769,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4809 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,Z5636,Z1805,Z1805⟩,⟨(R (R Z2584 u18 18) u52 52),Z7009,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u18 18),Z4986,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u57 Z2086 57),Z5797,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2848 u56 56),Z7300,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4163 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R Z5173 u84 84),Z1375,Z1375⟩,⟨Z2244,Z6761,Z2244,Z2244⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7614,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),Z4686,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1674 1),(R Z5460 u38 38),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2449 u109 109),(R Z6864 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3469,Z7812,Z3469,Z3469⟩⟩,⟨⟨Z800,(R (R Z4842 u12 12) u76 76),Z800,Z800⟩,⟨Z1833,(R Z5672 u109 109),Z1833,Z1833⟩,⟨(R u116 Z2640 116),Z7064,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3982 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5021 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,Z5839,Z2160,Z2160⟩,⟨(R u57 Z2939 57),Z7417,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4431,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5242,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2276,Z6790,Z2276,Z2276⟩,⟨Z3317,(R Z7689 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z680,(R (R (R Z4753 u12 12) u76 76) u84 84),Z680,Z680⟩,⟨Z1739,(R Z5587 u38 38),Z1739,Z1739⟩,⟨(R Z2479 u64 64),Z6886,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3524⟩,⟨⟨(R u65 Z853 65),(R (R Z4862 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u38 38),(R Z5711 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2665,Z7120,Z2665,Z2665⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z4890 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,(R Z5739 u38 38),Z1975,Z1975⟩,⟨Z2757,(R Z7192 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z287,(R (R Z4030 u12 12) u76 76),Z287,Z287⟩,⟨Z1199,(R (R Z5091 u38 38) u84 84),Z1199,Z1199⟩,⟨Z2204,(R Z6726 u104 104),Z2204,Z2204⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7464,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z440,(R Z4519 u38 38),Z440,Z440⟩,⟨(R u93 Z1590 93),Z5273,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 Z2354 62),(R Z6829 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,(R (R Z7743 u28 28) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4778 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1767,Z5618,Z1767,Z1767⟩,⟨(R u121 Z2538 121),Z6938,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1058 93),Z4931,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2021 71),Z5770,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2807 126),Z7261,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4086,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5149 u84 84) u109 109),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2230,Z6745,Z2230,Z2230⟩,⟨(R u116 Z3105 116),(R Z7590 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z515 u12 12),Z4599,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1650,Z5296,Z1650,Z1650⟩,⟨(R u63 Z2407 63),Z6848,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3427,(R Z7787 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z761,(R (R Z4828 u12 12) u76 76),Z761,Z761⟩,⟨Z1815,(R Z5654 u38 38),Z1815,Z1815⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z7017 u104 104),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1114 82),Z4995,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2112 121),Z5809,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 Z2857 120),Z7346,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4227,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1386,(R Z5188 u84 84),Z1386,Z1386⟩,⟨Z2250,Z6772,Z2250,Z2250⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7623 u104 104),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4738 u12 12) u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1694 65),Z5467,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6869 u104 104),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3475,Z7822,Z3475,Z3475⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4847 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u116 Z1847 116),(R Z5681 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2645 116),(R Z7077 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z3998 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5029 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2167,Z5855,Z2167,Z2167⟩,⟨(R u57 Z2947 57),Z7427,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4447,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5248,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2285,(R Z6808 u28 28),Z2285,Z2285⟩,⟨Z3323,(R Z7693 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z687,(R (R (R Z4758 u12 12) u76 76) u84 84),Z687,Z687⟩,⟨Z1746,Z5596,Z1746,Z1746⟩,⟨Z2486,(R Z6891 u28 28),Z2486,Z2486⟩,Z3531⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1909,(R (R Z5717 u38 38) u109 109),Z1909,Z1909⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7127,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37430 ok37430)
