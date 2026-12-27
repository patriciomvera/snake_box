import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s30980 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950455947288) (lf 101166881488944) (lf 90117)) (node (lf 56628540203047) (lf 1117015860944044056) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513262256791076880) (lf 8265123232001670463546) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 1026920779927552054) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1035944469373550632) (lf 4228259887) (lf 4228259887)) (node (lf 999919527894007962) (lf 1117009269511618644) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 7453178241490100633620) (lf 3490073) (lf 3490073))) (node (node (lf 30238247673875) (lf 1117009265149542484) (lf 30238247673875) (lf 30238247673875)) (node (lf 12349374612) (lf 1008918478260535340) (lf 12349374612) (lf 12349374612)) (node (lf 15369789605) (lf 1117021358502264918) (lf 15369789605) (lf 15369789605)) (node (lf 3227973) (lf 909828289865531414) (lf 3227973) (lf 3227973))) (node (node (lf 10805829783) (lf 1026915279751708696) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 8412670160794827784246) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676941) (lf 720657306387382280) (lf 15906676941) (lf 15906676941)) (node (lf 3309935) (lf 101165807747104) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204359) (lf 9328836648) (lf 999910174259544138) (lf 1204359)) (node (lf 1333091880732508168) (lf 981879282806915112) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14295916691) (lf 9150620990736868098106) (lf 14295916691) (lf 14295916691)) (node (lf 892989) (lf 6272568601973985820684) (lf 892989) (lf 892989))) (node (node (lf 1433739) (lf 1008908580441292858) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 1035951066443415592) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332690034775) (lf 1035953272311824484) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309861) (lf 828759098391920660) (lf 3309861) (lf 3309861))) (node (node (lf 18143619768341) (lf 1117012563415990362) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 8265123224305089069100) (lf 135801968320663) (lf 135801968320663)) (node (lf 131407143526567) (lf 8486529217773582450784) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293521) (lf 7453205266386399789082) (lf 3293521) (lf 3293521))) (node (node (lf 53330676293649) (lf 1116992771199516696) (lf 53330676293649) (lf 53330676293649)) (node (lf 1459221259480481796) (lf 9150566945342316298294) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194343) (lf 999881586956746760) (lf 16175194343) (lf 16175194343)) (node (lf 3408249) (lf 7453250307880231714852) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 819749699509993516) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 864793387331960872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 65427317907527) (lf 8855392024062220468288) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 7453205258689818394636) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 1026926274868150279) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 918834391084875820) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332555735073) (lf 8412697198885266473044) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391789) (lf 7453178242589612261398) (lf 3391789) (lf 3391789))) (node (node (lf 981871590588432522) (lf 1080989264223535204) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 94905178124558541550665770) (lf 9150666019036560490540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 59930565173291) (lf 9150666053121420951658) (lf 59930565173291) (lf 59930565173291)) (node (lf 3473755) (lf 7453277323980437848090) (lf 3473755) (lf 3473755))) (node (node (lf 6644129827) (lf 1026926274868150296) (lf 6644129827) (lf 6644129827)) (node (lf 129206375243971) (lf 918839889582620730) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194349) (lf 765702099425329160) (lf 16175194349) (lf 16175194349)) (node (lf 9059893259) (lf 828755801064947750) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 9739988966106397196292) (lf 837769595577647158) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577771) (lf 1053947873035026472) (lf 130304007577771) (lf 130304007577771)) (node (lf 50033349713947) (lf 8486529200181396406336) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 909804095912099852) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 123158993657952) (lf 10403111059) (lf 10403111059)) (node (lf 1499315) (lf 8486340038001930223660) (lf 1499315) (lf 1499315)) (node (lf 15504023779) (lf 9150666041026793046100) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 6494001593950499291158) (lf 3473723) (lf 3473723))) (node (node (lf 10478164998020239933460) (lf 105557411561496) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 35738356244511) (lf 8412580088802280210486) (lf 35738356244511) (lf 35738356244511)) (node (lf 1062978719843958954) (lf 101166076616740) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3457381) (lf 738678305187987488) (lf 3457381) (lf 3457381))) (node (node (lf 10773096719422698307588) (lf 1080980466318344216) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436465227) (lf 1080976073238118458) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 101166881308680) (lf 1859795) (lf 1859795)) (node (lf 102263909990424) (lf 91264163282982) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 155659) (lf 100064618266664) (lf 96762392526896) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1117018059967332376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 8855419042361449857082) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 828743704692031500) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 918828891447050372) (lf 1053942377423388726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449468971) (lf 119852807929896) (lf 7449468971) (lf 7449468971)) (node (lf 761947) (lf 131955086458966) (lf 761947) (lf 761947)) (node (lf 3244315) (lf 6493974571253223391252) (lf 3244315) (lf 3244315))) (node (node (lf 47832447000599) (lf 123154631229526) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 1080976072298594348) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029808365639) (lf 8634085152666482901082) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 82468070211606) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 1116987273641295896) (lf 14966579351) (lf 14966579351)) (node (lf 106115221553312) (lf 9150539923744552026166) (lf 106115221553312) (lf 106115221553312)) (node (lf 1957999) (lf 101165002031112) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 909815091028377632) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335435) (lf 125353386082344) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 837769590141796392) (lf 58827831861283) (lf 58827831861283)) (node (lf 1744981) (lf 954875284074168384) (lf 1744981) (lf 1744981)) (node (lf 1933532) (lf 6051225687487578062860) (lf 1933532) (lf 1933532))) (node (node (lf 1695879) (lf 1035930175722176523) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 1035953265466703912) (lf 62126769446957) (lf 62126769446957)) (node (lf 105784551419033653416149022) (lf 1053968770332967014) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 999900282278887444) (lf 3260711) (lf 3260711))) (node (node (lf 1261025489527685140) (lf 1035951068658057312) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076626847213796245654) (lf 8412724198492798189612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711999717) (lf 8634112177562782056544) (lf 16711999717) (lf 16711999717)) (node (lf 3391829) (lf 828752501724708890) (lf 3391829) (lf 3391829))) (node (node (lf 105563922088080) (lf 102260353220632) (lf 105563922088080) (lf 105563922088080)) (node (lf 56630687883331) (lf 8855446061760190873654) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040943823) (lf 101165404733448) (lf 16040943823) (lf 16040943823)) (node (lf 3506553) (lf 792723699068698660) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074183301) (lf 112161729896492) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350187) (lf 981886979388424232) (lf 33538393350187) (lf 33538393350187)) (node (lf 12618104422856248672278) (lf 1053947873035206720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 7453223273088327909388) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 1053947873035026439) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880044) (lf 8264961094718503436332) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101321437) (lf 8412724220483030745172) (lf 15101321437) (lf 15101321437)) (node (lf 3178801) (lf 720658407912374294) (lf 3178801) (lf 3178801))) (node (node (lf 2214813717) (lf 1053968765970890854) (lf 2214813717) (lf 2214813717)) (node (lf 12550815914) (lf 837769592020877366) (lf 12550815914) (lf 12550815914)) (node (lf 109412288176133265261609002) (lf 720657312091734036) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3277151) (lf 999900282681540634) (lf 3277151) (lf 3277151))) (node (node (lf 15235063971) (lf 1116998268757737496) (lf 15235063971) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 8265006138411358617658) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507124990128) (lf 90164651393032) (lf 132507124990128) (lf 132507124990128)) (node (lf 102263909990407) (lf 792724798580326438) (lf 102263909990407) (lf 102263909990407)))) (node (node (node (lf 106507) (lf 112162400985142) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 13690912808) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584816600607743361050) (lf 8634112159970596012096) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 6493929535256949604372) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 131955086680176) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 918839888643096620) (lf 12550856883) (lf 12550856883)) (node (lf 15772475619) (lf 1080983764853276758) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 747680006884605974) (lf 3244351) (lf 3244351))) (node (node (lf 1302559) (lf 119852807553048) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 9150449851752004452406) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315742821) (lf 101166881923120) (lf 7315742821) (lf 7315742821)) (node (lf 3408231) (lf 747685503637438496) (lf 3408231) (lf 3408231))) (node (node (lf 15369281699) (lf 128649974693912) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 8265096210403906191418) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 12348604424) (lf 991349) (lf 991349)) (node (lf 116557292929048) (lf 909818389563260966) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 548883) (lf 105562176487464) (lf 12348604484) (lf 548883)) (node (lf 1035927981061849222) (lf 1080992560946429976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704933395) (lf 8634085135074296856634) (lf 5704933395) (lf 5704933395)) (node (lf 2039993) (lf 7453151215494289850380) (lf 2039993) (lf 2039993))) (node (node (lf 647215) (lf 1080963975456096310) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 128649974693928) (lf 11879702699) (lf 11879702699)) (node (lf 15101305051) (lf 1053962173263200346) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 8191075026037589147668) (lf 3391773) (lf 3391773))) (node (node (lf 84023517438318590189256710) (lf 128652189450326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 8265096202707324796972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 13208400242012121219142) (lf 8634103167064992415834) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 909809593470238742) (lf 3342663) (lf 3342663))) (node (node (lf 53328528793625) (lf 954863182198259736) (lf 53328528793625) (lf 53328528793625)) (node (lf 6644342851) (lf 1035927976699150390) (lf 6644342851) (lf 6644342851)) (node (lf 62129856897103) (lf 693636807732150280) (lf 62129856897103) (lf 62129856897103)) (node (lf 3359091) (lf 6494001601647080685604) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 126453166161960) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 100061329932328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308434414017740820) (lf 1026932878112227392) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2015454) (lf 828747003226963980) (lf 2015454) (lf 2015454))) (node (node (lf 7600842271574581133446) (lf 1053944576715079738) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 1053968763756265512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101321435) (lf 1117021364139524202) (lf 15101321435) (lf 15101321435)) (node (lf 3522857) (lf 8781559987581718446100) (lf 3522857) (lf 3522857))) (node (node (lf 1269787) (lf 1053965467436007520) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8634103141776224976940) (lf 16711622839) (lf 16711622839)) (node (lf 2040039) (lf 9150639026026098540640) (lf 2040039) (lf 2040039)) (node (lf 3539285) (lf 828753601236353050) (lf 3539285) (lf 3539285))) (node (node (lf 1008911880453079184) (lf 1035930175722176536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 8855464076158700388406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855513644349823500462) (lf 747685501624123400) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375485) (lf 909828290805055524) (lf 3375485) (lf 3375485)))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 188423) (lf 188423)) (node (lf 59926403964941) (lf 1080966172666970152) (lf 59926403964941) (lf 59926403964941)) (node (lf 2040033) (lf 8412697187890150195264) (lf 2040033) (lf 2040033)) (node (lf 3211529) (lf 7453232280287582666764) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 1080969472745799744) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863632) (lf 9150404810258172526636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709958095008) (lf 9150593983432754987092) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309875) (lf 6125057705276382412822) (lf 3309875) (lf 3309875))) (node (node (lf 1812111373) (lf 1117019159478976523) (lf 1812111373) (lf 1812111373)) (node (lf 102816283967642) (lf 8633913996089433210934) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407546245291) (lf 765696606900404250) (lf 131407546245291) (lf 131407546245291)) (node (lf 3440993) (lf 8191264180520473935898) (lf 3440993) (lf 3440993))) (node (node (lf 12013887651) (lf 126457528238104) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871693) (lf 9150449853951027707962) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 765703198936973320) (lf 974947) (lf 974947)) (node (lf 9328459800) (lf 101166210383910) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 1155211) (lf 100061329932299) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 126457528238120) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510733373595) (lf 9150639008433912496192) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 675621313334919188) (lf 3162391) (lf 3162391))) (node (node (lf 5704425491) (lf 981901276059746388) (lf 5704425491) (lf 5704425491)) (node (lf 12416606373) (lf 8412580083304722071596) (lf 12416606373) (lf 12416606373)) (node (lf 15772442787) (lf 1035953265466703958) (lf 15772442787) (lf 15772442787)) (node (lf 3375425) (lf 7453250300183650320406) (lf 3375425) (lf 3375425))) (node (node (lf 6375612447) (lf 131948911853592) (lf 6375612447) (lf 6375612447)) (node (lf 11732412989545260630046) (lf 1026932877441138742) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7315693613) (lf 693631310173929480) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 7453250305681208459296) (lf 3359083) (lf 3359083))) (node (node (lf 1026915284114751620) (lf 1035947767908483096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 8855392020763685584954) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 4698177544) (lf 8121147495) (lf 8121147495)) (node (lf 123154362794008) (lf 909828291207708714) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1138821) (lf 116557292929064) (lf 111056043720766) (lf 1138821)) (node (lf 26940786663433) (lf 837764092583575592) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586579) (lf 8634103149472806371386) (lf 6107586579) (lf 6107586579)) (node (lf 1007725) (lf 5682272791614206427148) (lf 1007725) (lf 1007725))) (node (node (lf 1302673) (lf 102263641784378) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 1026940568519524392) (lf 16040452267) (lf 16040452267)) (node (lf 15101305037) (lf 1035951073288568928) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 6494001592850987663380) (lf 3244321) (lf 3244321))) (node (node (lf 86871553228934) (lf 1008926172627337306) (lf 86871553228934) (lf 86871553228934)) (node (lf 101717107859607) (lf 9150539918246993887276) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007335) (lf 9150621008329054142554) (lf 15504007335) (lf 15504007335)) (node (lf 3342667) (lf 6125039693076896153626) (lf 3342667) (lf 3342667))) (node (node (lf 6510092321) (lf 1026920777309929496) (lf 6510092321) (lf 6510092321)) (node (lf 124258908455107) (lf 8265123229802647207990) (lf 124258908455107) (lf 124258908455107)) (node (lf 13503521126143398363182) (lf 101165136265224) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3506547) (lf 7453232293481722200100) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483101701) (lf 131950724382760) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 1035927976698888232) (lf 129205167022243) (lf 129205167022243)) (node (lf 14832803989) (lf 8265096213702441074752) (lf 14832803989) (lf 14832803989)) (node (lf 3187075) (lf 6125039685380314759180) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 954868683179196480) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 1117021358502264872) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070927) (lf 1053958868151484500) (lf 14967070927) (lf 14967070927)) (node (lf 3260715) (lf 6272586621870053474326) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 1117015862219309152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 8855473077860397006892) (lf 1531963) (lf 1531963)) (node (lf 2040049) (lf 9150639028225121796196) (lf 2040049) (lf 2040049)) (node (lf 3490135) (lf 765696603209416730) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 112163071459352) (lf 2885984291) (lf 2885984291)) (node (lf 12175328513094792527882) (lf 9150620988537844842550) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792662171728) (lf 909815090625380360) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3473789) (lf 90165322760228) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1368199) (lf 1053936880133685292) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 105558888153128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51133398278171) (lf 8486511185782886891584) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326217) (lf 7453277316283856453644) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 116561923891284) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 837764094462738476) (lf 3691405331) (lf 3691405331)) (node (lf 6778806339) (lf 8634112170965712289876) (lf 6778806339) (lf 6778806339)) (node (lf 3522871) (lf 738672806824542230) (lf 3522871) (lf 3522871))) (node (node (lf 6241394709) (lf 1117024658312331376) (lf 6241394709) (lf 6241394709)) (node (lf 4362575917) (lf 7822284278442500816950) (lf 4362575917) (lf 4362575917)) (node (lf 129207851638955) (lf 792721503602212896) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539297) (lf 6493992592248802672672) (lf 3539297) (lf 3539297))) (node (node (lf 55528088969251) (lf 1008922871206674456) (lf 55528088969251) (lf 55528088969251)) (node (lf 1062970472097464460) (lf 1008918479200059450) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 111830139851395718072385586) (lf 909818389160312840) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 100064886702104) (lf 999900283486847014) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 1155085) (lf 1008906381149601846) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 116554004594728) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 999920078253867210) (lf 1026937276964044884) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 6125012668180596998164) (lf 3326231) (lf 3326231))) (node (node (lf 14295408787) (lf 1035944469373550603) (lf 14295408787) (lf 14295408787)) (node (lf 12349489316) (lf 9150449846254446313516) (lf 12349489316) (lf 12349489316)) (node (lf 13134604257418382426180) (lf 1053968763756265558) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522881) (lf 8191147084731138834454) (lf 3522881) (lf 3522881))) (node (node (lf 4228112407) (lf 864785690750451736) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047702560) (lf 1117004869988712502) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906726061) (lf 792710503452475400) (lf 15906726061) (lf 15906726061)) (node (lf 3506539) (lf 8191147090228696973344) (lf 3506539) (lf 3506539))) (node (node (lf 30239724216359) (lf 1026943867054456856) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040845519) (lf 1026922976333447226) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 999910174259494920) (lf 7986798647) (lf 7986798647)) (node (lf 126450682494987) (lf 8191264189316566958122) (lf 126450682494987) (lf 126450682494987)))))) (node (node (node (node (node (lf 155653) (lf 136348502523928) (lf 101166881570864) (lf 155653)) (node (lf 88858040197222780681601030) (lf 1035953265466703896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1513271052884099088) (lf 8412697184591615311930) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023607) (lf 6124985642184786214924) (lf 2023607) (lf 2023607))) (node (node (lf 774698310208405636) (lf 1035927978913873974) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 1053958868151468072) (lf 7449485359) (lf 7449485359)) (node (lf 1810525) (lf 119860458373206) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 6051252713483388846100) (lf 3522841) (lf 3522841))) (node (node (lf 47830433718291) (lf 119855827861590) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 1026932876770050092) (lf 1499191) (lf 1499191)) (node (lf 15906676901) (lf 1117024657037197398) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 101165136740374) (lf 3293509) (lf 3293509))) (node (node (lf 14966595743) (lf 1035922479140667416) (lf 14966595743) (lf 14966595743)) (node (lf 12953518256) (lf 8486457137089800208438) (lf 12953518256) (lf 12953518256)) (node (lf 15906676909) (lf 738671705165299720) (lf 15906676909) (lf 15906676909)) (node (lf 3342703) (lf 909828290536620064) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335431) (lf 119856096297000) (lf 1335431) (lf 1335431)) (node (lf 1333091880732491784) (lf 1008900880973791272) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 8855491099955487916090) (lf 14698569923) (lf 14698569923)) (node (lf 761917) (lf 6493929530858903093260) (lf 761917) (lf 761917))) (node (node (lf 1695883) (lf 1026922976333217799) (lf 1695883) (lf 1695883)) (node (lf 62125695688745) (lf 1053965465221333032) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332690001999) (lf 1053967670821339236) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162407) (lf 7453277320681902964756) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 1117012563684425818) (lf 13745439023113) (lf 13745439023113)) (node (lf 828762948696850582) (lf 8634058105779951190060) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135805726941351) (lf 8634103170363527299168) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 6125057707475405668378) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919787536) (lf 864793387331960856) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940565910645915652) (lf 8412724203990356328502) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194319) (lf 720660604922314760) (lf 16175194319) (lf 16175194319)) (node (lf 3424633) (lf 828759099465662500) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 837764098019508268) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 112162668757032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 52232641372183) (lf 9150539929242110165056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 6272631652368769122316) (lf 3326211) (lf 3326211))) (node (node (lf 5436088337) (lf 1026926277217255488) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 7822239236948668891180) (lf 132503030833297) (lf 132503030833297)) (node (lf 1585320401457348688) (lf 8634058127770183745620) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440941) (lf 6125039690877872898070) (lf 3440941) (lf 3440941))) (node (node (lf 981886983952621706) (lf 1117018060974129252) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 94905178124558541550665754) (lf 7084387493895012302902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 61030076604459) (lf 12349038600) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 8191147086930162090010) (lf 3490139) (lf 3490139))) (node (node (lf 11208532131) (lf 1035933474257109016) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 7822284280641524072506) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192107185) (lf 792723697592205320) (lf 132507192107185) (lf 132507192107185)) (node (lf 9060024331) (lf 7453250308979743342630) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 9740061023700435124228) (lf 864791193073483830) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 1080969471201902632) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584825608357357961290) (lf 8634103152771341254720) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 5682272796012252938260) (lf 3326221) (lf 3326221))) (node (node (lf 12013723795) (lf 125358016913508) (lf 12013723795) (lf 12013723795)) (node (lf 1532083) (lf 8633913990591875072044) (lf 1532083) (lf 1532083)) (node (lf 15772459235) (lf 1026940568519524438) (lf 15772459235) (lf 15772459235)) (node (lf 3506491) (lf 828753600967917590) (lf 3506491) (lf 3506491))) (node (node (lf 10478164998020239933452) (lf 13690535960) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 35738356211759) (lf 8486367065097252634678) (lf 35738356211759) (lf 35738356211759)) (node (lf 1071985919098699946) (lf 792724802137096230) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3506533) (lf 6272640670563140157472) (lf 3506533) (lf 3506533))) (node (node (lf 88255274378863047984037892) (lf 123151745466392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 1117004870257147962) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 909823886718533640) (lf 1859763) (lf 1859763)) (node (lf 105562176487448) (lf 91264834371622) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 286731) (lf 100059182333963) (lf 999895880608383024) (lf 286731)) (node (lf 127005875298467) (lf 1053968763756265496) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 9150566947541339553850) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161204) (lf 666609714825691148) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 253969) (lf 1053942375476805643) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 123151745466408) (lf 4228243495) (lf 4228243495)) (node (lf 6510321749) (lf 136353133035606) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 828750302298767380) (lf 3277083) (lf 3277083))) (node (node (lf 47832446984211) (lf 126452897726550) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 1117004869317623852) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029808365607) (lf 8855446081551400173658) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 909809593067487254) (lf 3227975) (lf 3227975))) (node (node (lf 1318945) (lf 837769590141796376) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 981884780365398070) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929895) (lf 909808493555515400) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457393) (lf 8191264183819008819232) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597579) (lf 125353654517800) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 864791188308672552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132995625029) (lf 112163071639616) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577847519) (lf 6125012663782550487052) (lf 16577847519) (lf 16577847519))) (node (node (lf 1433759) (lf 1035930178205564986) (lf 1433759) (lf 1433759)) (node (lf 35737416572945) (lf 1053967664244621352) (lf 35737416572945) (lf 35737416572945)) (node (lf 12913153249393756454942) (lf 1080990368097239142) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 909808493555859476) (lf 3309863) (lf 3309863))) (node (node (lf 1261021641035644936) (lf 1035951066443415563) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1107986675685179542) (lf 8486511174787770613804) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1892581) (lf 8855473106447699329120) (lf 1892581) (lf 1892581)) (node (lf 3424597) (lf 738675005445144602) (lf 3424597) (lf 3424597))) (node (node (lf 123156108132496) (lf 981886979388424216) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027664488512300269574) (lf 9150593966940080570422) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943791) (lf 84666556301320) (lf 16040943791) (lf 16040943791)) (node (lf 3539321) (lf 7453277329477995986980) (lf 3539321) (lf 3539321)))) (node (node (node (lf 90169886736517) (lf 954857688062918700) (lf 90169886736517) (lf 90169886736517)) (node (lf 26941055131661) (lf 1008908577555300392) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419007622332438) (lf 1080969471202082880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3547567) (lf 6272640659568023879692) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 1053947874981527616) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 8412535047308448284716) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123710025212065) (lf 8486511196778003169364) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211569) (lf 720658408315027478) (lf 3211569) (lf 3211569))) (node (node (lf 2214813709) (lf 1080990363466727526) (lf 2214813709) (lf 2214813709)) (node (lf 12550815898) (lf 8043618185729653817398) (lf 12550815898) (lf 12550815898)) (node (lf 109412288176133265261412394) (lf 101165137043478) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3318163) (lf 909811792090742810) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 119860458373144) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 8412580091001303466042) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 958547) (lf 909817289648668680) (lf 958547) (lf 958547)) (node (lf 9060401163) (lf 7453277330577507614758) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 221195) (lf 954863185621057590) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 119860458373160) (lf 130304007577765) (lf 130304007577765)) (node (lf 104576584825607806998102042) (lf 8855473088855513284672) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 136353133158520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 7822284272944942678060) (lf 12282388643) (lf 12282388643)) (node (lf 15504007363) (lf 1117012562409111638) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 8191102048734865047574) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 123151745089560) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 954875283403079734) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7315742765) (lf 12349038662) (lf 7315742765) (lf 7315742765)) (node (lf 3424615) (lf 7453232291282698944544) (lf 3424615) (lf 3424615))) (node (node (lf 11611185285) (lf 136347495612440) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 8412670162993851039802) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 111063023042568) (lf 958565) (lf 958565)) (node (lf 9060401176) (lf 8191264187117543702566) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 548899) (lf 105557411561483) (lf 111063023091786) (lf 548899)) (node (lf 1035927981531652230) (lf 1117021358502264856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107619411) (lf 8855446063959214129210) (lf 6107619411) (lf 6107619411)) (node (lf 1007723) (lf 666609716033650700) (lf 1007723) (lf 1007723))) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 131948912230440) (lf 11879702695) (lf 11879702695)) (node (lf 14832853205) (lf 1080983771027472474) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 6125057704176870785044) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279848181766) (lf 131950724382806) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578646) (lf 8412670155297269645356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13208400242012121219110) (lf 8855464095949909688410) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 8191264178321450680342) (lf 3162443) (lf 3162443))) (node (node (lf 4362346521) (lf 100061329932312) (lf 4362346521) (lf 4362346521)) (node (lf 5033746499) (lf 1053942375477067830) (lf 5033746499) (lf 5033746499)) (node (lf 62129856897071) (lf 720658405899026440) (lf 62129856897071) (lf 62129856897071)) (node (lf 3391859) (lf 828753601907441700) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 128651921014824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 981884780365135912) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308438262509764628) (lf 1053954475876499520) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1949918) (lf 693631312589963276) (lf 1949918) (lf 1949918))) (node (node (lf 1187857) (lf 1080966174479351866) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1080990361923141672) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123710025195679) (lf 1117024662674407536) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 5903651740395191353366) (lf 3162411) (lf 3162411))) (node (node (lf 3959676955) (lf 1080987064931844192) (lf 3959676955) (lf 3959676955)) (node (lf 136902151184567) (lf 8855464070661142249516) (lf 136902151184567) (lf 136902151184567)) (node (lf 16712081637) (lf 9150666047623862812768) (lf 16712081637) (lf 16712081637)) (node (lf 3359063) (lf 7453232287984164061210) (lf 3359063) (lf 3359063))) (node (node (lf 123158188531856) (lf 1053944574500093976) (lf 123158188531856) (lf 123158188531856)) (node (lf 1663051) (lf 9150611981338590085174) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 765699900402040840) (lf 1974385) (lf 1974385)) (node (lf 3391869) (lf 101166076264484) (lf 3391869) (lf 3391869)))) (node (node (node (lf 319495) (lf 1008900883591462956) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 1116994970222805032) (lf 33538393350181) (lf 33538393350181)) (node (lf 16644833492) (lf 8855419045659984740416) (lf 16644833492) (lf 16644833492)) (node (lf 3227913) (lf 7453250294686092181516) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 1116998269764829248) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 8486529211176512684116) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 6272631657866327261206) (lf 3359031) (lf 3359031))) (node (node (lf 4093861909) (lf 1117019160754192486) (lf 4093861909) (lf 4093861909)) (node (lf 4362575931) (lf 8855274924974350483510) (lf 4362575931) (lf 4362575931)) (node (lf 131407411962059) (lf 909811794976522266) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473761) (lf 8781559990880253329434) (lf 3473761) (lf 3473761))) (node (node (lf 15235113123) (lf 128656551526424) (lf 15235113123) (lf 15235113123)) (node (lf 129757137707210) (lf 954875283671515194) (lf 129757137707210) (lf 129757137707210)) (node (lf 1007715) (lf 101166210138120) (lf 1007715) (lf 1007715)) (node (lf 94567060045848) (lf 101166210400294) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1269899) (lf 100064886964278) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 128656551526440) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610245066955) (lf 9150666030031676768320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 8191029990041315360788) (lf 3227927) (lf 3227927))) (node (node (lf 1677893637) (lf 981901276328181844) (lf 1677893637) (lf 1677893637)) (node (lf 12416606357) (lf 8486367059599694495788) (lf 12416606357) (lf 12416606357)) (node (lf 8634112179769926238370) (lf 1053967664244621398) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408193) (lf 828759098526138390) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 136347495235608) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1035940076695896118) (lf 1581121) (lf 1581121)) (node (lf 16175177963) (lf 720652908340805640) (lf 16175177963) (lf 16175177963)) (node (lf 3391851) (lf 828759099197227040) (lf 3391851) (lf 3391851))) (node (node (lf 1368103) (lf 1053962166686400536) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 9150539925943575281722) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 130849266237448) (lf 8121147479) (lf 8121147479)) (node (lf 123154631229464) (lf 909820588183765034) (lf 123154631229464) (lf 123154631229464))))) (node (node (node (node (lf 1204357) (lf 116557561364520) (lf 999910174259494974) (lf 1204357)) (node (lf 26940786647049) (lf 864785690750451752) (lf 26940786647049) (lf 26940786647049)) (node (lf 102157552558725185994768402) (lf 8855464078357723643962) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007677) (lf 5903633720499123699724) (lf 1007677) (lf 1007677))) (node (node (lf 1433745) (lf 102263910219834) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1080983764853276712) (lf 16040452263) (lf 16040452263)) (node (lf 14832804045) (lf 1053965471798083680) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089))) (node (node (lf 100065692762246) (lf 1026940568519524363) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802102669479) (lf 981879282807259180) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577847527) (lf 8855491117547673960538) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 6272613645666841002010) (lf 3178833) (lf 3178833))) (node (node (lf 35736342700049) (lf 1035927976698888216) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042021443) (lf 8412697182392592056374) (lf 55531042021443) (lf 55531042021443)) (node (lf 13503516619794991923246) (lf 82468069883912) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539315) (lf 747687703466000420) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630585349) (lf 136348502523944) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 1053942375476805672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120960574963860) (lf 8412670166292385923136) (lf 120960574963860) (lf 120960574963860)) (node (lf 3195139) (lf 6272613637970259607564) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 105562176667712) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 1117024657037197352) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008928926708908190) (lf 1080980466318360660) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 6493947550754970746902) (lf 3309867) (lf 3309867))) (node (node (lf 120409073901723) (lf 1035953267681312868) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115755) (lf 9150620983040286703660) (lf 34638576115755) (lf 34638576115755)) (node (lf 136355549855972) (lf 9150666049822886068324) (lf 136355549855972) (lf 136355549855972)) (node (lf 3359067) (lf 7453250302382673575962) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 954868679756480536) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 8855491097756464660534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171696) (lf 87966299193352) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3506557) (lf 1071946878650204196) (lf 3506557) (lf 3506557)))) (node (node (node (lf 22541666164741) (lf 1080958477897957420) (lf 22541666164741) (lf 22541666164741)) (node (lf 90673421238057828838834188) (lf 981890277923356712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51133398212635) (lf 8634085138372831739968) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 13691314262) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 8043618180232095678508) (lf 3959840803) (lf 3959840803)) (node (lf 7181492323) (lf 9150621005030519259220) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 7453223278585886048278) (lf 3359035) (lf 3359035))) (node (node (lf 4093911053) (lf 94560953106456) (lf 4093911053) (lf 4093911053)) (node (lf 532541) (lf 864791189785149494) (lf 532541) (lf 532541)) (node (lf 1071986469458690250) (lf 101165808132128) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3375461) (lf 828752502127362080) (lf 3375461) (lf 3375461))) (node (node (lf 24741763391493) (lf 1026937269984591896) (lf 24741763391493) (lf 24741763391493)) (node (lf 1062970472097464460) (lf 1026932877709574202) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 91264834125832) (lf 2023651) (lf 2023651)) (node (lf 102258473893895) (lf 1071957877524906022) (lf 102258473893895) (lf 102258473893895)))) (node (node (node (lf 3020038157) (lf 1008906381418037302) (lf 3020038157) (lf 3020038157)) (node (lf 1433647) (lf 981901273039798312) (lf 1433647) (lf 1433647)) (node (lf 999920078253867162) (lf 1035944476218802260) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375385) (lf 6272586620770541846548) (lf 3375385) (lf 3375385))) (node (node (lf 14295408773) (lf 1053958870366240852) (lf 14295408773) (lf 14295408773)) (node (lf 12349489300) (lf 954875282731991084) (lf 12349489300) (lf 12349489300)) (node (lf 13134604257418382426148) (lf 1080990361923141718) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3547567) (lf 101165136592918) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 112161729118232) (lf 6375596055) (lf 6375596055)) (node (lf 11806208975238779502624) (lf 954863182332723254) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16175177957) (lf 909804095508938760) (lf 16175177957) (lf 16175177957)) (node (lf 3539307) (lf 8781442900588476366880) (lf 3539307) (lf 3539307))) (node (node (lf 56628003282983) (lf 1035951066443415576) (lf 56628003282983) (lf 56628003282983)) (node (lf 130856783569098) (lf 1053944574500323386) (lf 130856783569098) (lf 130856783569098)) (node (lf 7986667575) (lf 5534689831825006821388) (lf 7986667575) (lf 7986667575)) (node (lf 126453166161944) (lf 8781559999676346351658) (lf 126453166161944) (lf 126453166161944)))))) (node (node (node (node (node (lf 286725) (lf 136348770959384) (lf 909823886718648368) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1053967664244621336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716473473078771728) (lf 8486484160886587736122) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 918813498284261508) (lf 1035927979182309430) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468903) (lf 1080980466318344232) (lf 3154468903) (lf 3154468903)) (node (lf 6510321755) (lf 125358016594006) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 6125039689778361270292) (lf 3162395) (lf 3162395))) (node (node (lf 30238650343447) (lf 119856096297046) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307680295) (lf 1035940076024807468) (lf 34638307680295) (lf 34638307680295)) (node (lf 129757741858980) (lf 8412724223781565628506) (lf 129757741858980) (lf 129757741858980)) (node (lf 3342661) (lf 999900282413105174) (lf 3342661) (lf 3342661))) (node (node (lf 10671579287) (lf 1053936877918584856) (lf 10671579287) (lf 10671579287)) (node (lf 12953518240) (lf 8634031089679745056822) (lf 12953518240) (lf 12953518240)) (node (lf 15906480301) (lf 747678904554258440) (lf 15906480301) (lf 15906480301)) (node (lf 3375473) (lf 101165807829024) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597575) (lf 123154362794024) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1053936877918584872) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 9150639005135377612858) (lf 14698569875) (lf 14698569875)) (node (lf 14020074998952721350716) (lf 828744804203675660) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1302663) (lf 1026922976333217803) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 1080987063388209192) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690001951) (lf 1080989268585611364) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 909828289731313684) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768329) (lf 1026943869403299936) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107986675685277862) (lf 8855419034664868462636) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108016365720846502) (lf 8855464099248444571744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342675) (lf 6272631660065350516762) (lf 3342675) (lf 3342675))) (node (node (lf 123708011454623) (lf 112162668757016) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834057990211) (lf 8486511180285328752694) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175194287) (lf 747682203089190920) (lf 16175194287) (lf 16175194287)) (node (lf 3449251) (lf 792723698531827748) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 864785695515344940) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 954865381221548072) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 1008911876090413120) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 828752500785184780) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 1026926274868150283) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 819749695953223724) (lf 132504104607889) (lf 132504104607889)) (node (lf 1585320401457348640) (lf 8855419056655101018196) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457325) (lf 6493974572352735019030) (lf 3457325) (lf 3457325))) (node (node (lf 981886983751221386) (lf 1117018061242564708) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178115550791936065562) (lf 918836590779252790) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 58830516477995) (lf 666609718516678668) (lf 58830516477995) (lf 58830516477995)) (node (lf 3162463) (lf 909828290133966874) (lf 3162463) (lf 3162463))) (node (node (lf 11476967587) (lf 1053947873035026456) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 864793388808405050) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194289) (lf 101166075904008) (lf 16175194289) (lf 16175194289)) (node (lf 100064886702087) (lf 828759099599880230) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 9740061028098951421958) (lf 864791193341919286) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 130303739125925) (lf 1116998268757737512) (lf 130303739125925) (lf 130303739125925)) (node (lf 104576584825608357357961242) (lf 8855464081656258527296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162383) (lf 5903633724897170210836) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 126457528238091) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 8855274919476792344620) (lf 1466531) (lf 1466531)) (node (lf 15369789635) (lf 1035947767908483158) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 747680006079299606) (lf 3522875) (lf 3522875))) (node (node (lf 10478164998019837231116) (lf 116553870016536) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 35738356211743) (lf 8633941017687197483062) (lf 35738356211743) (lf 35738356211743)) (node (lf 1941613) (lf 101166210834470) (lf 1941613) (lf 1941613)) (node (lf 3539301) (lf 6494001599448057430048) (lf 3539301) (lf 3539301))) (node (node (lf 11611185315) (lf 125351037157400) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 954865381355978810) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 12348538888) (lf 1728691) (lf 1728691)) (node (lf 13691314200) (lf 1071947978161815590) (lf 13691314200) (lf 13691314200))))) (node (node (node (node (lf 548875) (lf 100064886702120) (lf 12348604478) (lf 548875)) (node (lf 819750800901554310) (lf 1080990361923141656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107603027) (lf 8412724206189379584058) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 666609715228344332) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 385041) (lf 1053942377691824182) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 125351037157416) (lf 7449468967) (lf 7449468967)) (node (lf 794717) (lf 1026940575498928218) (lf 794717) (lf 794717)) (node (lf 3293467) (lf 720657308400746516) (lf 3293467) (lf 3293467))) (node (node (lf 47832447049751) (lf 126450683002891) (lf 47832447049751) (lf 47832447049751)) (node (lf 65425170161703) (lf 954857684774584364) (lf 65425170161703) (lf 65425170161703)) (node (lf 65428391780391) (lf 9150593986731289870426) (lf 65428391780391) (lf 65428391780391)) (node (lf 3260743) (lf 82468070260758) (lf 3260743) (lf 3260743))) (node (node (lf 6509830175) (lf 864791188308672536) (lf 6509830175) (lf 6509830175)) (node (lf 5033730115) (lf 1008906378532274230) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929871) (lf 81369229328392) (lf 62129856929871) (lf 62129856929871)) (node (lf 3482023) (lf 8781559994178788212768) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 126452897726504) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 112162400288808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879364) (lf 981896881838440512) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16510730462) (lf 6272586616372495335436) (lf 16510730462) (lf 16510730462))) (node (node (lf 1695903) (lf 1053944576446644282) (lf 1695903) (lf 1695903)) (node (lf 62126769446953) (lf 1080989262411497512) (lf 62126769446953) (lf 62126769446953)) (node (lf 12913153249393488019486) (lf 1117019165116268646) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424553) (lf 909808493958610964) (lf 3424553) (lf 3424553))) (node (node (lf 1261025489527685128) (lf 1053965467167572064) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1107986125593821334) (lf 8855446056262632734764) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16712081639) (lf 9150621011627589025888) (lf 16712081639) (lf 16712081639)) (node (lf 3473749) (lf 7453223280784909303834) (lf 3473749) (lf 3473749))) (node (node (lf 123158188531870) (lf 1008908577555300376) (lf 123158188531870) (lf 123158188531870)) (node (lf 12027736546106338197510) (lf 8486529194683838267446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 909811792090447880) (lf 16040911055) (lf 16040911055)) (node (lf 3187075) (lf 8781442902787499622436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 954857688331354156) (lf 1105927) (lf 1105927)) (node (lf 33538124898341) (lf 1026922976333217832) (lf 33538124898341) (lf 33538124898341)) (node (lf 1843413) (lf 1116998268757917760) (lf 1843413) (lf 1843413)) (node (lf 3383707) (lf 828753600296828940) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 1053947873035026443) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 8633895976193365557292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101321377) (lf 8634085149367948017748) (lf 15101321377) (lf 15101321377)) (node (lf 3244337) (lf 7453205264187376533526) (lf 3244337) (lf 3244337))) (node (node (lf 4093911067) (lf 1080990361923141643) (lf 4093911067) (lf 4093911067)) (node (lf 12550750362) (lf 8264979114614571089974) (lf 12550750362) (lf 12550750362)) (node (lf 109412288167125515646877738) (lf 101165137092630) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375457) (lf 909811792090808346) (lf 3375457) (lf 3375457))) (node (node (lf 12013854883) (lf 123158993305624) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478159274122) (lf 8633941019886220738618) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958515) (lf 90165322481672) (lf 958515) (lf 958515)) (node (lf 123154362793995) (lf 792724799251415078) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 352267) (lf 954863185889493046) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 123158993305640) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610379350219) (lf 9150620994035402981440) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 675621312529612820) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 136353133191288) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 8043645201829859950636) (lf 12282388627) (lf 12282388627)) (node (lf 15504007331) (lf 1035951066443415638) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 6494019608349008805910) (lf 3309887) (lf 3309887))) (node (node (lf 2214846487) (lf 125351036780568) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893935505438) (lf 112162400550966) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7584194661) (lf 130854232744046) (lf 7584194661) (lf 7584194661)) (node (lf 3457383) (lf 747685504442744864) (lf 3457383) (lf 3457383))) (node (node (lf 15369347237) (lf 1008926169741606936) (lf 15369347237) (lf 15369347237)) (node (lf 7449731147) (lf 8486457139288823463994) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 12348686344) (lf 958549) (lf 958549)) (node (lf 9328836632) (lf 8781559997477323096102) (lf 9328836632) (lf 9328836632))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691314216) (lf 122058139484240) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1117024657037197336) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839151123) (lf 9150593969139103825978) (lf 5839151123) (lf 5839151123)) (node (lf 1007707) (lf 8191020978444014092300) (lf 1007707) (lf 1007707))) (node (node (lf 1187979) (lf 1116992772475125814) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 136347495612456) (lf 16040468655) (lf 16040468655)) (node (lf 14832853197) (lf 1117012568046501978) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 6493992585651732906004) (lf 3522845) (lf 3522845))) (node (node (lf 84023517546408279781031942) (lf 136348502523990) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 8634031084182186917932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13208400238163494748198) (lf 9150612001129799385178) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 8781559988681230073878) (lf 3195211) (lf 3195211))) (node (node (lf 6509830169) (lf 981884780365135896) (lf 6509830169) (lf 6509830169)) (node (lf 14161633475) (lf 1080963973643943990) (lf 14161633475) (lf 14161633475)) (node (lf 110620845065368920025317422) (lf 747680004065902600) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424627) (lf 747687702660694052) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 128652189450280) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 1008906378532012072) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832804051) (lf 1080976073640771648) (lf 14832804051) (lf 14832804051)) (node (lf 16510730462) (lf 7453178237092054122508) (lf 16510730462) (lf 16510730462))) (node (node (lf 1140957193) (lf 1116994971498381370) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 1117019159478976552) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101321423) (lf 1026937269984608340) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 6051225692985136201750) (lf 3195179) (lf 3195179))) (node (node (lf 6107389979) (lf 1080987063388209163) (lf 6107389979) (lf 6107389979)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 1974501) (lf 9150621013826612281444) (lf 1974501) (lf 1974501)) (node (lf 3408215) (lf 6494019610548032061466) (lf 3408215) (lf 3408215))) (node (node (lf 1335331) (lf 1080966172666970136) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 8634112154473037873206) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 792721498568917000) (lf 62129856716849) (lf 62129856716849)) (node (lf 3416479) (lf 1071957877390688292) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 1035922479140667403) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 112163071459368) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 9150566950839874437184) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 828759097855049740) (lf 3260681) (lf 3260681))) (node (node (lf 5570224147) (lf 1116998270033264704) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 918836590108164140) (lf 3959873587) (lf 3959873587)) (node (lf 6913040483) (lf 8634103163766457532500) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 6493992586751244533782) (lf 3408183) (lf 3408183))) (node (node (lf 2214764557) (lf 1080992562758418538) (lf 2214764557) (lf 2214764557)) (node (lf 4094124077) (lf 9150422830154240180278) (lf 4094124077) (lf 4094124077)) (node (lf 131407411962027) (lf 909811795379175450) (lf 131407411962027) (lf 131407411962027)) (node (lf 3490145) (lf 6125057710773940551712) (lf 3490145) (lf 3490145))) (node (node (lf 8338730055520019054755) (lf 131955086458904) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120960038027404) (lf 112162668986426) (lf 120960038027404) (lf 120960038027404)) (node (lf 1007699) (lf 91264028819464) (lf 1007699) (lf 1007699)) (node (lf 94567328481304) (lf 909828290939273254) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1400971) (lf 981884783385329718) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 131955086458920) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610245066907) (lf 981901280690258004) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 5903651739295679725588) (lf 3277079) (lf 3277079))) (node (node (lf 5704458261) (lf 1008922874092453972) (lf 5704458261) (lf 5704458261)) (node (lf 12013838485) (lf 8633941012189639344172) (lf 12013838485) (lf 12013838485)) (node (lf 1876069) (lf 1080989262411497558) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 7453277321781414592534) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 819749693805658136) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 1053954475205410870) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906726117) (lf 738667307118723080) (lf 15906726117) (lf 15906726117)) (node (lf 3441003) (lf 792721500045443104) (lf 3441003) (lf 3441003))) (node (node (lf 30239321546787) (lf 1080983764853276696) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966972619) (lf 981886979388653626) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 111055641034760) (lf 8121147447) (lf 8121147447)) (node (lf 125353386082328) (lf 909820588183830570) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1335429) (lf 9060401192) (lf 111056043720774) (lf 1335429)) (node (lf 1333091880732508196) (lf 112161729118248) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698586323) (lf 9150611983537613340730) (lf 14698586323) (lf 14698586323)) (node (lf 958525) (lf 6051207673089068548108) (lf 958525) (lf 958525))) (node (node (lf 1695889) (lf 981886982677020730) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1117012562409111592) (lf 1450033) (lf 1450033)) (node (lf 1008927827197329612) (lf 1080987069562355808) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178789) (lf 7453232284685629177876) (lf 3178789) (lf 3178789))) (node (node (lf 100066162565254) (lf 1035947767908483083) (lf 100066162565254) (lf 100066162565254)) (node (lf 135802102669463) (lf 1008900880974135340) (lf 135802102669463) (lf 135802102669463)) (node (lf 16040911015) (lf 9150639022727563657306) (lf 16040911015) (lf 16040911015)) (node (lf 3211601) (lf 828750302701420570) (lf 3211601) (lf 3211601))) (node (node (lf 53328528744465) (lf 1053942375476805656) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042021381) (lf 8634058111277509328950) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175194347) (lf 909809593067159560) (lf 16175194347) (lf 16175194347)) (node (lf 3252619) (lf 6494019616045590200356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 136348770959400) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 1080963973643681832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232641470535) (lf 8486457142587358347328) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 828750301761896460) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 981890280943468608) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 6863008545114027376684) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843297) (lf 1117009263874195540) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 828747003898052630) (lf 3326251) (lf 3326251))) (node (node (lf 120409073868947) (lf 1035953265466703883) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 8855491092258906521644) (lf 34638576050203) (lf 34638576050203)) (node (lf 1925227) (lf 9150639029324633423974) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 828759098794573850) (lf 3391835) (lf 3391835))) (node (node (lf 3422871587) (lf 981890277923356696) (lf 3422871587) (lf 3422871587)) (node (lf 129206509478091) (lf 9150639002936354357302) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792661942320) (lf 999887084514967560) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3539325) (lf 1071946878650286116) (lf 3539325) (lf 3539325)))) (node (node (node (lf 22541666230281) (lf 1116987274916986924) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 1008911876090232872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232909905995) (lf 8855446067257749012544) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 101164465651724) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 13691347030) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 8264979109117012951084) (lf 3959840787) (lf 3959840787)) (node (lf 6913024067) (lf 8855491114249139077204) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 738672807629848598) (lf 3391803) (lf 3391803))) (node (node (lf 6241394701) (lf 100059182333976) (lf 6241394701) (lf 6241394701)) (node (lf 499757) (lf 8043645207327418089526) (lf 499757) (lf 499757)) (node (lf 1071986469458690218) (lf 87969185267744) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3391845) (lf 738678304382681120) (lf 3391845) (lf 3391845))) (node (node (lf 55528357437477) (lf 1035944469373550616) (lf 55528357437477) (lf 55528357437477)) (node (lf 129757137707148) (lf 1035940076964331578) (lf 129757137707148) (lf 129757137707148)) (node (lf 2023635) (lf 792726996127137800) (lf 2023635) (lf 2023635)) (node (lf 102263641554968) (lf 91264029016102) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 3020005381) (lf 1026920779659116598) (lf 3020005381) (lf 3020005381)) (node (lf 3288719403) (lf 1008922871206674472) (lf 3288719403) (lf 3288719403)) (node (lf 999920078253801626) (lf 1053958874728317012) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408153) (lf 828747003763834900) (lf 3408153) (lf 3408153))) (node (node (lf 116558232961156) (lf 1080980468130512980) (lf 116558232961156) (lf 116558232961156)) (node (lf 101167016476820) (lf 112161729462316) (lf 101167016476820) (lf 101167016476820)) (node (lf 13134604257418382180388) (lf 1117019159478976598) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3178821) (lf 101165136642070) (lf 3178821) (lf 3178821))) (node (node (lf 6375858207) (lf 954857684640038936) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 8043735279319965663286) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16175177933) (lf 675621309442588680) (lf 16175177933) (lf 16175177933)) (node (lf 3162479) (lf 101165807681568) (lf 3162479) (lf 3162479))) (node (node (lf 56628540153895) (lf 1053965465221333016) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192783) (lf 1080966172667199546) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040055) (lf 5682263784414951669772) (lf 2040055) (lf 2040055)) (node (lf 128651921014808) (lf 101166881423408) (lf 128651921014808) (lf 128651921014808)))))) (node (node (node (node (node (lf 548869) (lf 94567060045864) (lf 909823886718713904) (lf 548869)) (node (lf 88859811120685952419553286) (lf 1080989262411497496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1513271053890756624) (lf 8634058113476532584506) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 7527046280383705464964) (lf 1053942375476805639) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 1117009263874179112) (lf 4228243499) (lf 4228243499)) (node (lf 6241869909) (lf 126457528238166) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 6272613642368306118676) (lf 3195163) (lf 3195163))) (node (node (lf 47830836387863) (lf 123154362794070) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680279) (lf 1053954474534322220) (lf 34638307680279) (lf 34638307680279)) (node (lf 1892455) (lf 8486511200076538052698) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 1071957876451164182) (lf 3162439) (lf 3162439))) (node (node (lf 14966579355) (lf 1080958476085461016) (lf 14966579355) (lf 14966579355)) (node (lf 12953452704) (lf 8855392018564662329398) (lf 12953452704) (lf 12953452704)) (node (lf 8855504637150434525356) (lf 792714901499052040) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3408241) (lf 909815090625626144) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204363) (lf 123154631229480) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 1116987273641295912) (lf 58827831877675) (lf 58827831877675)) (node (lf 981901281160872082) (lf 9150666026733141884986) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1941725) (lf 7453160222693544607756) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 1026922978950807610) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 1117015860944044072) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909938767) (lf 1117018065604640868) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 101165002522644) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 1026943869671735392) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986675685277846) (lf 9150566939844758159404) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16175128805) (lf 9150612004428334268512) (lf 16175128805) (lf 16175128805)) (node (lf 3375445) (lf 6493992588950267789338) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454609) (lf 954865381221548056) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630151012419) (lf 8634085132875273601078) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040943847) (lf 765696601867108360) (lf 16040943847) (lf 16040943847)) (node (lf 3473785) (lf 792723698934480932) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074117765) (lf 112161729863724) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 102260353220648) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672326) (lf 1026926274868330560) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3482023) (lf 738667308863750156) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 1035933476472012864) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 8043600165833586163756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1585320401323032608) (lf 9150566961834990714964) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522861) (lf 828750302432985110) (lf 3522861) (lf 3522861))) (node (node (lf 8043618172539877081226) (lf 1053968763756265483) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 7822257256844736544822) (lf 102816351084699) (lf 102816351084699)) (node (lf 109412288176133265261609034) (lf 666609718919331852) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244383) (lf 101165405175834) (lf 3244383) (lf 3244383))) (node (node (lf 12013838499) (lf 1080969471201902616) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 8043645209526441345082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177905) (lf 90164517175304) (lf 16175177905) (lf 16175177905)) (node (lf 100064618266635) (lf 792724798446108710) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1138699) (lf 112162400952374) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 116561923440680) (lf 130303739125901) (lf 130303739125901)) (node (lf 104576584825608357357895706) (lf 9150611986836148224064) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 6124994653782087483412) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 128656551796842) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 9150422824656682041388) (lf 1466515) (lf 1466515)) (node (lf 15369789603) (lf 1053962166686400598) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 7453232285785140805654) (lf 3211583) (lf 3211583))) (node (node (lf 10478164998020239884300) (lf 5771690008) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 34638576148527) (lf 8855301946572114755638) (lf 34638576148527) (lf 34638576148527)) (node (lf 7584194667) (lf 101166881873968) (lf 7584194667) (lf 7584194667)) (node (lf 3359079) (lf 828753601639006240) (lf 3359079) (lf 3359079))) (node (node (lf 125905692565667) (lf 126450683002904) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 8043735281518988918842) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 12348588040) (lf 135255098540210) (lf 135255098540210)) (node (lf 13691346968) (lf 909818389160575014) (lf 13691346968) (lf 13691346968))))) (node (node (node (node (lf 286739) (lf 102263909990440) (lf 111063023042622) (lf 286739)) (node (lf 1035923583015338118) (lf 1117019159478976536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933443) (lf 8486511182484352008250) (lf 5704933443) (lf 5704933443)) (node (lf 25233924212) (lf 666609715362562060) (lf 25233924212) (lf 25233924212))) (node (node (lf 385055) (lf 1080963975187660854) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 126450683002920) (lf 7449600047) (lf 7449600047)) (node (lf 761941) (lf 1035947774753685594) (lf 761941) (lf 761941)) (node (lf 3375389) (lf 7453205263087864905748) (lf 3375389) (lf 3375389))) (node (node (lf 84022336846697872777953286) (lf 126453166162006) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 8043735273822407524396) (lf 65424633159703) (lf 65424633159703)) (node (lf 61029808136231) (lf 8486529214475047567450) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 82468741365782) (lf 3293511) (lf 3293511))) (node (node (lf 35736342749209) (lf 112162400288792) (lf 35736342749209) (lf 35736342749209)) (node (lf 5570601027) (lf 1026920777310191670) (lf 5570601027) (lf 5570601027)) (node (lf 62129856929839) (lf 999880487445102600) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506545) (lf 6272640672762163413028) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597587) (lf 126450682626059) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 954863182198259752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308438262509879316) (lf 1008918479602712640) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2015470) (lf 6493947545257412608012) (lf 2015470) (lf 2015470))) (node (node (lf 1695919) (lf 1053944574500093963) (lf 1695919) (lf 1695919)) (node (lf 62125695639569) (lf 1117018059967332392) (lf 62125695639569) (lf 62125695639569)) (node (lf 123710025195727) (lf 1080992567120494698) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 8191264177221939052564) (lf 3457321) (lf 3457321))) (node (node (lf 1261025489527668744) (lf 1053965465221333003) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953526455) (lf 9150593961442522431532) (lf 12953526455) (lf 12953526455)) (node (lf 1974503) (lf 8855491120846208843872) (lf 1974503) (lf 1974503)) (node (lf 3490133) (lf 6272640667264605274138) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453079184) (lf 1026922976333217816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736550504854511622) (lf 8634103147273783115830) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040911023) (lf 738678302235164680) (lf 16040911023) (lf 16040911023)) (node (lf 3219847) (lf 101166076182564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 94567328825388) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1053944574500093992) (lf 24741897609229) (lf 24741897609229)) (node (lf 2040021) (lf 8265123235300205346880) (lf 2040021) (lf 2040021)) (node (lf 3178761) (lf 747674508118507532) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 1053947875249963072) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880016) (lf 8855256905078282829868) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101304993) (lf 8855446078252865290324) (lf 15101304993) (lf 15101304993)) (node (lf 3309873) (lf 8191075027137100775446) (lf 3309873) (lf 3309873))) (node (node (lf 6241394715) (lf 1080990363735162982) (lf 6241394715) (lf 6241394715)) (node (lf 102816283967642) (lf 8412553067204515938358) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407546245323) (lf 720660610626617370) (lf 131407546245323) (lf 131407546245323)) (node (lf 3408225) (lf 909811792493494298) (lf 3408225) (lf 3408225))) (node (node (lf 15235080355) (lf 125358016593944) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849485) (lf 8855301948771138011194) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007735) (lf 1071946878649925640) (lf 1007735) (lf 1007735)) (node (lf 9060024344) (lf 101166210334758) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 614411) (lf 100064618528822) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 125358016593960) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610379350171) (lf 8855491103254022799424) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 7453160227091591118868) (lf 3326223) (lf 3326223))) (node (node (lf 46730922074131) (lf 116557292945492) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550824099) (lf 8265006130714777223212) (lf 12550824099) (lf 12550824099)) (node (lf 15772442819) (lf 1117015860944044118) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 828755799991205910) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 128649974317080) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893667069982) (lf 1008918478931623990) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7584194605) (lf 666609712007053320) (lf 7584194605) (lf 7584194605)) (node (lf 3539303) (lf 6494019613846566944800) (lf 3539303) (lf 3539303))) (node (node (lf 15369281669) (lf 1026940568519524376) (lf 15369281669) (lf 15369281669)) (node (lf 6375989319) (lf 8634031091878768312378) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 111055640969224) (lf 2023543) (lf 2023543)) (node (lf 119855827861528) (lf 7453277332776530870314) (lf 119855827861528) (lf 119855827861528))))) (node (node (node (node (lf 1106053) (lf 13691346984) (lf 111055641034814) (lf 1106053)) (node (lf 22542605918217) (lf 819749693805658152) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107586627) (lf 8486529196882861523002) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 8781316788803793485836) (lf 1007675) (lf 1007675))) (node (node (lf 1187975) (lf 112162669420602) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 1008926169741606952) (lf 11745452199) (lf 11745452199)) (node (lf 15101305045) (lf 1026943874033811552) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 7453223277486374420500) (lf 3178785) (lf 3178785))) (node (node (lf 819742003734659206) (lf 136348770959446) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 8855392013067104190508) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040911075) (lf 8634112174264247173210) (lf 16040911075) (lf 16040911075)) (node (lf 3244363) (lf 6051252716781923729434) (lf 3244363) (lf 3244363))) (node (node (lf 6509830161) (lf 1008906378532012056) (lf 6509830161) (lf 6509830161)) (node (lf 15235375299) (lf 1116992771199778870) (lf 15235375299) (lf 15235375299)) (node (lf 13503521126143666798638) (lf 792716001010696200) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3473779) (lf 747687702794911780) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1409359877) (lf 131950455947304) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 1026920777309929512) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916693) (lf 1117004870659801152) (lf 14295916693) (lf 14295916693)) (node (lf 3162371) (lf 6051252709085342334988) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 112163072041024) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 1080992560946429992) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101321375) (lf 1035944469373567060) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 6125012669280108625942) (lf 3244331) (lf 3244331))) (node (node (lf 50031738740763) (lf 1117015861950873696) (lf 50031738740763) (lf 50031738740763)) (node (lf 136352328261814) (lf 8634112148975479734316) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040037) (lf 8855491123045232099428) (lf 2040037) (lf 2040037)) (node (lf 3424599) (lf 828755800259641370) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 1116994970222805016) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 8855473083357955145782) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722499121) (lf 101165807435784) (lf 62129722499121) (lf 62129722499121)) (node (lf 3441021) (lf 909817289648881700) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1237127) (lf 1053936877918584843) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 954868679756480552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51133398278219) (lf 8412724209487914467392) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293449) (lf 792710504392294412) (lf 3293449) (lf 3293449))) (node (node (lf 5570256915) (lf 116561923858516) (lf 5570256915) (lf 5570256915)) (node (lf 3691405347) (lf 7822257251347178405932) (lf 3691405347) (lf 3691405347)) (node (lf 7181475939) (lf 9150611997831264501844) (lf 7181475939) (lf 7181475939)) (node (lf 3506487) (lf 828752501456273430) (lf 3506487) (lf 3506487))) (node (node (lf 4093911061) (lf 1117021359777448042) (lf 4093911061) (lf 4093911061)) (node (lf 499771) (lf 918839889314185270) (lf 499771) (lf 499771)) (node (lf 131407411765419) (lf 999883787524096026) (lf 131407411765419) (lf 131407411765419)) (node (lf 3514795) (lf 6272631663363885400096) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 136353133035544) (lf 1351717) (lf 1351717)) (node (lf 129756131049612) (lf 981896881435787322) (lf 129756131049612) (lf 129756131049612)) (node (lf 811059) (lf 91264163037192) (lf 811059) (lf 811059)) (node (lf 100064618266648) (lf 101166210482214) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1663115) (lf 981884783653765174) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 136353133035560) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245001371) (lf 1008922878454530132) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 6051225691885624573972) (lf 3293463) (lf 3293463))) (node (node (lf 46730922074117) (lf 1035944471588290644) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416491669) (lf 8855301941074556616748) (lf 12416491669) (lf 12416491669)) (node (lf 59930162520133) (lf 1117018059967332438) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473729) (lf 792716003158392854) (lf 3473729) (lf 3473729))) (node (node (lf 6375596059) (lf 837764092583575576) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047702576) (lf 1080976072969682998) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906726093) (lf 765688905285599240) (lf 15906726093) (lf 15906726093)) (node (lf 3457387) (lf 7453277327278972731424) (lf 3457387) (lf 3457387))) (node (node (lf 56627600613411) (lf 1117012562409111576) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040714443) (lf 1008908577555529786) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 111056043720712) (lf 7986798679) (lf 7986798679)) (node (lf 126452897726488) (lf 909820588586516522) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1597573) (lf 5771689995) (lf 999910174259494982) (lf 1597573)) (node (lf 1333088032240467976) (lf 954857684640038952) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14295916739) (lf 8634112156672061128762) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 6124994649384040972300) (lf 893021) (lf 893021))) (node (node (lf 1302667) (lf 1008908580172857402) (lf 1302667) (lf 1302667)) (node (lf 26941189365801) (lf 1026943867054456872) (lf 26941189365801) (lf 26941189365801)) (node (lf 1826911) (lf 1117015866581385312) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7453250299084138692628) (lf 3195173) (lf 3195173))) (node (node (lf 819742003734659206) (lf 1053962168901124186) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 1116987273641639980) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577781927) (lf 9150666044325327929434) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 720660606935629850) (lf 3244369) (lf 3244369))) (node (node (lf 53330676293657) (lf 1080963973643681816) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459212463387459588) (lf 8855419040162426601526) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132507192090799) (lf 82468740972552) (lf 132507192090799) (lf 132507192090799)) (node (lf 3375481) (lf 765702100767555620) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 819749699241558060) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695816810634) (lf 1116992771199516712) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 47834326425623) (lf 8634031095177303195712) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 720652910354235404) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 1008911878707740736) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 7084369473998944649260) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332689952801) (lf 8265123246295321624660) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 693636810148102166) (lf 3375405) (lf 3375405))) (node (node (lf 837756402512576650) (lf 1053967666459263076) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 32439015923739) (lf 9150638997438796218412) (lf 32439015923739) (lf 32439015923739)) (node (lf 59930565173323) (lf 9150666050922397696102) (lf 59930565173323) (lf 59930565173323)) (node (lf 3440987) (lf 792718201510559770) (lf 3440987) (lf 3440987))) (node (node (lf 6644097059) (lf 1008911876090232856) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 9150666024534118629430) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657386792527724592) (lf 747687700647411720) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 3383707) (lf 6494019617145101828134) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79790579942186610048679940) (lf 837769595309211702) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 1026926274868150312) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909840411) (lf 9150593972437638709312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 909804095509348364) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 119860458774618) (lf 14161191059) (lf 14161191059)) (node (lf 11289668611578869858322) (lf 8412553061706957799468) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6913024035) (lf 9150639019429028773972) (lf 6913024035) (lf 6913024035)) (node (lf 3440955) (lf 6272640665065582018582) (lf 3440955) (lf 3440955))) (node (node (lf 10478020867438598586380) (lf 102258474024984) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 35738356244535) (lf 8265006136212335362102) (lf 35738356244535) (lf 35738356244535)) (node (lf 1071986469458493610) (lf 1071944680499691552) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424613) (lf 7453223284083444187168) (lf 3424613) (lf 3424613))) (node (node (lf 55528088969221) (lf 1053958868151468056) (lf 55528088969221) (lf 55528088969221)) (node (lf 1695823) (lf 1053954475473846330) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 909820588183601160) (lf 2023603) (lf 2023603)) (node (lf 102258473893899) (lf 909818389160509478) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 9887652990688889487364) (lf 1026920777309929483) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 1026937269984591912) (lf 3288719399) (lf 3288719399)) (node (lf 990912328639266970) (lf 1080980472492589140) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424537) (lf 693635710636474388) (lf 3424537) (lf 3424537))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 11946721428) (lf 981896880496263212) (lf 11946721428) (lf 11946721428)) (node (lf 15906676963) (lf 1080992560946430038) (lf 15906676963) (lf 15906676963)) (node (lf 3195205) (lf 101165136658454) (lf 3195205) (lf 3195205))) (node (node (lf 10805829787) (lf 1008900880973791256) (lf 10805829787) (lf 10805829787)) (node (lf 1441187618913386528) (lf 8265096208204882935862) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 16175177901) (lf 693635708220506120) (lf 16175177901) (lf 16175177901)) (node (lf 3285391) (lf 101165807730720) (lf 3285391) (lf 3285391))) (node (node (lf 56628540137507) (lf 1080987063388209176) (lf 56628540137507) (lf 56628540137507)) (node (lf 62128917192721) (lf 1116994970223034426) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 5903624713299868942348) (lf 16712130743) (lf 16712130743)) (node (lf 128652189450264) (lf 101166881472560) (lf 128652189450264) (lf 128652189450264)))))))
set_option maxRecDepth 524288 in
private def p30980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43641175181851605d40358219054a377c6ce833d01a646028c4d179173a2d748c38b9f05522b1c2bc8274a30f16743195185a30a3ccc1858ec0a30b01ac0ba917f23073f2c7e18ee71ca20a0419e80d30496460609c822f222b4454345517f80d60a2c1858ef51b3a3bc471380bd067a06ec01a824b046245f635d874b0cc201fa8bdc74b0dd9448e145805302ea44e48bd90aa8d5742ac09c91230d5545ee353879d0dd145e624091778bba18c28bacfd522e70c2c78047198dde1c62342c7ad0d0945c60c080b0a1eb070c0f84461a1ea08c211fc075047d116e230845b2085450e06283e5012519ae33580928c8b191403f4669809e024c02786690f3a19cc8a1810ea2df16d4201516d80da43b28b5c7070c9d1906027806f0c8245428a2c393228945a6002805ea19343240495167850a42aa8b2c7090e2b1ebc38a516380ea0a4405843cb80ee0f2a8b0c0c90161457e06581aaa19f024c8678110879b01dc1e6515d80b20a4c058515982ea01ac8ac515b861642d28acc0d3061643b28abc09d059d455601a807ea2a743bc35b515187c2013c1c983aca29f013c1d6514ba296024a8a6c71b0805452e3349149a1de018a337c66f0125451e0278125022145162a183baa2870c0c1065141a1de1c7a31fc04f0c7d44fe3328092a27b42b4102512fa25e024a3c9c7b50f26176289dc04f042e00e402f5139867a0daa89bd0ef0d9944d609280bb043209fc85a42b786ea0ada899c4bf080944c60b48099015616641b785b306e60b3a85ac04f21aa1d2c3558203001e001485a50d5809e195c33b90d4a1934324103512f8cd61bae3bf86eaa17b005404990bd0c7544b63a586baa257015c0c481188e031e7438051298b8a4132388c6ef0e21449e2e282cea24b1bb4891c74b0d1919163228092a243199c049511fa2160dfa88ec0d3021d08ae19e822aa237121420984a108c9429602c90a4a23301b4115511786b20a941bf46dd8f6a1b7288ac77f0d71444e1978326a2231c8c3778662a21f032413482c6a21b01c4064826921c5442e3d186f4a213075c17f510785260832305c60b220b18943d087b50f651abe3c686ae8c1b17a420684870c191926324872ea14b0a4c8525103a0d6131239ec7b50e791bc686886b68db71b6c3df86f08f471e943d151018cda024a87fc0ed05f51ca63da8728a1c306ec87090aaa1fb0ddc326c64d0db543ee1c490f9818e431a853c099013e429a87bc22d21eb024c85e86b48d671eb435950f38376143c10450f18f3a1a9a877c79d0ca5439e029821921cd43b60288093219e0452875c7bf0db543a635a86cb0565439e01b805e8cbb1ebc32e50438bb218948218790a1cb13ec858c5d921621d6a871c0470105438611690d98d4a43363d786b4a193433435346a380a64362322c6650f5a196a320c7110126191433746398d461aac31c86410c9e1c3c864470b8cd2024a31fc0930cca19a431c863f0c9e1c2c864d0c900c5437e1c590dd81260eb433490db8f3a1c2a86cc1bb0409435e06990caa1ab017c001810e8d971ebc36550d3a19e024a865d0cb012543463ce8672a19f19cc866c79d0cd1432e3359065021d1b3e32086cea193001c1d650c780e2429a862c7ad0ce142a602f80932152193a861c77f0d1543060b9810ea17f1eb435146878f5e1a1a383c7ad0e0d42f63d78666828701cc0a150bb81320b1a85cc0d9022d42de33a877f0d5142d6087805f216719c43d6864ea1631efc3c8505f80ee417a857c6410d551dce3da8772a15b1aac04986410cd942ae0dd82028d930ac404986c921531eb433250a7808a020a852c1c304191e2e2dd86478c8e1e2a0a3c073028d1b662d0862e8c97192c36c50a3839a073c2f3460d885e1cbc30686498c921ea2850c48d032a1312378c6f106f1427e2f88608a13b04d40b05083a1061b6a84dc2e105f5426631183788c9b19343785097898a17b420587510e5610ba84ac1c5008e07c2849c6f10da71efc36950918e521ed43a7508f892a18a2846c1090625422e0fe83108f2b1e542ec50898d261cae3d2872aa10f17f431746818c921a02842c7430eae1b8a39dc7bf0e75420e3df879ea103119483fc5d90e7e1e943ca507d8e4e1cce3df8732a0f70b1415e80b0a0f300b401784f2a0ef074c14c823ca0eb17ec0848448a0e70a5c11e5071893616041e94419881a10641cf80150dfa1eb431b506f8aee12541e183d2a0db1824261906b8f461e943a85069870606b2833c09d015a06aa832c77f0ce9418e17182f8a0c318943af87a50f6d071e0e381c90bcd417e1fa83cca0bb15f42c28b32a0b706040d4505981be109a82bc18309751d163d68744a0ab036407e41b389320f720d7c097014a06ba0d6c1b3013206b2829c5850c514146167904f815606ba826c0cb07020b3a825c4010e0e1eb438d44cb830606ac2658628a09318941bb87b30f6a1bca823c1ef03d200ca822c6250e76410e3df87b0847f0a6411f5041839608ea81fc5e90c1613ec81ec7a10ebb1ed43ae503b84ae1894362878d0f7140e62c29037893218a281ac48508c940ce2f485f30c1940c607481408c1f17a4307502f8bd217d4306502d86b60d5c5e7502b86b60d7457b5029883e108401950278c2e0b541af83530681409624286150942104c231502383fa0872304c5e90c11) (ReplayFast.packedGroup 6 0x1bbe3df876688371bbc20d474b8dde1e0a391c6ef0e451c16377870485bf1d2c16f477f8e961e02350c74b0d411d263bf87488d371dfc34d463b8f5e18ea37fc7af0dfd1a7e3d7869e8c4b1ef431247b18f7618923cdc7b30c491e663d886248f2f1ee431247918f6e18922ecc79b0bb11c963cc85d88da31e5c2ec46438f22176220dc72508350b7e36882de802b190c00a463b8c76005231bc6370029430619e8175050e0daa85cc05322cd41de0698051218141ce02c9106a0bb185488d504180ea41da818c07520e539662c0905c878f01dc1e3408980e20222043c071010d083602c820c879301dc1e4421180b20842107c059041d084e02c8212848701d4121423b80ea08ea11ec075047919b603a9040848301d4120411f80ae047a042c0710109020e03880828233015c08c463d80e640c20a0c073028104fe039813e828b01cc0a240938c7a024c88e8f871e96052435a8eaa8237091c7db82f7201d024e31e8093023639647a0411b8502447408d8f331b5a38d479d8f21043201a412581bb045a19b434e411b80ae3bd408d50ab80a644ec02f803505ee3922751cdb9029635ea3cecd8b02a235ea366c18100ae42e2049c63d01263d0408b8f7702921ad4751411780ae060408b801b21c1024e31e80931e7644747b881490d6a3a7a362c4ef00651ad606c86a780ae046a34cc2f71f4119963c686c4812718f489280570d4e1ad46d68f21012644bc740465385ee3cb215bc099008a01c4853808505ee4362049c37502de086405e805300da0a0409390e70c9e194c3d6879d0cca1a64366809303460adc1fe8f4e8d6b015c85586b5225f036408d50ab850201b40dd833d04621adc3ce865300a605246dc80bd043200dc03146b5850201b40dd833d04621ad43d786e702ea42ac74746a78502015c7998f6b02ea0cf41ba81491d3a036408b80990d4e1ebc35a8672a24b18f488ec181023b015c08e511583e2438e2c08628a1c3031c0388085010640e40d54e599cb24384871814b1eed438e02b8181022d438606c81511d4543662c282729f07396c0a58f829deb0364365c6cb0296052470846cb9c820544747469d850203041ba82b08cdb1b2c35a466782ea014c185911c8c7b18f43368fdf200a3d2c7f98def1e16403c05e81bb00d6086413f80530cce3e1c09281491d561a7411686b70f3a194c032469d848e1aea333c173037601ac13f8053018e1a740918eab218e378c122901b045a1ad43d786672286406234ec0bd037601ac13f869d045a1adc3ce865321ce44ec75586bb85ee3eda34ec0c70ceb01c4122824721c63eda336c63d0cda3f2c7e18dd91e663b9c140833d02ea129c8ba86751ed60dd40a48e9d0d3a1aae35a87af0d4f1b9c1b6469d80da0a0411881b90d170bdc7cc467580da0a0406386730cea378c7f546758d6a1ebc33386aa8ce701b40388231045e06e412290e31f3119c603880c70105129e0698175017a013c19e806d05021a2c09c84a71fd619c40928f6b018e378a338c175017a013c19e806d0502447433886750ce61eb43bf879d0c9e1a7435c86e9045e0a9489c469d809e01b486a874b0d7645a411844a7894e045433b917b06e1129e253912f06e11a2e027806d0d121a2c3ce877f0ce61ae488e822f024a048c1228f6b21f23a72336c63d00a60a2c336830b1d823bd4778806b02ea0cf40dd82310d6a1ebc33386e70d3a3c4c3538ecd21570dd41b646a782ea031c0c186a706e606a2353c28b06d91a768a18f108cdb0a2c029866d1b5a3d0479d8ec1017a086403681bb02f244d485590b51e421a9c091879d1d021adc87c8245045919b6145806b02ea43840ba828b00e23fbc7788ddf226a086405e8f71216a031c0918e9f008a43e404285851bc61a743369007835a3fee26786289bc7060c26681aa8d3b45e43188b9d0bb6158231ed0d90c7a1a747e58fc31bb23ccc728828100da0cf40ba824b045e1ad43d786670dce052c7b586ab1fd6378c1b9918a9bc70a041b646ab809e0a048a18fe88d3b0c2c8bf8ec08c7b43647fd90d90d5601ac0ba863d1f963f0c7288281067a092c376822e8c7b05d4035805305161a746f18fef1dea396419e81bb01a602d401a82310d6e1ad43ce87af0c7a1a9c33380150412024c1d390068d3b0a2c0ba806b0d3a438619e81bb04621bb635a87af0dce0dc234ec28b02ea01ac22a8ef11bbe394c89a8219017a3dc43768175051602f410c90b502463a7c7f8803500a601ac7fc8ff72286199417b87ad1f421a747fac1b704aa0782336c28b02ea01ac22a83730cda3fe4376c183099a3fd425d466d81a60a2c029817500d60dbc37486ed0f3a1d2c339866d022a129c04950d99fbe40147a58ff31bde397c13f806b037602f401a824b22fa08b2355d1850d563fee7998dad1e8238d479d805305160864034824b21c11aae8c2806b02ea460c0ba806b05161aac7f78ef5067a06ec0698139222a08c2355c28b00a605d4355837321b2086405e91231ca600d41b791490dd13fd602983df07f243247fa850f1ff543660ba806b1bbe367419e913901a6449409c46ab82ea462435591810432448c86c9135231946066ef833d069a2d0a355c3752302436406986ab231b3dc48c5c4cd03591aae145805302ea01ac19e86aaa1b30a2c029806b1de2389c19e90ab0496)) (q (ReplayFast.packedGroup 6 0x3ec435b90ef22750e9614281bb074a3c2c19e82310d6e43bc89d805f1db600d48b450b5a21a3eda1d2c285228642d4185900f01a60e947db910d22df397c0a882f71d550e9614290b5061606ec0368053007244ec32790c50eae18dc08883a5202d45a68868e26a2cf431c8acc24504d2129c7db4ea39d4644828aac57322a716742af4ea3858e4334122822c8f3b024c3ce80c901963a8c6d6479d8f3a36b28a2c1551d0135ee1c08f448f3b08bc0498d7b0f3a052c6dc50d986060dc282dc2950b8a0b2a3cec079050a06ec6f7879d067a08c435b86b921a21bac333914720b636726bdc22f050a06ec036805321b245148a78def1af60cf403882310d6e433486891210cce0f7c6ce8057016206246fc83e51bed451686c822f050a06ec03680531bde35ec19e817500e208c435b90cd21a2448433383df1b3a015c8b8514382ea05cc78550d981260a548a18def1af60cf486c826d069a45128a7c17502d63e1a86cc0831b72011486c51438126450c8a4c0ab0351450e1c08dea9fdb09ac314422f9e663f7c7e1833d050e37648a18e51016a024c0a581511ed63a740658fed22920b1c1228661045d45267998e510126052c7b583811fa93fb60658fdf009e02ac7f6914703513fb67ef8175050e01ac3758fed0cd5451e1b9838121820c0c36691749fdb0a547f683e71fd145162af89b2a28737640498fc31e663fa405f8fdf221a3e640dc8287067a08c435b90ef221a3e6489fc03900c144f624d8628a27315f43145135858e0b3c2bf8276a26703f406e82f8a2630e2c1d5512f8af209da892c4e30ac1447606c8118a237054474f426f84de18a2883d0eb0f3143a63ab866f0c9e1c4487450f3838e07c2874c063000e0eaa873c443022943863ab914c8b2f1dfc2cb50d98292362a86ace5b1d4b05447524661a25a19843c150c982e644841f284cd1d5d372e6e586b6a0a30e2c1d650358df21892802c27d21d208b27fac56d0eed3fbe38d84009e8315dc31447398e721c92253c1b9007208b48a9805e8657189437c8378823705dc3ab409381260c0c253811b06551bb60a58f868237129c376811b0432377a08dc093094e1bb479d811b1ca6377c7f88fef1e8200d4352869f1fe93fbe13f8303040606dc7a0cfa102a20bdc74f46ed894e06ec13f811b01260c0c3768e35049608b46d686b70432372e87890b88ddb06ec13f86ed0d6e1ae487886eb040608646f7827f067a05d41b846ed846208b419e824b1cbd046e253809302360c0c195d0051e8205d47f782b7867a0a1c0dd86728237129c049811b1e763fcc6ef8175056e3dc40a48e9f06063fcc10c827f1fe20cac10186a9836e1a62195c3750d521bac1b742b784fe086405e82b703023fcc0ba806b00a60cac74f80371fe2031c05e86ed22951efe87780628ddb0604376832f03611bb62668ff907ca3fda33ac203215e195c031432b808a438215bcff302ea0c0c1918ef1216a048c74f8045056e438208dc4a704fe024c18181bb065619d46f78f4b1f0e08640a490b91d561a94866811b045919d60dd827f060619d410c8db91b5a0dd419e90c10dcf08c486686e68ceb06ec13f830321721a9435490cd0dd608c419e8f2106ea05bc1b7432b837609fc18180c7065637bc10c90b90d4a433433a822c86570c0c19581810dda085410c8dcb008e4382376c0c7037609fc85c86a5219a08c4116833d048a091c796804701050cae0dd827f065608646d6833d02ea19ce3768230865706ec13f90b90d4a42bc8668231045a0cf41228dad1d8243e405e817921aa048c74043238646177c19544a781260c0c7998fdf1f863f2c19e828702ea129c728824b0dda08ba253cf331fbe05d47e18287067a3f2c04983031bb2129c7b5837506d605243738e9d219a08c40dc8f9905ee3f52253cf33094e3b9c0c08175067a031c14381a90ce60dcc35c86eb06d519a602c86688f7b0fcc898464580d219123ddc0532279106602990c8882f105c20c47b9818a45ba320c3e90c8118e602a8638845701b411547b7817e10023dac3e522651ece03791448f5f0a2c8ac47ad80aa43ca3d2c0cb20a11e6e0b691468f2b05b489a478d87c6453a3c1c06922a9018e027806280bf013c02f4061809e0182032c04f00c9152e309854a8a9b184c2a645498c2615222a3c6130a8d11ae30a846a88cf185423344638c2a118a101c053040501fe034807e845b01b4116413980d604e21d6c05507590ee603783b8875701541d543b180aa0ec21d7c055075d08260298208840b014c102420780a6081a08ac05102290446028811082270144089410f80a2043a1dbc06f076d10c62f68430886717b4219442f8bda10ba118c06d04610eee03783ba8683185c1a044698c2a11a2232c61508c91e0630a9034868b185c1a243438c2e0d0a216c5ed085908be036822e89fb17ac27e44f98bd613e227dc5eb09f51df63d287948ed71e943b547378f4a1cda356c7a50d5919fe3d2867e8ebf1e943af47778f6a1e6a360c7b50d811a463da86908eaf1eb489f46378f5a18da389c7ad0ef91bee3d687128df31bec37c46e58df61b92363c6fb0d8d1ac637d86b08d2b1bec34a46838df61a0a3aac7570ea91d0e3ab87428e731d5c39c472f8eae1cba3b8c78d0eed1db63c6876c8ec31e343b046438f7e190a3b3c7bf0ee1) (ReplayFast.packedGroup 6 0x42e410b8652856f024c046868b074e045c15b436d89e21b1215bc4ad050a06ec029806d229e142c055809906da03640c482b720323e1c80d83e5097e44043ab912d0e3608b412286ab859616cc20242b78de20ada286c50d07ca0fbc80e450da0420f8c80f436d895a142c8a782850376014c286833d08c208c435c86eb0d560494373836d013202ac893436d86e60db2285d11d0a1a453c28581930d5706ec142833d04621ae43758df91d9914367c381251e15142e14281bb0d4512b602981bb095a453c28584610d56062428681271f120f947c546ab87be12b402b86ab024e05447c48e4107ce01c40648f8d052a02c2355c3df095a015c756850d07ce3ac48958295004e458477a46a3867a1aac118450d8d463ab2285ceab024e3e1a256c4ad1d9a049c73744ad8246049474741178d16024c08b8f4f1e9635ec6e580cb0156060c7a883e5095a060476044ad850a06ec029806d02f23a8a225c17d0b36143c285850d095612b420987390895045e049808d0d160e9c35b81168ddb13cc2f346b78d6e032c14281bb00a601b46e580ab02d206040c18df720321bb480d4df7850a06ec029833d08c208c435c86eb1bee37e618583708dcf3c441f38f148d6f0a140dd83810dce403a1d2c381019643e4022826d04d2021489e9132822f0e9486a83a5201e032c08b910d0d6d372e06581a8822f06ec142833d04621ae4375817506e60dac181811722e51a8e1f28eae874b032c14281bb00a61a8c6e5838101960cf411890cd1bf204cc1d24df980da048c75690c903591a8e1c080cb0d46443c35b8dcb9d56048c0998f0a8d6f0a140dd8053067a05d423082310d6e43c46e581a90302060c6fbcf1107ca3c4a6e5c12306163a5c10b90b88d47032c8a443a78d1602343518dad1b720e9c6d68df71bde05ac0dd805308c20f946fc8dcb1b3a38d606c912a9b9706ec142833d04621ae4375830b03264302373c33d0dce451a351c0930d1637ac6d683811bee032c0dd80530d4606a2376c3e51d451a8e0b481831bde372c6fc468b811a024c7998dd9009e1a2c7b580bb024e049474e8ee701b244ac7ef8feb0d460f947f446a39ed605ac23081b91f324434351468b9bb21a2c05f8fe88d173f547f48dd901260234799804f0dda3a741c080cb1fbe1a2c0ba81b908c20f940d481831fd5372e1f284608ddb032c0918fd502663b9a230c06d050e0cf423040d189320f4a046c0d1011a377c333c0bf1fed023606886ed017e02347a7422fa2ea403a046c0d10dda02fc05d8f8901a21bb405f808d016608bc33380929b1706ec19e811704620c0c6e546678376406419e82310d6e43443338f110266404a376cdad0dda03446dc80c31bed1bc618186a68ddb024c11780d1011a02cc6f58133037637bc6ce833d0cce1bc411843a79b1605246dc40d181a23fc4068822f074e024c37682171f420bdc7d0910d1ca6446c79d46ed9e763fcc0ba828b22b63bc43768e531c4f052c7b8879d819604ca376cff305163cec0ba915b1de2032488681331f423dc40db8039227605243288e9f0d3e0114041824503c11aee17082f8874f03446ef436987ca1d5a068c79d045e0a140dd809301a23d2c1d386bb02de05e47908ec101961bb432786b3046208b41b08369048a3d141c082c7131a0a5418e862e8ddb38d4366c03500c11aee3ce80d1012608bc1d38f4b0d9a1aec7a282171e5a0bdc79091451c691b367a28e35006a0a140dd806d00a6032c1c080610c9e1acc3ab822d048a0b442e28f4f07ce3d4a35dce35006a0a140dd912300be08c4116864f049e42fc79690b906be3d1435d8f2102aa1bb235dc38112c10e9e7a586cd0d76389c327913b074d389e14281bb217e1acc85c836904611bb617b8e808d9b0a140368053221a3cb489d864f0eae3d3c1f18f4c8d77085c1d3d10d1e5903fe181811c81a31e74117809301a2032406590ab050a06ec19e82312246085c35140d1812603440b4817502ee453c807901b070213340d840d18f3a08bc0688217012603fc1d38fb722de403a1d3c093045e1e74068821701fe0e9c351c6cb0d460bdc7c146a39c92052c7af43a7845e0a140dd833d04621adc86886670d721bac049879d01a2085c07f83a70d46436436646a3842e3b6c17b8f00874f0e9486a8133830204ca1d2ce2702a239ba07fd0b5050a06ec19e82310d6e434433380ff074a44347af81491d2e03640228083010a03f4136913c874b06048868fb102670e040d440ffa21a3b6a068c79d045e0a140dd809301a205d40998e5f006a03fa099c175229e0a140dd915921f23aac01b80ff80be193c359813304610346049822f0f3a0e9414281bb01a2448c118833d1cbe00d402f864f217e42e418181511d561b3437640d1812608bc3ce83a52286403c8a1828522b203447c38e5b01fe0a740a48eab12c20e9c35d44a78aee15821d3c2850376129c89d824d0c9e42fc35990b90d4608c42fc833f0626424c1bb40d1850a06ec036805321f23aac068803700be193c85f87570c6e1a8c1d390169cb73a948b38e5b21571bb472f4e5b850a06ec19e82310d961adc877805f006a42ac72d5167850a450c7c3814922ce3aaa8a1c28503760cf411891238d6e43bc0324ea586e60e048a1900f22460c0c72d86cd1d49450e1c0910d201e0a140dd833d0462))) (q (q (ReplayFast.packedGroup 6 0x18247f9c64b0f553fae2178fe98e5e1ea48174fdf80ee01d42b58571111a045c4404fc38c9210ba7dbc027013e047a7d0c6470f2d20be41787909f1b17a430487a11cff1d743bb85d309f538ce73f81551c653e2e0a4814b1c153e2614b81cb041d3e1e859810e9f07032c1a081c3052607c429382ca86830a4c7a841d38ad6089c3cc90eb068107460e881d30bcd3dc63a784c49ea701b413e91009ea3070c1074f4f80a606dc31b4f4d81960e041634f4b851605f438541e1842e06dc0f04f4581963cee0c180b09e670a4412f8f2d838a08ea752c02f1d4a40a407e4f218ada398278ac4d7207d3c4e27e8f11a07a1822785c5e9205e0d648824f0186b20aa48244ef58b763bc632387a689e313c41d54ecd8ac615dc1e3474b818e384a35ec74b0d793b063aa87b09d6315dc2ae4eaf819e034c6fe4ead8c761942755c051219d3a962758ea38c0a179a74fc5050b02160c0444e9d84fa06e4123822c9d2f0614070811e85a305b4869811285930b4404d82c89d1f0ba41a44e818c46425a730c4d509f5397e205842e9cb7188430e861b1ca713548724e49892e18a2720c0db027d37e684481649b970cd41c44d8b8ae618a26a9c75f0ee925462f18504929b1cbc3d84947890a13123bdc5690ef524f620e843a925707b417f491d85c60bfa1a7c237069d2436271855a91cb41ac30448558e5e1ea4304482f8e5610ba3fcc7a10c11199627384e50065152e2468d5288d7107423c425b892218a20b1c1630c5211ac310825b0e821dc439f87a30a9624f43bd89471bf2362a2a5c46b0c42152c12d87410ee21cfc3d1806f00da15d44a3854d0ba2372c317446b82c611ac4a6825b0e821dc43fc89470ace1dec49e86290b06199442a416382c624ac24c88e48a9711ac4a6825b0e821dc42c4854b128e1fe6472816312561d2624c8f408ccb096c3a0866500d201b412c82a7105d152e037806d0ace152a235c1631256096c3a0877108d640dc47246c5890e1b12378c5a501611a3e885837888d71594378425b82c624ac235825b0d1e1d247a088e488d701ac037849f09622474486841308d51d264a388e50c3e18c42f785fd0e922542347c1631256096c347891d0ff22392713c5750c5137e62f78dcb8bfa18244a847f982c624ac2588dcb08f223e431885ef0bfa1fe44a84dcb82c624ac6dcc4b122ed23e62b286288ff30f0c4a387499af61dec871893c8d1f01ac03784690826243212dc06b00de120c2488497123a1b1447c41639b72096c30f874900d601bc318849f02c6372c347477985820e1a0b1c61f0c4201ac0348163032a1fe2371d0eb0d1d119e11b855c84b7096c23385cb890618a2233c25b0c521d24035806f0b961de43a186e3123a119c6fbc49f0c61172e2e589470e9201bc036854b1bdf16243174db984b618a2454c6250b9e18222e5c25b0c521d242e588a90c62127c6f78db900d601bc30a84670e861ec42f688e5093623e26f7c35d10aa37ae11b8ddf85c60d222e5c3570b95173616085c88b97185c3a4806b00de01b42e583450b9a18c43cc849f1b971cec2338db9923a1b8e24a88e48b9701ac03786e30dca1d0c31285ed0b9623e423484931239096e12d894d0afa23926d6c2991b3b071411e425b8aca096c47285770b02251c3bd893c9b1715e442a835511520b8c317855106911dee037806d0dcd096e2d9825b0e921dc447285650b0a15dc2c08855128e24f430985eb0f2e0d5445482e30c6218bc1a4829907f216c212dc56500de01a4036862311ca16142bb858110aa251c49e84d70a9a1dec363825b03ba20ba3a4c06f00da17bc2fe89510e92159447285770b02251c49e84d70a9a35ee3048d558f461dd26a9c06b00d20d6c0cc81628e9324342fe89510bde01ac3a4891d0f3b417439c873e8e9324343148483092623e420586090f421ca421780f50ff11ce63d186088de301bc036857b0ae624f44a386e789ae1532362c40d08d11ae6029870f21b642bc385800b04091ade03880c701611aae24a847e8d53144c3b686d086e30cf41b846a3a2a21e0c34cc65d0e111a2e1d6916b00c519d6862865a8ce70a041ba836a8ccf13a42ad465385020dd4880917b06d5142e01d83ad09e345ac03044ad88ea18f2225c0e705c604fa1d3c0db02d705fc09f4133817200fc03f41178aea4492049c13f028603a423c408d8126023408b8fc31bbe04cc7b88127024a3a7c0b58ef0856f193c031416b9fe60a2c79d816b00d6014c7fb80d922563fe405d83e5097e066e3378723080104ce7f88ddf0336199c09982170d3104ce0cd8ddf1e7604cc72982b71c4e3bc215bcddf033604cc72980350d523fcc14582b68267032c87c826902663fcc7d08ef1051606dc01c82b7861619d20cdcddf1d3e048c3ce8ef0822f0234049868b022e066c02e80bb017e02d47c48e6120260e0415b8f1102463ab487c826d200d0ade7a782851b1640620cdcdad056e045c345808d01160a140dd8db903361a8c6f742b79bd636b40498117016604cc08b868b0116367414281bb1bde0cf41858672822f1a2c0468093074e045c15b8f211e9e3d140938e81024a3b047a5816f01b244ac7a88d551aa60a140dd805300da0f9425f91010eae19ac857912d0efe1c6c3a48231045a0cec122844b1ea60a5425680990d5512b606c811f0606) (ReplayFast.packedGroup 6 0xcf46d248e99ba216144744da780e201d413a82710aca16142bc858303ae369c2fa88689b4f18243d0875d11ce3e2c47146cb866a20f443085f50ff20cfc4218da71f6e0cd441e88610bea02840388075005201cc3ae820d101e18243d386af0c8e1b2c0eb8db304ea0a741c0821d1c66369418589170292054470d4dd180e201d4160901c9b6715942bc858311623e2c45346cb80ee01c403a827104ee0a741c082c10aca15e471d8da5116622c436585430b75369e19f884300e201d417b88a184ee161444b433f866a20f419f88611b66203c2fa85e900ee01d41ae8da71142123481787a10eee184c4588117114e07747c64db380ee01d42b585711162045c4534da78bea369c44e8dab892239ea6d3cda70c52126444b4da7891218541ae891f8aca3d5a1f6c3ed104716643bf9100902f3a0c0a58e00867f3edc19f891f1b56208c71d8f1f0936205a411c3811b4e04d470c88229b57027c04a8dab05ee38ec1c081ab1b4e124424c90b49b5736ac0508029041a091403a8f8f1b6638bc7ce4db380e601d479280a11e9a390a6d5c0a100520834122807100ea36ac6d98dd11c96086c7df8f4d02963d8a6d9c0a100e201d410b90ab1aee3d340a58db29b5701d40398daa9c5f08646e04e19813e025424984911e3e06ac71d491f867e189c7db80a100520834122809500ee01d4113891f1e9a386482d855e9c3322344aa8da51e3e126c4734da580e201cc70c8e32923f0cfc48f838692ab403c24a88e6923f089c3138245013e0254038891f067a395c72382f712aa403c24881aa923f189c122809f012a38bc6d282f712aa06ac24c88e6867f3edc122833f070239d46d382271c5e247c6d24da7814200a4106807500e63ae47978f351e72369c18590969ceb0e040508029041a01d473a901f1e4e42cc8558dd104363efa859c07700e620343e88135104611fc23e8d911042102424f8f23103542ae10b82151bb93c9e0508029041a01d47c78f9d1e4e370484bc2191019407e3148019005209147cfc50303e139d61c0824500e2089c19e8e57123e391a72bc24f048e395a48fc077003201d401481f1222a045c473433f9f6e0cd441e891f1cea0cfc84b8e75067e0d5430b82451f3e407c42d8e3b026a3c7c6c8891910ee1234846501f9cea0cfc314857d203e390c0ee88169f3f091405080951f3d0cfe12280a1012a0cfc7cfcd8b1f3d0cfe1228227067a0cfc85590b2a16b04d446f50b380ee01cc807847f1b22179478f82fea15701dc00c8075005207c408b87ff111a0c4c488c109122139d61228077003201d401480732156089c8598e2f1b4a07c417b81170ffe24c40ca8eb31cea048c6d150b3848a028404a82cb0c5215f42b988e6a1570284014820d048a0254038807500e638b475c8f2f212e3c9412a8f35059618a479c857d061621a284bc2f71c7538be0388073049e091c7174e479c8e092c7d25013844e3542743c07700e20f6248fc335107a0d5430b86290aca404c48f8e3b0912089c743888d211b17d47abc5e90c153a1e09a82450142025403b801900ea00a408b85730aee07c41658da5102e0774471491f8c52404c7438e7b123e089c71d4e878c5215dc46f8e7b80ee01cc258847c9c7701d473d8e3b029605447434e3b9cf601c403a8e05029238ea721c07100ea390c0a58f56a0273c7c6c882f72026407c846881711be04d40ee8da4a11b091404a80a120fb171c165501f848a025480980a1070e0b2c2bd88e2a027091405080950afa3e7e165838692ab01dc00c807500522552795c07700ea15ac2b890129e4f3e7c769830b1f1d364603b80730926364248bce631bf6052c73248b58bf6423244ac7f31e46242241ecfb7116a20f409a8923112a12544764895916a3edc41e81351246225403b807308fa11fc48b849f0812107448088051e47123c2fd810901ea112483e842e9e3f009c00c80fc9d7f10342174eb58c2e25326d2c07100ea01cc7148f2504963c9a6c8c41d08fd20f603b801900ea00a40398da5048a364441e81f1022e255c1138f38907b36446d280a10052083441e80731e5601dc03a807303ba251408b8957044e36ae6d382171e5d36466d28895014201dc03a802900e63afc106883d1d6a07744a2811712ae36441138f2e9b4b0d5c44a82d510ba36946d54eb59e460c2c75a4da590ba2254050807100ea00a403988051d7e09c41c0820d107a364478c8da5024a3ada6c8c30b1b22085c75a4ebf814200a4106889500e201cc17b8ebf0702386680f830b1cc63acc0aa8e189d7f20f44028073122e042475b8d9104323aea6d5c07100ea01cc1a186df0ebe20146d5827504e215942c1857903ae25147c589569b570e0475f8f1f024a36aa810c5170bcd407e03880731e3239e40aa8e2a9aa3185c03a8073068a3544883501d8afe09d2370c56b044e0d142a487710dc11e2e3c58796a0371e5c3b084f89cf701c403a80731c5a3c6c0aa8e7aa0331dc42a4501783da09da0e9c61706aa074a809c8e7022e238a807c135123d401e03b807522a5255608b856103e2178c17f485b90b625542b7885890b7159c2b5885a9f17135c27d4e8d8c2e074a71fc7a30c1d38ce03880731c7e38ca189c5f5062538fe7c58e8d02a238fa7fcc6dd0da938ce7198f1e9fef01c40398f1d1c62055473e43138626)) (q (ReplayFast.packedGroup 6 0x44621ecc7e110c2042444d407b803201c403a88a0803301ec00c88b3067e21844218fb701420254014880f054e0834165808d9de63f141858ffc80cf17a4246860a80330cfc03d884310c23edc0508071003200a4106880f011a07e40fe88ab0a4e229c0f881dd1b8a391405a8ed700e63ca403b8fb1115616cc3e4806702e616841f68fb4811b210c03b807100ea3f04726824b1f8a171c1eb889680f7023403d833f0bfa0e14128c4cd0c6101f624780f51cbd01ee046807d00f623b424c82511cf6248a128c85d11f625642b7835505aa04d424487492026255a046c07b011a01f416a825111da24e424d83d91e82255a1eccd911246121442e856b044e36444918355026a3542128c07b011a21741aa893900fa0b5430b89010bda122c128840907b225642b787970ee214fc4ab82270db2254c300862f0b12152426b89450b0201dc03883d68db317e426d90428a7f01dc03a85770ac2134c27490430bf2254a1ecc07b011a240412889390916217403e807700e215f41ec8495124604d449f853e8d97180436c440980ee01cc204840d0d56248a29fc94912ad094603d88ed011b0234128833f0a7e028c04f8073120a12ec41e453f91ba125429f408d84a201dc039849f011a11f424a88dc811b094419f884f120a1f1403b807300ea023422f809f012a01cc48486cb0fd9213e04f809500ea01cc482884f12121fb40d58227026a065478d485b89aa17ac82148418b6218b2128c5fd04a120f609a8f4884a30944051809f0fab12ec31847c581420ed6014820c84a301f419f807700e636441da847d08fe127c20485e50a7e212429f88d90a7e3cac1aa8617112a122c128453f80ee01c41ea43b5892a0ed4470448185960e221dac49500fa212419f85fb05aa0ed2128c5ed129a09421dac4951e560d5424186271b22185c03b807511b217b420587b120861cbc2698e5f0ac2185c1aa84830bda125479587b10eaa239c113883d1aa1094687f8e5e80fb185c19f807700e621041aa8fdf00fa21ec12888771b2221b42f6848b0f621cbc43983b51cbe127c07684810bca0bea1dac6171fbe0d5424585ed0f621cbc20582db031610bc07681491fed0b6e76084c484a304d443d848508aa21047ef83550c2e028c04f8073097621cc82e84a10e86355c3d8407d867e01f4128849910d1094609a885b108101ee19f8fb70a7e1f54128887b11e601ec03ecdab10ed01ee436848f1fbe0d542f48617026a10343cc873b0ece1b14232886907d604d4436848f1fbe1f141aa807100ce01d403988fb093222446d2888d044e0ed47168eb91aa201ec03e817b0bae0b7416d85490c76163c89048fb8932369a479cd91092e21dc09a885b80ea01cc79b8227111a3d0443442519f6e0cfc29f87d510b6364447982511c922462128c5e9014201c403a802900e6122409a82d506aa185c79b8e311d7a094431286e506860c2c1068f3091e714fc7db833f05aa0d542f4861700e20064039856511e6122409a86251aa238c475e86e50496093c1a18f3d1e520c2c1c28f831e6123ce3ea885b1b22113448c485b8a7e1f54493885b11f623d4498848911e524c6113856b05aa0d544988d5091f70d542b58db290b7249c42d88fb1b4a2362498c13511e739ec479485b8a7e249c1aa8617091e24c447385f50bd2369c42d860a926314fc493848f0bea0d542f486171b4a24c42b2860a926301dc03a80730ac2178423f89309b4b01dc038857707b525562c48632929315cc80349278a7e1f5449384910932252416a82270ad6120c1aa90b51aa1252629f87d5124e126424884830c4e24c616a83550c2e239c2fa85e900ee01d42b084d31e562364821840d11bd249e241862705aa17d41aa85e90c2e01dc03a88f511c2125448c840d026a24fc49881170ac2249c2698571208524fe16a83550ad6404a474c72f0e492166303845290a315ec31447d5891a14fc1aa85e90c2e0cfc3ea88510bea18243d087770aca15bc2b585711282401c49f4851891a17a47ef884d8eee20d63d0860e8fab12343ea807700ea045c1aa85e90c2e20d47ef888d0f321ddc11387670f4218242e885ef1bde152241ac0a10052083403b8075022e0d542f4861700e640bc3d087770aca15ac42d85270c5225244aa81fd1e611f5624683550bd2185c3ea87770f4240bc40647d580ee01d408b856b106914fe19f88410faa14fa41ec07700e603b40a482fb098a179424f84808a7f2134247835705aa17d430b853e8a833a2c73e814b1c1114fe2f4807700ea18243d087770aca212441e879309a6158442c853f0a823fc241ec07700e6102420686ab10a11f56420833f1f6e364442880730faa04d475e8109109d1b2e0d581951e390cfe7db8335107a0cfc36588e9108236941ab85f50c2e23e4717884d1b2221442448f569c5f0d5c6d9c48f0bea185c7ab4da78afa3a1a6d2c5f51b4a213424d88489b4b120c42a87d501ea397c42748e980e201d46d3829d11d236946d98617110215b41ab8e2f091e12244368d9110ed38be2f48f570eee17bc3c38def0b7536966d380a1005208341c085f50c2e17a471785650b0a0d5c6d28f1f1b22182c719c48911bd38be038807504ee0bdc6d24e1980e201d46d9c583202d23a60508029041a374444883811b4a01c403a82f711d209da6d2ce3b1c66) (ReplayFast.packedGroup 6 0x39ee1fb82990aae16c243bc68b10ed206e0dd881a9ceb39d473d856d194539ee6578e758ace15a46524cdd962a15bc66e4e71838a07c2735c41d08f539760c38e409cb7122484e4e5789da00ca728c38d076d367e0e590309227244c10c8d9e9c9715dc27783c10ab50c7e03b805706420c7c85185e7072e00ca723c5db0bc2428c722c293041d213e287884e9c8713243144e3b893610ea717c581206d38b6243840d0859081635282049c4b3b042634df388ee05026ebd119225a3d4a6e8c06900de39426dec5c70c5136ce0bd8443022136ae05280970351369e154835906fd369604b80170105368e83e86289b3f085c7d44d8f80da06ec31d4d8d8bc210ea6c4c7a70c1106760ce870a9b03095403f4d7f8f4e183a6b9c227204d1f2e1f7804d02f6110c3e580bd043209fc3ab8eab0c9e000c02f4d718a1e37ca6abc0a7012e0b3a6a8c4871d7d06fe2bf8628837b06fc0de864292a718244a7c6430f3d1c3638690db20ca1c2c0048110929b1dfc2cc494b89ae15a427d49458042005c07e493b9dfa04947bf49278786156a488c0a9004a1982484c393076d2416249862891ef22cc6c08d6f029635fa459c8b31ae605446d148b382aa05246b846618afa15cc1e44447888e24c433087f690033ab403047f78c22029c04b80590a7214c43f187cf10020b3c47182ad1f891a2e00980050d15198619a84470152029c05280590a7214c440087f70fca22cc7ec84bb20de1ff42d886609167111c49888e2888f24c4223482d80ae241239ac1951d8d111e227893b088e1cd23e3c39d0c751cd645985370c2214e4298890911ee249c48783ff07fa1cd4488882d0f8e220c0fd81f700ae01346cc8de7020e040c1ce839b217920b602b81091b311cd602b88a71b31111e459893b0a6e013405f85390a62242447b840b124e243c24589450076111c3e18809105220b40319075073607fc32787350c6e1ca40778e5e888f249c20589110432085c2b68949110617dc790875b0eba1ccc3c384470a1e16ea4a4c40b1e45249e493883691ef23dc40c49458816122c216872d0e4e1d8439990751106202443e82171e4125060828101217924ee30880591276374a49fc56d05b524ee02c861100ae3b8c052809700b204940d58f669273160c31449318bfe0cc41944927911e07f44a5450b8716142a491c0591bae244e7cb821b1f91244643e81fd127523de47b81fd10d5243e43c892903fa2092471c7cf11c61f5a485c49b1e812426485886f03fa2072482c9051212362402b81211b31242602b8db7120b241409281271cd5241674581231d8d045610490b7022924066cf81211b1923f621c862891e7015c6d08dbd0242363a473c125024e39c2459c6111165238e0fe87f691bb097c16348b38152029c052809700b2015c29c90151e063f5c6f688810976229c10c821720063ecc165826904d63974314846f03563d1c0a58f849157015c77f8de9024a3e02453c7cf103a042440448a180b2374c7e2821b1f25226e10c82171f4522562c181ed12a20be2194c05900ae0b84194489180ae3c0c6f681251f0922166f482171f5d220602c8057064521ee32a870d0756001c030467382de19ca43bc639040921ce849837883ab17842f281d490db090c434c2e9069521860c28118909f0a3410247bf88021efc38f484387c20edc1cf883d8e021c5a41cc297039609848188573059520c6301862e9057428c106482788be04e2410c3970bcd206e1428208901f05e408a47fb8d1e183a3f6c3f70aa60e5c1e447e7896218c23ecc7970ee2151a014c059041e00a405847c98912185416a813521011f1626b84db194116862d087258c0218b2351c4d709f11026301863087b70f0c1ed43d985ce03e417f422f8b16136c2a3407b80f600643e287c9045e0f6403880750aca15b413b81ed10550f6619f87c5045e203441885f900f60b5400c83d91062185c2f584d508a2113c41088271036122c13ac40b20861c9472d872f03ae397c0768300845f006403d87c50f92374405180a1045e221413a88810ada1f6435184090b611f6603880751e42075c13b858510d11a8e3e2822f0ec61d542fe862d093e1f6422890a110f509d670c8018845f01dc7db833f04ea1fec0508029041a08bc00c824500e2243c0848e251b323bfc02e86a31e0509d600c8e19067e006403d87c50f920284014820d1f6e374405180a10fda16c40fe807700ea09d42c287e7045e3f047718fdb0a86244213ac1fd00ee01c403a827504ee0f5c14e81d711c63c843f0c7e10ec91fb60fe85f900ee01c403a85790ac209d413b855f09a60a740eb85890a261dbc3f0c6b104391f2630b8dd100ee01d44488839129e0b540fe85f91c3225042f587c909aa15e42af8589089e1aa4489840b11f91f266e880a3014216c484347c58032374470c853a8cc3162c7ed4409881201dc0388075022e15e4440827504ee0a740eb85bb1e4214fe3af8788881301dc03a85890b1622342bc855e87b33864415407b901e01ec0eb80191ba222cc430807700ea3864453856d07b222c42bc855f0ac2162426984e909f622ac3ad85f903fa1bbc28943d9803237444598e19114e15b4407807b03ae1f844308245067e3edc038807509ae13ec3b286b1112e161413a829d043a088c0fc81f500ba0f647778e250cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x1722902c22704ad480e20f843aa40315ec28251ff812a028416351f9815e47e28fec291052a15728fdc291047542ee05590baa3f3027416351f7838a09028fac2e305f547ae53e81fd1995473e16082788a1b0fac286518186b246020e9c48b03a5441e8e79107198d0bae30282eb0bcd37163b38548913747ac6e2889b1f2547be07285e685db0b94173803285d70bac1764ffd8bd23ff28f5d1ef23d50bb61768032a3e70a6c10751f186020bfc1708336a3df086c10a8dd2a3db0d7c1a9868ea3d73f1444d8de0a3d3102c5fa40dd81ba037c2f351e7837611828f2c295059d478e0f68504a3c3108c1e451df881a121c8ca51dd96ca27140848c48a3b7135c2a351d98246088a8ebc40d081633a28eac40b1511456619b82f8a02717ac8094f8ba2b23e2a8cad1950f31474e19a8384a16342c479051d1896a18ca586c40d1619473e2068413197947362c58248a39717a43054e578e320ee2275c4eb1cad472624f8632a38f135c2b490e4a38b093427d4f158ad23c528e1c5f30bea2e2a69bc4131a6d435686a875aa38315c42b48b3ea37f1cec3c04d7f83ae40f2126c7611afd09262b885eb04921ddc3cc901d0f0e1d9c2dd82472361092612487870eba1dcc7c5824d236146f60ee903da07a183a6ebc27d1bad2c8e2b8856916452c562b88569162940f681e8f8aa2131d743948f8b221210ba69bc5fb0212128469b51bb866e418a69bcd3708c91ac63b286b1204545663ae9158a3731d7c79051b78c4207747c5853f049146d626a87928f0b1e148d8510981da44226a9c03f10852cce15685ba8493135c2dd824904a6354c8d84b319662159c2b58569166546ce0218842a363135c2a451598f0e456484350198f2e135c80c51af89b617e42c591ad83fa144a8d5d08707f23d0269bcd37089146a61fa84ba9c5b38b43c04b3789aa2cda84ec5fb2085328e84e8ca28e6f104c39b4aed95da077452d473789421cdc82e51a78bd64072426c5e910991e762f9879ca34b16248d1c49f2165468605782992339467e1fc84baa33b12ec319519b8c0218ba8ccc589210d3bc677885bea32f0a9c2dd478b85521e2a8cac73b08c938b639f872b1c591e3e3aa878ea327127c7a050758826128483a5191855216ea8c7c2a9054e29728b7c3f507913a8e0e2916e99bb18dc37e83a08f0310343c044e189c23a8a58bccdd0ace15ac58b518d8c2a184c6615189929e427a8c2c2a704ad460e24584871a1946061528376a2ff1214663517d89b6162c2a4434d80e601d41a65179813a12ea8bac0af013a0b2a820d0410c6145ce82e8994a2e318543098b9c91531eac454516f852208f25c6c5f30bea2e328b4c4bb07f218ba8b3c3491e46179a657ccaf0ad6159c58450d780a2435a592d1671a3615ac59251678ace15bc5914f479e8e15ac2b38b40a2c332c42b58b0aa2b71ddc379837ea2b316242dd4f479a8215bc59f4caf9e8e32ba39bc73f0e6e41d27a3c56f160d34de39b873e967b3d1c7664b31967a15bc2b68b30967b34dc2b88b3ca2a706540b04f4b891a3d2a8a7c41308c5452630284ed89da179a8a3c0c90105451624684891a19450e2be913ca2773f5c10c8deca1b315a486c5129891a327a893c48d192d30be2468c2ea24b124c20e80490875448e6648b111d7e29f288fc56918f12c362098b0c8b9b15fc2e64cbf8912123465f4f118ad23c44351511b8ae21dda887c40d220f102c67551058ebe1bd2872c1dd207d43662b58af0a1ab102c32150d38dde1e7a867c4d50be240fa864c0cb22920b1a85ec13102c142de3988683025142d60c99116a16717f431650ab808e0222410c395104142762b4909c9947328c2b88b06a13b15ac5814c77891e123463b509783320caa840c21506ed41f62b48ca6a0d7109409e847aa083177c1a54ecd9d9a18c2818c4132085407e206840b19c5407630984d70ad2406e83084fa8fb3184c26b85690fb1405e0cc819313f1239647284c48c1717cc30550158522090a809c56d1099403e88f86088dcf15a437347858ece1e12803c39707993ff630984db0be2254a7fbc72f0ec53f7e1fb82991fbd3fc630085248d8b04d43624fdf848600c41e64d7b8be235ec1174fbf830a03840a04fb789aa15b480d4fb5a0b2179a7d9c0c521c13ec639d874c8c1b03d43064faf98263c846074fa3a0d6183a7cec4d511d13e5e0cc868f8d1e40ba7c7c17f01610b4602882d09ec715b47ab4d539aa613ea7a9c5671a753d360ca89c09e9706640b047398be61ce27a4c1cb052e090a7a3c6330c62180473d4f418bfa18c279cc19918e53cde6a0856d1a711fde18187f68f7f02fc3df446182ea118243dc0bf10f5210e1c688428dc30d543704e5b80a63d2a1b8c28706e1363e1f387b88c8302fc3204d8186ae396a01ec03d1b01209e0298d8e82ef05dc41343db892a0f6a0f0c03903c108ae143822a8f6b030c3da47b387d21eca3d6c2890f5939461f08e509e5f061c6f94f29852a44a2793c181023121860708860845f159c1174f258916397a3c1c0b50f0524362ba890c9c8f146472344ad830e12b2791c555208119b614b866c90ef143c43b4f1b8136027411e803107913b362ef83488c9319248194ec18386083275fc1dd0ae23982756c29304253aae0e182109d173b342ae4e7d85c60d2a34ec2470d39) (ReplayFast.packedGroup 6 0x20f61c683b9107a0e82718d22d1e3a38c2917c0db01be11ea916c1551c6138ae0aa81491c5521de1f88876a45702d4031522982de030c33752278b620fe431852258532090a87ec5f903fa248a742d02706be43f273cc5ed091e1dda71ece031cf2052c7424e319c7a05247184f1d82a23c721dac3b5016104460698110a447074411d52218396487e28e820ea26f44dc158521d8a32179a41cc8390c51486e1c983e907590d0e16a8342a3c7061c09f4e6b831204726cbce6b1b2e361a8edc9d72363322c0848b788d9301b413e82470d9140367e9830b2019468e0e58297041943d687a82e1065e012417d47bb801a004c3dd493f8aea24fa8b8c3f30b35452e0288053062908164138204a2371244258847aa1cf0a6c10950e59bbe458c1c149478942251a865c3e108050b6e24682da9f1b15b42f58f8d0ba2173c80d508587ea0f1a825c3c508f14066197909a9f9312247e1c3570eed3de619786ba8fe3135c3b087710fe213ea7bad08508c93d3e2f590189c4b185c0ca83571c493d0e2b38a749e7f40dc0d54f2f809e452a789d0a304213b3e1f4839307553aee0708f2e9d2305ec8734e739e7e3aec2218f429cd7049c0928e689ac73de47ba84431d8924fe271855c926f16742ae4933892639aa15bc217056d23ce02b88f312663a440928e729267048c0938ece925b42bc1044929859e226a492c557079122b630b86131159243e09a905c917f02a405385790afe16c206ac0d5019e10ba44fc0a9014e153c2d8487985aa0c420ffc20103fe24fa429c0591fa6110c7ec4825891e3d5a3fccdd30a1e37a215bc0391e9e0ada194c2d30c850abe41282af065214e449b47cd9f861822194c329125217c430382af0ff222fc30487a70f3e1abc36987cd053a17144188879121e408c49181d72376227a3e6c2af0f9a214c2bf85c892470b541af831090a70abc29a89250f9a0ca449485f10c121e842c4857f120e167449647f9855e214c2c487cd058215fc19489290a6a24942f8859d125a1fe4483c5690eba1dcc73087f18fe23a92429c7cd0b9a0aba3f8c1d7044a09ca3e6c32912520abc29a892509aa17c4429857121c914262f3843705fd0ca629782ae860f181419442af920e249428483070b1224cc28d8531126e0abc43c8329065e432c45f42af926614242988937120e24942b683070b1217d430487a10f4e1d7432385bb0fe20abc6b184d9853a075c10a8922855f24cc18385890ada17d430487a70c8e16e42dd82af0a12141c3e683e309b20e2c82583ac89f31c7c20044d985460abc2fa86090f3e1b4c3d0875d0ada3c4c27c81d903be08542eb84d9127e0c526b1c94b0b4e24b2483c52b0a13142449b9193088d14264998929060e02a405385b10b1217c430487a70c8e142445f82ad0b7615942b7856d10a6249427191e28a130c1c49485f10c121e9c3b685892236243c289879f0da621e42eb83150fe221e40848906860f45c449980a9014a17a4303919b125217c430487a10f4e1e7c3b686d3106221e448791a30b1624b4183831105a60b5444f834b233a18cc23b890d0a750c1e499858b125a20c443c80a9014a18bc8ce86330bb6241c18385790c5211b42ad43079266029c04b805900ae0b2c42982a71f923b846b18509087e0c1c3c951a39062243c49480a9014a144c29d84db125a24342ba919d0c6611b431444678af2119a8b8c9372346111a88dc32f1101432e2b6860f055a3bd27a5c35b1e950dc60ba83708a1b127c2864fdf8ad2476a752c569236132fe2478cbe9cff155c7ef46a38ad21a8a05bc5810a0900f605b803c87b715dc1ed494180623a9249fc05112811b6630986d888b7185422d47bd851e1ef243dc2ef06911e6e2f5893e87db01bc1f6470d80a2432a329c16f0ca50f5e028870c87ab0f5c31383d48c1700ec03044f1824a21ec832879b0022000c27843a78bd6446a15fc5eb1cfd0ae615f82b9016109461d3825106ae2d42128c3a704a2484c5ce8451177a26741ad835d16ca2b346ef8b93070e17cc13086290c1a125c5c243a7874e09449098b9d09122e4c2288bbd22e217a431485650c151926324842ea427124490950bd83264222778c6010b5e18ba5dacef10c11247e1569048911b0b9c17d43a789322dd2128c251074e2d942678601176a17f45de888d177606fc566818b213e1eac37c9117147522362fe8bbd074e2d942f784cf031618243d586f91b4e2b34314858516e90e9e5c985fd177a18045da85df099e0e9c24f84b1173a45c420984890bd2427c31487a10aca1cf43bb846506ae04c41a58b50874f2e4c2fe8bbd133a06940d38601176a17bc2ef85dd099e062c44688890c661bc484f87a10c5215941d38e7b08f22e748b884891eae247c1ae8b51159a4104132814101b60bfa1d3c5fd177a17a42ef85dd099e15941a48b510c2e0d5c3bb8489091e2e745c2847b074e10ea378c5a30de1215642a8e5e923f0d5c30b891f170a03d48448e5f173a1cc4248847b0d2a42f248fc497123e18a2844c489081a03d421790891b0148661c19217852a3d1290ac1a7070d484e25884d0a423066424684c4a41f32c42b38cb2a41b09e413b82b9048547f68fe82caa41701cc03b847ea4130d7c1bb4d97824e04846cb45238a46179a903c4e724010aee13b82790576090a2cfc59f23fa)) (q (ReplayFast.packedGroup 6 0xb44036800d801a38141d885071f1118166b780bb1c1602ac0e18ec11ea2383c302851d1c2e0a3c1f886691bfa061c31a5277a34601b4702527584be0b2a334c0d300d605a40558668a4df0c0c1064473817e3cba1cac4731d160e5243dc3f51c290c8672383e3052602fc1909275007249ba190c0550c9e43bc38383ad0a0e3e2410782131c0a00b40e683210bce382c92f816902fa05d470a8dfd08ea21ec0a35275817e0f8c02a924910c237f403592710a0e14741d68e1721b6382c14781750e1549ce106802d0d4d49c614983410426496c700526f9c02382418c90a4871b0f841c683b8a4db002408748238a0e384c14b8e0500da0a4c703829b1c2e014413d80c507ce16d4411526b867a04e2007c17900a20c2c08a870b21da43c40078208822b002400581149f6716d47d951ef81c647ba934ce1324ba032c6ff8d6f024a05b402780b3227e43bc92f8e0aa4cf049408f52658886047a931c53d048549860b782810ead497e03682870e1549761f18e0ea4b7085c92cce090632380a92bc8611bf9488613d827d04fe0a0c7028e032442385a92ace070436031414185b51f120acc1238e048b33166470b5253839a072c1a4411f823e37ea928c1c3039a0bfa927d04d1c1149361c08e08a4970e2c7065249817e018a238c29907ee155c73d83c9079600c423881bf04791af618c8e088b2b0a2411686bd0b290b1e14882c70bca097c17f524787ea0e52922c2191add490e6b78713818a0a3410c88768b330f8c2cc87130e361ee22ccc2830b6a0f8c2cc52419f123812810c1690239146e28d9020a1d7184c875523f85f2426c91ec04901f938c64e78c8d18f230c485e8bda8a8338c42a04e1d9c3a093c1238e229c3b38741258ed4a1d7185430b8c06927724ec6f3508386061eb27becf89068209da78bc13b1cf93c0600883aa9d1b061c23781429d0f3a1c0ca819314b93a1e4b5819912c131ee2478c7a9c670d4c16a835f1d1937161aa822705523a12470c58111c1246620680f5085d23ee8179083204d236648c8d91091e123446c88fb11e9246624684891c6623ec48c48e189363a1a44ec6150c2e227246fc8e1090a237a3ecc5eb0fb11afe90282271b8a1afa741c56f1e0139de87590269c733df40928efa902f205c73b4ddd9c6e3c5c0a88e829b8712341ab86170332456a6e0c1511c7135e61a6807a9aef35dc6e08d75048e35e26e0c24b049e370a6bbcd771b8209546ee4d8d8936363405b44ed8c0213b291cc6111d8d478e246848f17d11aae01784230d56478c23c5235891a30e2919c489091e2f9a90cc489091a300290bc48d0912313a8d6c07500ee045a0f3c4e703ce02da684c48d091234228d5c6130ace3d5a8b3d06323ea012411c514986ba12343bb510b8ada16ea81ec47720ad1dbe325876ea03b1bf41d14fc9a216427a20dc41b00293f0e38386fc93db02fc30549e38ada321211cc237047207c24e6c5f92359093619a824c8ba3060c0bf9040849b46ac7a0824d210d0d1e1a384ad22cd093690c838483ab0d7c12641658a5627e48cd85a713fa184c2c481d50a5e27fc4b58165139a48cc2f5862909060cd44df82ad0b761e1c1ad8776849b185c1a9904883ab07544cb852f13fe14ac4fc896b246618042838a010bea40bc12687a712fe174431747f38c2e3f0a2e8c6470a5e27fc4e692330a5627e42c485a70b7627f427ec29d0fe1093615381dd205e471c3d0875d09f9075629589f912d6059491985eb0fe60abc12681d703ba25fc198832f05c247c450080ed13c617cc30487a10ba227641ec80fb128200cc8a4820b083a07544f682350c2a3f244d645d193c617cc30487a10e5216fe205848f085d093629589f912d605949198331065e28044df903d0a5e27fc156852b13f248cc283824d09fb13f427d85d10c121e9c3578647044608742dd85bf017e182c14683e70c9e1c4c2cd416582ca14c4500483583ba252a1cac39508e60f320b2c16513fa1a562d3919a840b18547e44165906a14ac4fc8165132e1aec0eb923482cb40744bf89ad247214ac4fc84d70c2614f429789ff139a48cc2f58507247a1d8435184fb03ae010c17c830105ca03b410289bf0c5248342418079008a1894899869502ca04d424989ec840b0b542fa835f0c121e843cf87ab0dba1e4c36986f9204e0d0c1c78923242e09f40dd80d7055a081291ec5f51b1148e641a8357135920d629589f909ae48cc41a875d231e13ea80ec35d0a5627e42f5923d2472407291ec483139a18a28c7c1d720c527364e6858512fe15dc4fe852b13f218048c7923d140248fc0eb86bb20c6265c4d685f5044e18243d087731bde3a9291ec9cd0b0a25fc2bb89fd0a5e27fc919852b13f225ac0ee82a71f1548161aa9204a31f27342c2897f0aee27f429789ff246614ac4fc923d14020cd44b5918f03ba3e2a91ec52b13f227342bb89fd09ae16144bf9233247948fe29589f9139a15dc4fe84d72466471291ed239238948ee30b83571ead02260228088a47307744b5523783ba48d6126894aa46714ac4fc856d0d9627fa918c5a7106148b617282f8a42f0b841718997135a48261a992089f7b0fe490b4fbb830e0d2a43cc1fd10f1366e0278d9a9b7702f406080c51b75366e02880551b353ee67de8fbb07ce3ee27dec3e307e23ef278ec4910281) (ReplayFast.packedGroup 6 0x37f403580e30a4603340168175047221b489790c3060a0f7c1fc83f70cde383c70a8e110e32117c0bb8393067a0c741dd4305a25e430c11c886d01c237f40ba86bd1c06038c066802f005a420c90f83051c2245c4757905f1c0a115493543058472487c43680e11bfa01ac29181750d7a380c02980e301ca420c880912d225e1bac86180cd005a35142aa8eaf1c0a18ac0dd833d06e208ac2f3846102720d74186830509a615ac22d455580a614f431585e70aaa44d290fc23910da03846fe806b0a4605d435e8e0300a600bc07180e5210619bc38c912f218603340168e15243e384422f8177067a3814757853d07760e4c707521f9bfa45c48f3c3cd0792125423d517180a614f42ab9135a3ce3812897c86d01c237f40ba86bd1c06014c03585230cd6420e92e8e128aa7154c31585e6847308e4436c19b1c250c7629e8eaf1c0908e670b80e11bfa01ac29181750d7a380c029927f22021dfc85782391c2a4a0435e8e0301c60384291802d022645c429e8eaf1c0a03fc40d4239a4fe383c7048e6b0d7a380c287805301c237f4035852302ea440485780e501c6006c0168303063a206c10484190bce38140db924510da380470384e304723cca757c34b04851af635e8eae9e530eec19c92629e0300b41074eaf805a0832291c5232506385a291c18904f600b490f45218a42148a742c29501620fe42044e7b82f201440cd8125104e193c8778707218a043c0088e0f07c61e3492f85072481209e0cd860b1c191ef61f3828f0e151ba60298e0500da193c3ab869d9c1619a60bc8dfb02ea495a1cac11302310c7e1f8850f0759012e03b83f50cd2385c34e8dff1c1e38340898d6f0642141c2878e0306820a4c8ae8e471c02012c7c48ead041e3814016803124d20e5418f8dfa86430e2c1f180550336142c1d681250e2237ec19088611c0637f41468e0b00d648a234ec1130196133492681b08cd3383c70682950b8a19a49278dfe8cd317146b783e3033619a4283850b024a37ec02b912b1cd6006c01780e50a2e0baa334c03b07160f8c02a819b1cf63814705806d02de0a1c797870b224243bc30581251bf649c48958e03019a209a31ac6350c7f05f4705463583360fc402a828900da19ac3ab866f20ca193c38886350c7e143c70183411d5a3804181803900c649c46fd84431e023a4231fc06d05120fc431a805503364404857866f0e22044c31f927b1bf649c47019083023918d602a819b220242bc33787110226141c3c6927b002637ec08e830304124962278c29305960f8c1fa83331c224544387877f09e2381414486058a86166a278c3f51c22454438886590336097c8d18e010072018c705925b051e37ec0bc86408667141c2788e0305263ab416782cb1efa160c29d83331c1113c66b7850707c6066c02a81130a1e385c1fc82950b6214f4705835122c602c47028073037611846fe43518516015c6fd8179061638247948d571bfe0dcc092836f0dd21bac868926d0cd5044e0898e0e833702fc6b741899c0606161458e0a8227384c0898e0300a605a41f183511bf606140c481811c1637f470a8dff051601ac25f80c303350d4670983e30226380c0b483511bfe030c27884431c2a061c7058dfd1d5e0a2c185806b0e1a04946b744f19c260d446ff83e301860fce2788d6e86a3384c1f181131c0605fc0c18d6f1bfa385470580bf08861eba168c3531d0907360e88242817b02f46b7411382261af492841138226385c6fd8d6f24960b441f94113a4e6044c1688dfa8227070c0e58e05039a044c6ff817f1bfa0d44705833d0c6a38147008e0704e2091c50c43f39bfe382c0c18e1502fe37f40558605041e083493985070606385c83b83f3051e19dc334917b0efe02f43de46059bfe382c0bf8dfd022607340e58e0506a20cf44af42d19ade044c05d812505a2385c93981c303963804702803900be195c367869d1c150b466b7812524fe0b4401c86051c010b46092811324f202ec0b482d100be00247c342d1a496013c089816901764a0c8544113822635bc1688dfb0156492c70b8e0924fa0c6476042d181560b441818d6f0226492c0928e171bfe49f40bf81831ea23abc70a85071c1e3a4422183ef0cf21c441d742d1815608340e181131ade492c93e8e16822705a40558d6f02263d447c482131c0249f4702830324b6385c03682891bf60b447098dff24ba02fc0bf8eaf0e19044e6b785070a3a385c70783f1022637ec0c08dff017644ba089c51d1c2e383c1f89135022638540c19284a26b35bc04c80ab041a468c0e18e010436381c89a8d6f1c12086c7038381250b0b446ff41139c1e110c28381690606044c33c871124f54a0e1478e0aa4e702ac90f469d8d3a49ca93ece01043649ce31a8e06a497492c93e8dfea49702ac0928dfb1c12492c701831924e5492e93f81251bf6383c05d8169009e382c14781851bfa01ac38590db2502492c1d652818a1e383a93ec18124fa37ea93fc3f11c1d1ef63de8e06a4fb04946ff818312a949ee22183aea4f30c0c928c0ab24a20832168cd6f017602ac16883030426141c28e8e0f1c2e0fc4897c50b1c190b466b780bb1c161814700821b1c0e18d470b82d11c1d18d605680990156171428e905b0b623e2489742d182d20a3c1f882d1088638540c38dfd1d5e01ac38642d187ae))) (q (q (ReplayFast.packedGroup 6 0xfe470a839300de06d402a819b07be35146a381f30386072c7008e0504fa091c31f91010e16375c89690db1d3a0eac1d68545088210f4354833b1c15081e0cd82970536382c7028e1702f201b43de41f7867219ca08ac13f1bf903a670980e79c12039618183191bf639ec70540e389c61412025c443023237ea013c29b0a3a00a2009c00d0729003e18b8e08801b00bc707804b1bfa039c074800d07be0fc41f783e91c2e385470884770aa60f32006ce131c1e003c70b800d1ade038c6fd852300a2004c08a886d041205dc874400d801e385c0728e03001a3854010802703ee37fc7de8d6f0432381a0fbc86d0026383c07183f31bf5003e00980e31bf60394701886d0a46003c7074115802603947018e0f01c637ec291886d022a003c70b41158026039470180e31bf6148c06682991c1638140bc830b22d9003e287800f1c15004e43680e31bf605dc7058e0f01c637ec0728e0300a2148c066830b022a081c70b82090e16448438690ef21e2004c1d481f7047310646b741f781ca380c0718dfb00a203340fb863b00b635ba009c0e31bf6148c028870b21e2436c0728e030026383a103c0e51c06383c0718dfb00a2148c28782070e16436c8788012840f383c0728e030a1e16240068e15009637f4017806d00de058c7028e1107ea11dc1e685591fe104560728e03001a38540258dfd1c1e00bc057811500da01bc7028e11053211dc1e68e170ab2143c7f88162822b045470380e51c06038c6fd80510a461c2c87882071c2e0a6470292452171081e70785230a1e4914103411581ca380c70780e31bf6014429182950522385c702850f00da42b440d40e5822a03940718dfb1c1605e441140e5801a385408a82971c0a0a6c70b806d0a460a4c70380bd01c637ec0288e0b02f219bc38c82430eae1a5c880917b015e0334016811301ca37fc1ba823902f212ec25e81a302120dba121c04b1bfa383c22a84770f663842072c115052e381403685230526381c05e80e31bf6014470581790cde1c6414d8e17015e003470a804b1bfa383c26680e520ae384422a87b282ef05e47054115809637f4074802f00360084013802d041a083c28c82ea81cb0fd481e400d9c16383c06680e31bf6045474886790e2243440728e0302f6110c028852310da43b492f800c822b0394701830301c637ec0bd802d0422208c10640e581c637ec22d8e0f01ca385c28780e31bf605ec2218523019a21b408a90ec81cb039470380e31bf605ec70784430a46033414a886d02ee08260258dfd005e00b4036806f1c0a090c70840e59ade02f40718dfb02f6383c221804b1bfa148c017802d043203942878e17041201b40378e051c220a64121c3f70aae090c09e83cc8413038c6fd852302f6383c22180cd02ef116c87640e58d721eec1d8404b81ca082470b804b1c06038c6fd817300d6383c29180cd0042009c089829510da05dc05880cb1ade37fc709812507c6116c38641778412385c0718dfb02e601ac70780510a460f7c1fb83f90cde384470a87110726110c1d540e581c637ec0258e0308b6381c70580e5017a082470b804b1c06038c6fd817300d6383c0288523005a044c841912122021ebc230836b0d0e1c548bd84431c0a0ce470a8177048614f42ab8e1107260eec22a84bb099a0dbc1ba8dfe81cb02f41048e170096380c0718dfb02e6383c29180cd005e02bc14c8e0b1c0a0c2c19e80e508c204e41f484551c2216ac1e6420990da038c6fd804b1c06116c1044231a2a23842104ce0f07e2038c6fd81730a4601ac028866f0e224404857804b1c06143c009c20900260eb2025c02d009608c405e8e451c0d08c60259083005a0c3414b82931c0a382c703823108c10c36780804b90da141c70585190a3a0c747078e1707e2038c6fd817300d6014429180cd0cde43b438884431c2a0c347038e131ade45440258e10861b038c6fd85071c16147470b8519063a014470783f102e6148c03591010efe1184702836b06720c347a4436b9c1e038c6fd806b02e6033429190ed08863854028910122f6194c22f836a88c3383c0718dfb00d605cc066852321da110c70a8051220245ec19e90c10ca6117e1b9918b1bfd0c767078e1707e2038c6fd817300d6014429180cd005e00b4181831d1c0e02f410691a3224244040578e050d0e1dfc19e813908aa3a2c1e686051c21116e1858e0a8833018c0028202863b0a4c016926e847343b4118c30304210396346917b225a1a2487881bb061608ac10182a52181038e707823901c6385c14d8e0301ca0a6470282951c0e491485c83030226047207fc1b11bfd039611c80e31c2e0a6c701805301c237f470582991c0a0cf40dd82951c0e02f418e80af00d6148c066802f0d4a43c486686870e1608c409c83e90a7a0392071c31d047203846fe806b0a46038c703829301fe383c701805307e221b489040ff81c237f411c80e31c0e382c1488e05067a0a4c70181bb063a02bc29180cd005e43343438231027214f42a180e588aa0f3470840e381fe380c01680e301ca382418c821106e3147c90e40ffa48a49fc05e831d01c237f403585230226383c28780ff08310c760708dfd02ea382a186c53d0b3508e611c8e0a860b0fd4708417787be033401683f907ee383c70a8e1108be05dc1c98f2884731af4701805301c2) (ReplayFast.packedGroup 6 0x381a001d083002637ec00280b31ade013c70581790016381c0658dff024a0024701830b000500260058e070012382c006cd6f000a004c6fd80cb1bfe049470981790166013c8d18e0524be43bc413400b801235bc005821b043200a470081c31c05002e00280b31ade013c0098dfb1c1605e400587570c9e00247068d6f00760032005c0091c16004c6fd8005013601b4000800b1c0a009c70081c51c1a00a4006864f217e018c7608e0280c70c2c1014029800a026c6b78219041a380a006c005016635bc0068113000e017c3a581e2804f00240098dfb1c1635bc10d80271c060c2c4054027a4ee002670580271c063834014800900020c0c0098dfb02f200140598d6f00c6381c0658dff024a3e1c0304063805201ac6fe806d1c0a002418180131bf605e40028d6f001a044c031874b1bfe0494087867722f607da031c0650e0e018c7c440658e363e2428e87b91c2d00a60098dfb02f20014059809b1ade013c3ab870b0c9e436c70980291c0e3834003821b1c023d44031ce0f0a0e08e2014c0051ade032c08a40278606004c6fd8e0b02f200140598d6f009e009c001c0290eae1c34327800300c100a600280131bf602cc6b78009021e419470686550c15009e18180131bf6382c0bc8005016635bc0928dff0e96032c70382191c1a00ec0038f2f0c9e002c85f8202800f00ec92440059c1e384c00380271c0609fc6b78219017a044c389820907c6385c0148e0500ea0a6405880571bf605dc3e1804f0eae1c2c79790e90c9e43c400280650212080a014c0291c15012e23781408053009c70181bb00da0f8c6b7800704fe086405e804f001a044c334870b21e2047c10140279c1e38346b780071c1202f4014827b0536385c14b8e051c16009c7008e130716012c755831b0c5d012e6b7804f001a044c283878d0232436c1038dfa804f01b402780390436091c0dc80630c9e195c35986cf1d3a446401382b106c216343ab40299c26001c70780290a0e14742cc40299c1e001c14e8d6f02263d4470080390436492432b86cf24aa083c0e58028804f09f41594007800e381a007c34d067d001e0078e0f0096044c70980071c22009c702807522c6457470180571bf635bc0bb81850c81009e707804b1ade384c0038e1122a21c3c85780271c060a1440d822b0c820c0c8108dfa804f0894707804b1ade384c0038e1122a21c2438a800f022601647238293076a009c8ae85631d1e385c03982890a861ecc6fe8641026e22c2003ce0f1c260f8c6b7819b001e013c006811300ee457470180e9000e08c470281b71c2e382c34e925f21e21eb408fc3030616047a118c1131aae458a003c00f022601dc8ae8e031c1e0f8c0cd8d6f009e001c70b829501620d44705422b87c635bc0cd804f1c161a74185925f21e2206a003c3e31ade066c025804f001a044c1468287042e380470483811bfe382c0b780ff1c0a1ba492f90db21e20eb43d680070606499c03040ff852249d2074c00f022601dc8ae8e031c26383c0258d6f0b8a385c1468287042e380470480e9058241ec011801700ae382c0f88dfb0616149c197888281d3171470b8e130b8e18a46b7828d050e085c70080e51c0a18d470a804b02263834264832101fd039614888dc801f383c0258d6f015e0f7c074862701ca08ac0db82cf1c2e384c2d982311c06391c7be82610a3e090c70883f51c2a18d470282c7001e179a121cd6f0336454486d871f080508c612283df1ade0a3414382171c02097c702863503760c12115c0e507be012c6b7822b1c0649346ff80bb1c26090c70b83f907ee08c470a8e1121b601bc72d8e0a848735bc1468287042e380412f8e050d3a18d43208242850f35bc0cd8876846335bc1fb82311c2508ae07282c10c4e3df428e8e170456384a130d1a3214a09da115c0af1ade13c470a86351c0a468c927811581ce37fa072c04b015e416c1658e171ade384c0cd85b323f20f7c027800d022608ac70181151c0238241c08dff1c1603940b791a324ce381489f90ef24bd08ae6b783df051a38241c08dff1c1605bc3208e1107ea38543da894d0e4104561a090a50a4e43d2074c0af05d6368c1ef80af1ade013c0068113048a18a42e3826104d63814700806d0372085c7018e09209a37fc70580bb02de03a4143910120e644b4929822b02290c162ca8e150a860c12175c04b1c1e35bc709830d20b60fdc70891510e2219641759248861b0f7c7078d6f0096384c0cd86390d16385c4278e03061a38441fa8e150c6a20e4702430d87be383c0258d6f1c26066c34586391c2e213c70183b307f636f427842eb80723fb470041e3a4ce37fa0dbc5c523c9012e1758e03009617140db404b85d6380c025905b036f4a0470b404b9c1e0bac7018e130a0e0ccc70a804b1e8214ea025ce1307c6066c1228d6f001a044c27a81b71c02097c7068e05071601b47058e5b21b6012c1d541b7842e06dc01c924903c61a8432b42eb9c26141c7c48e0502260bac70b82930052383c6b786351c2a0ccc2e3830d1efa47e2186c3411ef23ab2175c2930052028c75680591d090ace12382b2848721ec70841f783ee04fa11cc3e320a108267078e0304fe01540cd83df001a044c9218e1707ee0fe47088e1500de0e4c31f91010eae1c2c857864f21b60eac93283030471072e70b83f71c22)) (q (ReplayFast.packedGroup 6 0x75c46181b7117617c426c809701ca18a445b868b093622f445c8f150c12232c3d0855d0e52178c87f8d50836f06dc43184d9110106de2ce88cb09b6162426c8097002e008c40881fd139a14d40db85c111421da4461890703e1136626c88d10fc6379415747e389b2234429788c70fc622ee29c88d28fc722ec81987a10eba181c25e84d911a2204429a88c31d7e21142bf88b7227a114a26fc5692211044e2b3811289b3137c46988bb0be618243d087291bf6137c46984d9055e194c3f144df89b2111e228844689b3127c26c8f4111a5136624f84df118e365446584d90b121c926cac05909d2169c7f844d989be231c29588c31022135c45d856d00b2015c2f9903f0b5a086c10a84d90886365226fc8bb0a0e37b42f886090f421ca426f82af1bf71f8c03e844d1171137e2d980a7015216c425088b720de22f226ec4dd09bd37b6303849f0c5a180c19b4de5841a22da6eec5eb1f6d375e1a683ba9b7b17cc2fa886e9b5f15946d78ca29b6336bc1e383f7015e08ec2ae4daf8ab6158414c92229b030d747ab487986be21e47f9909e902f360440b4da380e63e3a6c0cddd02aa05247144d6f8922125c21346a58d8e1a926abc03f1aab0e2c11c8fc30741351e03590d68a87150c1c64d45854a0ab45a04cdd8bd617b466b407f87c21004888807e992340a421d43f1871601541f890dc94df1d5c80e494d884a108c0194941977e31cc1af8c26926f037407e49278b0a06ca492c48f18fd247e55d8a270552299248cc3e70b6a1012123c6090f421dcc2d682470a9124468058443201124262468c9c91bb0fdc49246998d1a1a64099411b80d6046a45ad09f1aaa0452458c48f190122a60a98e78913f0d7456b488387ce3eca43dc62f1f7a18c2204c69722ca3b3a19fc409065e0cfa436d1c1166a15ac69c485b8c061f9a1edc3db06f121562b6885a909f065484448398bd615b43f9482f8f66209e7fc90fc8db70d7c36d87b28d2706546c08e3f0d25199e2d3866690471e047d892109037136c4e6480b86be202a149c20f1f120a4c138480b891e04d420683439eea0d0a3f6c48d212d1eee24687f28f73123460a47b386be0d0a3d7c19905b51eb624792348eff31f42b38c7e8edf29bc2b68a748e9729342b48a4e8e332ec42b48bba8e271c4c503856914211c4e2b68567140919a63348c5b032627f2386c9ff0332271a374cf391a651b8e3f684788d9b177c2f281cc86670ccc23f46bf8ade464235ec48712311ae61f7927a8d570efc35546b38c06444a352c56b24091a861a6824c8d3b02ac8d0469787d22422346c3e322611a2e2c2908e8d13098c84a40d18afa034205ac0b50d991a1e01a922a8cef244444f459f8ae624da235c57f239d0f5e249846a805700ac4a042bb8afe0aea124c61304910c762f488a88403184c8e641378ae6167a088c477026d017e0b9811080a7110c029805f063a07f410090a880bf1c441eb865903f2017a025c18701b6012a339c2990aae3672334c19503322712329cfa32141193624d90528c930d7c30246418bd60ab48ad44758bca177431884750695137e26a84df19b918fe08481b88c73440c8194635a0ba05344a3460b9d7e441488b460585aa22d22e9c5ed105d170e2448135232916b677a8608831317b40c4459b81ea1f322ccc4d5139916561ae856f0f2116361ad891e8ac70d6c3c84559891e03d41ba4555883a449487945538ade46122a2c75d0e5213ec30f8e5e8a4f38e46f245238ad215c457a451f8c060c92278c06d21ed00b60168e1d1c4112d60fe810906291186241913888bf3d9c77181251ba5116e19886ba888304d41ab819306be36043718342887b127c49940e38aea107c210904701c510662c0913c87f704d41a143f38e861cf43d8874f02ae13121edd09306210eee19f8630876b15d407143b18c2e0b543c9439587c6100a028c051009e04b21bdd11714990dd6205864886d7170c314436989aa17dc2ec409181963cfa014c4e30122160407183db038a011c131802886a3147487343418c0212d42d6862c867f0e141c18fbd0c5d0cee1ae835715cd0cce09f8145030e11e2016c0791c3a3b4c12a8eec803b007401680fc86431674418431d87de110c1d8431b8c0218c218cc22702290c5e43c876f13990c362bf8904860b19940f6810e85d7036c0a042c781b605fc0a042b3818e0ac602280848537189c14bc95105fd0a261af90270c9a0dea143c577124d0986018823b04820a647254243848609846da82171ec9098610d82151b61090e7ac8daf04323d52118c02d003607c2115cf1d0c5108362be9036841315a464842078ad23d3a101c59d0c5d07de1af81930d1d078e2fd88548397174c81f41c383261fea0dcc60f02521a043d4419b85c23de4197901907060e1419280491f05062624780f5105d061603b83f51e7505de7818ea7024637b209bc1872351047e055820e822b159c8be41138b1616e2087c5830a0903a62c48eb081cf0d641d340bd81f6449448e40918786129a032c1eb01f60bfa031c19305523ddc7bd85431edd00a6041809b20de08f2013c48f091a3342009d18322fe3342006c6150bda477a005c56f0b16136c35f400987ca05f43ab400581860da2001c003031200146ff8003012235bc70582811c0e384c073800c800b000c00280cb2442) (q (ReplayFast.packedGroup 6 0x15c7c28f7f1b6e3e047b38ec711ca00ec05f83e307160434029419d805a0abc0128097014a06ac053830700ae22ac0ce889310c61cd20cec097005a02940db802503562044455838b055e22441f1805700b2117c214804d03fa07e411c870921b61bfc1cf800100b636646db810503390c1e0728f79060e0c4c29d40a790a2009444a80a7012e0b2c45b87e2804b06dc218844b08b20bcc04b802d014a06ac1da8025055e029c02c80230c5224e42b284ff059608f424685090486377c2f78195100648ec3ee445988b20bfa225c1b7004a00b429d8601015202943ea8601083a10ec179851b0c5d009621881b7005a02a40128629037e362c2b285c70b8219840538023047a025c15780a500b2377c22588ad0bde06ac2468243032a200c6c087d2889702a405280210c5a377c25d841d066510c621883138a6a0c4a218c1b7005a0bdc21d88b70a760294054841d09760c6a189c017004606fc0f8426b9b7a1822134c0e5014e025c00b80230c520e2413588c3059506de016845282fb04140be831283130b540fc8367062100b60c4802d037e03942678778805b062429a8025004200b424c84971ade133c00b80fd015212441e38da5014a3c742418627004607c417f891d0bbe178c6d78db1115a205c423835d03ba21344a1402d831218a410688510b8e005c01181f1014e362c11e8097010e11340db802d0fa603d4425402d80ae35dc01681230fc906de00b802303e2008407e8059089606dc6c282151b0d06de10b821b1d31062613481b7031210c4314858510cd10c624c886684d309a4440843103ae06240db8021002e223c44981ed10fa113407e886b23ea123c42f83571f1910c601080170602113407e41898862029c04b82cb036e03943148491092e19dc197888f107e1f5c43a886b0ade0d7430a840d031119de07284cf0711112e02c8e931b06086474a4431836e029c04b82cb0862016400b80231f3e226a218c0e5065e224c433883f0aca15dc2c08889237a21f2134c32f01c906de0db8803205e1e842268269093e10c426884990fc910c605480a70042005c01184cf0c620c6c31980fd0c52177c2d888bf05fe15d40f842698e7a1fac22687e9081609a421887ef092218a4318831b0c66177433b4431890e11940989041026a1f72134c73d0e52132425886290fde159430a84871aa222a423241b7836e127c22682690bea40bc3d0879f0e521ccc258843111de1af4481443182121124209840b11e109a624f8915129223fa0dbc1b7205e1e84394844d0152029404b80250042005c01180fd04d218a445d85770b0a445404182ff07aa179422591e684d3126445d41b7836e2454084844d11fe016402b8021002e10c413480fd108b03d47334431889a23fc02b8021002e03f407a8d7c84d3113447f8057043209a445c82f701ea39a2134c44d01ca0e0447f80a5012e015c010801709a203f478e849901ea021448b41b7814e025c02c8057089a214c21881b7122a04247718d990432085c7798ed7059609a449388ea8863008400b84cd108906de81787a10e521134053809700b2015c0db81091dc6366410c82171de63b5c1658269124e22ea0dbc7a90d021e8439484bd00ae23bc46380f511a210c477f830b036d23460828f0502e204a2218c4bd0042005c21880fd1d51231e02c80571dc63f4c6e98fd9020a048c218c3ef0861214e181805900ae1fac463831b11c6214a465c3571cf1231e266838501c9230e42881f0917b127431448bb91ae01f446d48a1892624f2072c0e50c22228245cc05900ae3b5410b8ee0916f140c314486f85c2016402b886e8e8f162c35f44a987c60eaa218cd5109521d1c86d91310756103c21848a180b2015c19b82e110df180c19646778cee11e222cc5e50875106e22c841a8f97159c82147958be2159c2c585ac89b3015c24f8d63097e244477b432386fe06c66ac903481cb06c419187e9089a03920d7c3530f65039622381b110060abc3f590330f521d542f980e5033206bc90843238362111c40184290362039402c80570042005c3ca83230fae0d7c26c87dc8f2b10a4052805900ae008400b87eb20661f2c3d087ab0dba1ca437c80fd23ea0d6c24787dd027e0ddc72f81491b521ecc79887951d791f2e81987ab0df21f2c1bc80ed06a647d43ee47cba0661e843d587290df2426472f41af8362039402c8057035e3b1c7c08f671b6e0d6c3e5900e90a7214c771484581fa20b20d8c1b11b56251441641b1814a025c422844d0361211622380e500b2015c22682af033e3b1c422891502120c8c449484580ae0abc0cf8ec71156016422f88451102218e6de86090f521d54437844321412116185835b0d1d204602b893a8b7f20742df8818836f016402b81b68fef0ab40848ef2888f17f46fb844689b303f48fa41b7a01a3c22072c1b7118e1fdc46985f101ca14ec4688811014e025c16784d900b2226c0f688450ade0a9c8008fc50a1e16b23fbc097102206dc46384d9014a016402b893110c607f422887f70362117a0dbc1b701ca234426c85310a56234c461856d060e218c2fa903f09ae365446547e380b2226a0dbc0e509b2029c04b805903ae24a440840e581ca14bc46340e581ca06dc26c82f90bbe18ba072c0e5002e008c29a81f10afe06dc2e440e5802e008c29a81f10afe) (ReplayFast.packedGroup 6 0xd22291c52321b2318a48ac2f905f608c491e480785ca201a488cb15162615ac66a4903891e2daa47fc48f14cd23ce246848f199123c6247848d14f923be0cc911691d717cc2fa8b908dc712442ed86e291d3122468948e38912324a46dcaf118c6089c5e548d786ba2bc2469c489191923462c0908e918f124419948c389620c6a45fc22711f522ee30b861315c51b8e2f084b10dc604ea45cc93f022e16a41e342e98c063a3c7c482e885730ae490a48b7948204d452d48b38c2e184c5e645a58b4a20c2456c56f1609139e508856b130d139627284e6915702ac04c82ca896712cc26848a9832606644fd44e789ce00ca40ac6031029229e2b48ca885b712841ad82da91330d6c1ab835d15a5224e018801f03e1220630b8880912324cc1fa8888911f0b848894889883a124c23fc33301b611fa212c7d30bcd108e2118425079205ac23e402b803e00aa442c8611cf900ce07d8032874f185c1d3403381f200ca174c2e90696218419648818c26306227fc13509fd21f60cc873490f7306c67a885f1a2521d606d80fc8fe315a43f843a786aa0e9a3e3c39b0f8d21ce25087c890df074412046b18d623afa096c59d0ae604b2435c4a108261f22433c59d0b99218e26a918890bf04d43ce485380320eea425c3350775211e09a8d36907f489c317483b8eb61d9c75248378c0213ac2f348338be6019a416c2270dcd107e21d84590842107c0f581e5006520a604d904e9047027405681a8903b12dc40cc5b10c65205625b86308c0b0d7c0cf88730c09008e011832c902302b42d842c5896e0b1490a86f0900f007417f42c5858a201a404c14105d608c448e48078fba1bc48e84803a2d218c2400c475167a11e2072c4b101c9005e00b8c908ffb005c6d147f5802e25323f7c0171bad1fae00b887a81c7005c07143bb802e0eea182c0170609061600b818489d7005c2754665802e199215cc01705711fa600b90e48de3005c37847e5802e3ef2176c01705d900ae00b802a8fc7005c7a246b7802e1ada3eec01720f51f5e00b90468163005c0584033802e00ca3e9c01720511f3e35e9091128d1f0e3b489cc8f831dcc3b447b3855a1d961ad819306fd1ce619b91f48e6b128431c46f783321a964a387390ea10abe258911b23c211f2143c59d055e0a1a350c4b1230d1a6626a85f72161024e049847c8d27191c1c3829d221519de1f284008cc31ecc1af814f06f116fe2be908e8aa30d6c73c44ff8942208a27ec1c50b3d13662ef820289470b042be84658b3a1722225c4db11d1111e912862e8863007c82f43f3890e1af407a8df8849b005c126438985a60be20a9c4a102a635447408727029a46fa0a9c15307e61e02183c30712950db61af87ec8337180c0cd433f8c8e15b427e85ba86273afc0ee82a5060f1a943b242d785aa1b62157c5db040509ae206848701ea04d46a887270e761194134c49f0635091e00b8603067d06de7908ff7085d06ce00b894d209600ca0cec5510c65065e258854f0c65063600b836c827712c4316412d8406461c2ef85db069604442ad410d8332369a085c5ab0c5d02a60548da681e7005c35040e58c62177418d86331d9a410409e813b092211e41158b3d0afa11c2054c6f70c8e1afa052c03b0176200204bc5a70e4901661ad84892329015e2be81b2804b110c34c4023a3de046200bc447002d00861c5839e802f009441d87cf004603b400b82af10de202481787a90d02229c0ca8128802f009405480230042005c029c42901f9008e0118025089a2064012883b0f9e039421480f5203220247f485be804700943e782af01ca029404b881d2032229c01181ab1059008e01287cf1076039480c8809205e1ea43aa86810f86008c02c8057070242840ca848d0946129473284c7025a3b0c76480f3051611ca026c5cf0baa1f32016c40b0ba5008e0298025004620a4717881480470094016805301ca005c01184f5021614bc41b856d102a12643a486291066161426b880703e23de40268609207e1e7c22682470e66206440e88a70b12102c224849f0e49042e27a80250a76083440a40a9889a2062029c0e5005a009440e8053065e202445387cf20661ea43aa87c3055e029404b805900ae06ac24690a1032a136476184a3094a131c31f8ecb1b2609fc020847280a70394052809703560e22026c5f5101100b641d8025804a00b40db849b0fc900b60268053005a0abc43790330f521a0401280a708a60abc052809700ae008400b849b092602140d5814110ea065408481291c36054475940a7a0661ea43aa84a121410136029886f004a00b415780e50152029402c80571006224c084804d124212ec2508da11e0a3bac10c845308723be41c088f280a724543f58025005a0abc05480a5012e015c010801700a606dc24d80850356050448184bb2082065444c8693026a22cc0918eb280a70094016804d8926114a012c0a7004a00b415780a5012e016402b83070356067440187c10fea1f5c3f58dbd091a014c0c68197009a3b8c6cc8eff1e063bf40fe83e30a15013602c804d1fa609a4442404d8fae1fac085826b0f4236f42f487c1055e0164221843f20da01347888fd10ffa3654471404d87c60164026810d1ba607f40fc90de821b0e2c1f18059009a00ec4f6850b0c9e07f426a86371aca0b5c3c9405380b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x75c831856911ae1eac37c86130f6617d430487ab0df21e8436e902d1852423213bc607066e024446b81ad0bea18243d487550f4e1db413b8c6518ae36f48d7848d098e36dc1cfcf811efe016c6aa42778c0e0cdc2fa86090f421d7430985691296075c831839f0f5a3d5c44c8e0723e2201c2c29133008a09dc80a8278873f181c19b809111ae17d430487a10eba252c0ef81d90ee61dec35184d7073e181c19b875d1296075c83185690c2617a43bb8c2f242e364420e86ab1b8245621cfc42903ae418c2fa86090f3e1b4c3d086130bd20be4169914b0f260e3c1cf86fd1c1a105431b48d986b6386a46bc1ad1d0e14ec2838db71f0a3dfc7c0800722d608e2462c2ad2412269245fc57b1c92148a451c8990a470b8c83191f50a460d2a3ddc6130bd229742728a1a812314d4048452383de21d2139cf5b053a085413991a31ecd144616a84b486f7257c45f895a81a339ac31840918bea181c19b80910c121e843d586dd0df2034429188a30f7614440fb819306f62b7a3ddc8d71796236c16a8345026204d46288db92235148e04880d111ae17d430487ab0df21e842f48dbd114a148c8f6837f15be0a9452645238a46315c3dd8bca914b181c19b88a3a0c647d40248e711bbd03463038091066e15fc0688e49114606fc24884991c61228e83191f503d60de607e80db1cf90a861ad81c281a3024406885f50c0e18243d586f90f521d542d983371b7a47b42188da11146361452688a5181a0de41bf92110542131c1b282ab11830f9487044318afe47d447e84528587468c6ef40d18afe17d430487a10e5227040688e4918761af462882bb892206fa068c8c1118a270452f85f50c0e18243d487550d021e7c36985b3066e06b46de8c570ca6123426383e501a22f2c16a8189186205f411480ed01ea0bec6fb8c3a845304bc05f90e081a3297c831852f18c23aac0fe8f66812317d43098607066e15a415d8229205e3c543d081d70ee6418c44c908d058623644dc857d00ae03441d98fdf0b12172485d80c90122020c2188632937323fc0ee855115f5236637391e285871134309856904520aec30383370bea3c540eb90631132423446c86e724320b0c355891922b11b9e81787ab0df21e7c36985f506be47b44918377042a3a1a161ca4303ba2b52114c2bb0ad217d43098607066e18243d0875d0ee6252c0eb90631132386c16189b914aa03441d986e71cf208a2218d213086126e62fa86090f421d744a58607066e075c83185f50c121e843ae894b0c2615a444c8e1b05861dcc36e884d09122bb4450888901da03ec1d98fdf0b1226e42be8057228e17224dcc9b91bfa2f02161caef03ba297215dc5f50c0e0cdc30487a10eba252c0eb91f105f2418c17282bb008a44cc16180850d9b126c0df42c38afe026c16186cd04e5295652a81dd15d1386e246884c9c33240c3458df8937f2b0c6a88ac6930303d4247804d1cf1106e2b5856715ed08a65e1822715d5035e817879f0da61e8436e85f50bd20b540d788fb04520ec48a580d70835019e03389be8a2326046b989ae8813102428844e58ad6452205bc0b711c213946c6415f83ae0b8c106891d0696057c5604dfd85aa2ba461582271bfa18fa182c3d9060a043c2f180649b7b405c7a68c56923317946de44b3892212ca302c3530c0920be1a9882e818b031448c48798be221e20e5c5cf0395385e2ef87e68d57125435546b385c21aca66ec5e919b9170e30b85c2862f17e418b4baf891a38920fbc35303ed122e2458f5691070b8491f46198506220a103c613040d0a261a9828886d317ac1b441cb8c32072a060c0c124c100160b8800490ef0a3443b40e3a35a038a182ce1906091c6638c856d0ace2eba44fc357113d223635a888d0d4d38561ae835715c538361ad8e0c93470d6c4d14e1386ba25e2708c35d157d0ca626b83289c1f0d5c5a149a386ae268a706c3571789382e62d8c3f1e4a3122194c40b0652137a704c35b06ba2bd2703c35b06ae2f02702c35b06ae2f32040c58501020f72701c84d009a4632700c5e505e638ea448c889079202b472088909bff43ac42644258c021092614c48d185110ae2f484d71e2210ac3214dfd829e0d120afc25501da04c40af4825904a3102212c4eb084937ee2468ccc9bf3123c2448b7c9bef179471d4ded88260ec26f2c7a70c8e37bc35f4dd7891a2b226e0c2e5090600cc21d4dbd85ca00cc71d43478c02377c73e831b068e18ba65cccb90212277a6d8cfbb063536be73c8ac29b57123464d4da98c2e184c5ef4da586ae0d7450c4da386ae0d7456f4da186ae0d6c5e54d95988e397c61d4ce39aa2338a6c9c35706ba2b926c3c48d13f136162468c0c9b07123c4ed4d8183d2201a6bec565227a39d26bbc02f079135be25685e6943f287c6d38a569ac7123c2448c749a6f123c63e4d13891a2e8a66ac48f091a333a648c5f30bea2e52614cba918ba19846094b7386a6251258acc0309422fe2370c4db0dc112e625c863296270e141c185d122bd2c1671e8e2b1b823c62570c6170c26293a4a2c9451ead25364758f56928b17d42f88b7291d717c447548d786b6235a4a1c35d06ae2b8249ec48d16dd24ce2478c289263123c4c84929891e2d62493c48d14d912ce0d284b2924324845658569159924862b58571175d245e17190631b3a) (ReplayFast.packedGroup 6 0x17422685f50c121eac37c87a90d02181c33481ad11ae06e40978f6704320c2c1be40678bea18243d0872900ae181c19b8067116638145e680810122225463140918bea18243cf86d314c2062416a809118de15b470d8c5b207230ca048c5f50c12233446487a90eaa1a042d9857f1c9219a462d848d0ca6131c0be83e5186608a40768df705f5019e02b85f50c121e843948067010330fc03e8c4880cf015c2fa86090f42181c19b906303da318c0f581e503ae47d417188cf0eba03e402e8c6f1e421094634405d8afe23f202bc61300ba015c4c6895d0c1e1e843d586c10df2019c4ba83590ad60a9488b9237109a2664498815d131e09740eb80b680cf017402b898d0c1e1eac37c87a312ba184c2f48067133e159c156835b0ac6386c1bf8489132e062c909899480cf017402b898d0c0e0cdc1ad8067112a2662033c57f0c2615a44268e1b126239244cb405780ba019c06b860f0f561be402b8081216a1ecc567405780ba019c06b8607066e14d430787ab0df2248404890b506b6184c426860f0f561be43d086911bae2b2c6d781930eca122426b91c515822b1c0af8057083a22848538e412235024630787a106b6184c04840d780ce01743098a2b157e38442b58e1b16be035c5b3884d054e1e542448b6311862d7206bc05d00ce38443098a2b157e15ac70d8b5f246e2d84426857b1c9224a2040c60f0f4e191c51e8a170d7e1d1c2c4919b1471019e3038337112a019c30787a100ba184c303833706b6035c38c808102b202460a7809082b3183c3d586f90eca0ab481c8b76829f184c426880d146e135c8e2848903ae28b4519906305f21aac48c40818c26213430787ab0df2181c19b81ad032624f41bf85850101035e02e806706b6183c3d486810f421ca434882450c26035c70c884d0ad22e040c981c301ea15640dc812f02ce035440786750f05035e2bf80670c1e1eac37c805d0c0e0cdc72481ad03260d6c1bf80810ad21b345b840818c2621340408d131afe09ca048c551145d020670d8a3480cf01743098607066e17a4432806716ce183c2b387a10eba020483182f91c1e2d0c426820516ae2d743558919125102060eb81ed12962d82033c05d0afe019c81b8b5680cf01743038337112a2d842b4861316be386c2188e0e80bb184c30383370bd217d430487ab0f461be4048808100ba0dec164806701ae159c1ad85631c36063c156837f029e05740ac8f3d1caa3a8474b90a7011a0b0c720418f92d638bc4b140d78bea18243d586f90f421b044b8898709ce0a9488b8f0b082a140431b40678bea18243d386470eda1e8c30985e912c2271c20d89791c2646bc153859500ce270c2dd84890c02162409d89bc80bb02040488389071e0dec2fa86090f561be402e87b30bea18243d586f90326369c06b405d8c0e0cdc16485670bea18243d586f90f4e191c3b6861308560ab48d785bb031e163c295805c885717d430487ab0df23a1c6d388d914450e3e1c48567010217d430487a70eda1e843098607066e0dec1c788a30a4619848d7852b130230f21c7c44d071d10561ae815d02b2097472a8ea103ae011474f438f8ace17d430487a70eda1e8430985e90f7646bc2958c5922922bca1c4c38f071202441bd80810bea18243d586f9082a064c88b8e2f161110567178a74871f0e241bd8081012217d430487ab0df2181c19b819323da105429185f50c121eac37c81930f421a441c7902b0d1e0d8c1b2837f0f521a040288607066e06b41cf4415882a445c572439f885213d47bf8f851b7636dc7c0803b07c60e2c537438f8a9624d21c4c09106f640ac2fa86130836386c62e844d10490dee040860704ef0cdc44a405d82c637848008fff00ba0fc20c7c365031e0df206bce2f1439020604885f50c121e8c30985e904ee020421580d70e2627046c1856281af17d430487ab0df21e84309837b01ae159c3d9855114fd0dee2fa86090f421ca461d80f5091e365206bc5f50c121eac37c8aad0326445c1cf8ca4810309dc04885f50c121e843ae86130c0e0cdc2b4894b03ae10ac06b838920c6268c846848309320e3c040837b03ba15444be44998aa227821c4c6090f421d744a581d70ad2184c4dd848f09323d5a06bc42b0bea18243d0875d1296075c2b4827701221eac37c8607066e192483180d7093246ac1c482ad06fe0ddc0c5835f242648ca1c4c4830bea18243d586f90f42184c47f80810326154450f40d78bea18243d0875d1296075c83185690c2640b4846838901ad192621585f50c121e843ae894b03ae15a413b86130c0e0cdc32490630cc2077424c91ab090624cc040848f15d50206303808123e1126683186071132381c8f884990103020489946619482232c52b4649885617d430487a101221ca4620807d189518de2fa86090f561be43d086dd20c60d6c4da8661211910ae2268276882b07dc528439f9cb240da1c7c5f50c121eac37c88c512c5035e2fa86090f421d7435185e90c26135c3c9838f1296010c3b9877b0f3e1b4c2158bf10c92035a13bc0910bea18243d0875d0f46184c30383370bd209dc389839f082a252c6c38562882b075c83189a3211a1b9c24689ac873f184c4e080671296463c4d142778c0e0cdc04888d7035a09dc20a8dbd0a76141c6db839f1f09105630383370bea18243d0875d1296)) (q (ReplayFast.packedGroup 6 0x213c3bd48658c2a185c60548598bc60f0417648578c2a185c601484f8c2a185c60448259a82469c69d480d901a1eb240bcce1142a347c8448c26901f18247ab87a10eba203a1e0c3c1094d203e6d18f21128520364798f15031d1ffe78a8e6114151fee3fd856f0ada2c0a3fdcca50ae22c223f4c56f0ae234ea13ccd03142a2efc6138d33108e347a138c56f0ae2281a0e6c27104f215e40e647139b4a1c4a3ddcd29154607f45d346e18b161b823d9ca33146a28bc4ae884f14511eb635f8f568ef724246c98f568e8f263c0fe89d08e6344ac31846a38d4623da38cc5690ace2ab214dc29b08b11c4e5118e1b144d1b9e5bc86619916042433046bf9c2a3c546d1442b92e610ac51f46a3902e085c582467b8872362a33ac2a7026a39ca334c3d516f119865f18b0b192a192611381351d7118de11388b48baf08f4120809b015602bc3f4458fa21a43ea2b1d14513122c9c5688ae7165e211c58f424f9da23b7c1278e1e831b39c40c6455f819647f22acc299047506362ae855f00ee06322a8c1fd16090af615e854b847a0d22291ce151bfd139e017801f01f9139644f879089bf48ec1ae89768937026c05581aa89330d5c4bb44818b1616ea225c25f1d450cbe0d580ab0595068e6e48dcf1aea36fc6e68dc70a1e355a01bc037006a000a05dc0bb0345003e197800e887b02bc04e9067090109ce5fc8ad904e60922218cb4f157a4864124442b82122a5220dc1091765105665e810917111026517810914f10f7615381dd060d0e7e3778726871f27ac0ca8cee871328040848baa86fb089c58c437b9e4a102c2f685fb05aa112a1bcccbb17e2243c662431789b6162c18b42ab82c20aaa185c2f905f6012482a42c3852a16c20b0c2c306160cbc55c8bbd06f211341bd853b142634c46808057167e0d740b080ed010632c20b0c195091a0424094867d0cf61a0c34887330eb2058483a90a1026210f468e437b85860cbc5de8601142634c40ca8d0102120dec09480ed06fa30941718ddf1b620d1c48e880304ca24121beca131a6212346808847114234721bdc6830eb209a485043799a0217ec509810919be01f44a4872d0e4e127c3b686d3063634f40fe83150bae0d964aa89cc86170b0c4ab8365089a091c4468a131a022ef40848d4b1a6206542468b13061630943f988470cfa347409480ed11410d961618d011426337c1b280f500fa2ef439881090d0604a40c5838486cb255c12342c3866a113c16182ef8a620bba1b1c48f0c2e0d5c2e94361970a2a0c0fe8cd8861735f444a83058aca44f465742ef8bfa03cc03d83ba85870cd480c85ff1106036444742ab98e2113c22881ad0cd2271461f80f518b6312470587310e521a0c3a781292142477422183311f010a866bd858b08110a5e2448cc4810722840418d8c83cf323c2428c988107238424d858124060f74023801703ce020c04e83cd20e109ce2448bf48457122457f422989122f5a0fbc13518a107ce2448a9683c70d6c70741c38c2621320dcc56916e1063e2478dfa82fb3544076829682cf17a430487a109ae184c3c982d309bd057e1af90811245056609a81ae829f1254428408183da0202087cecd1b5a18ca06bcd9111bd02460cc91ec811b122468240819cbe03b408785e31255019e30984e480bb0bbc11a834880af07b4182405180ae014451d8b65133a183c3d586f900ba2b3488b819f04a22e9a02ec05700a2267451d8b650c1e1eac37c87a90eaa221c445805d16a2064c150876505020d8415682ab177609440df8ba70906194c46084c680bb015c028899d14762d9430787ab0df2181c19b8765055a2eec83191f51cfa07ac02e887480a3015c30383370bea18243d586f900a227144b78067130a0a948c0835f13660b0c48b8ddf1cfa0a4474b808c80cf015c02889c512de17d430487ab0df21e8436e835b00ce26cc1af81af23da0ddc09a8669055a27cc15d8a1080cf015c0288607066e019c4ef848f23ea03b40f189e880cf015c0288607066e1ffc2fa86090f421d74171906323ea01940eb81ed03ca03e45028067092e23e473084251415019e303833720c6075c02b805103da28140e589c506b602444fe87131c3501462fa86090f561be402b8607066e019c04082a106be035c45280510a45035e0a790b515c501460338607066e2294028906323ea245c73e80f90156140c115405181ae019c04080570bea18243d586f91c120a84452836306ca1ea43408607066e19a40d68051222e0dfc42b839e81af019c04080570bea18243d586f9114a1e843488607066e28940c98da723ea39f455b80ed026222fc7a58aa28103015c0408bcd05aa019c57a8a610bea18243cf86d30c0e0cdc8ee831503e607f463486cb0c0203441648c6f054e0232040c05714c2019c70485f50c121e8457a86910c0e0cdc17191f5069603b40988e970102035c45f82c918de47741538ef281af19a462d848d02c1020645280678bea18243d586f900ae019c040814f02b2035c42c81f7041a2f7a0acc1f70f66308a0a7c1f7149d035e02b806701020d6c2fa86090f561be43d487550d0216cc2bf8e490cd247b402887fb06fe293c4578c1106c60aac2468653098e00241f2914c8103181c19b906323ea07ac040837881230cdc21840818c0e0cdc02b806723ea03b483181ed0586) (ReplayFast.packedGroup 6 0x45d483389de8f2b2a7454a8a3f108e294a3bdcaa71a5a305433ac2a70015154687588eb0ef623ac30487a70eda43ac577894d0a46250c3ca91af0b160a9c4ba8af3032a2bc2071c2ff089a22cc0718a010405038e071853a871f44a447b912684bb1fec44340e385fe0bec19b890b215611344598eab03ae15d4071801709c622e408b893f0906179c01783b30b1218ac2f786a7028a220c19d88650ac609e44f28675070e0a742a885bb0f0e1b0439e877704ba2bb41c7902519292bb66a781511a9115465538bab0aa234b233ac2790ac6157c33a8b7917c6275c6458847192919d65538cef182a19d468648838c121e8439e8af503160e1c14e8aed0b5a220a57ac6090f421cf4576888315e718243d487550b5a2bbc1538af1098a2bfc2508afc95e348ec56e4aef9b4a253430a861714912bb6577856f15da25ea577cc9d192640946444aed8ade2bf45608b0115aa211c57f49c98ade2872459c69d1e59005e0f481ef002d13f610189bb0bb613f2424c2ad201d11fe02882d11e8e17b423f47e78c021f9c23fc84910ba22cc3d8872f08fe217442489c9102d2bae1ad835717a1110622089d693d730dc4f589d68f1f10744508d9109da00ca1f9c13507e50a260cc82888b7b130c3c785bc92fb25f46064ae38c2a185c4d54adf9e6e15a47a94389871233ba451c2e31cfa0bac0568fbb10310b465f98b8918862c64670837d05a1074e6138b41128234cc0e98d408027219400985d2904b228c41249bd89ce00744de4ad990da337442e802717e62e24621837d14712af655e8c66942b33f468c890f1a59284668a8cf7121e349a498c8651a7e340c6138ce11a762efc1fd840b12610fee6138941177e0fec68f46e185aa04d4370481798e628540c98816920346e43c8447f88fe24023b3c85d0ade17b43cc8767005a33f45ff83191a011cde39b8af893d331c46128d1d19be42f450949c991320cac50889e8900b22644028193065511fe4e480f5188511ee6098c5d06be2ea21e4c47f079245bc0568e4108f52b365e5819918192afe67b8cd71e4a349a34cc2d50d312af660e835f176529be6338d39183a2ecc7198b3491af235c69c4a618c2a185c5e345618ac2156c2d58f2c90432244410888894ab180c398832694730d6c73b8798940f007447c432b91660cac5038940859b025405082cd00c524c616a86e506d124066268e5f1885239e2f68c809047239c480473795a224c459746a1993e2de46458737192911e630b87ec88471a840b5d213096212444118423055e11e46bb816a9403176c2cf49eb993e2f8c5bc86051915256608e88118c6602ac408441b883633da4abc6131abe35746ac85b51a8123568d8812890bb185c3098c248363064c0d8423f847e18ba402ca0113d61fb2051c9b7142a26244d089c91b8a284a031c0a10146201446a885d12ae25642d88062925324a46334a29982a0d7c5d549e99d0627a41954a239a4e345467b8a090e6e2eca50fcc27142a31cc5df8d030c0a34ca085c10b0475286e791862e9423064c4f54147828e061c3194a078c4a0cac37c8da715ce0d7c56849299252349a4f9c143030e18c24f5c9b706be26824f4c193131127962b78cb293bf365c7448db502463b124edc22b109900e601c924892ab18ac842855a91a721344698dab12aa079a46cc0df092223624e2c5f30be2321a4e0d0d30c1126f62798fb4937715cc2ce82030b92176c8fd859e9373397c671498da10a18ca445c88b0065210625d8840930b1bbc3cc451389aa144a4aac5f11e290a5e24782969267123c2448b0e8b9f183c44c85e90ff6358c3d187910c2a185c4278bc71bca2b6a073ccbf137222644c685cf0c123d5c3d0893301ce26140488954931b2264307884d0f4224cc073898c9373185430b810d1f9230124d1cb9b121e2e3a4c6cadf0ade306a086c6170c2a213c56d8bc7021a30024c2cd250ade2ca24c0c6150c2e2f5a4bec35f17452576606921117952556565856f1761218e47585e90c2e404c5b38c5318d6312c16a841310c5253e30b8b7291b70b5426a894e919f2fc4467842e81cf15b407388db15ca47b456745cf8be217d45d685cf0be217d48098bb6836712c424888c5036506760ce8348929327e44f2879d13dd236e0cc88da926b12344bf4933926615bc2b88c6492672bdc2b68af092632b9c4c48605163d24a65048bb3183a181467b49218ae22c0248bc57115d123e61a582eb0a9702ac2a540a9832602a247bd0cf03cd06c66d382a903611e2e1ac878a91d348bc07e42d185520b4246fca0919ae345460e90bd18cd233e5f880f5136922be4578a148fd31fa45a0856d166922ce46788b291b715c42b68b2c91b348bc8b7847e91af30741138b34919f0d541ac8bd0919b33840168d0291930d6481d48b395ce0d4c57c437d99be0df45f943c19166232469d426189de09841e048cb98f215c457d48c98ada32ca424c48f0912331a2accf2b1091129e2bb84a70ab2156a462c49120d523062f585ed13b522fe0ca819318bd22d60a4879a916715b465348af977e0424681444197c62de464a8441186d216617182ed04c22162452c5eb2035228e4a58f211a79174e88785d2911f475c0b3488da1d62cc43d68d091e2a23a2445c3c51111221e47588830c12203c3d0861b0c2a185c15f8c029107))) (q (q (ReplayFast.packedGroup 6 0x1fec1c7825c8afb15f44e544b39f4e3e5410c8dc6801f04ec07180ed066e003c2ee820d0966113400e8d63137626f42f7863714ee329c640863f0e5a1d841e48b0a8c7f397c64546379ac6337430487a10eba1ca431b863f0dc22c1c4df84d715fe2c346a883b115ad1b860ee8ebf129632a231fc9b918f118de6b18a691cbe299a2eec13b0a751306244848f14f50f2675f8cac827704ec1e4845288fb390472e88108793038c17b83370276106429a83b5060a0f240b08a7708d332cc6568b0b06330a9c2c585bb0f0e1e243b9876b063246bc5aa43c991d60f246c989431c2a3694304858b0f4e045c3b691af15810f262f480ed03ce22241d9860f0f421dcc6d4884d121224f46d5822f190e2f744e88c99175e130431f424f821208a60fe824e83cf43ac42688e3045608a46d5863703cd04ee07182f71c5e0cdc22683b50a6a139c40e8e4102760abe23481611966320458586e117c6089c157872d00fa322a157c771022a32b209dc4b109220f24157847d0bba0fdc09d49e180a2217443689e106d9272e66e805110ba2b644bd802714de272c33aca1115f113fe27f8ba083a719d46138bbf19c20b542f681d28ceb28e457c8c6d17a219d46384a39804e0b241568d670dd128a61568d68915b22b42b78ac115aa21e457449c9939229d2005c00b157528465b48c6d189a2f4416a85f909aa435475f49e1854a27840cc8dc30c1630824f0cc1513c234c21b6c89915a22b9c57c836d165d073e10891a3039e167a11dd211093e461a09bc59d09c624fc09b823a905f2eac696882f182925ee0288ae11572299451380270ad625ea11dcf2d240e08ea2bdc57b120928061528ae493ef01445b48c6d18e646bc63846e980a221747a3832b0dd20664514858c88f3203c4fb8ce11282309c69985ed08f127de40782ad193e06641bf8c810de617b43f98be2919f29944678aba93cb135443949cb80a2451444c8981101607748d389ca93c334b41898d2685b7066416d457d8afa16742e491f9217612ec8c348ef9132277c02890eb10da30dc8a28ca7130217ac64f8a770c4a1be447749df8ae6167410185db0b3e156c8c383f5210a12ec01880ab04751ebe6058bff182a12843d749cb93963092405ca9d154e2a54250880a9397272c5de49cf93963092405ca9d150e28fc4058a52904f26045f18b79139635cc4138cac939734742688d3c930323dc513497b95722a1c51f8a53044e17b451c469990ca31546338a6515f22da46368c4d17a231cc20985eb03ba1a624acc9811ead23de5688b3b15ce134459348cf954e2a1c5138a53123e17b42b78dc288f72cb423d918080172ae455a8a2714a6247c00548c7998e2e2466d8a8717e6134609a882e832f066469840e381c60bea0c6c2310319045e15385ac81c7045c07183371142065c22984b38962124426884b3034e1bc4319446d88da18b2446cf2d1e660e62443c57b1107096c2294197822e038c17f88a1110608c422984b104b6065c40e813f22ee446a0cbc197096245dc4634883822e038c17f88a106f2114a1ccc49b070d0de6281825a822f01cc0388095013e01ec0d483370a81038e17f80e3022e0de429a839908a521163938c1d0e7628423e9c7d313ed1dee698877b142513f60eb84fd04f10e6611881450d4e083427e91f713ae1b9c65843798a6a114c0eb820d1ac613f447586090f421d74394837907321af44e9894b139d0e6663e894b18f10de64e586090f421ca43ae839901ea0de21ccccc3129633021bccc751cbe320a08bc0e3022e114a0a1c379199d045e29d80e305f60cdc1b982ff1d56075c7178117073211a41558cb3103a050c44186e1941e26dc4d089f70dc2262240ec0ab015a20723e9c845198d11a66b188eb195e18243d0872908d22754265c7d30d7a31fa234c8eb0c121e9c323876d0f421ca4875852315de3d5c44f8943235e162c26589750d7a2b1a08bc0e305f60cdc71782ff0aea18a425a85890b563cb445c8117005e0ecc35381451ac63aac0eb846913ae32044418845184e22bc09a80f51cc5220e640884511062b4459d8ae7163e289c0fe8109026a3ada441ca770d7a0a9c39686af195a408c5bc4845953a2e8468c8ceb03fa0424422480f93ca2c2a234c8eb01d618243d087a70e521cf4323880f08d227844fa86c51369203e2dd829d099e0e1a234c7d308d21af465d44698826233c09a84688fa733a403e8cc4899716ec1538aee896b15d449f8f2d1e66026c31984cb070d03ae075897b0ade2752075c0eb15fe2c342cd8afa81d715bc649860d18fd038e17f81d7089a038c07591430a6a09e6651838f04f2275c6538c9f0f2a1dec25a875b129512d636987d3174234646058ceb05aa17e425a47d38e662de483a8c8a8ef730946808bbd108e347213ccca321d623ac35f894c81d7038c17d8337089a0bfc0eb830501d610643e9833b228a158c13c81610ef6469c5048d15183a33dc4238bb28fa743ac4758609111a1e84407875d1a12252c046c48d011903ae07182fb066e0c1422682ff03ae03ac1c7825d071e43ac19d8161194e135c45240eb85f60cdc0718399060a113417f81d7002e120c44185510ac609e40b089d70ef603ac1538794873339ac4ac40eb83d207bc3e980eb0731220e0a18e8d10210e660f481ef0fa61f5c33283990796) (ReplayFast.packedGroup 6 0x2ad451f8a53152a2a1c55c8a9d09b6102c439404d809a244430487a10e5219ec6a88b228053037c00780e305f201240eb803101da00a463b80fd1ce207c40e4859f194604dc19d885d19ba1ec43cb872f0ec22afc7308cac826f23ac6518c77009903f64288887093900a6007802905f2038c02480df0a6a224c018888d03e207242cf889109f9037e007813701be2452026c04d1019037e07e813701c6003c014803101da234406f825d197e0cec1438f4721d6174c4668b1919b60c6466f425d91d617a48758cbf0c121e843d387a30e521db41508f5709ca364c4a18e151aa2397c12e42a1964a354458b40fd8a7604dc0188c770052003c07180ed01fa0cec06f828710ba203c1508d01005a337a150c85d101e233458583190ece336a143cabb144e1d9c543424f901e11a207ec137006231dc071800f005203b447580fd08aa037c65786090f4e1db41278d93113e250c70a837504bb136c150424f9eae013630b8613009a2fba06fc4e301bd03f609b8031093a18a42b2857501f904de09b814f883214ea09bc53b029e00a4018800f087a038c17c888d0d6a03e42c780490032199406f847d026e0f2c4eb8cb10cc219a20f3c383065e0e120a7c029001e00c421e80e305f2075c00c814f1126097444489051122153c1c183850c66126c3f1414f805200c400782f901c603e402480190cca037c18280fd026f140c48240fd83ce188c2a840df8aea0e0c2af8384805300c400780e301da037c07e802919ba04dc0a78027031a093c14381cf12f5093e07e802901c603b4007803101be04dc0a789ea839f2784537418d99ba319c5328bd11886185c33a414f913201441438c77029e23ac30487a10e52365448b82bf03ae093a0a7c05118ee073c2ce88eb1132053c4a2894f1ada35946b5850f009a2fb20a7c8cb0c121e843948e5f15fa15c464241378a7600a607e80df0062003c07180ed005204dc144814f03190a26028885d18be2da46368c4d17a2310c1bd8c70831b01448b0802712f622640768213054a0632109c05110ba2c642f6836c831b21740c685ed005a41245cb835f17fd06366688bf317120df4144402981da063410980291e8e25ec1218c6d15f231cc18c8c708487009c16885ed0dd1084e076818d004e2264407821318be31345e88c430bda3ad4792421381da06344678027113211e20c6c051005223ac44c8c77031a084c7ab8617009a2f0a109c2c904263d5c30b8d6914522802109c6091eae1e8430b85d50e5210bc522418d91d627244568c35115a18243cf87ab0da61be41099117033211ea07ec0df0062003c07180fd031a450c4f54241835a3a1c2158ec6831b038c007803101be03f42bd80fb1132014447582870b3a15cc8c3818d093e172414e8241048630bc127cf570c2e35845208bcb03ba2b4a121c8eb113218243d0879f0f561d7436986f906fe3a1c6de88a91d7e066428842418c3e090448b8c571b7a18e46234241913218243d586f906fe36f40cc892081fb14ec05bc2c91b2203e407e805110ba3d1c50f873704821aac3eb80b6848330dc89488050552359a07ecd91111607a41da40df8062037c07e82410afa23ba120c53501bd04ee0288bbd139e31c207ec0df0062038c8a180ed13be04ea06fc0df0062114a06fc53b0832038c21c80ed1c4e04ea018c031001e113448a4031801e038c17c8049089a21d407e803101be446a018c0e30062003c17c844d1c5e139c1208535055d09062718575096a158446e88b8845329dc11488f715f108a64328a770592203c61b82a51caa3cf46b3814b065505ae0b586090f3e1b4c10988ad1eae28a4530421395ee2b9459c90fd159d05ae1d988990c121e8439e816b127e16241098f57022e213a109c8ad192631fc3628be082d718243d0873d0d820ecc1128e7f0aa618cc24f8c93229e3222018ce2f01c600c4076816b0277014422040318aea096c2ba84e3001e038c17c80490ac2392427389371172255473f8632801f038c09d800f066e084c2ee82430b7e28442e384531946022417b86b501da22244488821076600c42f7824114ee1b84114824f15a22cec5738b1f13120b540fe819502120c5409486810dad093e0ee8cb109ae093c113854d0eea1d7c4a5424f98422d544db824f17fd08a65978bab1a5a0e2411446e19a6a33dc5d98a0911ae07f40848ede8b8f171c22946bf98ee328c6d28ae11289171e19b82430b7e28444758ca3111224141d986090f421e7c3d487730da61d54370882d039622ec2888e1b0c4638547ef85890d7e171c1c346bf83164724262451192fe2cac58e8ac90a222b720e5c6090f421d740ee8ebf0d7e072c4a58e1b1a5120b66518da3224e1c4e440884c8dc318243d087731946369457087130dc2386c551882d149528462b989cb920a114a121c243137f450c22948e39446345409a8c1c8c7f18fc4b9467ba1d632fc6d189b9196a24448e5424388a6090c33d88ab8ac6329c53b81dd04f11dc66518770848723ac19b821305ee10e43148d8b0aca09e487587710f2a077411582428b832bc426f84c4848715942e385c11022090c26fcf5715e2065426f4811a0ce415c3194795a1d6368c3704771a1d6369470d8a6c8dc3449c426463fa28a1e545534637a2ea0b0c455919c871f368c046884c84273ab41cc821284bb)) (q (ReplayFast.packedGroup 6 0x8ec2f5813504c231b41278c4c84c3066436d425d8bd62ad454a824f89aa21aa11dc2d51a32315454e81fd06be08a60cc83da83ef317c6868aa7026a20ba0e7cc2114a62d545e88c1503fa066419b81ad05f23aac7b34137801615e406f81370c52219c0e741c997322d340e48ba8839f120c32688eb1c92073c30487a10f521cf43aa81e703ee1cf441c890f191107de41c8c9283cf2f5c30a81d30c6a2f520e9d01317c1073e24188eb0396120c47586090f421d740e7861506ae404c64e41cf9f5e075c21c82fe8397300468583570c2e3d8a0e4c61506ae404a09bc8eb0af23924122813703c605ac0c6c1e311d618243d087a90e7a1d540e48615090a25342b6818d16b6243c5a1418d831a243c11d8b94831b12140c641c996ba2d2c246823b10722e7a0d0c8eb146628ac518848503321284472416b973218542448f570ada2dbc3668ba8826f23ac29e8137012323ac0a286090f421cf40b581a1012212141ab890f10c6450c61541a18122485c1ab8863228630b20b5c8eb028a18243d487550f421cf490c816b0c2a06845e2863520262f3c8a18bc0834323ac30487a90eaa063630a835b033208ec80986a517f905ae5e3835b033208ec4248c08828b23ac2f486090f421e7c36e86d3028a05ac0ac8c59188a13546f6416b989e43f46834145a43230045e4861506b6404c609914317b104de073810b14924864520887d148d042e08584850c2e18243cf87ab0da61be409b835306be23ec8f6892306ee404c0dd81a1200904de45b879d14b1042e0488a5a81cf17a454b8a4b15162a8484f86150826236a06fc8eb0016015c2bc8e4901be19344338c970c121e8439e80e713462d3a073c5e90c1e1e843cf873d0e66325c0738c8d121e33d44f1820481cf300c5fc9075135d02360468a99149a2a3451b8a9f108e25b206fc8eb1b42020c06f810b01ce0b545e58acd0d1d042e0468b6102162e8a073cda101ce18243cf86d3062207f47cb8c6081cf315c69088791819037e04688eb01be039c5b0810b973621f45c740e78c121e7c36980e70216311c1af8bf882171ea43aa87a10e7a128482e895d06be07da073cd0f180643f462840df92fa315a041ca99149a2a3442f8a9e809b01345cb85f7177101362fc85fb19f9003e42f8d228017003c02680190106002c01480df08a502de05b896c81bf177c8a189191c02079c355809b0132042a014c90b08a5002e0418453001e00a40058137009900a606f80830052002c45540df8106003c005804d01be039c09b8c77194623ac2f486bf0c121e843cf86d3028a072c45d85111c36227c70a832915f905166d18712826f00642ef8555092600c422c40e78106013400c800b001e114c17285df0aaa124c445845881bf003c169800b010600a406f8cbf11d617a4073877081bf013400785df01be214a085c43d1081037e0078429005243ac0058ca311d6020c2ef82d30bca0bcc3b8843b090618243d0879f0f5209e43b986d30eaa1e540e581df0a22386c2918f1109be17044a184d7098e127c7fe862d0b12151c22e88428107002c041820d0a75020e0268019001e177c1dd800f1c2e020c53b800b0bca11342ef8f1305ce0bcc35389d70fa62c2c65383c90ec61cbc35e8c808107003c70b800b010623ac2268cdd05a6358c06f80e7a1d618243d0879f0eba1ca4073810b15fe2c3432184d7166d042e0ee8ebf1296274c68b86bd19b1039e8758c7901c726e4071840d0c861af450284db1405038e07a89ee81bf23ac4b186090f421ca453386bd14d502de53f86bd1531020e475800f089a385c00582d309b21fec66e8d63010602dc4ac86090c36227c4a187a109aa433c3c981dd081a102c58d40b78ff6368c42b8f568107358c3fd8da512b10136005800f0bca0134041805101be038c24a86ab241624644bd8cdd004e02da071c00b009a037c29d91430af9037e026820d001614ea041c04d1132002c00782e50bc6177c26c8261094e01dc1e183bd1232042c7458cdd0b12020c65f80e710ca1fa434c89310f162602041c749009b01340148082816f073c0c6408380a227aa026c00b001e385c0148051194e30dc53b898102760a940ee830717c500a6007800b09b214ea005c00f0bbe002c00c802905e20eea014c02908a6003c00580190bbe0a6c018c2f3077500a600783b5001614d470b844d0bc614142c082ae8017003c014803103ae0bc417a81ef1c5e013402880830a6a002a026d1ad10b100c62c089508053003c014804d03ae0bc405b853500a200c4005c1d3001502de00785e30aea01341738561235a1f5c1e28145005242ac17a82f1035a1502026c029001e0ed429a804d12f6014405b80ed04860a2205bc337060101362f19201006300c445082f3016d00c60288a77049e04ea014c00f05ce385c01482f50062014447687d7009a14d423f404d892e480a018c0292156003c17881d705ce385c0a285e309b215d42b08e490c52120c114848300622bbc47582c9113205aa018c8eb059222640b589c88053003c70b83b500a229dc4138c36801f038c076800f00620be40eb804901be00a48a191390b7e120c459853519ba08c444981f1084e07240e3859f0bde43ac026833b10da04dc12e828789ae406a12ecd01177a34c466f8d3d184a347420589e4826f211455f40fd954e) (ReplayFast.packedGroup 6 0x13fa09bc05116f1037e005809100b2023405381af00a2217457581370d16063406f813b0422238c2b4816b0bda2bac3d78bd0842314d4046413780a22bac5f1813706be30da0d7c05115d62994405815f8d1629da053c051009a40e415d818d220e17b40538b7917c632b461b84d11929029e028885d15722ad451f8a5314ca2a7426d82d5026a176437281ae811b0244028804d10ba2bac02c800b011a009c085827719ba2b7c05387770ed21e1c4fb815f17722ef45df82ad0901057e028802710ba2bac0af8c2517e6309c2f6856704b9042e026885d15722ad451f8a53152a2a1c55d84db05aa102c2f687ca811b0164048800b2072023470b84b109220cdc17c82fb03d623a2046c051241e22c4026885d15d6063488385ed011a04ec6568b7915d6042c16a8aeb03fa136c354877d0b161b7c1fd410b84223082046c05115722ad451f82d714a50166048800b00ae023411481bf0afe450c72484830926016416085cd11c616240858b79053705143bd82610fe21d0450a414598422d541308c2482172a9c0a28a5280b3002c11481bf0926120c2bf8e4922860234026809110ba015c57580df053604ec83e810b0bd6016426b82d3054205ac5cb903117410a866108b5517fe302c20986d88217042c60e429b94a60514557415f8bd62b7c3bb87910daa1bcc3b4875f13ee057c412425d90ba308461287b90423309c4c291ae814f029c60e420584223aac91640a79a7234ec69a8bb3157a0c5a046c00b00ae024402888eb0c9a113411481bf0afe0c3416084830b9a1624053808d04ba08145b7827905131fc46c44279933a2e745c981950e6908162f486090f421e9c3b687f10b32229c1028d1684c3135c48387c284bb23ac5b886090f421e9c39e876d192e09743e289cd19410976679890f1a21023604686090f4e1fc453940a7845a09745a68b491316029c5a5425d97b240bc3d3879f0fe21ccc6038bfb20ea26ca116cc0d17f226bc0538c028453002c0c4c0570a75056630b815786ae253209bc04d05aa29dc64f8cad186e07f411440f18bd218245348a710f42102c8da40e78c121e843948a8d00fa25b2048c00b012215e44418091001604dc0ac80e701e2238c66e80130286441c65f886506ae055c36a876903122e5c5d08bab177e243c2b6904483130d5c026886505aa0624116825d19fa2154681425d90ca01341ab82d5031204d448784a10e861f2471684f70f6108b616a8aa71a5a33bc0fe84d50a2a0c5422187c88313346442a8d1e82af013439e8a1509aa0ec45cb8ba1121e2eaa0a1c04d220e336c6688b89197a2794663401390ca337465f8c0b17fe307460a8bf3184e12842b6815300261e6c0a4800c81e3002c048813702b2039c0ab80f111d632fc30487a1028623ac30487a10e7a1ca430b85e906ae404c8eb842d03120ec45d48b9f121e2e520c4c4d509ee122c6954143997e1cf441c814281e314f4122808391d617a465f860901061e843cf87290e7a1b4c12789b90e52407c21680410e7a03c40c481c193462e8a0c4c2d50312452c16a83570e521b7421683b107220e84381912d04ba04d41a281c104590976687891b09b9093e6648cc1121e32d20acc1370122002c2bc81bf0b3a127425184d90b92080c2ed859f04be45620abc137012223ac00580e703c632fc30487a10f521ca439e875503ee08ec21780f502b22b8c0ab41599812304c5fe81590e69055e11d8157202508ee20691e882af18243d487550f9a166c0ab89ad1356251c4d441f7997e2f9c5f28bf117d2185431a856d2395078e65f8beb181a300c5fc840b162a23943e6815982921e7209bc0910e9204dc0ac8cdd17c6073c0e9cb7905aa0134883886513ae074c64a8cad1f3a1af20e9c04d19b632f4543841506d207f43258314839f013466b8aaf1a6a33dc5d98a0903fa0b5403e841b0e4e1b4c18a41a186be16320c6c8c71885056609b800b039e23ac09b800b0af218a42418749031a185c0d084d903c607dc0ac41a1831a185c4758137001615e431484830e9206840e981e383c62dc47ab856d16ed074e0d0818d026e002c2bc862909061d240fb81d28343002c04881a083ef0b5430b88eb0c12381c431879f20263d5c1af86d31956422c3b741d3831a04dc3a4815991d618243d086dd18620564646418d826e002c2bc862909061d240e984d9031a2f6a0e9c137001615e431484830e9202445ed818d034316743a485790b92080c2ed859f0ab6097c4c684e705fd06365eb86151c0e074a09bc00b01cf07b41da40918016015c0e7813705ca02446c8888b1141024609b85df05a6002c02b85791c9202448a28865009a2bac06f80e7021617ac0b58b9717422ee4209890f09aa41fa0b5c04d228a08ec026813502d60984626416b826a17ac20984a10f920d0c26a835f18d905160268a3f04ba2a72085cd15155e34d45d984d118cd039e575804d10ca30846058bff183a104c42a8203184d037e0fb8c148123002c2bc8e490a7a091406f80e7028a042c048818c821723ac08581a0828b06340488a4114921bdc52340e791d6039c0a281e302d5039e47580e7146904de0058579120a002c02b85791c9204dc4718059039f219c29d40598bd6219400581cf03ee093c5cb8ba116d2104c250813500b215b45bc86cd177d093e0268aeb03ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8a06fca271572294c21586491539029e00580671186024430089f301a2013411f8e2f02c2028e37389d68123002c300862f009a024459880670032002c02c85890b5e029c0518da31b260d0418d84b70162183c0d386930f4d029e2608df912660a5c2fa811681472cc46ff40918a56002a033c00b0d9601640058067012201344bd80a3048631ca051c97b1e8e2174013889904260b4412182a70bda2da45e88c4d18e2189416a822708161b1c372834504b205441b140938942170a048c69500a1023644c884d063a1be4086406780b2019c00540819682309c6a08c731a3e089c09a82a51e69019e34a80511e8e0b442f687e680b30164365800a80b30164026885d0676002c7a3844d01020dcc00c852b00ce238c8a2863f0ac60aac26b808383ba2292040c44d009a01641648337035a287c39b80a301020a9c45f8f7281032a9c51f8a53152a181453240798592289c55c8a53123e2a7411381351e690166005852f001611340268051003214ac300805900ce37bc03c8b310102020c04685f3171a32448e18ac5172646dc2428227040d02362f486090f421fcc6eb91c71a11020e5a9843116a102062fa8079166218243d0879f0e660204041848d0bea48ea041c7730bea17a40418d0909ae471c7ef83b108ae2c82041c3a715e1020690c85f521d62cc47ab87ad0a46364c0ee827312ee2bc483a8ada80f32cc4440838e80cf241445088890b0e03ec1df82ed0f1d016600586011bde002c226804d0a562cc46d28ae100b2019c50b8a3b147a28d4246824880cf002c226804d00a200642958b311b4a2b8402c85e90bea423430489270f421dcc033807900f71aac48c878e80f334240f984d70a9212141138a2080cf28645258067149d016654f88331519013634a800b8016024402c808d00f206fc2bf82c1090614d42e6858900f6337442e809301be02040e7804d0b7e1dec0a187f105361cb4053404d809a2de466e82d501060984656408399be340469e840b0105037e0268cdd02be03f2049c07b009a024442e80590016023403c853519ba0b042e685890afe40e415d910714ee02040e78c8101261fc426b872d0da20b54053cb9700fa2682049c2511a7a0b54041c1fd09aa1aa2040c145183901ee046800b00f206fc16085cd0b1214d4241857f00b20244475807b0126020430487a10f4e1cf405385bf010602dc3f881c0816f09e45d3408391d618243cf86d30f4e1db43d0873d0e52185c2f4824505aa020c3f880e3049d020e16a88eb026e020c2cc8cf900fa282a053c8eb0c121e9c0538b7516d606e43f8861717460d5c24540a78c2e23ac16a86090f421e9c394876d014e1fc41ab80b71036280c03e8cf0816f332488f8e1a814f23ac304879f0da61e9c3b687a10e5204dc0ab8cf300fa2812040c8eb037e0b042e685890a6a120c2bf80a7016e02042df822d0476059a05bc535058215fc5f58b4717da09842c485cc814f306460f8b510c121e9c3b685cd0b121662049c07b012223ac2f4800b011a01e40df853509060b042bf805915c2024c05b810b0276039c2df80df0b9a162405382d50f65039e47580e7145a0b54078413b94fe0d5c2b4894c82172b842f4874b148a292c523848b02a6290c2df8a4881272b8447585e915062aac5278ab1152228ec26a840b05aa254a03dc09111d6002c03c81bf09060234160857f00f6016481c82bb21d6173429a8589058a024c09d815902160a245b8410b8bd20b5430487a10f4e1e7c08587290fe2038a085c7a70eda1fc40858cd282b323ac2f4825105aa18243d087a70f3e1ca43b686d3026e038c0abc599195104ee4758a7314ce037c05b813b05aa28b209dc5e9014d02de26b84db1551029e32186d10e4e1fc405b409391d6290c040cb450c121e9c3b68bdf0fe2206c60b40798276020404880a7011a01640059039103a05840ab807919ba073c0e984b10922024c1d98b79196632b411787c1235d01e60ab885d0b0607b46c0825b241a441c4738079190201340be815916f105f65078d1906ae0fca0acc2d503fa136c35483b10b161b54457831482af30845aa8bff17e6309c4db91af073e01f2040c0590102114a09dc05908a5020605380590122002c81c8081120634dc63d816b1249042e26d83648103024402c80a7001640e408580811cea0562040c00b01220164053810b207223ac2c181ed04b604ec0ab818d0c121e84394808102fa2e2a0c6c1ed0b0618243d087a70e521db4040817d19ca46bc674416ba05e434c8d7415791d61dfc91d413b83da160c47582510c120b543d0879f0e521b4c09b817d0102339a09bc36119720c52085d03911d6042c48181371a6d042e4758bdf021604dc5a4898b0816166a09bc6090f4e1db45ee91af17c1042e4e08bf1168e46bc5f640a780b202440538a53150e123c1ab810a814f024402c800b0bd223ac09b86090f421ea439e875502761614829908f0906055c053816b0e321fca0b5caab10722ada053c58511d618243d085e903da1ecc28282d509a6029c06f83b082af2b845288a4b149e291c52485670c6a472a09dcc77148623ac5398f43247504de0059039012201645398f4311fe2b840ab8a4281bf10348ea40a7950629ec5408a7908263ff2046c0590122002c028808d014e037c5c48b9716aa2eac5b481370d16) (ReplayFast.packedGroup 6 0xd3417180290696247406d80fb0cca141431384f500a210a4018808901da0d1c74b83492346089419c83870316419c24d82c70ffa16c411e883f08aa200478d81b50bde127c6cd80e702c2275c53b80f103463ee4259805b12260e2c1d186fd0e0e0eb407e87750cfe235207ec115196503c689480df0d061d642628c9e81cf183c3d087a90ee61a0404880e3025204bc02d891301be3ee4259838b07461c0c37e87050e0e0eb41d5843f0212040c49e82df002a23947fe892e81bf028c06f40e381c623944848dab022a2742071c9fd13f627fc0b5899681bf04bc10b805b1f8e3f2c4218fcc8147085410d8dd91baa46cc6ed4091924e2394536405180160d1c1da853a80630d2c07282eb058e02ac04c8fbb070e18cc165859d089a281a014c0a308a601440148493037e02440f2803100160cdc8fa806580ca14ea051c00b069a014404881eb005207943fa803105c60aec25888c5106e14ea02ed1430a75014600582e30062014400580290062024417180bd1ce20d22028c337122900c6014800b05c60d34048834b027a1f5c01884950b020efc1e940318a6a02440f6805d00a200a400582e306963a5c1a6813d0fae028c06f8c370692075c0288a7716160b2489482251b3a00c441482990c26065c4ab40df83da0b24249920305ee275c61b81ad048235140c98f72814702441bc802880bb002c04881ef03d200a41a681b30aea272a007cd45001d00c66a2880f11ce2322014c031005208344df40298016028c018802901be161402e903700ca114a014c0290a75037e014800b05c60d2406f8059038a46ea06fc00b066e459a014c00b014600c413b82e3069246ec0e288f91c5e00a2053c56f022d013654d8a930f3a2a92018c00b05c6028c1a4804d0122099402480310c02017403289370a2e114c31484c90e490196171834d00ca03e421240a38e72002a049c83b129502468dd800a80b30b8c02c834a80f70b8c4288d8b1bbe0d2c0e280598a962022018c00b066e0164018807a80970d2c02586308063418c17191f5069209940df8049006210e424e407b80160b8c19b906323ea0d2402485351ce10166005833720c601340f6853a809b002c19b906305c647d41a481c511f201247388575009a22f4005833720c60b8c8fa8349038a012473888f90aea23f2026c00b05c60cdc8fa834920c6012473881c511f215d4018ce4910ea0d2a013c1c70dd900662d585a90161004e3bb86d521f9003e1538af88017002c3658019001e004c013868b014d009e00780a30062004c00c800b0a561a2c03d885d17c6009c1e08cdd00b2322c640840b009a2de202cc3c100b101ee30085790b4e039c33340318026003c00c84930062414c05340318032002c04880130062003c00c80570016024456f885d0146037c2f5807b1a6631cc4a087ec80f7002c00780a300263644049807b2251024e00586010032003c05180130122015c42e8adf0126037c2f58493083a038c8d381d707b20ccc1d98def0fb1037e02b89288127294c60a87b9184e30745e881990c81004e051800f0016037c00983570016006400780a301be004c883852b19ba238c34a8adf0126135c0788d1f177e340c69985fb10e503c688386950126135c43291450c0203c42c280fd0f2e0cfc2c4862d093e170a07ecceb17420b5484e40939a0234740498d3081e3441c64a8c8b0126327a009c52b0025037e00780190146037c3268c9513ae04d435040e398e22ae40d08bbc81bf003c00c864d17c5028e00588c30145029e1ab8be28147002c00c9039089a003c0518be2809b0b5402640a3a072320464a826b13ad013665884d7208617ec645400f80160064295804d001e1a2c73a80df014603c407185f5014e0d5c63b8bd517a618243cf87a10c3617a41948bde81e331dc07881c316e903c62fa8da91ead039e2368628801f002c29580df0146013465f800f1922039c07e835701e103f600780e7192243ac65f80f10c123d5c3d085690e7a34bc68d890f19fd03c65f8888f1845039e43d8d24801f43ac00780e721d632fc2f480f103920d5c3108b471696054c5a440f18bea18243d087a90e521cf43aa83570bea32fc0fb823b085e059c07a89b281cf188465f85e901ce2e8c5cd8b8102a62e3a073c5f506ae078a007ccbf001e15b46ff400f8e26159c6888cf3001e306206fc00b1186006481c80a31ac6006481c800b0d2a14ac05180df01ce0d5c81c8bd50be618243d0879f0be643ac2f48bdf06522f4a073c35717d62d3c4d7901f01ea3faa06fd0eb1cea2132051c0190016015c04880510062028a053c35717b500c66c8864d0c0222840188820814702440288d7d0c9a11340518483127a449c68485f509ae40fc0eb80d707b2180420f80fb09d600c428440a39bfe028c071902f014e1e843d4873d0eaa037c1ab8bf681c70d5c5a240a78be618243d487550f421cf405380df86ae079a053c5f30c121e7c39981650396042420982690891028e1ab822c8123180427485790b4e15748d185248033002c297801880b3009c66b8cf7141203d4016401980320164229406781ea10bc396876112960774593826b15cd006600580670032230c048804d0c0208fc06889f301be0584053805906823bc418d84b70162069c1c380c901c60f5405140e3879a491c44984e71056)) (q (ReplayFast.packedGroup 6 0xc40eb800f09d2014403281bf09921682032d0eb1cea358c66e805915d6406c46f40599c0e2132028c8990a5e0162007c0030c0600c40e381d7009a114c17085e70dc6008c269800b2032003c03281bf0afe0144264862d0b12171403388df13d232043f8872d191601f44eb4067938a18243d087a70eba38c427d87f10412274c3068c7c80cb008c29d400f8006180c44c889309e626ec00740598c06328c8758d6313e633742e788df220e27a44eb807920c220d40338b18801f358c66e87fb0b9e205c4328c3713ae29dc3bb800f0de61d92026c0030c060b8402c90a30099016e04c917880b3000c17088a11c76016428d883080b3000c301802305c2179c005853b00a241e402bc6030e620cb2028c4ef0b3a26348aa404d906214848f940438c0600de72186308047000c17086030bce406428091f08017000c00588690c06008c25686308047000c170800b0c062214196921d05d1002e00182e105fe0714301844700060b84005892b05fe099412f869508ca14ea005c0030c060b8400582e910d221841968d9f09d235bc04b400b8cda000c30182e1001617840188f2d0156008a018c003203247c2014c0030c06080c29d400b8c06286c2f34003801600a4001803120721934229403185c60d240189143041a16fc096869d140e367448e403185c600dc021891d0062114a021c03705c60d240e284531c5e1d240728058806f0d1c0a7400380160b8c0148349069a00dc02181eb04ca097c1c385d1009a17342d186f10572114c005834d005200dc02181ed03d60b8c1a4826504be0e0c1c3804d0ba2173437880b30b460ae41a5852f08e216242d9818b05ee18a413181d7046e3a5c09891a3044a0dcc18688030bde120c0018a230d42024c50940038c121e9c3d4876d0eaa000c4a487f112de02dc2cc8a0a80071abc122805100ae2394263850d08061c74390865d0d9e000c111821f04fe0ad2001c7830006016c0918e2280b7086415a82811c9d015e64b87f1193501465358a6d0f3a29a2026c62905c60d24119823706960d340268ffb093a419c23a813d08de20dc40c404d8ba2392448290671022200c30085b0808700dc0058029123a010c3bc82b308d5010e0058037123a010c07282e3069208d4229805700c9010e1718349046608dc1a582eb1b62228a01bc00b00520b8c1a583490086071401b804905ee39c443a83850bae15d448282c6806f014400582e30692010c751807b025a03fc04c81c5069604c4229804d0aea241401b8088809b07c405e8808806f002c171834900860144751807b025a183c3d386af0f460d1c475845301fe02648ba853d053a42ac0eb834b1d2e04c41a684f50aea005c48284830976467459e858900b6013410e82230e8e00dc0938823024a39bc1f0883d1cd901ee00580e505c60d2402180511d46024403d84c9230d024600580e5089a0b8c1a4804300a23a8c14e81d7068e0d2c74b91a3044a03fc8ba80991012050431e84e3005e179c1e385ef121a1624048880f16161f4c64089d706ba095c361872b0d7902466b180eb0c1e16b43d087a70e521abc2658a0d133e408c4b8405180520e1c005804300a2419c2e882e306960d241a68453012212ec23780bd002e39c2048c00b0086014422982e30692071424d823d025a062c1a581310c6218cc59e819d0bde16241eb86290906016c044c6a113ad016e30787a90f461d54026805b01122c044a38afc8113029c64e89471911016e64980a715fd01362f4804d143a29ac30a859480a30b8c26784cd0c5206740874043801600a41718349123a00c4021812d00a2201c15e8399047901460058029008624741a680511e2e124c02d87dd06d612e202dc00b123a00a4021853500a211d422a842905c600c409685b301da0d1c1a58e970692468c1c3818b20ce126c3fe823d01663c6c0e883d70bde127c315805b14ee2c2c65381dd1962252c3b1868111aa275a02dcd9b194618243d087a90eba1a04048805b01123b547d28fa91f5a3eac7c8828f02f2143c1f6408981be02240ee897f126a239202dc0a30966016c3ff8089a24e23944fc405b825e016c10c8f9910863e6a028c2e306960bac1638fbb070e18cc21c836a8087002c1718029123a00c4229800b05c600a448e8031068e0d2402880430b0e241434e88a280870144005891d01f610a41718029006202241a580db01da418c1a38e9702620d248d18225069a13d433285050c4e039c14e917507020a4431b82c3107e0b2c22a88010bde02cc78d849f008605844eb8a771616038c33e91db025204ac08181db042e043477488431dcd038e89486910ee603f4696835d22a5010e657860f0f421e9c3d487730d5e1a0407880430346087407187470207016c0928edb1dba210c76c40e39eba3d8471b8d531ebd010e6cd80e30206042c08a804307160e8c382865900c21d1c1104115822a1d1c6ea4115a27e085c8778dd11fba3f8c7f2816f0f79042e08581150086210c5da89d4822b37c410b8fe08207194c081811500860e2c1d186fd0df6045c11087bb193a32640b58b6e822f049410b86971dcd04560868dd51ae23262086c125042e3b92081c1030086042c4218bb51939042e7f382171be9040e78681251be1038e071812f00b6085c7b48f6b10863db2078c09114da06544b140e78016) (ReplayFast.packedGroup 6 0x154059809d013600ec28580610a0e193c32c90ef0df61c8c00785b30b6a3f6c2d88fcf0a7a05bc92f838d1f82155c7ea400f9fae031c7b380c91f8a0f8c02a80b3219610147ea84bd02223cc403580e8800b3d9c0788dd2800300047e98fd9000a3f5404c809b013a3f5c25f8f670d6e39340658fc507ca003c122825504963e4c7e086731b3a3f6c29e82830b6a363c2cb8720801f026404d809d1fae12fc7b386b71c9a374c01a804f01963f141f280b30f06197c33190db21de1c8c343840305461914252868d1fa100167eb84bf1ece032c7e280990136027435b8e4d1ba60f941c980050f06197c32d90db0df63b3c25083b6800b3f5c059809b048a09541258f931f82367429e83b90e2e1bec877871b0d0e0a9c20140019fae3f641f28fd3000239340738f670196374c7e28035000a3f5407e800f053e1efa002cdd3006a032c7e280051fae0f9405984010f7e1c7444d865d0f06091412580f281cf374c7eb83e5016613e4062c18b013203aa002cfdb018a3f146e980cb1ece01547eb8099000a039c3da871f01d743bc07540e7818a3f140658f671ba63f5c1f280b30b2613e404c90db21de1ae405a80e71dc500167b380691fae0f9405980051fdd031603480551fae02cc14180fb018900067e980011fb100e66e9889b00723e4a000cfd707ca02cc20080c71ece374c02a8fd707ca02cc38d800101923f141408fce8003000408d80ff08bd0006027871f0e3643bc002800100c103fe4308f3081fb374c02780691fae0f94059840101f71c6c0048fce81f33a6c7ea814b1e62036c6f940f38ce63f02078c45f024e38d474d40eb816a117c073c12701cd03a60608fce81cf447474d40e58bd615b43cc40e3854e077435840df8fc23afa032cc770906019487188f280cb23c465f8c7700061a2c03281dd01be3354153861f0b9615dc7c5818e81bf118463b401d8bfe0cc400e40af815e1c3206ec3310bfe14c4227801c81af11dc84240bd8ade465a05bc533000501be02a806f07d21c2a057c19503263172055c56d1201029e1ae8066814b012449b40a387c21eda050c0a1014625e204fc0ab013d028e15682a5130d028615382a5138d027e04c82ce812f0d448434093815e455a048c48f12c9023651a8109151502268739086810728ac0848a5881033f4c1f78fd880ff25c44ad82a912c101ee0f686ba80bb17fc170909b00ba07a435d407983760a1427840718c2a0b6a033c56f1f42465a00ec2e1003a426c02e81e50d750196246848f16210076170801d05fa08c41928f51064e02ac08c4063844a134c074401d803a01761938325023e447202cc6170c2626ca02bc2d300a317ac729404d86ba1262023c14920b9010e2b88082806f15b464e403381e6000a018c61502a500ae02780a480530d5c2e1402382e6351a00bc1690975003e05c807e8017181c001c0030c060b84005800f069a0ba4434802b10c20cb410580330062000c301800b001e0d3417082e9005621a4430832d041600cc229400f8016000c30182e1001e0bdc01182f705c203e452a400f802e114c007852f00063de400780170016180c170820d084600a410189bc805314d40074017801e1b2c00580030c06003c2d28017041e10dc85140178006002c17080f900ad003e007845300060b8400b80290016003c273803190b641641b840298006002c1708603065a03643984017801e002c001860305c2005c17b802386160c9a00bc003002e002c007802308a6180c170885b206e16044de4023802e003c2bb903708a5005e005800f003a005c011820f0526026c1584023801e000c00582e10c06114c40a911d0659005e00580031ef2003c00b8029195e226427380ed08a6236401140298006180c005801701ba138c29d40178a76002c00784e7002e32bc0018f79113203b4229885b004743ac6b18e030ba63202007c0230016003c07d80f90006180c17084370bce20dc0388095013e028408c86b3059e073417b85190a3d008e0c4800e802f46b43eb83b4801f000c0cd800b01f603e430182e1086e179c226800f09d213b4270842510de01c403b83d51b2201cc44c8046801f14ec001819b089a06b41708603001610dc2f380fb01f2138c332886f00ee3644470855901ae0234166400b8006002c747800f002e008c229800305c21084418851d00ad008e00b803103ae000c80c82e1006e24ac34a903910b611342978e751ac63374875805915d6237c14389e8802f003c00182e10086114c21a8017125606fc29d4017801e010c2298435083a00c400580032032005c014805d1132008a014c0032032003c00580310086114c20e84350052005e44c81ad002e14d403b889d23fe23842ac91ad01ae21340314043809a000c01b853b0afe010a026c00305c224ac01bc031001e000c2268037112608c442d8426806f00c400186030a0600da023cb31059206b40238a772252329c4eb8c37010217ac0d88b0a808f2cc404689271b56449c91b822a8047008c6538b0b195a32c453b8c3706262f8a011d0eb1946276c8758ca311a6213449381dd224d003e0078003009a114c40a802305c2180c2f3903900a213a4276834105fe08c40f8813f008e446c80383d480a340e4001860305c20bfc3a48893004d003e02684530046000c17086030bce134c00590190dc6))) (q (q (ReplayFast.packedGroup 6 0xba002c019199e15bc00d8c3900ca001401287910c2e00be0198be8804b17a42f58cd10a6e3322002c01b18722dfc3d1902f19a214c419a91eb040a0012010c019199e15bc0328ccd0c260d7400f8cd1004242345bf4021803630e447a8246803f17f400d8c3911ea212a00dc003003e333c53e82a500362dfc12285330a5a332466591eb03ba1f84891401b8036333c001801fa10e27642c480a88037006c1908ccc8037000c00d8ccf0ad6184c1ac837300ca007c4ec401b8ad6184c1ac837300ca008453e82a513b206b40c9801b0ec900860328cd11eae1b2c2f88cca803f06b40c98da700371bcc3bb83311ab5005e61c84f50a0e019453e801717d2185c1a98019199e039436990fd16fe007400140198a72000a00bd063001f18440014005866a00060078f670002008404d400180423a6c6e98ee3019e00047ea8fd307d2003c7b380051fa201147ec84cd1fae003c7b3818300023f541f4800513da02fc32786590a161bec391838d1ca2432c2c58455233e3f6a007cfd300023f541c9800f1fae12fc06183eb08021c7c00b90db0951005e00780210049003e7ec800f1fa200047ea8005097a3f5c01a8dd2801f3f440008fd51fa60e4c1f480051fae030c6e989ed0a16193c32c90ef0a0e1c1c37d87231ca20ee41ca84550b66162c7ed862b07f2005c029400180423a6c01f8f67007200041e8803c800300fc7b38fd100423a6c00280011fae003c05683df07ea3f640b884bf029202147988dd3003627b40278140801f015401f8f6700ee008474d8001001e0524798847701ae0f2c017801f072e00640a38467010d015601f8f671fae3f4400280011fb20f940b884bf010a374c00f89ed078e013e327845500c100960128080807f3f5c7e980051fa2374c4f686590e46193c38390ef017e013c11c80551dc600fc0c08f3100d6017c0ba8fce80bf0f8c03b80010e1609ec05883f71fb6164c1ca405587c601540028fd11ba627b432790c521de02fc02780011b663f642668111030a3cc413d806b02e61c2a02ac0211d3603340678098808b36cc22186790e2244c201fc0e11e4d00e60aa8e4c804b110c012400f80423a6c0c18187001e3d9a01ac9ed2282028a010cdd31fa63f5c1f18fd1004212f400289ed22821eda010cfd700aa374c7e88f67018600144f686590e4600847ec84bf0ced008601f80051fa227b4327870700421a347e94021807205b40028fd113da196439186550d36030c03280ed0002359401a8e4d218e008444a89d9017627e4203835b0ada00b201ac00513da196439186510cba030c6b280351fa500860cc80391e3e139c0028fd113da195c36780c300ca03b40008d65008a431c43a82ed048a225479882f90d1200840a6910d1f8200b47e285b704fa0ad202acfd71fa2374c0028001009e02fc4f6864f218a1a146f181ab1fb205a40c0817f07ca3b8c7988e7d1f9e017c069907702360d9c4d684a10271014e1c9806f24360ee413d85930a7a489c7ed403f9c6a3b8a01ccfd708523f446e98021800a00ec4f686510dfe00847e94009889e000a002cfd71ba600e40028f670002002426781aa801300240028f67030201a477181ad02460e0c1d28e9a807300240028f6700a601a46e98055000200147b3805300d206a401f808b011e0dcc00482450c5209bc1368fc5113644dc01c4069800a3d9c0c08ee30012374c0918e9b056640e487c403f80a600240028f67034a374c01f8055a1f219c474d801b02460464771403f8012374c05f83731fa60f8c02a826f0c523e4c133826d007d014e0028f67000206ac0c08ee30012374c0918e9b0566414c87c403f9f8a226c3648fc0807b0f3c314400980123f42012c8611dc50026726803d007e00147b380951ba6002412281330cc61c8c3db84bd22be060c0c08fd91dc600947e94009800a3d9c7e780951ba6013c05c806900024324029871d0e361c8c38a807300ea0b2c13d8291052a1d5c0048fc11fb605e40ba8fd90a863b8c7988ebb1fa901d60d28095017201a43ee80751fb60a3c3ab800902f205d47ec8ee31e6212bc7df4075899e0daa039c0051ece3f3c6e9804f00d200048af81690cde0a3c82d8fda80a71edc20184bd0b660cba01fcfcf00e601d403b834d1e623f041ea833d112d00f66e98e4d1f8a00f43808dd31f8a393401f803d8cbe1c5c38f8783007a363c122824b1f263f6c7e081c50ce60a6411e8fd50a7a0e3201fcfc51ba600fc03490db21de1a1c44d821b013a3a6c02480b31fa63a6c029802081673a6c02780cd01b2036c7718f3102e618647e9838b07c60eb4010868d074217dc26e85130a8a1da204ec0051ece03b40918ee30137060484d811c81333c9c771409587ce0f947ed87e51fb100160028dd281033cc40a48e9a800b02540c5800508be3f4c0408099061610a47e88fcf1e620be404d910d0296393204dc03b00d6013c7e280c10dfa008204cc18b10c2117a04ac18b024e3a6c22f82e10d6901863a284aa80b7002c4b9400f82923cc2000c00f1fa6000402d8f67012a027404d87e3099a41a202dce4d1ba63f5c1f180b3018a1c5c38f8401097a016c22a809902aa1a5c07c4035816a194437f864f0e0e00d41f181330d1a0554201802102b605742b7802c801f000406380051fa2031c7b380c91f8a374c7eb8fd307c6) (ReplayFast.packedGroup 6 0x379c1d483a08017102c00c857103ba00845db800b007217dc3b18b670e5e00cc7928b5301da185c02b82fa804307741538021017a1e1c3c487290d5a476479240238006022400c8023170e2e045c18b7b0ada17ac5b580251586466401a40258d162df40388413094200a45ac8033168d008e084801f196d0036001802f011200040028045089e019400d8007007e01140018019089e2304017808900020014032801b000e0034184830f03fa280c50689e713a215b4205802313061a2c4f8861500e2009a011ca030006113c012400d8006006422788c100ca00bc0028999133e266c4c7899307fe0ff40fd800d004625d475f82010eb6267439d906f22e5003600c899f0ada1a2c4ca80310c2a128400688b50059009e20588c10032009c5068983138627442b680330d1600244f884a10051009e20588c100321354321877d0e4e1cfc21780ed23ea002400e89d5130e1a2c48789f4803b135400e4025803209c412288c1004a00241718914804b077430b835500a228344e882a707ba019c021903b00c6282a00ac7290e9e1cb432387610032000c00580bd234a1312005cbb11d7e2eda003c0030bfa03440058019004a000c22780890002011c3a787510ea619fc32380270e520ff41ff804b000e404477f803b0812048c72f842f081e0122003c7290eba21dc01e8efd0252353402080070716193c32887070dfe1a7c3c683a10ada3c8400a85bb04a6078201ec4090246035472f8433007a207c1c582b68097366409780f5081101265478a31103e07fa023c0030112000400c844f004e00de8c984c4804f00941fe818b0322067c49d91d30a4e295c52f881301060a2c1ce84731b31006e001919300060064022844f00ca00bc2fe80d10112001400d913b004a002c0bb84c301da1d3c3a9875d0e52191c01e81d720c6009c0238f251aa200dc5478a8d1512044c1d3868b20de2892023ca2f150229fc53c81090ada011c2dc403d807a397c5408f2114fd011e774850f1e1d00f65478f21151900de7928a68804f29147928a468037006c010d1990005006e001844f00ca00bc00285fd0b7a006c00c90030f4a02bc7c240058006011406e8004803b15b413a40058006001419a82ee803735e41dd4013842e048c0db40058006006c044800514ba2d7c62c81fd0c220002002c0030a6e000c308801b0006009c01083530c2e00dc00c85fd003a0344227809700ca00142f68013008e226c0eb80488027000c00c844f003a009c010803706e60b24049809f007a1a2c0098b6e809300040fe8ba901562e8a023c9fb1a562e943fb8cec804f000c00d800f05c647d48318045089e17f402385e1009243cc2738875069e009a023c00323ea418c22785fd0149011629b8002806f00dc00d8aa0806f000c2838037146a0cc402e801c806f0dcc74381ad00160c0c00185fd01a2023491c40138c2e00142f68065006e075400982ad1a5500e601c860b03fa067c4cf403f93ba07f44c8403d8bfa1f5200ac5eb1fe90026001800908a20082004c9a90006002422789a68013002400c89b5002a26cc2b38059091a17b473c87990e9e00b439d800b007e26ac01e89770d16269201ec009003226d400a89b30ace123402c87910ebe000c053803d0b1626bc29489b0807f011c4a34009803226d400a89b30ace187402689a90012269c4d280310d1626aa00ac0150c3a18844d48009134e00c44d2906f1355005600180150a6e26ba00ac003001614c44d889a5002a41bc5714015934a135400c89b50ada17ac29e848d00061f7c3ed80e51bba02ac021873b0dde075c0ec81df12ee116c345890b131626ac4d385f90b32105c1cd85890b22410c85982d9093e005472b8462807b20d40054039854a077406f401386a6004a01acebf0a7e02f2005c0030a721f44001824d007225b4012800b1d0e06b44b0896b0ada0024048803d0bd6258c4b3807112d21a2c01a82c90645002e005845112e500f61ab835b12be00cc4b040398a6e016a012c03914c600f45528971033e009451e8a93021200fc542807d01ea42da01fc00b089e2aea01cc00b1576009451e89710072113c54240258016009455d403d88a2000a018c487006100e654985fb081614c455985ed0066294429b861705aa2ab426a86430e4e01f201bc037192d00d6050807e8043000c0108537181900860108bc90a62303c19a8a4b09ea03745a68205003d00865258373005e00d4606800b0042305201ac00b0a6e3052017c003004b14dc06e401d889e0072010c02500360082012c00b0a723052010cc1317920ab45a6856d0bd6303c4d680e3089e2b740328bd90d1630040c9861506b6456a00fc1fd0001005e18f850f125a1c3a002c00500062c4400b833100f6037200bcb7f003647ac00b8003066a0814000401b8a62000a00bc01f199e000c2968ccb0042332400d80168043007c05b8cce803f2dfc61c801f19920d6c0018005162229f4156802103da14a466583770dea1dac1da91af199900860028b1100060d7c5f485fd127207b4171804b05fd007e53e8c39055a2dfc0028b11000601942f5856d03aa2fa42fe862f0b1237ac6ef85bb199a08943c2401b96fe3aac8f5800f00010016032801b18720064667856f004200140198be90c2e0d5400f8cd11eae17c49188cca800b006c61c800506aa)) (q (ReplayFast.packedGroup 4 0x17dc16e801d133100560178019000617f43d28d790fd5004e6cc80bf031606440cf866b0dd60dbc29340119e66459c225400d817e0f8c01d838b03f207f40fa81630f1a142c38490db0c761c2c0778411032242dc217400b800a00bc02280030032113c032801b000e17f40688d9b0112000400680230016042400f81f9020204140fa816319e233ec1ff83fd22421c2c86d83af0f8e4042005c0030032113c0038023011200042fe80d11b36002c4388b9517222e3c1ff83fd16da00440b9817b002606447b840138eba1cf475f8781158a1a2c5c5401183f643b438580110822436c00983ab1bd1002e0018019089e001c01185fd0016005400b8acf16ee1a2c5cf81950d7a4224250872916a61d3c3f7921116cd005e20585ed0006022400085fd01a215b4012842d1e4a0e6c0768121024600846a18de90e9e1d4c3a684450eba191c0de8301002e075c2dd8b331cc20a741c18b62804b15b420585ed00060224000872d0e4e1ca43b086470e9e00840c5819f024a24ec6a18de9073611140de80170b760a7410a8dcb1cc22d8a00bc28d002d008601b8002802b2b2c5b8868b173606543e7400b820e000c04480010bfa00640688d9b00162ec443f8bad07fe0ff40fd87570dfa0084792872d002a191c09287f90179008609180f71bd2) (q (ReplayFast.packedGroup 2 0xf8c05f8219042e3bcc76b80111dde01b41428015247200240068f070a1e0fc40c889dc801b006400185fd052a474c77d883f059205bc29e824500f100260018089000217f400c80d11b32086477982171dae00447778285037601b405f8eff07c60e2c6a68d4b1b3600346ef80130a16267c4c980090056) (ReplayFast.packedGroup 1 0x308a2003c00185310016001401780450006113c032801b000e17f40688d9b0112000477e8eff1b32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30980 : (runProg 6 (evenMask 217) (s30980,get4 s30980 0) p30980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h95 h100 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30980 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4038 u76 76),(R (R Z7690 u28 28) u99 99),(R u1 Z4 1)⟩,⟨Z935,(R Z4887 u76 76),Z935,Z935⟩,⟨(R (R Z2052 u36 36) u38 38),Z5559,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6887,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z292,Z4348,Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5152 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2347 u125 125),(R Z5715 u38 38),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3437,Z7062,Z3437,Z3437⟩⟩,⟨⟨Z496,Z4584,Z496,Z496⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5261 u38 38),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u116 Z2590 116),(R Z5812 u107 107),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3635,(R Z7251 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z736 71),(R Z4778 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z5467,Z1649,Z1649⟩,⟨(R u126 Z2815 126),(R Z6733 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3824,(R (R Z7446 u28 28) u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4156 u84 84) u107 107),(R Z7834 u104 104),(R u65 Z25 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5065 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z5579,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3192 62),Z6905,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4396,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,(R Z5173 u84 84),Z1187,Z1187⟩,⟨Z2402,(R Z5738 u38 38),Z2402,Z2402⟩,⟨Z3495,(R Z7118 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z547,Z4642,Z547,Z547⟩,⟨Z1387,Z5285,Z1387,Z1387⟩,⟨Z2652,Z5838,Z2652,Z2652⟩,⟨Z3694,Z7301,Z3694,Z3694⟩⟩,⟨⟨Z778,(R Z4811 u76 76),Z778,Z778⟩,⟨(R (R Z1735 u36 36) u38 38),Z5486,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2856 127),(R Z6761 u68 68),(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨Z3859,Z7506,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4196,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1074,(R Z5102 u84 84),Z1074,Z1074⟩,⟨Z2206,Z5614,Z2206,Z2206⟩,⟨Z3326,Z6940,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),Z4445,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z5211 u38 38),Z1223,Z1223⟩,⟨Z2469,Z5762,Z2469,Z2469⟩,⟨Z3528,Z7182,Z3528,Z3528⟩⟩,⟨⟨(R Z647 u78 78),Z4684,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1469,Z5310,Z1469,Z1469⟩,⟨Z2726,Z5869,Z2726,Z2726⟩,⟨Z3738,Z7347,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z830 1),(R Z4832 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1903,(R Z5510 u38 38),Z1903,Z1903⟩,⟨(R u116 Z2905 116),(R Z6794 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R Z3895 u76 76),(R Z7568 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4316,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1106,(R Z5123 u84 84),Z1106,Z1106⟩,⟨Z2313,Z5638,Z2313,Z2313⟩,⟨Z3378,(R Z7022 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R Z4528 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5230,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2535 121),Z5786,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,Z7216,Z3594,Z3594⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4755 u76 76) u84 84),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1556,Z5437,Z1556,Z1556⟩,⟨(R Z2770 u125 125),(R Z6363 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3780,(R Z7406 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R Z885 u26 26),(R Z4865 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1981 7),(R Z5539 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3996 u76 76),(R (R Z7605 u98 98) u99 99),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4130 u84 84),(R (R Z7713 u99 99) u104 104),(R u1 Z12 1)⟩,⟨Z943,(R Z4892 u76 76),Z943,Z943⟩,⟨Z2083,Z5563,Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6891 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4354,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1145 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z5722 u38 38) u107 107),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3445,Z7071,Z3445,Z3445⟩⟩,⟨⟨Z503,(R Z4596 u107 107),Z503,Z503⟩,⟨Z1355,(R Z5265 u38 38),Z1355,Z1355⟩,⟨Z2625,Z5819,Z2625,Z2625⟩,⟨Z3644,(R (R Z7258 u95 95) u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R Z4782 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5471,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2825,(R (R Z6738 u28 28) u68 68),Z2825,Z2825⟩,⟨Z3828,(R Z7474 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4166 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,(R Z5088 u84 84),Z1041,Z1041⟩,⟨Z2136,(R Z5598 u38 38),Z2136,Z2136⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6918,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4403,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R Z5178 u84 84),Z1197,Z1197⟩,⟨Z2423,(R Z5743 u38 38),Z2423,Z2423⟩,⟨Z3503,(R Z7134 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4654,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1391,Z5292,Z1391,Z1391⟩,⟨(R u116 Z2694 116),Z5843,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3708,(R Z7310 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4817 u76 76) u107 107),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1779,Z5491,Z1779,Z1779⟩,⟨(R u127 Z2865 127),(R (R Z6769 u28 28) u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨Z3863,(R Z7515 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4212 u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1078,(R Z5107 u84 84),Z1078,Z1078⟩,⟨(R Z2212 u44 44),(R Z5621 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,Z6953,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),Z4453,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1230 u84 84),Z5215,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u108 Z2481 108),Z5768,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3545,(R Z7193 u95 95),Z3545,Z3545⟩⟩,⟨⟨(R u14 Z653 14),Z4696,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5422 u107 107),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2741,Z6109,Z2741,Z2741⟩,⟨Z3754,(R Z7359 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z847 65),(R Z4836 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1920,Z5514,Z1920,Z1920⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6799 u68 68) u99 99),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z3918,(R Z7581 u99 99),Z3918,Z3918⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4328 u38 38),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R (R Z5139 u38 38) u84 84) u107 107),Z1114,Z1114⟩,⟨Z2320,Z5643,Z2320,Z2320⟩,⟨Z3385,Z7042,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z4544 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z5236 u38 38),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2544 121),(R Z5793 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,(R Z7222 u104 104),Z3609,Z3609⟩⟩,⟨⟨Z705,(R (R Z4760 u76 76) u84 84),Z705,Z705⟩,⟨Z1565,Z5441,Z1565,Z1565⟩,⟨(R u62 Z2777 62),(R Z6495 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3786,(R Z7415 u98 98),Z3786,Z3786⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4872 u76 76) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1990 7),Z5544,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4010 u76 76),(R Z7618 u104 104),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4138 u84 84),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z4898 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2093 57),Z5568,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6895,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4360,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z5161 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2377 126),(R Z5728 u38 38),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z7079,Z3452,Z3452⟩⟩,⟨⟨Z515,(R Z4608 u107 107),Z515,Z515⟩,⟨(R Z1363 u28 28),Z5270,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2634 u52 52),Z5824,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,(R Z7278 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z765,(R Z4803 u76 76),Z765,Z765⟩,⟨(R u1 Z1669 1),(R Z5476 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2831,(R Z6748 u68 68),Z2831,Z2831⟩,⟨Z3833,Z7490,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4172 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R (R Z5093 u84 84) u107 107),Z1049,Z1049⟩,⟨(R Z2160 u44 44),(R Z5602 u38 38),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z6922 u28 28),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4408,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R Z5183 u84 84),Z1203,Z1203⟩,⟨(R u127 Z2430 127),(R Z5748 u38 38),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3515,Z7162,Z3515,Z3515⟩⟩,⟨⟨Z599,Z4660,Z599,Z599⟩,⟨(R u90 Z1424 90),Z5299,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z5848,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3715,(R Z7322 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z809 u76 76),(R Z4821 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1791,Z5496,Z1791,Z1791⟩,⟨Z2874,(R Z6780 u68 68),Z2874,Z2874⟩,⟨Z3873,(R Z7525 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,(R Z5112 u84 84),Z1086,Z1086⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5626,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),Z4458,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u84 84),Z5220,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5772,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3560,Z7202,Z3560,Z3560⟩⟩,⟨⟨(R u14 Z657 14),Z4703,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5427,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2749,Z6245,Z2749,Z2749⟩,⟨Z3760,Z7385,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4854 u38 38) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1960,Z5519,Z1960,Z1960⟩,⟨(R u57 Z2939 57),(R Z6806 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z3980 u76 76) u84 84),(R (R Z7589 u28 28) u98 98),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4335 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5143 u38 38) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2330,Z5648,Z2330,Z2330⟩,⟨Z3422,(R Z7048 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z447 14),Z4558,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u90 Z1316 90),Z5241,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2551 121),(R Z5802 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3614,Z7232,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4765 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1579 u63 63),(R Z5458 u38 38),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2790 62),(R Z6715 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,Z7428,Z3801,Z3801⟩⟩,⟨⟨(R Z913 u84 84),(R Z4878 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1996 7),Z5548,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R (R (R Z6856 u68 68) u98 98) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4022 u76 76),(R Z7646 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u84 84),(R (R Z7782 u95 95) u104 104),(R u65 Z20 65)⟩,⟨Z976,(R Z5059 u84 84),Z976,Z976⟩,⟨(R u57 Z2102 57),Z5573,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 Z3181 62),Z6901,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4386 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5166 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2388 126),(R Z5733 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z7096,Z3471,Z3471⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4624,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1375,Z5275,Z1375,Z1375⟩,⟨(R u116 Z2643 116),Z5830,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3670,Z7294,Z3670,Z3670⟩⟩,⟨⟨(R u14 Z774 14),(R Z4807 u76 76),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R (R Z1706 u98 98) u99 99),Z5481,(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R Z2850 u63 63),(R (R Z6754 u28 28) u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3840,Z7495,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4180 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,(R Z5097 u84 84),Z1067,Z1067⟩,⟨(R u108 Z2175 108),Z5610,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3318,Z6933,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),Z4430,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R Z5188 u84 84),Z1210,Z1210⟩,⟨(R u127 Z2441 127),(R Z5757 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3522,Z7176,Z3522,Z3522⟩⟩,⟨⟨Z625,Z4668,Z625,Z625⟩,⟨Z1447,Z5304,Z1447,Z1447⟩,⟨(R u116 (R u100 Z2709 100) 116),Z5858,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3722,(R Z7334 u95 95),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4827 u38 38) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u38 38),Z5501,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6787 u68 68),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,⟨Z3877,(R (R Z7547 u99 99) u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4240,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1100,(R (R Z5118 u84 84) u107 107),Z1100,Z1100⟩,⟨Z2302,Z5633,Z2302,Z2302⟩,⟨Z3359,Z6986,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z415 65),(R Z4516 u38 38),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),(R Z5226 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2515 57),Z5779,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3579,(R Z7207 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u14 Z665 14),Z4724,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u62 Z1515 62),Z5433,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2764,Z6307,Z2764,Z2764⟩,⟨Z3764,Z7400,Z3764,Z3764⟩⟩,⟨⟨Z868,(R Z4861 u76 76),Z868,Z868⟩,⟨(R Z1974 u104 104),(R Z5535 u38 38),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2948 57),(R Z6812 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3992 u76 76),(R Z7594 u28 28),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨Z247,Z4342,Z247,Z247⟩,⟨(R Z1128 u94 94),(R (R Z5148 u84 84) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2342 u125 125),(R Z5711 u38 38),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,Z7055,Z3430,Z3430⟩⟩,⟨⟨(R u90 Z476 90),Z4571,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5245,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2581 u52 52),(R Z5807 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3619,Z7245,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z722 7),(R Z4771 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5462 u38 38),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2807 126),(R Z6720 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3808,Z7441,Z3808,Z3808⟩⟩,⟨⟨Z922,(R Z4883 u76 76),Z922,Z922⟩,⟨(R u71 Z2023 71),(R Z5553 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z6871 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4031 u76 76),Z7675,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u76 76),(R (R Z7692 u28 28) u104 104),(R u1 Z5 1)⟩,⟨Z938,(R Z4889 u76 76),Z938,Z938⟩,⟨(R (R Z2053 u36 36) u38 38),Z5560,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6888,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4350,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1139 7),(R Z5153 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2348,(R (R Z5717 u38 38) u107 107),Z2348,Z2348⟩,⟨Z3439,Z7068,Z3439,Z3439⟩⟩,⟨⟨Z497,(R Z4590 u107 107),Z497,Z497⟩,⟨Z1341,(R Z5262 u38 38),Z1341,Z1341⟩,⟨(R u116 Z2599 116),(R Z5814 u107 107),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3639,(R (R Z7252 u28 28) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u71 Z740 71),(R Z4779 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5468,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u126 Z2816 126),(R Z6734 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3825,(R Z7447 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4160 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5066 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z5581,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3193 62),Z6906,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4397,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1189,(R Z5174 u84 84),Z1189,Z1189⟩,⟨Z2406,(R Z5739 u38 38),Z2406,Z2406⟩,⟨Z3498,Z7122,Z3498,Z3498⟩⟩,⟨⟨Z548,Z4644,Z548,Z548⟩,⟨(R Z1388 u95 95),Z5288,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2657,Z5839,Z2657,Z2657⟩,⟨Z3696,Z7307,Z3696,Z3696⟩⟩,⟨⟨Z783,(R Z4813 u76 76),Z783,Z783⟩,⟨(R Z1736 u36 36),Z5488,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2859 127),(R Z6764 u68 68),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨Z3860,(R Z7512 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4200,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1075,(R (R Z5104 u38 38) u84 84),Z1075,Z1075⟩,⟨Z2207,Z5615,Z2207,Z2207⟩,⟨Z3327,Z6947,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z343 7),Z4446,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,Z5212,Z1224,Z1224⟩,⟨(R (R Z2475 u44 44) u64 64),Z5764,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3530,Z7189,Z3530,Z3530⟩⟩,⟨⟨(R Z649 u78 78),Z4686,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1470,Z5418,Z1470,Z1470⟩,⟨Z2735,(R (R Z5991 u28 28) u68 68),Z2735,Z2735⟩,⟨Z3739,Z7350,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z840 65),(R Z4833 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,Z5511,Z1905,Z1905⟩,⟨Z2908,(R Z6795 u68 68),Z2908,Z2908⟩,⟨(R Z3903 u84 84),Z7572,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4318,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1108,(R Z5124 u84 84),Z1108,Z1108⟩,⟨Z2316,Z5639,Z2316,Z2316⟩,⟨Z3380,Z7037,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z427 65),(R Z4532 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5231,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2538 121),(R Z5790 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3595,(R Z7217 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u14 Z676 14),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1558,Z5438,Z1558,Z1558⟩,⟨(R Z2771 u125 125),Z6407,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3782,Z7411,Z3782,Z3782⟩⟩,⟨⟨Z887,(R (R Z4869 u76 76) u107 107),Z887,Z887⟩,⟨(R u7 Z1984 7),(R Z5540 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z6833 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3998 u76 76),(R (R Z7607 u98 98) u104 104),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4131 u84 84),(R Z7724 u104 104),(R u1 Z13 1)⟩,⟨Z958,(R Z4894 u76 76),Z958,Z958⟩,⟨(R u57 Z2086 57),Z5564,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6892 u95 95),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4355,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2360 62),(R (R Z5723 u38 38) u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z7072 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z509,(R Z4602 u107 107),Z509,Z509⟩,⟨Z1358,(R Z5266 u38 38),Z1358,Z1358⟩,⟨Z2626,Z5820,Z2626,Z2626⟩,⟨Z3645,(R Z7259 u95 95),Z3645,Z3645⟩⟩,⟨⟨Z758,(R Z4799 u76 76),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5473 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2826,(R Z6742 u68 68),Z2826,Z2826⟩,⟨Z3829,Z7476,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4168 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5089 u84 84),Z1044,Z1044⟩,⟨Z2141,(R (R Z5599 u38 38) u107 107),Z2141,Z2141⟩,⟨(R u127 Z3254 127),Z6919,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4404,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1199,(R Z5179 u84 84),Z1199,Z1199⟩,⟨(R Z2425 u63 63),(R Z5744 u38 38),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3505,(R Z7139 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4655,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1392 u95 95),Z5293,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z5844,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3710,(R Z7311 u95 95),Z3710,Z3710⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4818 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R Z1787 u36 36),Z5492,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2866 127),(R (R Z6770 u68 68) u95 95),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z3864,Z7516,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4214,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1079,(R Z5108 u84 84),Z1079,Z1079⟩,⟨(R Z2213 u44 44),(R Z5622 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3339,Z6959,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z368 71),Z4454,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1231 u84 84),Z5216,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2484,Z5769,Z2484,Z2484⟩,⟨Z3546,(R Z7194 u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u14 Z654 14),Z4698,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5423,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2743,(R Z6193 u28 28),Z2743,Z2743⟩,⟨Z3756,(R Z7364 u95 95),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4851 u38 38) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,Z5515,Z1921,Z1921⟩,⟨(R u57 Z2936 57),(R Z6800 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z3939 u107 107),Z7582,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4330,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R (R Z5140 u38 38) u84 84),Z1115,Z1115⟩,⟨Z2321,Z5644,Z2321,Z2321⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z436,(R Z4546 u38 38),Z436,Z436⟩,⟨(R u121 Z1276 121),Z5237,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2547 121),(R Z5794 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z7224,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4761 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,(R Z5454 u38 38),Z1574,Z1574⟩,⟨(R u62 Z2781 62),(R (R Z6543 u28 28) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3787,Z7417,Z3787,Z3787⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4874 u76 76) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1992 7),Z5545,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6842 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7620,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4139 u84 84),(R (R Z7754 u28 28) u104 104),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z4899 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2095 57),Z5569,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6896 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4362,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5162 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2380 126),(R Z5729 u38 38),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7082,Z3454,Z3454⟩⟩,⟨⟨Z518,(R Z4612 u107 107),Z518,Z518⟩,⟨(R Z1364 u28 28),Z5271,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2635 u52 52),Z5825,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,Z7280,Z3661,Z3661⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4804 u76 76) u107 107),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u1 Z1672 1),(R Z5477 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2832,(R Z6749 u68 68),Z2832,Z2832⟩,⟨Z3835,(R Z7491 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4174 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R Z5094 u84 84),Z1051,Z1051⟩,⟨(R Z2162 u44 44),(R Z5604 u38 38),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z6923 u95 95),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z334,Z4412,Z334,Z334⟩,⟨Z1205,(R Z5184 u84 84),Z1205,Z1205⟩,⟨Z2431,(R Z5750 u38 38),Z2431,Z2431⟩,⟨Z3517,Z7173,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z602 14),Z4662,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1427,Z5300,Z1427,Z1427⟩,⟨(R u116 Z2703 116),Z5850,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3716,Z7326,Z3716,Z3716⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4822 u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2878,(R Z6781 u68 68),Z2878,Z2878⟩,⟨Z3874,(R (R Z7526 u28 28) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4226,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1087,(R Z5113 u84 84),Z1087,Z1087⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5629,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),Z4462,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5222,Z1235,Z1235⟩,⟨Z2507,Z5774,Z2507,Z2507⟩,⟨Z3572,Z7203,Z3572,Z3572⟩⟩,⟨⟨(R u14 Z658 14),Z4704,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u62 Z1504 62),Z5428,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2757,Z6269,Z2757,Z2757⟩,⟨Z3761,Z7387,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4855 u38 38) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5532 u38 38),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u57 Z2942 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3982 u76 76),(R (R Z7590 u28 28) u99 99),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4336 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5144 u38 38) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2332,Z5650,Z2332,Z2332⟩,⟨Z3425,Z7050,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z451 14),Z4560,(R u14 Z451 14),(R u14 Z451 14)⟩,⟨(R u90 Z1317 90),Z5242,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2556,(R Z5803 u107 107),Z2556,Z2556⟩,⟨Z3615,(R Z7238 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4766 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5459 u38 38),Z1606,Z1606⟩,⟨(R u126 Z2800 126),(R Z6716 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3803,(R Z7434 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z917,(R Z4879 u76 76),Z917,Z917⟩,⟨(R u7 Z1997 7),Z5549,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R (R Z6862 u68 68) u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4024 u76 76),(R Z7654 u95 95),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u84 84),(R Z7784 u95 95),(R u65 Z21 65)⟩,⟨Z982,(R Z5060 u84 84),Z982,Z982⟩,⟨Z2105,Z5574,Z2105,Z2105⟩,⟨(R u62 Z3183 62),Z6902,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4388 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5169 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2391 126),(R Z5734 u38 38),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4627,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1376,(R Z5277 u107 107),Z1376,Z1376⟩,⟨(R u116 Z2644 116),Z5832,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3689,Z7295,Z3689,Z3689⟩⟩,⟨⟨Z775,(R Z4808 u76 76),Z775,Z775⟩,⟨Z1720,Z5482,Z1720,Z1720⟩,⟨(R Z2851 u63 63),(R (R Z6757 u68 68) u99 99),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3841,(R Z7496 u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4182 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R Z5098 u84 84),Z1070,Z1070⟩,⟨(R (R Z2187 u98 98) u122 122),Z5611,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4434 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R Z5190 u84 84),Z1212,Z1212⟩,⟨(R Z2449 u107 107),(R Z5758 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,Z7177,Z3524,Z3524⟩⟩,⟨⟨Z641,Z4674,Z641,Z641⟩,⟨Z1458,Z5305,Z1458,Z1458⟩,⟨(R u116 (R Z2714 u84 84) 116),Z5860,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3733,Z7337,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),(R Z4828 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z5503,Z1897,Z1897⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z6788 u68 68) u104 104),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z3878,(R Z7551 u99 99),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z155,Z4244,Z155,Z155⟩,⟨Z1101,(R Z5119 u84 84),Z1101,Z1101⟩,⟨Z2304,Z5634,Z2304,Z2304⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4518 u38 38) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),Z5227,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2518 57),Z5781,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z7209,Z3589,Z3589⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4751 u76 76) u84 84),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5434 u107 107),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R Z2766 u125 125),(R Z6309 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3775,(R Z7401 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z876,(R Z4862 u76 76),Z876,Z876⟩,⟨(R Z1975 u98 98),(R Z5536 u38 38),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 Z2955 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3993 u76 76),(R Z7596 u28 28),(R Z3993 u76 76),(R Z3993 u76 76)⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4344,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1129,(R Z5149 u84 84),Z1129,Z1129⟩,⟨(R Z2344 u125 125),(R Z5712 u38 38),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3432,Z7056,Z3432,Z3432⟩⟩,⟨⟨(R u90 Z486 90),Z4576,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5258 u38 38),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2582 u52 52),(R Z5808 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3620,(R (R Z7248 u28 28) u95 95),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4773 u38 38) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1630 u64 64),(R Z5464 u107 107),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 Z2809 126),(R Z6725 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3809,Z7443,Z3809,Z3809⟩⟩,⟨⟨Z924,(R Z4884 u76 76),Z924,Z924⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5555 u107 107),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3034 57),Z6884,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4032 u76 76),Z7677,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4044 u76 76),(R Z7699 u95 95),(R u1 Z6 1)⟩,⟨Z940,(R Z4890 u76 76),Z940,Z940⟩,⟨(R Z2055 u36 36),Z5561,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4352,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),(R Z5154 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2351 62),(R (R Z5719 u38 38) u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,Z7069,Z3441,Z3441⟩⟩,⟨⟨Z499,(R Z4592 u107 107),Z499,Z499⟩,⟨Z1352,(R Z5263 u38 38),Z1352,Z1352⟩,⟨(R (R Z2611 u98 98) u122 122),Z5817,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3641,(R Z7254 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z742 71),(R Z4780 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5469,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u126 Z2818 126),(R Z6735 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3826,(R (R Z7448 u28 28) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4162 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5069 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z5582,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6907 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4399,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R Z5175 u84 84),Z1193,Z1193⟩,⟨Z2408,(R Z5740 u38 38),Z2408,Z2408⟩,⟨Z3500,(R Z7131 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z551,Z4650,Z551,Z551⟩,⟨(R Z1389 u95 95),Z5289,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2665 u99 99),Z5840,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3706,Z7308,Z3706,Z3706⟩⟩,⟨⟨Z794,(R (R Z4815 u38 38) u76 76),Z794,Z794⟩,⟨Z1776,Z5489,Z1776,Z1776⟩,⟨(R u127 Z2860 127),(R Z6766 u68 68),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨Z3861,(R Z7513 u95 95),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4202,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5105 u84 84),Z1076,Z1076⟩,⟨Z2209,(R Z5618 u107 107),Z2209,Z2209⟩,⟨Z3328,(R Z6949 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),Z4447,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R Z5213 u107 107),Z1228,Z1228⟩,⟨(R (R Z2477 u44 44) u64 64),Z5765,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3531,Z7191,Z3531,Z3531⟩⟩,⟨⟨(R Z650 u78 78),Z4688,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1472,(R Z5420 u38 38),Z1472,Z1472⟩,⟨Z2738,Z6029,Z2738,Z2738⟩,⟨Z3750,(R Z7356 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z843 65),(R Z4834 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,(R Z5512 u107 107),Z1914,Z1914⟩,⟨(R u116 Z2911 116),(R (R Z6796 u28 28) u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z3914,(R Z7578 u28 28),Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4320,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1109,(R Z5125 u84 84),Z1109,Z1109⟩,⟨Z2318,Z5640,Z2318,Z2318⟩,⟨Z3382,Z7038,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R Z4535 u38 38),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5232,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2541 121),(R Z5791 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7219 u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4758 u76 76) u84 84),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1559,Z5439,Z1559,Z1559⟩,⟨Z2772,(R Z6411 u28 28),Z2772,Z2772⟩,⟨Z3783,Z7412,Z3783,Z3783⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4870 u76 76) u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1986 7),(R Z5542 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R (R (R Z6839 u28 28) u68 68) u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4006 u38 38) u76 76),(R Z7611 u98 98),(R (R Z4006 u38 38) u76 76),(R (R Z4006 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4132 u84 84),(R (R (R Z7734 u28 28) u95 95) u99 99),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z4895 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2089 57),Z5566,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6893 u98 98),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4356,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5726 u38 38),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3447,(R Z7073 u95 95),Z3447,Z3447⟩⟩,⟨⟨Z512,(R Z4603 u107 107),Z512,Z512⟩,⟨Z1359,(R Z5268 u107 107),Z1359,Z1359⟩,⟨Z2631,Z5821,Z2631,Z2631⟩,⟨Z3647,(R (R Z7265 u98 98) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u14 Z762 14),(R Z4800 u76 76),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u1 Z1666 1),(R Z5474 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2828,(R (R Z6743 u68 68) u104 104),Z2828,Z2828⟩,⟨Z3830,Z7478,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4170 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5091 u38 38) u84 84),Z1046,Z1046⟩,⟨(R Z2157 u44 44),(R Z5600 u38 38),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6920,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4406,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1200,(R Z5180 u84 84),Z1200,Z1200⟩,⟨(R Z2426 u63 63),(R Z5745 u38 38),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3510,(R Z7158 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4658,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1393 u95 95),Z5295,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u116 Z2697 116),Z5845,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3712,Z7314,Z3712,Z3712⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4819 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R Z1788 u36 36),Z5494,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2868 127),(R Z6773 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z3866,Z7521,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,Z4216,Z88,Z88⟩,⟨Z1081,(R Z5109 u84 84),Z1081,Z1081⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5623 u107 107),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3341,(R Z6961 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z387,Z4455,Z387,Z387⟩,⟨Z1232,Z5218,Z1232,Z1232⟩,⟨(R u108 Z2487 108),Z5770,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3547,Z7196,Z3547,Z3547⟩⟩,⟨⟨(R u14 Z655 14),Z4699,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5424,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2744,(R Z6195 u28 28),Z2744,Z2744⟩,⟨Z3758,(R Z7377 u99 99),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4852 u38 38) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1923,Z5517,Z1923,Z1923⟩,⟨(R u57 Z2937 57),(R (R Z6801 u68 68) u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3947,(R Z7583 u104 104),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4332,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R Z5141 u38 38) u84 84),Z1118,Z1118⟩,⟨Z2323,Z5645,Z2323,Z2323⟩,⟨Z3388,(R Z7045 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z440,(R Z4548 u38 38),Z440,Z440⟩,⟨(R u121 Z1277 121),Z5239,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2548 121),(R Z5797 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z7227,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4762 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1577 u63 63),(R (R Z5455 u38 38) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2783 62),(R Z6567 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3789,(R Z7418 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u90 Z908 90),(R Z4876 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1993 7),Z5546,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7622,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4146 u38 38) u84 84),(R (R Z7760 u28 28) u104 104),(R u1 Z18 1)⟩,⟨Z971,(R Z4901 u76 76),Z971,Z971⟩,⟨(R u57 Z2099 57),Z5570,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6898,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4364,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2382 126),(R Z5730 u38 38),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z7084,Z3458,Z3458⟩⟩,⟨⟨Z519,(R Z4614 u107 107),Z519,Z519⟩,⟨(R Z1365 u28 28),Z5273,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2637 u52 52),Z5826,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,Z7282,Z3663,Z3663⟩⟩,⟨⟨(R u14 Z771 14),(R Z4805 u76 76),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1703 65),(R Z5478 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2848,(R Z6751 u68 68),Z2848,Z2848⟩,⟨Z3837,(R Z7493 u98 98),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4176 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,(R Z5095 u84 84),Z1054,Z1054⟩,⟨(R u108 Z2163 108),(R Z5605 u38 38),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z6926,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4416,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1206,(R Z5185 u84 84),Z1206,Z1206⟩,⟨(R u127 Z2435 127),(R Z5755 u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3519,Z7174,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z609 14),Z4663,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u90 Z1433 90),Z5301,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z5855,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3718,Z7332,Z3718,Z3718⟩⟩,⟨⟨Z811,(R Z4823 u76 76),Z811,Z811⟩,⟨Z1888,Z5499,Z1888,Z1888⟩,⟨Z2888,(R Z6782 u68 68),Z2888,Z2888⟩,⟨Z3875,(R Z7530 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4235,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5116 u38 38) u84 84),Z1088,Z1088⟩,⟨Z2295,Z5630,Z2295,Z2295⟩,⟨Z3355,(R Z6982 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z402 1),Z4464,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R Z5224 u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2509 57),Z5775,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7204,Z3574,Z3574⟩⟩,⟨⟨(R u14 Z663 14),Z4712,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u62 Z1509 62),Z5429,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2758,Z6271,Z2758,Z2758⟩,⟨Z3762,Z7398,Z3762,Z3762⟩⟩,⟨⟨Z859,(R (R Z4856 u38 38) u76 76),Z859,Z859⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5533 u38 38) u107 107),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u57 Z2943 57),(R (R Z6810 u68 68) u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3984 u76 76),(R Z7591 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4338,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5145 u38 38) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2334,(R Z5709 u38 38),Z2334,Z2334⟩,⟨Z3427,Z7053,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z453 14),Z4564,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u90 Z1322 90),Z5243,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2560,(R Z5804 u107 107),Z2560,Z2560⟩,⟨Z3616,Z7242,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),(R Z4769 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R Z5460 u38 38),Z1614,Z1614⟩,⟨(R u126 Z2803 126),(R Z6717 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3805,(R Z7437 u99 99),Z3805,Z3805⟩⟩,⟨⟨Z919,(R Z4880 u76 76),Z919,Z919⟩,⟨(R u71 Z2018 71),(R Z5551 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z6863 u68 68) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4026 u76 76),(R Z7667 u99 99),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4154 u84 84) u107 107),(R (R Z7818 u99 99) u104 104),(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5062 u38 38) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),Z5575,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3190 62),Z6903,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4392,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5170 u84 84),Z1182,Z1182⟩,⟨(R Z2396 u78 78),(R Z5735 u38 38),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3488,Z7101,Z3488,Z3488⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4631,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1377,(R Z5278 u107 107),Z1377,Z1377⟩,⟨(R u116 Z2646 116),Z5833,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3690,(R Z7297 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z776,(R Z4809 u76 76),Z776,Z776⟩,⟨Z1732,Z5484,Z1732,Z1732⟩,⟨(R u127 Z2853 127),(R Z6758 u68 68),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨Z3854,Z7501,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,(R Z5099 u84 84),Z1072,Z1072⟩,⟨Z2200,Z5612,Z2200,Z2200⟩,⟨Z3321,(R Z6936 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),Z4438,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,Z5208,Z1217,Z1217⟩,⟨Z2454,(R Z5759 u107 107),Z2454,Z2454⟩,⟨Z3525,(R Z7178 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z644,Z4675,Z644,Z644⟩,⟨Z1461,Z5307,Z1461,Z1461⟩,⟨Z2719,Z5864,Z2719,Z2719⟩,⟨Z3735,(R Z7343 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z825 1),(R Z4830 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1900,Z5504,Z1900,Z1900⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6790 u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z3879,(R Z7560 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z158,Z4248,Z158,Z158⟩,⟨Z1102,(R Z5120 u84 84),Z1102,Z1102⟩,⟨Z2306,Z5635,Z2306,Z2306⟩,⟨Z3373,(R (R Z6996 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4520 u38 38) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),Z5228,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2521 57),Z5783,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,(R Z7210 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4753 u76 76) u84 84),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5435,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R Z2767 u125 125),(R Z6331 u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3776,(R Z7403 u98 98),Z3776,Z3776⟩⟩,⟨⟨Z877,(R Z4863 u76 76),Z877,Z877⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5537 u38 38),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u121 Z2956 121),(R Z6818 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3994 u76 76),(R (R Z7597 u95 95) u98 98),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4346,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u7 Z1132 7),(R Z5150 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2345 u125 125),(R Z5713 u38 38),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3433,(R Z7058 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4580,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5259 u38 38) u107 107),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2586 u52 52),(R Z5809 u107 107),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3632,(R (R Z7249 u28 28) u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z725 7),(R Z4774 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5465,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2812 126),(R Z6731 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3818,(R (R Z7444 u28 28) u95 95),Z3818,Z3818⟩⟩,⟨⟨Z926,(R Z4885 u76 76),Z926,Z926⟩,⟨Z2038,(R Z5556 u107 107),Z2038,Z2038⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6885,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,⟨(R Z4034 u76 76),(R (R Z7688 u28 28) u95 95),(R Z4034 u76 76),(R Z4034 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4122 u84 84),(R Z7712 u99 99),(R u1 Z7 1)⟩,⟨Z942,(R Z4891 u76 76),Z942,Z942⟩,⟨(R (R Z2056 u36 36) u38 38),Z5562,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨Z296,Z4353,Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z5155 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2354 62),(R (R Z5720 u38 38) u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,Z7070,Z3443,Z3443⟩⟩,⟨⟨Z500,(R Z4594 u107 107),Z500,Z500⟩,⟨Z1353,(R Z5264 u38 38),Z1353,Z1353⟩,⟨Z2613,Z5818,Z2613,Z2613⟩,⟨Z3642,(R Z7256 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z746 71),(R Z4781 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5470,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2821,(R Z6737 u68 68),Z2821,Z2821⟩,⟨Z3827,(R Z7455 u95 95),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4164 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5071 u84 84),Z1032,Z1032⟩,⟨(R Z2131 u107 107),Z5584,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3207 126),Z6911,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4400,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,(R Z5176 u84 84),Z1195,Z1195⟩,⟨Z2412,(R Z5741 u38 38),Z2412,Z2412⟩,⟨Z3501,(R (R Z7132 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z557,Z4652,Z557,Z557⟩,⟨(R Z1390 u95 95),Z5290,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u116 Z2693 116),Z5841,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3707,Z7309,Z3707,Z3707⟩⟩,⟨⟨Z804,(R Z4816 u76 76),Z804,Z804⟩,⟨Z1777,Z5490,Z1777,Z1777⟩,⟨(R u127 Z2862 127),(R Z6767 u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z3862,(R Z7514 u98 98),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4210 u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5106 u84 84) u107 107),Z1077,Z1077⟩,⟨(R Z2210 u44 44),(R Z5619 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3335,(R Z6950 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),Z4450,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),Z5214,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5766,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3534,(R Z7192 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z651,Z4695,Z651,Z651⟩,⟨Z1490,Z5421,Z1490,Z1490⟩,⟨Z2740,Z6031,Z2740,Z2740⟩,⟨Z3753,(R (R Z7357 u28 28) u104 104),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z845 65),(R Z4835 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z5513,Z1919,Z1919⟩,⟨(R u116 Z2917 116),(R (R Z6798 u68 68) u98 98),(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z3915,(R Z7580 u98 98),Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z194,(R Z4326 u38 38),Z194,Z194⟩,⟨Z1112,(R (R Z5138 u38 38) u84 84),Z1112,Z1112⟩,⟨Z2319,Z5641,Z2319,Z2319⟩,⟨Z3384,Z7040,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R Z4540 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5233,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2542 121),(R Z5792 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,Z7221,Z3608,Z3608⟩⟩,⟨⟨(R u14 Z678 14),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1564,Z5440,Z1564,Z1564⟩,⟨(R u62 Z2774 62),(R Z6493 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3784,(R Z7413 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z897,(R (R Z4871 u76 76) u107 107),Z897,Z897⟩,⟨(R u7 Z1987 7),Z5543,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z6840 u28 28) u68 68) u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R (R Z4008 u38 38) u76 76),(R Z7612 u99 99),(R (R Z4008 u38 38) u76 76),(R (R Z4008 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4136 u84 84),(R (R Z7735 u28 28) u95 95),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z4896 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2091 57),Z5567,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6894 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4358,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5727 u38 38),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3451,Z7076,Z3451,Z3451⟩⟩,⟨⟨Z514,(R Z4604 u107 107),Z514,Z514⟩,⟨Z1361,Z5269,Z1361,Z1361⟩,⟨Z2632,Z5823,Z2632,Z2632⟩,⟨Z3649,(R (R Z7273 u99 99) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z764,(R (R Z4802 u38 38) u76 76),Z764,Z764⟩,⟨(R u1 Z1668 1),(R Z5475 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2829,(R Z6745 u68 68),Z2829,Z2829⟩,⟨Z3831,Z7489,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4171 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,(R Z5092 u84 84),Z1047,Z1047⟩,⟨(R Z2159 u44 44),(R Z5601 u38 38),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z6921,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4407,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1201,(R Z5181 u84 84),Z1201,Z1201⟩,⟨Z2429,(R Z5747 u38 38),Z2429,Z2429⟩,⟨Z3512,Z7160,Z3512,Z3512⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4659,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u90 Z1421 90),Z5296,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z5847,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3713,Z7320,Z3713,Z3713⟩⟩,⟨⟨(R Z808 u78 78),(R Z4820 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1790 u36 36),Z5495,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u127 Z2869 127),(R Z6779 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z3868,(R (R Z7524 u28 28) u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4220 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5111 u84 84),Z1082,Z1082⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5625,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3351,(R Z6962 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),Z4456,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u84 84),Z5219,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u108 Z2493 108),Z5771,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3550,Z7199,Z3550,Z3550⟩⟩,⟨⟨(R u14 Z656 14),Z4700,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5425,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2748,Z6233,Z2748,Z2748⟩,⟨Z3759,(R Z7383 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4853 u38 38) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1959,Z5518,Z1959,Z1959⟩,⟨(R u57 Z2938 57),(R Z6805 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7588 u28 28) u95 95),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z5142 u38 38) u84 84),Z1121,Z1121⟩,⟨Z2325,Z5647,Z2325,Z2325⟩,⟨Z3390,Z7047,Z3390,Z3390⟩⟩,⟨⟨Z444,(R Z4554 u107 107),Z444,Z444⟩,⟨(R u121 Z1279 121),Z5240,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2550 121),(R Z5800 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,(R Z7228 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4764 u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1578 u63 63),(R Z5457 u38 38),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2787 62),(R Z6713 u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3792,Z7423,Z3792,Z3792⟩⟩,⟨⟨(R u90 Z910 90),(R Z4877 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1995 7),Z5547,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R (R Z6850 u68 68) u95 95),Z3018,Z3018⟩,⟨(R Z4018 u76 76),Z7637,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4148 u38 38) u84 84),(R (R Z7776 u95 95) u99 99),(R u65 Z19 65)⟩,⟨Z973,(R Z5058 u84 84),Z973,Z973⟩,⟨(R u57 Z2100 57),Z5572,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6900,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4380 u38 38),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5165 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2386 126),(R Z5732 u38 38),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7089,Z3469,Z3469⟩⟩,⟨⟨(R Z540 u76 76),(R Z4616 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1369,Z5274,Z1369,Z1369⟩,⟨(R u116 Z2640 116),Z5828,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3665,Z7293,Z3665,Z3665⟩⟩,⟨⟨(R u14 Z773 14),(R Z4806 u76 76),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u65 Z1704 65),(R Z5479 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2849 u63 63),(R Z6753 u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3839,(R Z7494 u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4178 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1058,(R Z5096 u84 84),Z1058,Z1058⟩,⟨(R u108 Z2166 108),(R Z5606 u38 38),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3317,Z6932,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),(R Z4426 u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,(R Z5187 u84 84),Z1207,Z1207⟩,⟨(R u127 Z2437 127),(R Z5756 u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3521,Z7175,Z3521,Z3521⟩⟩,⟨⟨Z615,Z4666,Z615,Z615⟩,⟨(R (R Z1445 u76 76) u84 84),Z5303,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z5857,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3719,(R Z7333 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),(R Z4824 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u38 38),Z5500,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2894,(R (R Z6783 u28 28) u68 68),Z2894,Z2894⟩,⟨Z3876,(R Z7533 u95 95),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4239,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,(R Z5117 u84 84),Z1098,Z1098⟩,⟨Z2300,Z5632,Z2300,Z2300⟩,⟨Z3357,(R Z6983 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z405 1),(R Z4514 u38 38),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1250 57),Z5225,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2512 57),Z5777,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3578,(R Z7205 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u14 Z664 14),Z4716,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5432 u38 38),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2761,Z6281,Z2761,Z2761⟩,⟨Z3763,Z7399,Z3763,Z3763⟩⟩,⟨⟨Z864,(R (R Z4857 u38 38) u76 76),Z864,Z864⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5534 u38 38),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u57 Z2946 57),(R (R Z6811 u68 68) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3990 u76 76),(R (R Z7592 u28 28) u104 104),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4340,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5146 u38 38) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2336,(R Z5710 u38 38),Z2336,Z2336⟩,⟨Z3428,Z7054,Z3428,Z3428⟩⟩,⟨⟨Z455,Z4570,Z455,Z455⟩,⟨(R u90 Z1328 90),Z5244,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2566,(R Z5805 u107 107),Z2566,Z2566⟩,⟨Z3617,(R Z7243 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z720 7),(R Z4770 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5461 u38 38),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2806 126),(R Z6719 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3806,Z7438,Z3806,Z3806⟩⟩,⟨⟨Z921,(R Z4881 u76 76),Z921,Z921⟩,⟨(R u71 Z2019 71),(R Z5552 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R (R Z6869 u68 68) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4030 u76 76),(R Z7673 u104 104),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4155 u84 84) u107 107),(R Z7820 u99 99),(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5063 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z5577,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),Z6904,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4394,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1183,(R Z5172 u84 84),Z1183,Z1183⟩,⟨Z2401,(R Z5736 u38 38),Z2401,Z2401⟩,⟨Z3489,Z7112,Z3489,Z3489⟩⟩,⟨⟨(R Z545 u107 107),Z4636,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1381,(R Z5283 u107 107),Z1381,Z1381⟩,⟨(R u116 Z2648 116),Z5835,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3691,(R Z7298 u95 95),Z3691,Z3691⟩⟩,⟨⟨Z777,(R Z4810 u76 76),Z777,Z777⟩,⟨(R (R Z1734 u36 36) u38 38),Z5485,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2855,(R (R Z6759 u68 68) u104 104),Z2855,Z2855⟩,⟨Z3858,(R Z7503 u95 95),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4194,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1073,(R Z5100 u84 84),Z1073,Z1073⟩,⟨Z2204,Z5613,Z2204,Z2204⟩,⟨Z3322,(R Z6937 u95 95),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),Z4442,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,Z5209,Z1222,Z1222⟩,⟨Z2463,Z5761,Z2463,Z2463⟩,⟨Z3527,(R Z7179 u95 95),Z3527,Z3527⟩⟩,⟨⟨(R Z646 u78 78),Z4680,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1464,Z5308,Z1464,Z1464⟩,⟨Z2725,Z5866,Z2725,Z2725⟩,⟨Z3737,(R Z7346 u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z827 1),(R Z4831 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,Z5506,Z1902,Z1902⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6793 u68 68),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,⟨Z3881,Z7567,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z162,Z4314,Z162,Z162⟩,⟨Z1103,(R Z5121 u84 84),Z1103,Z1103⟩,⟨Z2310,Z5636,Z2310,Z2310⟩,⟨Z3375,(R Z7003 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R Z4524 u38 38),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1256 u26 26),Z5229,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u57 Z2522 57),Z5784,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3593,Z7215,Z3593,Z3593⟩⟩,⟨⟨(R u14 Z673 14),(R (R Z4754 u76 76) u84 84),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1554,Z5436,Z1554,Z1554⟩,⟨(R Z2769 u125 125),Z6347,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3778,Z7405,Z3778,Z3778⟩⟩,⟨⟨Z880,(R Z4864 u76 76),Z880,Z880⟩,⟨Z1977,(R Z5538 u38 38),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6823 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3995 u76 76),(R Z7599 u95 95),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4347,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1135 7),(R Z5151 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2346 u125 125),(R Z5714 u38 38),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3434,(R Z7059 u95 95),Z3434,Z3434⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5260 u38 38),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u116 Z2587 116),(R Z5811 u107 107),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3633,(R (R Z7250 u28 28) u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z733 71),(R Z4777 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5466,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2813 126),(R Z6732 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3823,(R (R Z7445 u28 28) u98 98),Z3823,Z3823⟩⟩,⟨⟨Z932,(R Z4886 u76 76),Z932,Z932⟩,⟨Z2050,(R Z5557 u107 107),Z2050,Z2050⟩,⟨(R u121 Z3048 121),Z6886,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4036 u76 76),(R (R Z7689 u28 28) u98 98),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30980 ok30980)
