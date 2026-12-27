import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s25121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080987064931844192) (lf 90117) (lf 90117)) (node (lf 1351817) (lf 1080969475899916342) (lf 1351817) (lf 1351817)) (node (lf 47834326425623) (lf 972858892499451912) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 8191246189211708604484) (lf 3293455) (lf 3293455))) (node (node (lf 1206973497100812292) (lf 123151745466392) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466515) (lf 1080980471687282772) (lf 1466515) (lf 1466515)) (node (lf 15101272225) (lf 891813890684928012) (lf 15101272225) (lf 15101272225)) (lf 3375445)) (node (node (lf 14161207443) (lf 123155772080204) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1035953265466703948) (lf 1597507) (lf 1597507)) (node (lf 13355938164155175485482) (lf 7305649325995941199894) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473791)) (node (node (lf 10805829787) (lf 125357211877476) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920104516) (lf 1144040757645852758) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147495) (lf 972885282657959972) (lf 8121147495) (lf 8121147495)) (lf 1080963975187660854))) (node (node (node (lf 1597579) (lf 12886179864) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 8634031089679745056822) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033349713947) (lf 972868788104249352) (lf 50033349713947) (lf 50033349713947)) (lf 3326235)) (node (node (lf 81605370723245044590002182) (lf 1080989262411497496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135801968320663) (lf 1117012567241195610) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772442787) (lf 7674521155976508391444) (lf 15772442787) (lf 15772442787)) (lf 3375457)) (node (node (lf 30238247673875) (lf 125354795368534) (lf 30238247673875) (lf 30238247673875)) (node (lf 5704818755) (lf 1117009263874195540) (lf 5704818755) (lf 5704818755)) (node (lf 61030076833839) (lf 7305793441184017317910) (lf 61030076833839) (lf 61030076833839)) (lf 123154362794008)) (node (node (lf 123708011454623) (lf 981901278542774356) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966989007) (lf 9371981937213971415130) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 972881984257245222) (lf 2039929) (lf 2039929)) (lf 119852807847947))) (node (node (node (lf 11074084997) (lf 100060658843672) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 8634085132875273601078) (lf 12819243183) (lf 12819243183)) (node (lf 1745053) (lf 972885280778911752) (lf 1745053) (lf 1745053)) (lf 3178801)) (node (node (lf 1140957193) (lf 125355869569124) (lf 1140957193) (lf 1140957193)) (node (lf 12752142506) (lf 1080992566315188330) (lf 12752142506) (lf 12752142506)) (node (lf 65427854647335) (lf 828759098391920660) (lf 65427854647335) (lf 65427854647335)) (lf 3391851)) (node (node (lf 1261025489527668744) (lf 1144037461124431968) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 5839118407) (lf 8634103163766457532500) (lf 5839118407) (lf 5839118407)) (node (lf 140203773452495) (lf 936849887898239002) (lf 140203773452495) (lf 140203773452495)) (lf 10469605387)) (node (node (lf 15235063971) (lf 1008926174841929818) (lf 15235063971) (lf 15235063971)) (node (lf 101553901350691461298487312) (lf 9150666047623862812768) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140204310257855) (lf 972886382974910512) (lf 140204310257855) (lf 140204310257855)) (lf 1008922874092453972))) (node (node (node (lf 1630343) (lf 116553870311448) (lf 1630343) (lf 1630343)) (node (lf 132504104607919) (lf 116561118134348) (lf 132504104607919) (lf 132504104607919)) (node (lf 9371954918371161129118) (lf 828744804203675660) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227975)) (node (node (lf 14026940553) (lf 1116992773615976502) (lf 14026940553) (lf 14026940553)) (node (lf 12819292335) (lf 128649974693964) (lf 12819292335) (lf 12819292335)) (node (lf 16712081639) (lf 8191237155624174780436) (lf 16712081639) (lf 16712081639)) (lf 3506547)) (node (node (lf 10537361549) (lf 105565331488822) (lf 10537361549) (lf 10537361549)) (node (lf 58829979623499) (lf 1053962166686400598) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507124760752) (lf 936849888300892192) (lf 132507124760752) (lf 132507124760752)) (lf 11543347211)) (node (node (lf 1368103) (lf 1144039661221429348) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 9372063010803357253738) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 909835988728627270) (lf 3383707) (lf 3383707)) (lf 136348502523990)))) (node (node (node (node (lf 286739) (lf 1144037459110920203) (lf 286739) (lf 286739)) (node (lf 828759099600830600) (lf 100061330112566) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12618104422856248672278) (lf 7231799291609604079624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162391) (lf 8191291225207982391364) (lf 3162391) (lf 3162391))) (node (node (lf 95118293049477) (lf 131948912230424) (lf 95118293049477) (lf 95118293049477)) (node (lf 169328146415636) (lf 123158187999318) (lf 169328146415636) (lf 169328146415636)) (node (lf 1859683) (lf 7453340366678639755276) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 1220629) (lf 131951865233484) (lf 1220629) (lf 1220629)) (node (lf 5570617411) (lf 1117019159478976588) (lf 5570617411) (lf 5570617411)) (node (lf 130857656139946) (lf 828759098526138390) (lf 130857656139946) (lf 130857656139946)) (lf 9060319243)) (node (node (lf 10671579287) (lf 136352328155256) (lf 10671579287) (lf 10671579287)) (node (lf 1695823) (lf 1144046255204073558) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 828755801064947750) (lf 8523800663) (lf 8523800663)) (lf 116561118134283))) (node (node (node (lf 7158066364012550996100) (lf 125354795368472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119165653132) (lf 981884780365398070) (lf 95119165653132) (lf 95119165653132)) (node (lf 1558295504352788506) (lf 855785093397463048) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277089)) (node (node (lf 1433745) (lf 1117019159478976536) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 1053965470992777312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848542276) (lf 7231844334202947633172) (lf 195719848542276) (lf 195719848542276)) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 1008926173768187994) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6778691653) (lf 8486484175180238897236) (lf 6778691653) (lf 6778691653)) (node (lf 132507192090855) (lf 972886381230080022) (lf 132507192090855) (lf 132507192090855)) (lf 126452897726488)) (node (node (lf 864779649745649808) (lf 1053958872580833364) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 16040714443) (lf 9372063002007264231514) (lf 16040714443) (lf 16040714443)) (node (lf 3080313) (lf 972886382303821862) (lf 3080313) (lf 3080313)) (lf 125351037075467))) (node (node (node (lf 13221601413) (lf 1080963973643681816) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 8855464076158700388406) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701915) (lf 8191246156226359771144) (lf 69825498701915) (lf 69825498701915)) (lf 3309873)) (node (node (lf 2214731785) (lf 136350985846904) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 1144050657679884408) (lf 1564735) (lf 1564735)) (node (lf 16040911075) (lf 882806691967041556) (lf 16040911075) (lf 16040911075)) (lf 3285391)) (node (node (lf 10671595675) (lf 1117018062383415396) (lf 10671595675) (lf 10671595675)) (node (lf 113263053914246) (lf 8634112170965712289876) (lf 113263053914246) (lf 113263053914246)) (node (lf 8855513644349823500462) (lf 972885281986871322) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 119857237147659)) (node (node (lf 1351717) (lf 1080983768879988826) (lf 1351717) (lf 1351717)) (node (lf 123159329751184) (lf 9150621013826612281444) (lf 123159329751184) (lf 123159329751184)) (node (lf 140204243140798) (lf 882809992917844030) (lf 140204243140798) (lf 140204243140798)) (lf 1117009265149542484))) (node (node (node (lf 9739988966106397196292) (lf 125351037075480) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 106114751766673) (lf 125357211287628) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332689952801) (lf 6272613637970259607564) (lf 53332689952801) (lf 53332689952801)) (lf 3490121)) (node (node (lf 1543675923) (lf 12886179926) (lf 1543675923) (lf 1543675923)) (node (lf 17114325151) (lf 1026940568519524428) (lf 17114325151) (lf 17114325151)) (node (lf 1974501) (lf 7674755343157132083220) (lf 1974501) (lf 1974501)) (lf 3424633)) (node (node (lf 10537312397) (lf 981884785868357686) (lf 10537312397) (lf 10537312397)) (node (lf 99740291233317385788735498) (lf 1026943867054456918) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 7305793446681575456800) (lf 811059) (lf 811059)) (lf 119858310889483)) (node (node (lf 10847144907794593103878) (lf 1080992564973011050) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 186922681647172) (lf 5534689829625983565832) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260681) (lf 1071965575314260038) (lf 3260681) (lf 3260681)) (lf 1026940568519524359)))) (node (node (node (node (lf 1138821) (lf 1117018061242564708) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 1053942375476985910) (lf 11745468587) (lf 11745468587)) (node (lf 136354476007636) (lf 828747002958528520) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326231) (lf 8191291226307494019142) (lf 3326231) (lf 3326231))) (node (node (lf 774704907278172292) (lf 1026940568519524376) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633159703) (lf 131954281152598) (lf 65424633159703) (lf 65424633159703)) (node (lf 6778806307) (lf 7674755338759085572108) (lf 6778806307) (lf 6778806307)) (lf 3424599)) (node (node (lf 10182981044251920580612) (lf 1026937273742819412) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161584323) (lf 1117024657037197388) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 891813891356016662) (lf 62129856929895) (lf 62129856929895)) (lf 100064618266648)) (node (node (lf 14966579351) (lf 119858310889548) (lf 14966579351) (lf 14966579351)) (node (lf 7449747535) (lf 8855446081551400173658) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 882806693175001126) (lf 7986667575) (lf 7986667575)) (lf 119859653468250))) (node (node (node (lf 2483101701) (lf 139648446742552) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 1116992771199778870) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066907) (lf 936849886690279432) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 1695883) (lf 1144050653250650136) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 1035953271506518116) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848296484) (lf 8191075026037589147668) (lf 195719848296484) (lf 195719848296484)) (lf 3457381)) (node (node (lf 100065692762246) (lf 1080983767806247002) (lf 100065692762246) (lf 100065692762246)) (node (lf 125358554259650) (lf 9371927890719907987540) (lf 125358554259650) (lf 125358554259650)) (node (lf 140203907735783) (lf 7453223280784909303834) (lf 140203907735783) (lf 140203907735783)) (lf 136347495104523)) (node (node (lf 1008911880453062800) (lf 119858310889558) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1712209) (lf 9150612004428334268512) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 882806693846089776) (lf 2089087) (lf 2089087)) (lf 131950455947340))) (node (node (node (lf 1105927) (lf 12885606424) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 9150620988537844842550) (lf 1450033) (lf 1450033)) (node (lf 69825364451415) (lf 8781587002582412951560) (lf 69825364451415) (lf 69825364451415)) (lf 3522869)) (node (node (lf 5436088337) (lf 954863187030343734) (lf 5436088337) (lf 5436088337)) (node (lf 1432213954964602910) (lf 1035944469373550668) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 16577781959) (lf 999900282278887444) (lf 16577781959) (lf 16577781959)) (lf 3441009)) (node (node (lf 14698143899) (lf 1117019161895043174) (lf 14698143899) (lf 14698143899)) (node (lf 1035941177349128326) (lf 8855491114249139077204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 7305658338692754096160) (lf 1974385) (lf 1974385)) (lf 126454307012619)) (node (node (lf 11611185315) (lf 1035951071141085280) (lf 11611185315) (lf 11611185315)) (node (lf 131956429430928) (lf 9150666049822886068324) (lf 131956429430928) (lf 131956429430928)) (node (lf 3195139) (lf 999903583229689918) (lf 3195139) (lf 3195139)) (lf 123154362794070))) (node (node (node (lf 221195) (lf 136347495530520) (lf 221195) (lf 221195)) (node (lf 16174686353) (lf 136352327729228) (lf 16174686353) (lf 16174686353)) (node (lf 193520556703776) (lf 8191102043237306908684) (lf 193520556703776) (lf 193520556703776)) (lf 3342667)) (node (node (lf 3422740499) (lf 126456723374182) (lf 3422740499) (lf 3422740499)) (node (lf 106115691389089) (lf 1117012562409111628) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925227) (lf 999917874464931860) (lf 1925227) (lf 1925227)) (lf 3539321)) (node (node (lf 4228128799) (lf 1080963977670688822) (lf 4228128799) (lf 4228128799)) (node (lf 1053955576127045770) (lf 1144037459110920278) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023635) (lf 972891879459389472) (lf 2023635) (lf 2023635)) (lf 100060658843655)) (node (node (lf 12416508069) (lf 1144050656337707128) (lf 12416508069) (lf 12416508069)) (node (lf 119311307530437) (lf 6124985639985762959368) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244301) (lf 999913478834339920) (lf 3244301) (lf 3244301)) (lf 1053962166686400523)))) (node (node (node (node (lf 1204359) (lf 1144046255204073483) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 954863182332723254) (lf 15772016811) (lf 15772016811)) (node (lf 16644833497) (lf 972865489569316872) (lf 16644833497) (lf 16644833497)) (lf 3195163)) (node (node (lf 385035) (lf 1035951066443415576) (lf 385035) (lf 385035)) (node (lf 101717107957911) (lf 1026940574693621850) (lf 101717107957911) (lf 101717107957911)) (node (lf 15369789635) (lf 8781650055176219508748) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 116558232961156) (lf 1117009266290393172) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235342531) (lf 1026937269984608340) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574823) (lf 1071957876451164182) (lf 69826572574823) (lf 69826572574823)) (lf 116557292929048)) (node (node (lf 1297054836638023696) (lf 131952938975308) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7449731143) (lf 8855464095949909688410) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 118759605190694) (lf 17114783975) (lf 17114783975)) (lf 128655746220043))) (node (node (node (lf 4630683653) (lf 128654404042776) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 9150566945342316298294) (lf 4228243495) (lf 4228243495)) (node (lf 1794261) (lf 7674701293364533772296) (lf 1794261) (lf 1794261)) (lf 3309863)) (node (node (lf 1695903) (lf 116559776546900) (lf 1695903) (lf 1695903)) (node (lf 12819259563) (lf 1053968769527660646) (lf 12819259563) (lf 12819259563)) (node (lf 1892455) (lf 828753600833699860) (lf 1892455) (lf 1892455)) (lf 3408231)) (node (node (lf 13745439023113) (lf 1035951070067343456) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026937276495052932) (lf 8855446078252865290324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411994831) (lf 8191120065332397817882) (lf 131407411994831) (lf 131407411994831)) (lf 11544002571)) (node (node (lf 3422871587) (lf 128654404042838) (lf 3422871587) (lf 3422871587)) (node (lf 6510223437) (lf 9150621011627589025888) (lf 6510223437) (lf 6510223437)) (node (lf 1720444884563509310) (lf 7305766433879904206896) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 981901273039798279))) (node (node (node (lf 581639) (lf 128655746220056) (lf 581639) (lf 581639)) (node (lf 11879702701) (lf 9371999931821271629878) (lf 11879702701) (lf 11879702701)) (node (lf 140202833862815) (lf 7231790286609372577804) (lf 140202833862815) (lf 140202833862815)) (lf 3309887)) (node (node (lf 11879456909) (lf 1026920781068402742) (lf 11879456909) (lf 11879456909)) (node (lf 17114341567) (lf 1144030862041055308) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 7305793440084505690132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)) (node (node (lf 88521223397517) (lf 1144042958682570858) (lf 88521223397517) (lf 88521223397517)) (node (lf 5436383241) (lf 9372026969911710318676) (lf 5436383241) (lf 5436383241)) (node (lf 202317723467824) (lf 972874287273082912) (lf 202317723467824) (lf 202317723467824)) (lf 136349911810059)) (node (node (lf 15369347237) (lf 1144037462198173792) (lf 15369347237) (lf 15369347237)) (node (lf 6107619411) (lf 9150666050922397696102) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 936856486981271620) (lf 3318163) (lf 3318163)) (lf 126452897726550))) (node (node (node (lf 1269899) (lf 1080980466318344216) (lf 1269899) (lf 1269899)) (node (lf 1499315) (lf 1008922877649223764) (lf 1499315) (lf 1499315)) (node (lf 123710025179345) (lf 8191120057635816423436) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 12013707411) (lf 139650862907518) (lf 12013707411) (lf 12013707411)) (node (lf 106115624272048) (lf 1053965465221333068) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630363545429098570) (lf 828750302432985110) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359103)) (node (node (lf 6375596059) (lf 116561118855252) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 1144039658134208598) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 936849888569327652) (lf 1728691) (lf 1728691)) (lf 1008906378532012043)) (node (node (lf 11879620745) (lf 981890284097585206) (lf 11879620745) (lf 11879620745)) (node (lf 119311307415701) (lf 7231790284410349322248) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 1071978769453793374) (lf 3162383) (lf 3162383)) (lf 1026943867054456843))))) (node (node (node (node (node (lf 155653) (lf 1080987063388209163) (lf 155653) (lf 155653)) (node (lf 1515697) (lf 1116998272918945846) (lf 1515697) (lf 1515697)) (node (lf 52232641372183) (lf 8191020976244990836744) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 8781541999571487998020) (lf 3195157) (lf 3195157))) (node (node (lf 9887797105876965343236) (lf 125351037157400) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 417813) (lf 1117009268706312276) (lf 417813) (lf 417813)) (node (lf 15101206689) (lf 909828289194442764) (lf 15101206689) (lf 15101206689)) (lf 3391829)) (node (node (lf 12013756563) (lf 125354795368524) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 1080989262411497548) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 828753600967917590) (lf 131407411962027) (lf 131407411962027)) (lf 3506559)) (node (node (lf 10805829783) (lf 126456723505254) (lf 10805829783) (lf 10805829783)) (node (lf 1495239061920104460) (lf 1080992560946430038) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147479) (lf 7674737337554715590692) (lf 8121147479) (lf 8121147479)) (lf 1144014369366392839))) (node (node (node (lf 1335443) (lf 116558702215192) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 8855392018564662329398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1558297154224275530) (lf 828759097586614280) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178785)) (node (node (lf 1187979) (lf 1117018059967332376) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 1144034165005467738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8634112179769926238370) (lf 972859992816402452) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408225)) (node (node (lf 30238650343447) (lf 126454307012694) (lf 30238650343447) (lf 30238650343447)) (node (lf 55530505150531) (lf 1144030862041071700) (lf 55530505150531) (lf 55530505150531)) (node (lf 110620845065368920025317422) (lf 7674728322658879438870) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123151744958475)) (node (node (lf 106113677893777) (lf 1008922876307046484) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040730831) (lf 9150639022727563657306) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 7305793449980110340134) (lf 25233924214) (lf 25233924214)) (lf 123154362794060))) (node (node (node (lf 13221568645) (lf 100061329932312) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 8855446061760190873654) (lf 16040468655) (lf 16040468655)) (node (lf 123159933780124) (lf 8191237149027105013768) (lf 123159933780124) (lf 123159933780124)) (lf 3211569)) (node (node (lf 2214731789) (lf 126455381196902) (lf 2214731789) (lf 2214731789)) (node (lf 12752142490) (lf 1117021363334217834) (lf 12752142490) (lf 12752142490)) (node (lf 13208400242012121219142) (lf 7674638249566820237332) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441003)) (node (node (lf 1269787) (lf 1035953269090599012) (lf 1269787) (lf 1269787)) (node (lf 6912860231) (lf 8855464092651374805076) (lf 6912860231) (lf 6912860231)) (node (lf 140203773452463) (lf 118759605092378) (lf 140203773452463) (lf 140203773452463)) (lf 116558702215179)) (node (node (lf 11476983971) (lf 1026940573351444570) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353743) (lf 9372026976508780085344) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773386943) (lf 8191246178216592326704) (lf 140203773386943) (lf 140203773386943)) (lf 1026937269984591883))) (node (node (node (lf 1122313) (lf 5771984920) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 12885606476) (lf 12953460909) (lf 12953460909)) (node (lf 1144037465621381278) (lf 7305586270103599759372) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342663)) (node (node (lf 11879587985) (lf 1144014371380248630) (lf 11879587985) (lf 11879587985)) (node (lf 12819292319) (lf 131948912230476) (lf 12819292319) (lf 12819292319)) (node (lf 1974503) (lf 7674737328758622568468) (lf 1974503) (lf 1974503)) (lf 3252619)) (node (node (lf 88521223348365) (lf 100067101474870) (lf 88521223348365) (lf 88521223348365)) (node (lf 99739700883462732043010058) (lf 1080983764853276758) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 118759605141536) (lf 974947) (lf 974947)) (lf 116559775956999)) (node (node (lf 30239724199971) (lf 1080990365949755494) (lf 30239724199971) (lf 30239724199971)) (node (lf 981901281160872082) (lf 9372063014101892137072) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178761) (lf 936857586492899398) (lf 3178761) (lf 3178761)) (lf 139647037456470)))) (node (node (node (node (lf 548883) (lf 1035953267949748324) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 981884780365316150) (lf 1400875) (lf 1400875)) (node (lf 12618104419007622332438) (lf 7305586267904576503816) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211543) (lf 999917877686157380) (lf 3211543) (lf 3211543))) (node (node (lf 6346382602072256233604) (lf 136347495612440) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 125357211287638) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 972885281047347212) (lf 6913040483) (lf 6913040483)) (lf 3539285)) (node (node (lf 5704425491) (lf 136349911810124) (lf 5704425491) (lf 5704425491)) (node (lf 6644359235) (lf 1144040757645852748) (lf 6644359235) (lf 6644359235)) (node (lf 130857655943338) (lf 7305703369191469744150) (lf 130857655943338) (lf 130857655943338)) (lf 9060401163)) (node (node (lf 12819095707) (lf 139650863038590) (lf 12819095707) (lf 12819095707)) (node (lf 5436465227) (lf 1144050653250650198) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 828759099599880230) (lf 8523800631) (lf 8523800631)) (lf 12885606407))) (node (node (node (lf 1089541) (lf 126454307012632) (lf 1089541) (lf 1089541)) (node (lf 96768634421388) (lf 1026920777310191670) (lf 96768634421388) (lf 96768634421388)) (node (lf 14967070875) (lf 882806691161735176) (lf 14967070875) (lf 14967070875)) (lf 3195173)) (node (node (lf 1695889) (lf 1144040757645852696) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 1080987068757049440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195719848542244) (lf 7305631310497920057364) (lf 195719848542244) (lf 195719848542244)) (lf 3375461)) (node (node (lf 84023517546408279781031942) (lf 1026940572277702746) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042086981) (lf 8634058127770183745620) (lf 55531042086981) (lf 55531042086981)) (node (lf 140203907735787) (lf 8191246163922941165590) (lf 140203907735787) (lf 140203907735787)) (lf 131950455947288)) (node (node (lf 1008894837821505680) (lf 1080980470345105492) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972615) (lf 8486529217773582450784) (lf 14966972615) (lf 14966972615)) (node (lf 16712130745) (lf 8191246172719034187814) (lf 16712130745) (lf 16712130745)) (lf 126450682920967))) (node (node (node (lf 11074183301) (lf 1116992771199516696) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 9150611981338590085174) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701911) (lf 7674755336560062316552) (lf 69825498701911) (lf 69825498701911)) (lf 3391797)) (node (node (lf 3288473609) (lf 139649520730238) (lf 3288473609) (lf 3288473609)) (node (lf 69823216672815) (lf 981901273039798348) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007367) (lf 891813891221798932) (lf 15504007367) (lf 15504007367)) (lf 3309935)) (node (node (lf 10537361555) (lf 1144039660147687524) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 8855473099850629562452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762365821102) (lf 828752502127362080) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 123155772080135)) (node (node (lf 6778298403) (lf 1117012565899018330) (lf 6778298403) (lf 6778298403)) (node (lf 131955422773392) (lf 9371981942711529554020) (lf 131955422773392) (lf 131955422773392)) (node (lf 140203706269886) (lf 891817192172601406) (lf 140203706269886) (lf 140203706269886)) (lf 1144030862041055239))) (node (node (node (lf 79174032212100) (lf 126450682920984) (lf 79174032212100) (lf 79174032212100)) (node (lf 132504104607917) (lf 126456722931788) (lf 132504104607917) (lf 132504104607917)) (node (lf 193520556818512) (lf 828750301761896460) (lf 193520556818512) (lf 193520556818512)) (lf 3162443)) (node (node (lf 1812111379) (lf 119859653607514) (lf 1812111379) (lf 1812111379)) (node (lf 140200551833759) (lf 1035947767908483148) (lf 140200551833759) (lf 140200551833759)) (node (lf 2040037) (lf 972891878654083092) (lf 2040037) (lf 2040037)) (lf 3449251)) (node (node (lf 720662262378037388) (lf 1008906383632629814) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129206509461699) (lf 1035951066443415638) (lf 129206509461699) (lf 129206509461699)) (node (lf 679987) (lf 972885282389524512) (lf 679987) (lf 679987)) (lf 123156845821963)) (node (node (lf 12282290339) (lf 1117021361992040554) (lf 12282290339) (lf 12282290339)) (node (lf 186922681647124) (lf 5682263782215928414216) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293449) (lf 936859785516154954) (lf 3293449) (lf 3293449)) (lf 1026940568519524363)))) (node (node (node (node (lf 1204357) (lf 1144039659006836836) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 1080963973643862070) (lf 11611234467) (lf 11611234467)) (node (lf 15034163412) (lf 7674539163777948139528) (lf 15034163412) (lf 15034163412)) (node (lf 3424537) (lf 999917877820375110) (lf 3424537) (lf 3424537))) (node (node (lf 139275) (lf 1117012562409111576) (lf 139275) (lf 139275)) (node (lf 11437512784544503578662) (lf 136352327729238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181492323) (lf 8191264172823892541452) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 85771907383428) (lf 1035944472997576788) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235326147) (lf 1144050653250650188) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574827) (lf 936849887629803542) (lf 69826572574827) (lf 69826572574827)) (lf 12886007832)) (node (node (lf 14966841503) (lf 123156845822028) (lf 14966841503) (lf 14966841503)) (node (lf 5302214727) (lf 9150593986731289870426) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 891813892429758502) (lf 17114800375) (lf 17114800375)) (lf 123158187999243))) (node (node (node (lf 1409392645) (lf 12886310936) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 8412697182392592056374) (lf 4228259887) (lf 4228259887)) (node (lf 122610245001371) (lf 118759604944904) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 1302663) (lf 100067102130230) (lf 1302663) (lf 1302663)) (node (lf 16711622839) (lf 1080989267780304996) (lf 16711622839) (lf 16711622839)) (node (lf 15369789637) (lf 828752501322055700) (lf 15369789637) (lf 15369789637)) (lf 3506533)) (node (node (lf 100066162565254) (lf 1117012564825276506) (lf 100066162565254) (lf 100066162565254)) (node (lf 116561454579844) (lf 8412724220483030745172) (lf 116561454579844) (lf 116561454579844)) (node (lf 140203907735759) (lf 828753601236353050) (lf 140203907735759) (lf 140203907735759)) (lf 136348770959384)) (node (node (lf 1335331) (lf 123156845822038) (lf 1335331) (lf 1335331)) (node (lf 5436465229) (lf 9371972933313251541088) (lf 5436465229) (lf 5436465229)) (node (lf 69826438225983) (lf 891813893100847152) (lf 69826438225983) (lf 69826438225983)) (lf 131948912148491))) (node (node (node (lf 73735) (lf 123158187999256) (lf 73735) (lf 73735)) (node (lf 167129056133136) (lf 9371981917422762115126) (lf 167129056133136) (lf 167129056133136)) (node (lf 69825364451359) (lf 999917873659625480) (lf 69825364451359) (lf 69825364451359)) (lf 3359031)) (node (node (lf 5436219409) (lf 100066027814966) (lf 5436219409) (lf 5436219409)) (node (lf 12953575607) (lf 1053958868151468108) (lf 12953575607) (lf 12953575607)) (node (lf 15503777959) (lf 1071957876316946452) (lf 15503777959) (lf 15503777959)) (lf 3457393)) (node (node (lf 14698111123) (lf 1144040759659315302) (lf 14698111123) (lf 14698111123)) (node (lf 5436399685) (lf 9150639019429028773972) (lf 5436399685) (lf 5436399685)) (node (lf 62129856716849) (lf 972868789714862112) (lf 62129856716849) (lf 62129856716849)) (lf 128653330300935)) (node (node (lf 15369281699) (lf 1053965469650600032) (lf 15369281699) (lf 15369281699)) (node (lf 1728595) (lf 9372026978707803340900) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 1071961177267748926) (lf 3227907) (lf 3227907)) (lf 123151745466379))) (node (node (node (lf 352267) (lf 139646433067032) (lf 352267) (lf 352267)) (node (lf 132504104607889) (lf 139650862661708) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101321433) (lf 7010528436916257636364) (lf 15101321433) (lf 15101321433)) (lf 3375437)) (node (node (lf 5570224147) (lf 128655746629738) (lf 5570224147) (lf 5570224147)) (node (lf 106115691323553) (lf 1144034160575987788) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076801099) (lf 7010456384819777716246) (lf 61030076801099) (lf 61030076801099)) (lf 3187075)) (node (node (lf 6375612447) (lf 1116992774689718326) (lf 6375612447) (lf 6375612447)) (node (lf 1053962173398212746) (lf 1035953265466703958) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023603) (lf 828753601907441700) (lf 2023603) (lf 2023603)) (lf 981884780365135879)) (node (node (lf 1368229) (lf 105565330702390) (lf 1368229) (lf 1368229)) (node (lf 14295916741) (lf 6493920521460625080328) (lf 14295916741) (lf 14295916741)) (node (lf 3260685) (lf 1071971072872398928) (lf 3260685) (lf 3260685)) (lf 1117012562409111563)))) (node (node (node (node (lf 1597575) (lf 1144050654123114616) (lf 1597575) (lf 1597575)) (node (lf 15771984035) (lf 8043735279319965663286) (lf 15771984035) (lf 15771984035)) (node (lf 136354476007636) (lf 7674584199774221926408) (lf 136354476007636) (lf 136354476007636)) (lf 3244315)) (node (node (lf 647179) (lf 1080987063388209176) (lf 647179) (lf 647179)) (node (lf 105015777091735) (lf 1035947773948379226) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 828744804740546580) (lf 15369789603) (lf 15369789603)) (lf 3473755)) (node (node (lf 954848892909928580) (lf 1144030864054665300) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161633475) (lf 1035944469373567060) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574799) (lf 7305766419586253045782) (lf 69826572574799) (lf 69826572574799)) (lf 116553869885451)) (node (node (lf 10625756950164884619280) (lf 136350985551948) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449862223) (lf 9150612001129799385178) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 999900283486847014) (lf 17114783927) (lf 17114783927)) (lf 131954281152523))) (node (node (node (lf 4630814725) (lf 131952938975256) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 9371927874227233570870) (lf 7449468967) (lf 7449468967)) (node (lf 1794205) (lf 972881982243979272) (lf 1794205) (lf 1794205)) (lf 3162411)) (node (node (lf 1695919) (lf 11544002646) (lf 1695919) (lf 1695919)) (node (lf 12819259547) (lf 1080990367291932774) (lf 12819259547) (lf 12819259547)) (node (lf 61029808365607) (lf 7674593213570546450452) (lf 61029808365607) (lf 61029808365607)) (lf 3424615)) (node (node (lf 18143619768329) (lf 1053965468576858208) (lf 18143619768329) (lf 18143619768329)) (node (lf 125358554259588) (lf 9150593983432754987092) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407411994799) (lf 7453277323980437848090) (lf 131407411994799) (lf 131407411994799)) (lf 100066027552779)) (node (node (lf 6644097059) (lf 131952938975318) (lf 6644097059) (lf 6644097059)) (node (lf 7583965261) (lf 9371981940512506298464) (lf 7583965261) (lf 7583965261)) (node (lf 1720444884026638398) (lf 972881984928333872) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 981901273039798283))) (node (node (node (lf 1122439) (lf 131954281152536) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 9150666024534118629430) (lf 106114751783085) (lf 106114751783085)) (node (lf 1144037465621479630) (lf 7453151215494289850380) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3350935)) (node (node (lf 14026940557) (lf 1035927980323160118) (lf 14026940557) (lf 14026940557)) (node (lf 140200686117047) (lf 123151745466444) (lf 140200686117047) (lf 140200686117047)) (node (lf 16175128805) (lf 7453367392674450538516) (lf 16175128805) (lf 16175128805)) (lf 3391859)) (node (node (lf 10805813403) (lf 1117024659453182064) (lf 10805813403) (lf 10805813403)) (node (lf 180325276237892) (lf 9372062998708729348180) (lf 180325276237892) (lf 180325276237892)) (node (lf 16175194321) (lf 855785095008075808) (lf 16175194321) (lf 16175194321)) (lf 139648446742535)) (node (node (lf 15369281669) (lf 1035953270164340836) (lf 15369281669) (lf 15369281669)) (node (lf 6107586579) (lf 9372026979807314968678) (lf 6107586579) (lf 6107586579)) (node (lf 3482023) (lf 118760410644548) (lf 3482023) (lf 3482023)) (lf 126453166162006))) (node (node (node (lf 1400971) (lf 1117009263874179096) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 1026937276158738516) (lf 12282388643) (lf 12282388643)) (node (lf 123710025179297) (lf 8781415867995595816972) (lf 123710025179297) (lf 123710025179297)) (lf 3490125)) (node (node (lf 14161191059) (lf 116558702215244) (lf 14161191059) (lf 14161191059)) (node (lf 106115624272032) (lf 1080987063388209228) (lf 106115624272032) (lf 106115624272032)) (node (lf 1630363545429098538) (lf 7305631311597431685142) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3383707)) (node (node (lf 4228112407) (lf 12886310998) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 1053968763756265558) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 118759605174308) (lf 135255098540210) (lf 135255098540210)) (lf 1035927978913873974)) (node (node (lf 1450149) (lf 1008911881861857334) (lf 1450149) (lf 1450149)) (node (lf 14295802005) (lf 7305577260705321746440) (lf 14295802005) (lf 14295802005)) (node (lf 3211535) (lf 972886383914434622) (lf 3211535) (lf 3211535)) (lf 1035951068658057312))))) (node (node (node (node (node (lf 548869) (lf 1117015861950873696) (lf 548869) (lf 548869)) (node (lf 1450121) (lf 1144019870683217974) (lf 1450121) (lf 1450121)) (node (lf 65426780905495) (lf 8781316786604770230280) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227925) (lf 972888583340376132) (lf 3227925) (lf 3227925))) (node (node (lf 95117487743109) (lf 126450683002904) (lf 95117487743109) (lf 95117487743109)) (node (lf 3422855189) (lf 1144030866470584404) (lf 3422855189) (lf 3422855189)) (node (lf 123709622460577) (lf 936849886958714892) (lf 123709622460577) (lf 123709622460577)) (lf 3424597)) (node (node (lf 14161240211) (lf 126454307012684) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 1117018059967332428) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 7305658333195195957270) (lf 131407411765419) (lf 131407411765419)) (lf 9059893259)) (node (node (lf 12819112095) (lf 128655746760810) (lf 12819112095) (lf 12819112095)) (node (lf 1495237412451287052) (lf 1117021358502264918) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 972886382169604132) (lf 8121147447) (lf 8121147447)) (lf 1144014369366392843))) (node (node (node (lf 1597587) (lf 10469687320) (lf 1597587) (lf 1597587)) (node (lf 96768634470564) (lf 9150539923744552026166) (lf 96768634470564) (lf 96768634470564)) (node (lf 1558297154224275482) (lf 7674638242969750470664) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211553)) (node (node (lf 1187975) (lf 1144039658134208536) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925158) (lf 1026943873228505184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 8191029990041315360788) (lf 1876069) (lf 1876069)) (lf 3440993)) (node (node (lf 47832447000599) (lf 131951865233494) (lf 47832447000599) (lf 47832447000599)) (node (lf 5704884293) (lf 8265123246295321624660) (lf 5704884293) (lf 5704884293)) (node (lf 110621361578709332299202606) (lf 972885281718435862) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 125351036649479)) (node (node (lf 123708011454621) (lf 1026937274816561236) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893198023) (lf 9150666044325327929434) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 972885282792177702) (lf 25233924214) (lf 25233924214)) (lf 123151745384459))) (node (node (node (lf 10000375941) (lf 1008906378532012056) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 9150593966940080570422) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 7674737322161552801800) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 3288473613) (lf 128654404452458) (lf 3288473613) (lf 3288473613)) (node (lf 12752076954) (lf 1144042961098489962) (lf 12752076954) (lf 12752076954)) (node (lf 13208400242012121219110) (lf 972874286467776532) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457387)) (node (node (lf 1270031589404983306) (lf 1053967667600113764) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 6912925767) (lf 9150611997831264501844) (lf 6912925767) (lf 6912925767)) (node (lf 9372026984762366017742) (lf 972881983451938842) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 10469687307)) (node (node (lf 15235113123) (lf 1035947772606201946) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353681) (lf 9372063005305799114848) (lf 132506252353681) (lf 132506252353681)) (node (lf 140204243271902) (lf 972891880533131312) (lf 140204243271902) (lf 140204243271902)) (lf 1035944469373550603))) (node (node (node (lf 1677795333) (lf 119852807847960) (lf 1677795333) (lf 1677795333)) (node (lf 11879686289) (lf 119859653066828) (lf 11879686289) (lf 11879686289)) (node (lf 1144036915530023070) (lf 6272586616372495335436) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408201)) (node (node (lf 14027071633) (lf 12886179916) (lf 14027071633) (lf 14027071633)) (node (lf 17114325175) (lf 136347495612492) (lf 17114325175) (lf 17114325175)) (node (lf 2040039) (lf 972886381095862292) (lf 2040039) (lf 2040039)) (lf 3375481)) (node (node (lf 10805813397) (lf 954863188104085558) (lf 10805813397) (lf 10805813397)) (node (lf 99740291179273090748661770) (lf 1117012562409111638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 999900283084193824) (lf 974931) (lf 974931)) (lf 116559775957003)) (node (node (lf 56628540203047) (lf 1117019162968784998) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 118760544862278) (lf 3211529) (lf 3211529)) (lf 139646433148939)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080989262411497483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342097980609806346) (lf 1008906378532192310) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 103367511432038389123694614) (lf 7674521149379438624776) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227927) (lf 1071975471724216388) (lf 3227927) (lf 3227927))) (node (node (lf 702640716170477700) (lf 139646433148952) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 30239992635415) (lf 126456722931798) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181475939) (lf 972886380558991372) (lf 7181475939) (lf 7181475939)) (lf 3359063)) (node (node (lf 5704458261) (lf 139648446742604) (lf 5704458261) (lf 5704458261)) (node (lf 13356277955) (lf 1117021358502264908) (lf 13356277955) (lf 13356277955)) (node (lf 129207784521898) (lf 855785094336987158) (lf 129207784521898) (lf 129207784521898)) (lf 10469179399)) (node (node (lf 14966579355) (lf 116559775957068) (lf 14966579355) (lf 14966579355)) (node (lf 5436465223) (lf 8412724223781565628506) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 7305703377987562766374) (lf 7986798679) (lf 7986798679)) (lf 12886040662))) (node (node (node (lf 872488965) (lf 131951865233432) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1035927976699150390) (lf 1433647) (lf 1433647)) (node (lf 14698504347) (lf 891813890416492552) (lf 14698504347) (lf 14698504347)) (lf 3227941)) (node (node (lf 1302667) (lf 1117021358502264856) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 1117015865776078944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 7674566191972782178324) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391845)) (node (node (lf 819742003734659206) (lf 1035947771532460122) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377182403) (lf 8855419056655101018196) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192090831) (lf 972891878788300822) (lf 132507192090831) (lf 132507192090831)) (lf 136347495104519)) (node (node (lf 1008911880453079196) (lf 1117009267364134996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16040714439) (lf 8634103170363527299168) (lf 16040714439) (lf 16040714439)) (node (lf 16711884985) (lf 972891879862042662) (lf 16711884985) (lf 16711884985)) (lf 126450682920971))) (node (node (node (lf 13221666949) (lf 1144014369366392856) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 9371972910223507357750) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701903) (lf 972891877848776712) (lf 69825498701903) (lf 69825498701903)) (lf 3473717)) (node (node (lf 5435957257) (lf 105565331357750) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672799) (lf 1008922871206674508) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577847527) (lf 936849887495585812) (lf 16577847527) (lf 16577847527)) (lf 3375473)) (node (node (lf 14698127515) (lf 1053968767111741542) (lf 14698127515) (lf 14698127515)) (node (lf 126457193447558) (lf 9150621005030519259220) (lf 126457193447558) (lf 126457193447558)) (node (lf 9372026984762097385646) (lf 7305649331493499338784) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 123155772080139)) (node (node (lf 6778298373) (lf 1144034163663290458) (lf 6778298373) (lf 6778298373)) (node (lf 1080987069898670224) (lf 9150639028225121796196) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1148553160883421374) (lf 936853188446388286) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 1144030862041055243))) (node (node (node (lf 1138699) (lf 128649974611992) (lf 1138699) (lf 1138699)) (node (lf 12953460881) (lf 128655746220108) (lf 12953460881) (lf 12953460881)) (node (lf 193520556818464) (lf 7453205258689818394636) (lf 193520556818464) (lf 193520556818464)) (lf 3195211)) (node (node (lf 3422724115) (lf 123158188490848) (lf 3422724115) (lf 3422724115)) (node (lf 9371810785588483047582) (lf 1053962166686400588) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2040049) (lf 8191291198819703324692) (lf 2040049) (lf 2040049)) (lf 3473785)) (node (node (lf 2214846491) (lf 1026920782142144566) (lf 2214846491) (lf 2214846491)) (node (lf 129207314768067) (lf 1080987063388209238) (lf 129207314768067) (lf 129207314768067)) (node (lf 1666396739890462770) (lf 972886381901168672) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105565330522119)) (node (node (lf 15503646887) (lf 1144042959756312682) (lf 15503646887) (lf 15503646887)) (node (lf 1531270608053633044) (lf 5903624711100845686792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 118760813297738) (lf 3178765) (lf 3178765)) (lf 1026940571136852058)))) (node (node (node (node (lf 1335429) (lf 1117019160485757030) (lf 1335429) (lf 1335429)) (node (lf 129204227498147) (lf 1116992771199696950) (lf 129204227498147) (lf 129204227498147)) (node (lf 136354476007636) (lf 828750301493461000) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522841) (lf 999917878491463760) (lf 3522841) (lf 3522841))) (node (node (lf 139271) (lf 1144034160575987736) (lf 139271) (lf 139271)) (node (lf 11437512784544503578646) (lf 139650862661718) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181459491) (lf 8781559983183671934988) (lf 7181459491) (lf 7181459491)) (lf 3359067)) (node (node (lf 954848892909928580) (lf 1053958871507091540) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624729795) (lf 981901273039814740) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929871) (lf 118759605059606) (lf 62129856929871) (lf 62129856929871)) (lf 9060319256)) (node (node (lf 1318945) (lf 126455380754508) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 8486529214475047567450) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 909828290939273254) (lf 16712130791) (lf 16712130791)) (lf 125357211287559))) (node (node (node (lf 2483134469) (lf 11543347224) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 8634058111277509328950) (lf 7449485359) (lf 7449485359)) (node (lf 999919527894007962) (lf 999900281473581064) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943)) (node (node (lf 1695879) (lf 12886311068) (lf 1695879) (lf 1695879)) (node (lf 16711688377) (lf 1117018064799334500) (lf 16711688377) (lf 16711688377)) (node (lf 15369543845) (lf 7674584206371291693076) (lf 15369543845) (lf 15369543845)) (lf 3539301)) (node (node (lf 819742003734659206) (lf 1144034162589548634) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125357547602052) (lf 8486511196778003169364) (lf 125357547602052) (lf 125357547602052)) (node (lf 140203907735727) (lf 7453250302382673575962) (lf 140203907735727) (lf 140203907735727)) (lf 139647037456408)) (node (node (lf 2617548835) (lf 125355869110358) (lf 2617548835) (lf 2617548835)) (node (lf 6510223439) (lf 8634112177562782056544) (lf 6510223439) (lf 6510223439)) (node (lf 1720444884563640414) (lf 936849889374634032) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 139646433067019))) (node (node (node (lf 188423) (lf 125357211287576) (lf 188423) (lf 188423)) (node (lf 1369155862660497424) (lf 8855491097756464660534) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 140202833862875) (lf 1071975467697684488) (lf 140202833862875) (lf 140202833862875)) (lf 3522871)) (node (node (lf 9731940489) (lf 981884784794615862) (lf 9731940489) (lf 9731940489)) (node (lf 12953575599) (lf 1080980466318344268) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526567) (lf 7674701299961603538964) (lf 131407143526567) (lf 131407143526567)) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 1080992563899269226) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294601) (lf 9371999948313946046548) (lf 4765294601) (lf 4765294601)) (node (lf 202317723713616) (lf 828759099197227040) (lf 202317723713616) (lf 202317723713616)) (lf 131951865233415)) (node (node (lf 125905692565667) (lf 1080987067414872160) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 9372063007504822370404) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 891820490707484740) (lf 3260675) (lf 3260675)) (lf 125351037157387))) (node (node (node (lf 614411) (lf 1026937269984591896) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 116561118150740) (lf 1466419) (lf 1466419)) (node (lf 15101321425) (lf 7453250294686092181516) (lf 15101321425) (lf 15101321425)) (lf 3391821)) (node (node (lf 10134659219) (lf 131954281513072) (lf 10134659219) (lf 10134659219)) (node (lf 106115288670369) (lf 1026943867054456908) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076604459) (lf 7305604289999667413014) (lf 61030076604459) (lf 61030076604459)) (lf 3219847)) (node (node (lf 2080595991) (lf 1144014372453990454) (lf 2080595991) (lf 2080595991)) (node (lf 1053962173196812426) (lf 1080989262411497558) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1859795) (lf 882806693040783396) (lf 1859795) (lf 1859795)) (lf 981884780365135883)) (node (node (lf 1450151) (lf 954868686333313078) (lf 1450151) (lf 1450151)) (node (lf 14564368581) (lf 828743704423596040) (lf 14564368581) (lf 14564368581)) (node (lf 3293453) (lf 122060287705182) (lf 3293453) (lf 3293453)) (lf 1144034160575987723)))) (node (node (node (node (lf 1204363) (lf 11544002584) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 8265096208204882935862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 385031) (lf 1117015860944044056) (lf 385031) (lf 385031)) (node (lf 135802505339063) (lf 1053962172457893978) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772475619) (lf 7231799298206673846292) (lf 15772475619) (lf 15772475619)) (lf 3490139)) (node (node (lf 116558702747780) (lf 119857237147734) (lf 116558702747780) (lf 116558702747780)) (node (lf 15235375299) (lf 1053958868151484500) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574767) (lf 972881983183503382) (lf 69826572574767) (lf 69826572574767)) (lf 9060401176)) (node (node (lf 10625756950164884619280) (lf 139649520484428) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027448523) (lf 9371972930014716657754) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 1071957877524906022) (lf 16577781943) (lf 16577781943)) (lf 136352327729163))) (node (node (node (lf 9463472261) (lf 136350985551896) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 8412724203990356328502) (lf 7449600047) (lf 7449600047)) (node (lf 1843413) (lf 7305793433487435923464) (lf 1843413) (lf 1843413)) (lf 3195179)) (node (node (lf 7600842271574581133446) (lf 119858311430234) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819194011) (lf 1117019164310962278) (lf 12819194011) (lf 12819194011)) (node (lf 56631493189671) (lf 972868788909555732) (lf 56631493189671) (lf 56631493189671)) (lf 3457383)) (node (node (lf 18143619751945) (lf 1080987066341130336) (lf 18143619751945) (lf 18143619751945)) (node (lf 5839052867) (lf 9371954912317672259668) (lf 5839052867) (lf 5839052867)) (node (lf 140203773485263) (lf 882806692369694746) (lf 140203773485263) (lf 140203773485263)) (lf 12886179851)) (node (node (lf 11476967587) (lf 136350985551958) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192781) (lf 8855491120846208843872) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204310388959) (lf 972885283463266352) (lf 140204310388959) (lf 140204310388959)) (lf 1008922871206674439))) (node (node (node (lf 1237127) (lf 136352327729176) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 9372026953419035902006) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008928926708908190) (lf 7674512144379207122956) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3547567)) (node (node (lf 10805715081) (lf 1053942378832674870) (lf 10805715081) (lf 10805715081)) (node (lf 140200686117039) (lf 125351037157452) (lf 140200686117039) (lf 140200686117039)) (node (lf 16711999717) (lf 7674728321559367811092) (lf 16711999717) (lf 16711999717)) (lf 3424627)) (node (node (lf 86322065875085) (lf 1144046257217454192) (lf 86322065875085) (lf 86322065875085)) (node (lf 180325276221448) (lf 1026940568519524438) (lf 180325276221448) (lf 180325276221448)) (node (lf 16175194289) (lf 882806692772347936) (lf 16175194289) (lf 16175194289)) (lf 139648446742539)) (node (node (lf 125905692565637) (lf 1053967668673855588) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698586323) (lf 9372063008604333998182) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 999906881764573252) (lf 3514795) (lf 3514795)) (lf 128649974693899))) (node (node (node (lf 1663115) (lf 1144030862041055256) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 1035944475413495892) (lf 12282388627) (lf 12282388627)) (node (lf 123710025113761) (lf 828759097855049740) (lf 123710025113761) (lf 123710025113761)) (lf 3244369)) (node (node (lf 10403111059) (lf 10469687372) (lf 10403111059) (lf 10403111059)) (node (lf 106115624206496) (lf 1117015860944044108) (lf 106115624206496) (lf 106115624206496)) (node (lf 1630363545428901930) (lf 972865490508840982) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408255)) (node (node (lf 6375596055) (lf 119859653738586) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 1080990361923141718) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 7305766427282834440228) (lf 2023543) (lf 2023543)) (lf 1053942375476805639)) (node (node (lf 12416491657) (lf 1026926280371372086) (lf 12416491657) (lf 12416491657)) (node (lf 972894631594852500) (lf 7453151213295266594824) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244303) (lf 972888582937722942) (lf 3244303) (lf 3244303)) (lf 1035951066443415563))))) (node (node (node (node (node (lf 286731) (lf 1117015860944044043) (lf 286731) (lf 286731)) (node (lf 1515657) (lf 954863182198439990) (lf 1515657) (lf 1515657)) (node (lf 12618104422856248672326) (lf 828744803935240200) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293461) (lf 972891881875308612) (lf 3293461) (lf 3293461))) (node (node (lf 95118293082253) (lf 128649974693912) (lf 95118293082253) (lf 95118293082253)) (node (lf 303125) (lf 119859653066838) (lf 303125) (lf 303125)) (node (lf 1013431976446263456) (lf 118759604977676) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473749)) (node (node (lf 7748434236364146507923) (lf 128653330301004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 1144039658134208588) (lf 5033746499) (lf 5033746499)) (node (lf 130857656139978) (lf 972868789043773462) (lf 130857656139978) (lf 130857656139978)) (lf 10470088715)) (node (node (lf 14966595743) (lf 131954281644144) (lf 14966595743) (lf 14966595743)) (node (lf 1495239061920055308) (lf 1117024657037197398) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800679) (lf 972891879727824932) (lf 8523800679) (lf 8523800679)) (lf 12885524491))) (node (node (node (lf 1597603) (lf 119857237147672) (lf 1597603) (lf 1597603)) (node (lf 96768634470540) (lf 9371900852629469298742) (lf 96768634470540) (lf 96768634470540)) (node (lf 1558297154224209946) (lf 972874285662470152) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244321)) (node (node (lf 1302673) (lf 1080990361923141656) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 1035951072483262560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 55531981545509) (lf 828750302298767380) (lf 55531981545509) (lf 55531981545509)) (lf 3490145)) (node (node (lf 84022336846697872777953286) (lf 136349911810134) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6778626117) (lf 8412697198885266473044) (lf 6778626117) (lf 6778626117)) (node (lf 110621361574202983892762670) (lf 7674737329858134196246) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 125353654517784)) (node (node (lf 123708011454609) (lf 1035944474071318612) (lf 123708011454609) (lf 123708011454609)) (node (lf 14966972619) (lf 9372026973210245202010) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 7674737338654227218470) (lf 25233924214) (lf 25233924214)) (lf 125351037075463))) (node (node (node (lf 11074117765) (lf 1035927976698888216) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 9371954895824997842998) (lf 12819226795) (lf 12819226795)) (node (lf 53332690034775) (lf 972886380290555912) (lf 53332690034775) (lf 53332690034775)) (lf 3260721)) (node (node (lf 5435957261) (lf 131952939335792) (lf 5435957261) (lf 5435957261)) (node (lf 11946770586) (lf 1117024661869101168) (lf 11946770586) (lf 11946770586)) (node (lf 13208400242012120989734) (lf 855785094202769428) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506539)) (node (node (lf 10404368998033136959498) (lf 1080989265364385892) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217821735768159698950) (lf 9371972926716181774420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762366017710) (lf 8191210137324945391642) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 119857237147655)) (node (node (lf 8338730055520019054755) (lf 1053962171115716698) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131956429430990) (lf 8855473108646722584676) (lf 131956429430990) (lf 131956429430990)) (node (lf 140204243271870) (lf 8781587024572645507120) (lf 140204243271870) (lf 140204243271870)) (lf 1117009263874179083))) (node (node (node (lf 1677860873) (lf 123151745384472) (lf 1677860873) (lf 1677860873)) (node (lf 16174686381) (lf 123158187999308) (lf 16174686381) (lf 16174686381)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (lf 3457353)) (node (node (lf 1204243) (lf 116561118724180) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 1008926169741606988) (lf 17114325167) (lf 17114325167)) (node (lf 16712081637) (lf 8191246162823429537812) (lf 16712081637) (lf 16712081637)) (lf 3408249)) (node (node (lf 10805813389) (lf 100067101556790) (lf 10805813389) (lf 10805813389)) (node (lf 99740291233317385855918090) (lf 1144034160575987798) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 1071957877122252832) (lf 811091) (lf 811091)) (lf 119858310889479)) (node (node (lf 10846928735012479320070) (lf 1144040760733057126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734814781461) (lf 972854494452875272) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 999907981276201030) (lf 3227913) (lf 3227913)) (lf 1008926169741606923)))) (node (node (node (node (lf 1106053) (lf 1117018060974129252) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1026920777310109750) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 136904298930389) (lf 972859992011096072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 972891882009526342) (lf 3277079) (lf 3277079))) (node (node (lf 774698310208405636) (lf 1008926169741606936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 128655746220118) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806339) (lf 8191246158425383026700) (lf 6778806339) (lf 6778806339)) (lf 3408215)) (node (node (lf 5704425477) (lf 1008922875233304660) (lf 5704425477) (lf 5704425477)) (node (lf 13624713411) (lf 1144042956669141068) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 882806692101259286) (lf 1957999) (lf 1957999)) (lf 10469179403)) (node (node (lf 12819095703) (lf 11543429196) (lf 12819095703) (lf 12819095703)) (node (lf 6376005711) (lf 8486511200076538052698) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 855785095410728998) (lf 7986798647) (lf 7986798647)) (lf 119859653066763))) (node (node (node (lf 1409359877) (lf 136349911810072) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 1080963973643943990) (lf 3288719403) (lf 3288719403)) (node (lf 122610245066955) (lf 909828288926007304) (lf 122610245066955) (lf 122610245066955)) (lf 3309861)) (node (node (lf 1433739) (lf 1117024657037197336) (lf 1433739) (lf 1433739)) (node (lf 12953526455) (lf 1144037463540351072) (lf 12953526455) (lf 12953526455)) (node (lf 1603336999258325028) (lf 972865490374623252) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424613)) (node (node (lf 86871553228934) (lf 1053962170041974874) (lf 86871553228934) (lf 86871553228934)) (node (lf 125908377182341) (lf 9150566961834990714964) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192090799) (lf 6272613645666841002010) (lf 132507192090799) (lf 132507192090799)) (lf 136348502523928)) (node (node (lf 1008911880453079184) (lf 1144030865128407124) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16040845519) (lf 8855464099248444571744) (lf 16040845519) (lf 16040845519)) (node (lf 136905708208312) (lf 972885283060613162) (lf 136905708208312) (lf 136905708208312)) (lf 128649974611979))) (node (node (node (lf 13221798021) (lf 116561118134296) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 8855473083357955145782) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701855) (lf 8191291192222633558024) (lf 69825498701855) (lf 69825498701855)) (lf 3506485)) (node (node (lf 3288604689) (lf 100066027733046) (lf 3288604689) (lf 3288604689)) (node (lf 1432179319744348190) (lf 1026937269984591948) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 16040911047) (lf 118759605043220) (lf 16040911047) (lf 16040911047)) (lf 3408241)) (node (node (lf 10671579283) (lf 1080990364876013670) (lf 10671579283) (lf 10671579283)) (node (lf 126457663250566) (lf 9371981933915436531796) (lf 126457663250566) (lf 126457663250566)) (node (lf 9372022478413690945710) (lf 828753601639006240) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 125354795368459)) (node (node (lf 1315106069256880132) (lf 1026943871886327904) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1080987069898670224) (lf 9371999957110039068772) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162371) (lf 118760007991358) (lf 3162371) (lf 3162371)) (lf 119852807929867))) (node (node (node (lf 106507) (lf 131948912148504) (lf 106507) (lf 106507)) (node (lf 16174817457) (lf 131954281152588) (lf 16174817457) (lf 16174817457)) (node (lf 1585320401457250336) (lf 828753600296828940) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293515)) (node (node (lf 1812127763) (lf 125357211746404) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 1080983764853276748) (lf 106115691389105) (lf 106115691389105)) (node (lf 136355549855972) (lf 8781587009179482718228) (lf 136355549855972) (lf 136355549855972)) (lf 3506553)) (node (node (lf 2214846487) (lf 1053942379906416694) (lf 2214846487) (lf 2214846487)) (node (lf 981897982089117834) (lf 1117015860944044118) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 8191246169420499304480) (lf 2023651) (lf 2023651)) (lf 105565331185718)) (node (node (lf 8486322024707295297670) (lf 1144046258291196016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 186922681532436) (lf 6051198663690790535176) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195149) (lf 118761215950928) (lf 3195149) (lf 3195149)) (lf 1035947767908483083)))) (node (node (node (node (lf 1597573) (lf 1117019160754192486) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 1144014369366573110) (lf 15772000427) (lf 15772000427)) (node (lf 16644776148) (lf 7305631303900850290696) (lf 16644776148) (lf 16644776148)) (lf 3162395)) (node (node (lf 385041) (lf 1026943867054456856) (lf 385041) (lf 385041)) (node (lf 11437512780695877238806) (lf 1008926176184107098) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772459235) (lf 972891878117212172) (lf 15772459235) (lf 15772459235)) (lf 3391835)) (node (node (lf 116558702747794) (lf 1080980469271363668) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161600707) (lf 1008922871206690900) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929839) (lf 999900282413105174) (lf 62129856929839) (lf 62129856929839)) (lf 5100470283)) (node (node (lf 53328528744465) (lf 128654404042828) (lf 53328528744465) (lf 53328528744465)) (node (lf 6375989319) (lf 8634103167064992415834) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 936849888703545382) (lf 16712130743) (lf 16712130743)) (lf 125357211287563))) (node (node (node (lf 4630618117) (lf 125355869110296) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 8855419040162426601526) (lf 7449468971) (lf 7449468971)) (node (lf 1843419) (lf 1071957875511640072) (lf 1843419) (lf 1843419)) (lf 3260711)) (node (node (lf 1433759) (lf 11544002636) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 1144039662563606628) (lf 136352328261814) (lf 136352328261814)) (node (lf 125909249589412) (lf 972867689397911572) (lf 125909249589412) (lf 125909249589412)) (lf 3359079)) (node (node (lf 18143619768341) (lf 1026943870812586080) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026937276495052932) (lf 8634085149367948017748) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773485287) (lf 7674611231267590848538) (lf 140203773485287) (lf 140203773485287)) (lf 11544002567)) (node (node (lf 2885984291) (lf 126455380754518) (lf 2885984291) (lf 2885984291)) (node (lf 7583965263) (lf 8855473106447699329120) (lf 7583965263) (lf 7583965263)) (node (lf 1720444884563640382) (lf 118759605272624) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 116554004594699))) (node (node (node (lf 319495) (lf 126456722931736) (lf 319495) (lf 319495)) (node (lf 1369155862660497424) (lf 9150639002936354357302) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 140202833862863) (lf 828743704692031500) (lf 140202833862863) (lf 140202833862863)) (lf 3277119)) (node (node (lf 10805715085) (lf 1008906382558887990) (lf 10805715085) (lf 10805715085)) (node (lf 12953575583) (lf 1117009263874179148) (lf 12953575583) (lf 12953575583)) (node (lf 135805726941351) (lf 972881983049285652) (lf 135805726941351) (lf 135805726941351)) (lf 3506545)) (node (node (lf 88521223397525) (lf 1117021360918298730) (lf 88521223397525) (lf 88521223397525)) (node (lf 5436399625) (lf 9150666041026793046100) (lf 5436399625) (lf 5436399625)) (node (lf 202317723713584) (lf 7305703374689027883040) (lf 202317723713584) (lf 202317723713584)) (lf 131951865233419)) (node (node (lf 11611185285) (lf 1117015864433901664) (lf 11611185285) (lf 11611185285)) (node (lf 6107603027) (lf 9150639029324633423974) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 909834889216999492) (lf 3293443) (lf 3293443)) (lf 125353654517846))) (node (node (node (lf 1155211) (lf 1035944469373550616) (lf 1155211) (lf 1155211)) (node (lf 450611) (lf 981901279884951636) (lf 450611) (lf 450611)) (node (lf 15101321377) (lf 7674611223571009454092) (lf 15101321377) (lf 15101321377)) (lf 3440973)) (node (node (lf 10403094675) (lf 136352328024184) (lf 10403094675) (lf 10403094675)) (node (lf 869299194036617376) (lf 1035951066443415628) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 58830516477995) (lf 8191048005539336503318) (lf 58830516477995) (lf 58830516477995)) (lf 3416479)) (node (node (lf 4228112411) (lf 12886310988) (lf 4228112411) (lf 4228112411)) (node (lf 8634058124478159274122) (lf 1117018059967332438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 891813892295540772) (lf 1859763) (lf 1859763)) (lf 1008906381149601846)) (node (node (lf 1368201) (lf 105565330784310) (lf 1368201) (lf 1368201)) (node (lf 14564368533) (lf 7010429355525432049672) (lf 14564368533) (lf 14564368533)) (node (lf 3326221) (lf 130856380727406) (lf 3326221) (lf 3326221)) (lf 1026943869403299936)))) (node (node (node (node (lf 1335435) (lf 100066027552792) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 8486457137089800208438) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909840411) (lf 7674593206973476683784) (lf 52232909840411) (lf 52232909840411)) (lf 3293467)) (node (node (lf 385055) (lf 1144037459110920216) (lf 385055) (lf 385055)) (node (lf 100617327796375) (lf 1080983770222166106) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772442819) (lf 7305586274501646270484) (lf 15772442819) (lf 15772442819)) (lf 3318163)) (node (node (lf 1237015) (lf 123155772080214) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1080980466318360660) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 8191210135125922136086) (lf 69826438324327) (lf 69826438324327)) (lf 119852807421963)) (node (node (lf 106113677910173) (lf 116559775973460) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027448519) (lf 9150621008329054142554) (lf 14027448519) (lf 14027448519)) (node (lf 1144050661371723958) (lf 7305766428382346068006) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 139650862661643))) (node (node (node (lf 10000343173) (lf 139649520484376) (lf 10000343173) (lf 10000343173)) (node (lf 11879702699) (lf 8486511180285328752694) (lf 11879702699) (lf 11879702699)) (node (lf 1843357) (lf 7674728314962298044424) (lf 1843357) (lf 1843357)) (lf 3244331)) (node (node (lf 1187857) (lf 123156846313568) (lf 1187857) (lf 1187857)) (node (lf 12013887643) (lf 1144040762075234406) (lf 12013887643) (lf 12013887643)) (node (lf 61029808136231) (lf 8781397857995132813332) (lf 61029808136231) (lf 61029808136231)) (lf 3359083)) (node (node (lf 1261025489527685140) (lf 1117015863360159840) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 6912794691) (lf 8486529211176512684116) (lf 6912794691) (lf 6912794691)) (node (lf 140203773485231) (lf 891813891624452122) (lf 140203773485231) (lf 140203773485231)) (lf 10469605383)) (node (node (lf 12013838499) (lf 139649520484438) (lf 12013838499) (lf 12013838499)) (node (lf 7584096337) (lf 9150639026026098540640) (lf 7584096337) (lf 7584096337)) (node (lf 140204310388927) (lf 7674737344151785357360) (lf 140204310388927) (lf 140204310388927)) (lf 1008922871206674443))) (node (node (node (lf 1368199) (lf 139650862661656) (lf 1368199) (lf 1368199)) (node (lf 12953460911) (lf 9372062982216054931510) (lf 12953460911) (lf 12953460911)) (node (lf 1144037465621479582) (lf 972858892767887372) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211591)) (node (node (lf 11879456905) (lf 1080963976596946998) (lf 11879456905) (lf 11879456905)) (node (lf 140200686117023) (lf 126450683002956) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 972885281584218132) (lf 1892581) (lf 1892581)) (lf 3473779)) (node (node (lf 10537361557) (lf 1144050655263965304) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 1035947767908483158) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 891813892027105312) (lf 16174948529) (lf 16174948529)) (lf 12886310923)) (node (node (lf 1026915284114751620) (lf 1117018063457157220) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916739) (lf 9150666053121420951658) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 1071964475802632260) (lf 3547567) (lf 3547567)) (lf 131950455947350))) (node (node (node (lf 1155085) (lf 119852807929880) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 1053958873923010644) (lf 1466531) (lf 1466531)) (node (lf 15101272273) (lf 882806691430170636) (lf 15101272273) (lf 15101272273)) (lf 3342673)) (node (node (lf 12013723795) (lf 119857237147724) (lf 12013723795) (lf 12013723795)) (node (lf 106115221553312) (lf 1144037459110920268) (lf 106115221553312) (lf 106115221553312)) (node (lf 1630361895557480490) (lf 828752501456273430) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441023)) (node (node (lf 6375858207) (lf 123158188621920) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 1117019159478976598) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 972881984123027492) (lf 8523817079) (lf 8523817079)) (lf 1053942375476805643)) (node (node (lf 1515685) (lf 1035933479626129462) (lf 1515685) (lf 1515685)) (node (lf 52232641470487) (lf 7674512142180183867400) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260687) (lf 972886384317087812) (lf 3260687) (lf 3260687)) (lf 1035951068926492768))))))
set_option maxRecDepth 524288 in
private def p25121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3942151c2a30ae60aaa371c06f1d5117fe03785fe8dc301bc75a46df80ae3a3a36ec0c31d6d1b5601f81b08d9705bc74d46c982de3baa362c16f1dc501a60298068828b01c40a241e780ae079a0a3c071028d0206037808086cb01d41b2434780b20d1a094c0550251049e02a812686c701d41b1436780ea0d9a041c06f01051aee1de8380841f01cc107436980ea0da2357c6eb0db91aa637586ba8d231bac34846138dd6184a33ac6eb0d5d19ae37b86748ba71b8c2e9462d8dc618b2302c6e30c0917e637985f88b9f1bcc2e7465d8de619aa328c65d0ca1185632e86148d4f1aa4353469d8d521a72349c6a90d251a2635486888cf71aa433d46698d5219a235fc6d50d891af636a86bc8cf31b5433c46678daa199a358c6d50d61175637d85d48d6f1bec35f467f8df61ada32dc65b0cfd1a7e34f86ca8c5f1a7c31746298d9218a22e8c6f50ba118ae37a862a8adb1b842b646d98dbe15b22eac6d90ad900362ea800c8ba7174c00645d18ba200322e7c5cf00193b5e06480531dad3c06029816d019604f40178ed69dfb05b477e4ec1830a3b020e2c07b0389091603d82449c6301847184e3b81ca38ea1b7c07d06dd024603b8090811f01dc047437180fa0dc21bac07d06e907be02f81ee843b01ec10e413580ba04d2097c05d025d041603c810482ab01e40aa434d80c20d321a7c061069d392e18a8e4a9dff010c71f4e1f80be387a761c24f1d853b5e76b80689dfb01c407581449df7127c0144ef981ea04c602e81309d7b032c75e4ea5830604ce02e81329ca3035c046c077011918f6752863c825b01740c1812d002601747284e4388fa390a035c03d00b601aa77bc485079d0d4603083509deb16b420c4ef388f63bc60c384629ddf14ac2e546598d3e1962776c44b136119c632d86708c2f1bcc30b463980de031401a80808baf00342eb86389dd703a409b81269c6b010c71a4ee98492153a2ffc0c51d1907a602b81e8814317fc0504ee7874202f235cc4c30db61ae232fc65f0cdb1bd4336437380fa0dca772c0e303553a8e0508ea302510dde03e83769dc7014c09d81288bf317e40504ee184de0bf2747ce8f03d11b6e37b86db0ad93b7e029803100d11b4e02986d28caf1b2432b4edd8c1a186a74fc00d01423a7c2e84edb81760f3a76cc05d032204ba331c65b0cc53ace75980a08bf717ec0504ed79d7e066276ac5e70be13b4e1ec844708493b462238bb2841b01cc1064ecf8cfe196c2fb4ecd8afe112432a45d78d3e175a744c3d71d1117762ee868887a30f442364ecb8dfa1a5e37b86968dd31bac37446018c020282341c6f70d053b2615782f89d8f069417e4ec58b12112c2dc46f98df61be474146038c061bd42f24ec3874602f2045c0d501153b0617880dd035118ee379863a8c6b1b8c31a4ebf8c4e179e37185e69d7b015c75e412b80aa0284751812a9d7b00bc03445ef8dea17ba320c64104a93aee71286aa9d2f15b474b86aa9d73069417f4eb782da3ad605080831d6717e437985ec9d63031412a408b80ee00f40454eaf8a26254a2fec5fd0141198637186609d5b02f400e812e9d5700fc71f4ea98102094c753c5ef1d4b1bd432146498c920282306c6e30c193a8e30686e30bf919262ff860f024d17662ec86488c131bcc3044e9b80aa00c4064813b0da701a405086d30bc51876364861c9caf395c12946319d3618c2750c6f30c61186637a86189d3f1bd42fd46238c46066a74ec0cf0332028436986229d371bcc2f14e998dea180a74bc6fb0db13a560678e8c9d27176431c4e918dfa1b0637b86c09d1f18e405085d90c013a36129864181421904369c6f30bf1176e2ed86d280d703540354e278afe389a745c5310b8d19561df8e608bbf177c32a4e8987d63a1e34485a70bbb177437745e18bc21be2742c5810b453a0e2bf85b88c971bdc32545e18bc21b942d34e818b1a0d142034e7f8b2e0ac42d74e7d8afe169a0e0c1c1005139ee34283ea9cf3162c2dc46538df6194a73bc46b0d061bdc3514e7587b21092739c125052939c615a85ae8dbb1b742b646858dd61a12737c5930b8d39b634086958df61a52735c4071cd31a04346c6fb0d19128e16182c504fe0872139c4a30af5098613982610179128e0118025094507160e282490439399e2c88e65824a1022122c2450439398e2da85550df21bec3664e618b46397e23583d18dd21bac35243c7878e02ac1e84e5d87aa0fa272dc013004a0cca0dfc1bf037a0b1a72cc2d9058538ce18a8e329caf18c437986409cab029c055845c9ca702ac05c81aa869301841a44e5181ba01aa307c6c90c1d393e26584d10af5393605880b5005107060df81c10af5392e03083a50691392602d80e500d5391e06e8183035139161d780bc9c870e84720c18708b90e2e1c583c09c7f03740d8c05b00d506b60d880a7035938f62c985ae9c7711f41d083ce9c73164c2cc84ee9c6f090c2a64e3380fa0e941b7445f80fa0c3c719434b80c20c341a5445b88be02e422d4e3580b603840354e33873a0dba718c39f069138be1b084fc9c5b16942558e2b8dce1ab637b86ac9c530d842144e278b4a16dc3728e258df61be2711c5830b4d041608281549c4316142d343e187be0f840144e1f838609140f74e1d888e0f642114e1b8772385a70cc3bb077e2bf270bc34506b5) (q (ReplayFast.packedGroup 6 0x16e437dc6fb0e05418e2d69062a0e304ec09e8ca08c0704443018068a0df1104199506d85b20bf2835c3610705418e83180b5014a018402e805b09ca13b41e78d131bc630c48338139199a0fe482f506980c2017402d8d11185a04ec6af50678e520d1438e5063816a029400d800f09da0f3c831906589d60cda831c05b18620184830cde320bf0d546ec505d8b1a1a4c740505b816a02948034e6987aa41647348e66a0b304347d0505784621b7a82ac2790585414e0c4812ea0a308ec0f4504f82321104089504d802e006c010802707c20ff2825ce4d06a141261d68350a08f02ac05485c30a9d4116187836ea087166c2e35041883e051a81fc05502fa180281ec31d0af538be0268334987316c42e182d1187111562c185850afa28bc7178b6308aa0b942e44e2f8b06161451782e50b0615942be85850b022df451785c70a1e14dc13c8b8305820b0c105814315c638a4717903b8d7e1a6a81cc2af05f540de09782aca06b20a408689109d5b017475650338dce1ab425450318a6216642e2502f8b2e0acc2d7502d86520fbc343868b0d62194425785698ad20a22815c3292053123425450278b360b6c2e45025864e12a2811c4492046159c2b284f91d2216d2811c4491f564062810c3291f19407e2b383e7095d407624584a90702406e33d86b29f2312347c884f8a033112421150178a22124c27c501580920242798c07d00f63cc2809c2f904a2155a808cddf186e0d546f4500f983a3644806c3551b2513d66c48d9509ea3672368c6750da13a2e2cc8e8aa0170eec2aa5009860e3a7a803c55b079d401671285b6a007111428785caa0030cac2b6c56d0d120fa27ffc50f0b6d3ff603b807b04d6089a7fdc5250d3e18027fcc43703553fde24684aa9feb0d8427c4ff386c2108a7f8c3d707d539ce2c88e729fdf0d8427f46f780ee007400880790dee05aa7f6c3d91c511326264857a9fd301ec03b8fe89fd701f403d8f3e9fd3098c1134fe78b0a3f9a2efc5df05293f9e14a86f18b4e177e2ef86f09fcb11242124fe38d5e1bfa7f0c52b0ac1197e23180a707990da61c98307068e197c1b445cf80ae06d42e74fdf847205fc2fe4fdd81b2087c0474fdb8b0e16da7ecc0e31faf061405e4fd581c6061c05e4fd39bb60d646f74fd1999a0d646644fcf875a0d3a7e6c2f505e236e237cc6f90dc93f2e2468e2c9f9312c471585a49f8f12342574fc59f6a02f403c82c698b30dec1bc8c589f87155c7e0c5db0dd93efe7658424997f08c411a8cbe9f7b00b41bd80829f77107c1b14fb986b2349276ec1391db93ede77185f09dab3b540404fb580f6091c05e4ea380aa3a8a76ec0e902ea051476e81288c7b08bc129863d0419083e11781b7041d3ece75382549f63154c12b43a5831203f409a4315874a0c527d7c4fb1f5b0b2410582c09f571a74381869b0d7e144c27c8fa98ac616d27d3c16505f53e96169827905813e8e24584aa9f430f541f54f9f898a3e7633f86aa9f2f0f547cb4f9b88da3e6635387029f2f3b141f586850dfd047613182fe822f047400981169f2b144c2db4f93821a39ea18ac31506a13e4625486750d850cee07281ae86630cc400b833a9f1f1a6c33c83849f1b1a0c35684a90ace0fa27c2cf8509f93e2e10b82c689fb144c27e4f89892e141a7c3c1a505f53e1635b86729f071a0c2258f818d4611aa7bfc449084d3df67b086a49cf701c403a8d4707ae39ec34c4f7b84de0bfa3fec6e70b4d1eb624d849900511d463d687fd087e1d427bcc07500e613f229ac53501791fbe10b85088f8b085c16047ad80e201d40378751088210ec3e287ef0f5a351c34d86791eef0ee41c14f758cf21a6a7b9c26b0ac13dc603a806f1ecd3dbe03a80731e513db627f85a31ed71ba43614f6984c60be27b3c3bd07053d967698f638d323d8637485a69e53123427f4d4787ae10a268fc07701ae02f20ccc1991e52020267bc049011933ce67981751a3d33ce67b8cf302fa351a67bc17b02ee05fc67b4d1f82f205dc68f4ee7830e03947734f5f893a141a32cc6010cb20b3a7aec43702aa004c0464f5b807a0232082c43102093d660bd828f024d3d5e0c281ae9eab063c0974efb89423bea7a9c3a108c53d46022808c863306140d4431786320c5c2bd4f4f82ce0232782ce8f0665391e7828e469e9b1abc7a5c69908453d2629985c48c6306d476f863103cd3d1e1c785f89e8b0c347184f4380ba063c05e4f418a7a171279fc52b0a153cf6060802d00d13cee0bb81449e73186431281989e6f0b5c05e4e458326391279ac0df03613cce2a6854b1e6312742864f2f8a5a02f2761c18f00ba3b0a796c12f004a0d22795c19b01063ca62f786249e3b0ebc78e4e45849e3912793c3ab069d3c9624b850c9e4718142f84f2181ea04ba75fcebf03353c7e18683ab06913c762e18f0c9e370dfc0414f198252183c0064f17873e0f2278ac0db02d20232789c30d06913c4618683329e1f009c19a46238bf2188a786c24f0a993c2e0c781329e130eb41a54041808206c2783c0f502693c1621f81ae9e07170c12782ec8d271a4c2b64eeb8d2a108a771c5e700d13ade0b6802f1dad3ad606d808e9d5312d418683369d3703940d54e8f86260c442bd46fb8d4e11aa37bc44102311bd611886f3818a00d437146eb81ca0f22155c04502c6) (ReplayFast.packedGroup 6 0x1b9c37686ad0cce05041ae84d90a620a32184c3450fa10a4605a80a500b631041a9860082c70d541ab80b5014a017c7038da5213a058c1e7428d90020eec3d141b99a0e018402d8c47037202d405280611bfe0d6484c41b98136002c05a80a50792006c007833307f20cd40dc87a28377018402f8da88373018427488010776383a005c09b00c2006c007800b0372338c3ef81bb0f460cd41dd84e9100106ee005806100b62fec0dc8ce319ca339c02e8c9f08f632ac09d87df0036003c19a8715077613a439541b980c2002c673812b88ea41e2079c4790791002e005809b01e641e40954163897e138c3fd412b86ae02cc052805f00ba32846668cbb0e4204ec65681af05e20abc66a828f0eed03ce005835506ae01740958475199a33ac2d6847b195a0324838805f19760174650871d0e0a1cbc1a28401080a0d042d186e501e203cc11d823919de33547138734825701746788ced194a33842428cb1016a029400d800f07960cd426d90668017016c601800b0d961064600400b80b6017c5f8805d17d22fd405a84b317da05bc600847917fe1f7c1c6835301a216b4005834508021014095816301e601d40388bfd17d610cc822416380b6017c5f8823104062fca095c05b18022fd42d6805f17e206d40dd80f117de1aac37284b5095a168c40740f382de1b7a078c1bb03721752005c05b00be2fc402e8be900a21c2c3f0828d02c608e414785fd0256198400580f101e60d1c26084bd0c25058e02d816318090a3625f823b0bfa19841a3800b06160c240958291051a184e2d185d50dc912ce23d8c0082c72fdc71385c30fc5050618f8489096612a43fb409b816a029402d84670ef6058c04d83c917fd026e23381630ef6018402d809b20f2311204dc1410ef6058c04d805b20f207fc60d41418d96058c02d84191865026e0b186cb0ef6026c23786a50c26050437485a90e5d18061e48c4c813702d405281630792026a0aec6690ddd026e3bd805b189a016c3bd8c4f18621b2c6a98c3f060600ec0ae809b0406309204dc05d00b630340b7805f183e06d4067809b0c01057602d806f00e22f94609815d0e0d180611880510bf6180482b85d11d26130425e80f101e6079c2ea81210dca168c397409b80be016c60f823100ba30340b780b50166014404d839906860e4c62881e9189618cc31b85d10cae03bc6098433187211820b1cd0702c51b7603886dc82c71dec8478162902b080c6e24163996a42243bd86cb016a029440a83cf03fe361c1018dc50e5e017c6d6823100ba34b405980a5027635c40d581630de6325a40ad09b0d96138c40a83450fc14276703905b1c19426e65a877b0d9602cc0528061211e426c6b6816582ca06aa84dc06100ba34a409d872ea1330f2470747358b861cd265ac77b016a02940308cb50792338a65ad0890ef6006c007835520f2337465a8334998702cc05281ae996b017c65d84a5096a32d401881b5039e18b432282031986032c1188252a11f397c2d450898ef602d4052908907923332844c77b21121dec05a80a5211d4226365806108360fe484450979a1e04ec6ae508f879237ba844d07920c13fee052800f01191ec62d485dd1cb91dee7fd83590ef60ee41df86cb00c210646ff801b001e1ec4842c4e9066941a6030805d19f604e465550658afe16d27fdc0610ef6016c6838c468ef70efc3bd83b90f613c8e0da90569aa70fe420d477b86a60d5c02d877b1882341e365841898ab0c1c1b1477b8036003c3bd84e9066d1dee05a80b307ea341c21c845c8e53017c02d8c2100a23154394823b1ff5170602f805b18420174607859b0b7a16642e08729210a30ea3b7c0831e460442365c0b3014a016c365876f0ef616b483281af20d20d5c1a98c2b07f21e046a984e120cd41a62d6906921114196030805b0036003c832908f1859419602d801b001e0d5c1a99064a12b4234616477b8ef642243655093891612a2848c26b05fd423e2758337211942262768d52a0cb4194615508180b630aa3efc0610fbe0d5c1ac8cd88fbf018402d8bfb06a62fe23c0c05d00b642023bdc05d0ede16b402f877b05a60a8a3bdc76f0b5a1b2c844877b06ae0d64030805d1a22375409c83f919951dee3b785ad0d96018402d908f077e1f7c848878109c21dec1a28c2ca123049484847df89da1f7a848c76f0b5a017402d8c06a11f1ddc3e8805d00b6049460341218246048474f508d86ae0d646ea508988261dba842c28f0ef5418e1ab8de69e0704341f7476f8d96341c84282b505661dba683c06100b61f6662983571c251dbe05980a5035e017402d84e509da354c6839063181e1dbc092828f18763c0c39487d8a0c7018402e83571a5204ec6b64d538e420efc395472980c2016c62a84bf188d1b2e831908d211202d405980a500c2017c02e805b035e080c0ff84e509da0f3c6268d2d1b5a383c6c38d711b8a04ec11887050e520d0c3654d0780be017402d8c211a0e04ec6a9508d856a4222845c05b18a5422683190851be9421e05a80a5079e3852842c0b5016616bc2c98462a10333e48408bf500ba016c841c137180d420602e8cf900b6305267cccf9027604f464d4cf9994e04e467c507f8272344a83ec13b1ac941ee05283c8a0f3029405a83c8996304e409d8cb0a0ef0ad40d75075986a345c09c8cd0a0e7))) (q (q (ReplayFast.packedGroup 6 0xc02e8d1301d2017c6cb802f03f635e40da801b001e0cd40dd84a50c0e18bc0e74019800600bc034801900ce0c2c093c01b001e12f2033c01900ce02d4052805d024e058c68a4127816a02940b1800920f211f431b8df480cf178c30485e5000600bc004805f00ba0144382812702ca358c68a8d9902ee1b240b780e91bda0e4c1838066824f000c02e87050bc618242f2800906ae00bc02f80511ac2344c6cb86c902de03a4094833d0682019e03385d081db05f4201812880cf078c2fc40198bc61824004835706aa000c02e8ddb1bb2343c0748019090a05046ae84030d890066004835506ae37642f585d9016a0294030805b079e416c2a8855f202236c411a8254801302d405280610032002403380ed024e42340b18de2824f0024076848100ce0064001805d00c2344409c80e9005e002407686611bc6033409383e50c05049e00d800f066e13ac20840ed80c23794033c0610406019c6e0806701da000c09380188377006c0078735066505de00d800f08be10e41994127824e04e4017806103763af42f2862b03fe36140da801b001e073c2528334824f018402e8d28813f02940078f4e80cf000c00c80090406018402e81ff024e04e40338d0b1a02027c68d83b318c63fec0bb815901d633d21d9c05d00c2017c09c86f51a0905de02e806100be341411886611a4e01447fd8159076633d430f861d00e205dc2ec80a10b9f0edc12a43b380ba01840ac8f3b19e9027e178809e824f00640018009040601842d6802f00ba173c06680690bc618241d986311a1603a47ac8fcd1b72330c36f847b0516370c0be8126876701842d68203005e017c02e8d051b1a03a402e806100be3414066870500a201a42f186090df2367c119817b0bf20ecc38a46f980ba018402f8d0505e21b7c661828b08f6049c0be8daa8c630334397802f1d7a178c2f285eb0c1218ac2ec81ff0c620a2c2c285a30dda1af436f86f91d4208c40da81e91f62130c24581ce8df3018402e8d011afa03a47ac46df85e20ada318c711055e1c4a2e7c0190012018407686610b5a1cbc18f820300be369c6df835b0462032c33386ed03fe168c6c185850c6103b6004801900c204ac07685ad083200640308009025612040764163890a0f22095c0b5014a120c1e440ed9bfe0d64707409f8902330a004c0610012357c04f82031aad027e00180610012357c00c806100ba33ec074810920d2017c6a88ebd0bc6179474c802f02220f940b18d69064a0c840ff8d4d0e12173a004c003003200bc030805f00ba04f4095872b0dbe027c0b781711a2234146938d0b06b23af46908d290bc617942d68ea11d32058c1f28111001203b40f38fe70e5d1b7e00c8003027a0324017806100be017436f8da71a4e36fc0748ebd0bca1be474c846702220f942098e0e8dbf0064001813d019200bc30d86de8e6b0f94088472b80320324001802f00c2017439a861b04061cac688461b88ce186a39ac12b00c2080c6f1472b82de1be238cc16f01921be2095c71902de01740308173025634aa38cc0b5014a0f2400c8003027a032401787191dc6189a38cc4670032000c09e870b8192066a30dc4690ef5181606180828033016c0308019188d1706302861a87ef006c007843d0665006602d80610032000c02e8c0b07ee04dc2408c1687ef006421e871900c2016c00d800f0e2a0ccc1928c3c813700cc061876e8033016c0308003185a016c030805d181602cc0528c4708321b2c83c8c45003241dc60b4019826e11a43904003816a029400c83c900061704030805b013630b461583531861026e04d8ef50033026c2e080030032003c23f843d087e04541fb470780ba016c604835318190fde02d87df17fd002e7e085548007026c001847f016a41ec001c00b06b2000c04d80611bc6338c2d683f68df304ec36fcebf00d10fde00c800f07ee045421f841a8cc3121483c400b8006170404d80611baa16b40058cd88c871bb42d44641993a04ec654463788061c72001c09b0b820d541ab8637000616b4005c3f7082d000e1ab83550b82026c05a80a500c201748308d0f00060f2409d84851ab9000e1ab83550b82002c05a80a500c2017c02e90611a1e36441e580030abe36c231bc16519b9180611886408b83003c00d809b097b0fd419944b3836a079a0dcc5190985059623f907882bb05741ad409b80360064007809b087e10f4199811502c9026e83c809a82cb018402d8c0119ca0d5466f409b8016018400d800f061617040b284b31c1e0d6404d8dfe82cb06e40b2805f00ba12f41ab8dad1a5a35c409d80031029059605980a502c9000e1cb805102fa100c38580cb046217e475185e3000601a22e0c0610b8233941ab8cea8b83016c600430b80c20c2c6f284c186ae37ba25ec05d00b630646268c0f08d2100c3e844b380c2016c62344018df239f2185c05b18650c2631586428523029405a83cb001e006c842428d8a6e171a04dc3fb0665002e04d800b037310f400c800f0231058e00d800f066505066ec84791bb9026e68381b901361b2c40280b50166018402f828d06ae058c18487fb0fa2160c2d186e70dda1ab42ed81410522118c2cc84d90a1e14c42aa88008523138c843428d8372026c3658805016a02cc02e805b18a6303c14883090ff61f4423184050b82168c18f806100be) (ReplayFast.packedGroup 6 0x140627485008edf0e74407450188761dbc2808915041610ec1af848d1e521b0c47d8d0b8cea40923b7c4ed0edd1c561dc87148edf14046858d2504d6082c21d835f0ede241c195895712b215fc2d386e70d060fbc691c2870b4e1b9c3568683203e0fa23b7cf290d861b1c33a867b1a461ba44858e7d1219140621d8945087624446858d25041610ec1af876f085a30f4270894b11b2250c13b850107aa24823b7cd0b1a4a082c21d835f120625243b7894a9a4b0b642e4842d0979348e1958291070a072403f822a8edf15fc192876e9a430b9468dc59b0b91342e21d88e7041610ec1af88f311de2394794832b0d861b1c33a867b05220e140e4807f1941341e1958e5c9a0b07641124d01861e1dda2f5c5eb0b9133ee1638cf58582062c0aa454f8a9e3dca677c451084533b62c288e299cf02e41764ce39efa11b266ac44b16b9330e15782a299771b0c33a9028996b1a5c7c04cb1804a005c08c4cad8a3e2e52655c10d195309dc1444ca5821a3a22650c2670455327e34e87030b69140624985870a01318e34486b2923b112c48e4c539ec6300a628cc130fbb1f7437f4c4b8a32389a07ec18901fa0552622c56b07d50cf616c833c987f050c61ec2d320a930e637385a8984b0b240a182c29843050c16486af04ea0b0a60fc6c118371b3c2aa4c17877e155239ac2630e69304e2c385190b6930266048b50981b3f445fa4c098a322d22603c5130a3e2eda602c5130a3e2d2a58ac44908962c52418c10d10612b162018edc95532aa45618a7f158a2ffc54e4c0387ae40625ffc3d7203215fc7b14bfd8b263d225fbc3d717ee351a5fdd01917ef39b41f44bf388a22daa5f8c51f01652fbe28f8e2697db3e343734beb821a20825f2cbe5177d2fa6172905497cb11245d148159fa630ca350c6950d41203e1d48560900b09a411547d1816e06ba280c7d10a0120062888b4e8ff70d1426145018926147c28047f78a2602ca0dec1bd096d1fc61948e5c8fc7098c11547e18a26389a2f0c5e11d891f7e35f87010b6d1f763748e7c8fa31abc36147a38a323f6a3c0c18101791dee1a288568eef076425b476f8ffa1a0c36083e90ace13fa39ac1d904550cf62e585c90b320cf2397c5930b911cae0ca82c905f91ca6124854a8e43000c05e454f89c6153a371c0c50dc51c760678080813f030c04f41b98b0e06e238ac32720391c4e0698fb08e23015c7ef465f8742197a384c0e10da91c1e2bb82c2814b06040524705806a020a37cc51320451b7e0bc90408d97031c78d46c984823f62362c43f1eb9198601980808c9304f475b40b5831a02d2030c18d00c1181601986048c6f060c097463381fa414a318c0550d9104160c681048c5f011478a41c58a0607121a8c4e306a118ae038807500e61a5435b8f6f09fe1fac314c5670851187e1d7861b849202f2303c3bd08d5180e03a87dd1c3a1fc22f5c5730581177682c85478bba388a2a2c5c7097b15cc72c447584c63b1a22fc2790549101620785ae87ef3d8c70e43e385b6410a1d9c5591f8216a21a0c19508dd0cf61d482490a0a1522185c3af0326170c230411b8096046a148c32b1f8d095667c8c32848b16342c1858917b9078e450886f065621e20e1c3271615058e0168162837706d411c81e6833b03547ad4199916e230419588b8816715fc0594177899e41220b2c1c30489058e0608ed500d102d61d3843308c102960ad8ff902a901762a280bb0a8d016e10b82248037122c7d185191f3d006602181b0801f160424590330b49002625f90508007003c001800900ba00641aa8d2506ae0a44696401980ba016c607400f800600240b180b5014a006c00783c9097a00620b1c47f0012000c1fb801980ba1c1c1aa83571a45000e00c8003025704ac77a414186a6313a095c5ad087a105a093c3d707d102ce2f085b4813f00cc79540678c66079a030c43302a9017e061819880a30f8c2bd400380be0024028835706aa000c1fb8e068007002402f800300a204e431b847500120d541488e0a80bf000c0288139001218dc02f8051000604e4365872e80bf02d405283c9001201441ab83551c0e02d4059801b001e017c1a28403080a38542d1845d0dde10e4353833708d6137c3fd405f8006014409c871c80a30024030805106821c72028c06100b6000c033870518320064004805100b630640048c4d06a6186c62083f70e4101460b7805f00b6308407480b5016602940288203184e08c406780a11d4618a4201908b013e0f3c82d84630aa216c4394409f88ce0672033c05b00ce3134004809f06a60fdc620409f80320024033805b189a000c0748061071a330c02f805b1842014417a82f1184e30ec11880d3051e05ec382864880cf018400480b5014a0f2402d847d0c6e314a030c05b0012000c09b8c1900c231041a9812b1899018602d8003026e306405980a50036003c1fb906f03550066001805b0032018403381391865019e030805d1a290186001810900321e0402d800900ba018460383570cc241fa030c003003204e4093805b0006042400c8781001242041a986611861006602d801900c20c2c618800906a6049c6154061816a02941e4805b00ba006460380090e3a30cc20184791869006600c80c9019603040308c7d013e3552030c0b5014a01842af83ca80c30184004835720c2)) (q (ReplayFast.packedGroup 6 0x30f40a4814b211e42667d281650b363f1a847c441211230f40a189a3135226844d7898d0d4311243505089a1122fa40a19085130a25dc4be908b86c20c945fb5089a10a262c4bf898512ee25f4843c36117fd3f961eb8fe4a10b11044bc429384ee161414950819d8a39e4518507fa06e0b0283dc57f0b0a16045295079987a0b4c0a49077825e0a8a24dc49b03a612da7b1c59305b23fec73783af08ba02b47b146a186c20ee4350507186e641be1d383a90a0141860a19060a0d3124c28884fa8d4311ac350842680170eec0054f5986c23d62833c2c3058a01ec81b5061888a12f282dc07900f60b12829c3af1c811bde05180ad035e1bda828c14b09b535465f4814b17d235440a4812ea083272c76989bca07b11a46e2503784fe0a0401450338b4e40c62c2858313ed128e16282c300f615cc25144bd897a3fea811c2d905f5221e443836110c5407e11f821c9ec706347b144a385b2128c162901d8492171a6a8c27905ca166c6a882aca0231174800c3af0b8d071616081c50af53fee16c85c89ff3144c8324fdf86c21be265ac447196a38727edc65513313ebe249851f1f5e3f6a7ecc1fb096d3f4e0d182fc9f9b112c5434fc785a609e481b4fc3828638a27cfc45120c93e067e18e7c9efb14642aa4f63816e064c2514f5d877e3d6e0058e7c9eb30f642288fab084533be1ec8cee9e9f165c13c82c1058605940a4814b206d3c8e0a18be89ddb082c76ac27905ca0b02750c345037138ae34c86911ccd384609282b51a2d101e2038e098d221a6219ec33d1c5529662bf858514b1360e11a8e8c93d327a476689ec989f38247088355189d3356691842d88923bb21fbc44919a90036276800d088210b41b983a9073a0fdc7b98d8287ef003422083f71191360e1fb88f69afb11442248b6e9aa3059416044db858e0b0c123821c87ef10b46c1842d001a0dcc26d843d1e9215f4220835f11da23ac1fb88e889b7003421e842d06ea0c7418d835f09b612346a8857f1d421ff424684e30d5a40945354d519aa215f42c2857b04f228126a8c5a70dce1ab476a44db885a0d7c6a8835f1e4615fc2d386e70dde1b043538d7d09b6138c55844db89b629ac54d84491e770ee42354f2389d22ada6a8caaf154a136c6a84f1b88a22da278ac57705813bd635484c29dbb0c9c6c64ed5a04a29ca75ec345024a3442612c0cf1e4510b621c800c828b3094741400d801a10b40a289a8885b13b42164e998a3e35f47488fda8f2b09e42cb857a837b06f410e442d9d321e54006842d06e60e741d48ebd1ee626b275ec39d07520d7c2718ebc9d7f0f644cf4ebd9ee626bc75089a69d3310b400683731d3225e275bc2ed0581397e72f8e7c9d4335f436186e91d09348e6be8e911b4d095613b9000801b003412a8795885a0b643ca85ca84ab09540a2883297fb0f5c554c3d516c920ce21f88b48f2b0ea41b94255885a00341b983a90b960b641ba8025002e1dbc69080b9026a2ff40558267040608142088119035e0954419462b8656169c69186e70d060fba006c4ed001a18ac0a28794901f04341f54795887e2312315c00d085a18ac3ca41bd893606f23cac35f13da271c4e98bff13d518ae216800d06e60e741d48f7306be2aa2006c4ed09d210b4407814506be0dcc1ba876f0602114c0068495887e2322006c49504de003224ac43f1179114e21f88ca828b10b4750400d87ae15fc73e8f610dce1b9434c86830c56108c6a383eb08a6043c0858283028a1b6c30e8495091a1e540064ea186e63a66133876e9b4f147c2c385b49aa339f43738da7154d203e274880e9a9b3d8433b8380901f10b46c1880e8c2709dc3094c5386563e32601c1ed1aa1203e407842d06be262c4be897f17fe2622407c42d101e09ac3b78372901f10b4750835f18a62ab455a8aa118061a6434d86750d7e3ca4105880f14e1314e6298a9707ae2a9474c8a6698a715fc6298a99091a35345324ea1885a0d7c55b8aa314e60f5c74cc32b07d21a1c35886790d7e0a441c28f29039201fc10582289d2708741604e899396300c4eb4e6d84ea0b1a6c1cd8306e538ae16c85ea9a4f349c3594d238656348a6f6c2791f4a0b4c2cb82b102ca0a926e1c44b0b6936fe2cb82b1054936e633f86e49b5b122c2c08e2c8bab09dc2c785d49b57124c28f87fa9b5309bc17c4da78d8235f26cfc59d0551361e13785609a4b092416045018b261712216c501085a349421d88b49aaf0ec45f7c50f0ac110b621d8501118a14046ab843b1b0e136c27388c9085a0b1416488cb17de230a6c3c5011aae10ec6cf88c11192232c0cc88b5085a3e946c382c511661bf4164858b0b6e147c27088c29b3f10ec46088cb033215fc6c6c7fd1b0f1ab48144d85863640f26c1c26f0edd35f6249851f09f135c633b8d698cea12a26abc50109d2082c1af843b118a10ec4608f290d8619d40cc90289aa3167422f454f808e0232280c4ed1aa210ec2808d2511cd14066a8843b0a02153c4734d5384ce08926a8c43b1aa23494479843b1aa23494690903111ee23c446684930b0209dc2d386e70db60f544744d51887614042a78d531aa1153e135876f044a089c023808d0152036c2a74d5384ce34126a8c43b11e610ec47b843b11de23e4472848d1a9b0cac2548e2b1cf9349e34483ee901f0a4413381c90449) (ReplayFast.packedGroup 6 0x1fdc4e485a704de1b943778e250d4e3b14395846c92d311047088df917f6382421d89691f4a30f40b281491f8e16744e3842d17e227124b4c9c7091a26844b489b11e730f5430947dd8fba3b12708ce1112fa37e40a682c3059215fc2f0897a9c23382421c897c9bf33ce420e84db17f638446fc8d511f4a30f40b2814302923f1c2ce89f108923d2c34e90409e971c0c4f58da713c937e679c84db1e9637e422482c30592420437f89eb12e626f424683d91f513d2e7088f3909b63d2c6fcc143137a10741ec8df89e9739644f84f399d12136c21c89ca9c133a2412a8f391e9610ec7f18c3d0292050c7d2816505a62fec4e683d719863f1c4df811f0afa38227f1c9ed091a27341eb8f638c2625d27a5c255135d3ce612a898a9d133ce426d89d709b63d2c12a8e1113e227ac2468f6304f225cc21d89cb07ae3ea434c8e8906c2266a7b1c4db13e210ec4e583d708923d8c0a18fe50d321a142e9883c9f5309dc2c586ae9ec730f41618973059209dc2c58fe31cf13d2e26d89ac9d233a4427d425580be09544e78f4b04aa017c7b184a3028605346a889c312da16147b289b49f37160c2c28a2a9ec7095485b4f4b84aa3ce626d805f13bd32ee32e85ec8c871ac432149a99976431a12ac2551366354412a89a91dfa0f544b58613091a274a77ec4db13ad26a64d1825584aa3544251814d13523bf479c89b9091a26c41eb89670c2716143094f39894605340a185831eca271c1ea8583091a184c4b44efd935209546a884a3029a050c26d89bd07aa37e66fc848d13d537e68208df912e526a612a8d51094605340a1899f135212344d0896507b23b4c6fcc6690d31095612a89791bf23842775c6e7206537e64bd89850b0637e41438fca84ab05345f489791c2225ec4c2896112ee160c1ea848d04a9384626d8988881316442044df98b4e1b9c3418fa107d60f5c5434ded94c229f4193800e881304942044c079fa602f2204c409084920ee77586aa89b720ec26d805f139d1b3680286cc9077136c4e9843b09b620ec7b189d9138226cc6f6848d08a20f644c9896b06c219a47a54bfb8046414256dc45115b528a639790c108b925be6038bfb178520ee26d897e90733bf40b680d11e7119a613b85910d5d16ee33486b289b728a4842805f0b76278421d845b07ee37b426d89b512da384441b45bb945237b4842843b08b616ec4b7883b089237b426d8838907737b44b784ed088220ea66acf9b0b71136e1d2813100460a0426d496f93da123466a89bf12ea20fc1ec82770b221a4c7334839937225bc7088838907711246f6883b0a260ad4272805d1bf120ee4dd8971107639a44d54f4f9d763fda66ac447137d16ee842843b139a10b44e3848d0b7627244c884e1138a33546d386fd0e061ab4353846b06f212a22ddc9cd085a144c2dd87010bb6305a2ddc9970b752d867d484fa945342145148b61131611244bb8987130a0d8469184e113052d8621d897c9453421421d898b12fa25dc7ef89848b7743345b08a290a263d3c16485baa19b162476285b50592144c7a78a3496c711242258b62a1972e9c7698b88a1931124225887e9f9b11247e647df8fbe431e24684faa18b0ca409350c3849239ba860ce6f075e1cba704c4471da610267048408a17f0e9c22e50bd9a8e42ee81d84f8a1730fb46319028a10b4214251814d1ec542de02f8980a10b421421d897d130a26544bb4e2b87b2111c7158ed2a16b318c25850b387760e02858c58d07aa15b2857c4130b5d42b62c18f64a15702e41e4438388d20e0a854c50f088a1402853c0bb0492428a852c149075e1172851c45d0b95426605c83cca113382470e5061874e0dca7edc5131f013e0e7c18e5c9ec31124743c325077239de73b81268daf1a9c36b4e6d87b2111c7334d4d86c2405a65ac67f0d992fee2888bba80bf13ac02f49978a26162c2da44a385b2128a02fc43b00bd1a861928e5c8c7f1bb435e84c48ba704347f8420d836e174c31f820c8853082c73641bd88464184214405f837a1a845fd8d4d00be272c4f5899b132b0f5c4cb405f932a26444b48585064a0ee42d386e70dde19ac34186a7070e0fbc2358471006604340b9805e932b0f5c4ca8cb507ae25bc4cbc32507720d841f483810cf21a1a4cac96312ee265c13b858505b2169c37386db092626542cc8e8b1ff611147ed4d4d93ae264c4b589c1196b0c942c28e8697f711044d189a9134226341b083b9196a267a350c4412112426435089cb13d6266c4f883d706c20c945fd46a18d4225a44c889cd0b0a0c941dc85a70dce1bbc33586830d4e0e1c1f7846b08e200cc086844f00bd1a867b086a112ea27b42c2832507720d846a64f6187ae258c4ce899704ee16145ff84491ec2169c37f86e70b6a13cc36d5099888242244eb899313b227042bf908f864a3a1e7438126a1170c940935089934626844d7898d135a1a862bf8449077239820dec1bd0d422fa40a4814b21322622350c989187a050c4eb89f1139627ac350899a837b42248478441187a05240a5909902863e940de908aa13f0b4c83b41bd837a02a405d823f04920f242b085a90dce1bb434b85db213e27b44ce89cd21430f5c714509f9fca271c4e48991213b0ef410ec5130aa906f60de821d213700540138332a11730f40a189931382422c4e9508fa112)))) (q (q (ReplayFast.packedGroup 6 0x16a874c6ed0bb61554873c3bb12014396274893d0a32137c49c474b8e9622fa842c557059242123a5c8ed21ce24f449f8ef50dca389437685db0dce1ab4131874b21ca144c855474b8afe23b43a6874b039212ac7fb84891276085c3f78fa50a1e235c2aa90650b6e155c0bf82cb21c1439e77a86e70d5a138c49c848b204a2402872c05b1275438e274893c9deb3bd445f50139f463aec35682c90d9e404a75dc7a31d763e8a77ad0e3126e098c73e893f09ca0ad449c82f90b0e122c164891f09da24f43d18519068a3bd437f50e389d639f449f50e181a60e3c74650ab891a1ac435f90ab0955437e13582fc983f307c27c42198432084402f50dd81d605b40a350db88f23cda86cc5050e51435e24b8508a1ab14ac28450d38d0619926e7cd99051e373a868c49d0fdd07960f284c4a0fb345c83e8c349ba7374c25f8dcaa19f0d7c28350cd8a0a0dc2864c5571f833f042d250b79b26100c6cd50aba18e07241058224a14b14ac7c4508584a20be22ebc7ef042e3c520ddc1b50bae06ea00dc58700351c76019871c825304dc0944705818a1c12330c0c30cc1048602a8120825305bc094426984d2096c05e45478a8e0faa08ac04d1cb60452841c43f11b942062cc85430b8d41e610882c4a0a3171c1248145058a040c0aa45358a6614d2820c2f91fab090c7ea503d85be0b7405e503b999e30cc09c8d149cf3112473c4805810e2012562cde51a2a30cc6a18ccf158a37d281cc0b70172152a37acdb71af6321c37a8d98811f035404750338c321792231c0ad08c5135e26b857aa05b0f5c1f6501d81521f4208cc04d02312c5e6be8b17172539960c2816a99f300a40a59066848b09147324c1599f230548418bf4a00b14a42844fe580f201ec1634fe39b9237742d98dde995f01f4657419383260b0a11fc23f048614227e3c0a721553c061648e269ab340f46ac4d6b824e2a5a365c0370d95271e5b289c7170932be1878028983330646578c010276328a094c0e9025133f6135822a98333064607813d19f9306609b8139183135266b58c411b7a337c7808d489f8b0c6c1b74fbf85523d541524aa99b9e37d42d98df684ab09545548b2e8bbf15fc2ef8e7c9d9f3b3c66b4fad855204042bd4f65824e27027a5c27b1e953d8e0248eb49e9709f40144f3787420f2277ec3b908e12c5e2258b64962b2c5458b4ee1888e2c8a767cecf1a392c5e58b845116493b3e09c8c3a911f4324447845111013afe44a8e91888e2232744caa108922ab207dc0f901f615ea279c57f09e53a0e05580b9035d399e2d68dd89c230ee47084e658b022e02708c3251c0d37e604382269a0310ec10b84970a1a14241d48d0106dd354616a8f36983705241624bfb810e09a41134bf18a26398a4b4c9691f290036830800c96c3123481249ed8afe161452e49eb887e017a176c0a9014e0bb24f4c30d069927761e183c51f89274e24684f8938f0d84572496788a2259a4dfd07b0b4526ce16990389327049468a498584820bb24b4cfad218d259e1ec8e648ff70ca42b647f78a221fea357cecf07811786086902c89ff082c4d444f78d5a306a279c5890b1628c2204c3d90811136e2c4845107b23efc2da442d85d20524161442587ae3afa12ac3d707b22c820a2c2e7203a0b0202fc42500be273c02f842513ba017c26d81450ae609d42168425087625a44e189e1136a15fc1fb85a707b21b9c37286970d821b6c7128e1d09ee13cc5b0414580be051426d8439085a10944e189b50b062fc422383d91e9627820a2c42500be13fc216825513c20fdc4e1857f0b4e26944da83d5028913fe02f8425085a09540a682c3059227842bf85e11369136e21290b6885b017c21284db13bd109621289d3085a123421284ff04f225ac2c285a70dce1ab48128992885b136c4eb842589fe1094216843b04f21abc52c8985138e27b422485a71c2227a2357c4ff084a10ec2b98969130910b621284db13d510964d984ff04f215cc13a8425087625a4216848d137e15fc22487f717f6259c1ec89630d5e0d8434c8e1c97f711242bf86130b4e0f6470889ba937f26fc1ec8f62885b10b44e64425887626cc24684ff04f210944be49d989f240ec21349b3891a13fc13c827509b610ec4b989bd1396164422383d90db61a3c733883c92d30b642518ffb214a171a27fc4ff13a63a0c24684ff1bf225a421c8bfb1d123e9461e8d51041605940a48fc70afa16744d989c113b22744228851f1d2216d2744c48d136627044b583d90c253a0e27f8efc9bf310ec74484ff1d06268c2bf85a7138237e44d94e8384aa13fc4ec4e09829a0b0a6fcc3d7187f11440a249b9888a172a4b4c97f09ff25a46fc84ff187e11242bf89b907b23d2a61fc4ff12d237e44c289ed17e226e227fc9691bf213fc77084490fee2fec7048c3f07b226ec74189669e9705142d34ee1889225ec1ec8c3f828a39f227fc48d12d237e477084ff137e0f647b18c3f215913fe16c8d5117e20b044b3820b1c421b9c36084ff06c2263a770c48d084a35444c5442592f60f643098960828b1b9c37286971c4a05142124bf18b062fc2741ce111c412fc65f88e589c231b943778e250d4e3a0c23682c9032a3b82704cfa502ca0abc83c4bf182863d924e2c50f0b8926c611980d31d191cae1578da8885b271c2bf842d1362) (q (ReplayFast.packedGroup 6 0x6a2892d125105d458611881b523424582126ce1f03de093486b51bb89e6164452f51af87b2101c7f95197962e2ea28c3c3bf07762b9a8b6c0e5235d458611c916c9b8716246e14fab816e3eaa62ac39318a9448621f91608a97170c2a550d9855e448285fc26b0449429e1d490d8848b1684122462580de1892828c0db19ed3ece173905092cf16244b34fab85ba429a122c57f048937fe1cf91968c37141c28683ad0c351c4e06b8cf6854310cc85f41c18096070214fc02502620a7c15083168c8b06d400486350c8a08ec6ff87131b6d37fe1ab82051865062e0c58fb4810303147d98080989b31347d58dfea12b42546f14e1b8ade15dc8c34bed97da16a22ddc5bb1c3546ae24591aaa0e7112c83951b9855e3f52136c26d03460bfa1e8c3d11c4546de8108c3886833dcc86f83b10681318e63187f0a36b04cc3198c3ca36709e41568633058546c628c85870d9946be1d18146a35b0cc466f51ab8656341c631cc63095146a624584c29f573eac7074d0584c6341270bc3bf1c2d469e8d38bd90a3e2f7a8d3c5130a322f5a8d2cbdd17c614445f05159a2b230a28d1cd671a3204ec61b51a1818a395a0b8c17302e210028cfc0171c613bd62458c131dea06e227bc51309ee40a28cec50d0a0e466e124854c8d9b1b342aa50ed8a3243b28ccc3f9231d465e24286ea81c7038c0d741c78436071a8cacd4f1a0604ec60e424b8412092c0f74fff85b23f567ea8ffa8ac712242b18fff0a11151e1ea8546a32705bc0cd444d821a239a1dac3b5089a397a8c8c59908ae15042e24fd585f60be47ea85c6a31f01346588336a31b0c5c1a4518b8a26431a8c4c5990b913eee1ca8fbaa01301d48044cfb842e054c6808cfa81ef03dc0aa5187862e0d328c2cb171789460e10b8228a3030ef42aa431d863a0dd22b4c6ad0c9615a42554cad973a32b45cb4ca183ae3282797c52b0b8d14a629490d08a5f14bc797517f865612a22b2c56507d545f60128017022545ee0868916a2f3111c5c44b5f96be112c5c74b9197222d8c5d350bf831a42fa263c345098d45de13582f89f5731341ac8c469b7f36fc0fa82f8884f0d847d58426a1db122c87643139f120c4c2835115a22a358a7ebc5110aa930fe1ec8c3e8c3b085c2864147849e3f5a041c117182900161c780c706f6107c0a386210c3a19c42f98363000a020a732c18b1cc93d1e0688f46a2eb01742a683a90a1945ce2678fce8a4b1a7c2925171892e12da77bc0e50ab60e8c77b516f861a05da8b6c28f03cd135e07f82c289ab135426b45fd872208f42fe4c5f802e06c262bcc5f0256315a184c309039d3d260b882330bf10aa61d382a88993133426440bd817a14d47a483a10ac131366268c4106ae381a626c35306aa313284bce21149933a640e810d117133761ec90ba98bb425c6154c5998b2337262dcc5b19d20df462e4c5b86fe0de462d515da2ba08a28b5c2c703160b028b4c4830dd5459e415810d122545960e4805aa2c70ef423851619ffa3f9402f857722994576008801f22b9441e0699106a2bf0bc482d515d84ce077a85dc3612176108a8adc07700f6089a799cf330a1545666ad813b1a19455e09c8cc6a2ab0f642ea5153816202b421c840f08b940261c99008a2a3028c00881b0a29f09e47f2514d80fa01ec286514b8042004419a44638162118a8a4c3d906c219a436184f8a28f160c6c64153892e009410b82810fde3c9416383a902a60dba8a2c07b00fa3c928a1c21700b608a406c808ca2830afc2bd513f865640a289ec3a91e1944ee06e8040a2731ab42585137829a30f289acf7300bd301e1348c06a267143c3f75131850e36b2897c2171f4944b674b84a88e971d2c4a041e9846207a2895c5ef0c0944a606d83ca879b119c1e6512789161752892c10d12313afe08688a8911f223c75f889e93b30d844ec4f4f9e9e3e52891c49d0a1143060c3818109793eb616c90c10e5e3eb47375041856a3da27d6d04120450aa618d842f06ed0a9615282a9031e3eb4097512185b63da2787c2d905f1399e7338e06802b00547874edf81963b7a7eac3af1fa9064e0c681929817014c02a805918151bce11986f2a0cb1124832511f8b06111c730511d886e10fc0aa408f807a023a41dc3d7091a0cac2548361107539ae72e83d51cd53fce1ec8ff28207144c27d4061842e0b14160857702060184286454b875e152a802c49d2009094e3228252a23714a47af511980ba15241d785c8a22f0e7c1a74fc19f8215622a5c24f0a954456619813b1a2900b60168080a2270e9c822511184060bf2887c41d02a90c4e1898334a21b08e42fc510b814e02e41e5510580264412884c19102651896039807118c9186630c8624a20f06dc31e5105804a0cd2881cd93051e372a880c0dd030606ba87fc0dd035d43f60998131014e43ee00981b0a1f3112c47450f787360e4423545278736149a14bc05500ae0a5a87ac06b0411146e28d844d0b6943ce3419058a1e30e9c1b750138a32404a877c3bb064e43b62aa86d1095143a60c290e581ba06aa32cc17f071e19623b7c76f0a5a141a871c38f02fe26c277ac6bd0e0105760ae85a291db176c25481b906a615523a5c8ed1dea1bb437285db1c4a1d2c27282b5127213b449e8519210b42143d1474b8e9624dc87188ed1dea439487450eb84c6) (ReplayFast.packedGroup 6 0x1b9c356902b1516168415b84e9098625ea410c3d32062168c37285a1082e0adc4c9884f10ae0f544104993a1ea43f44c950f5932604cc77c81832429208624985d483cb124c29081e487a711041e944c39522124c2d186ed0bb61af42888fd721ea130c00581c903b20d4c7e48adc87a722d488484e9245a28b42d186e70d5a168415b843d083223cc477848d20520c7c466861307a60ff477c8d1511d20494410522f90d22b747368ae8a213168415b922f245a28b447988f503b2168c37686bd11e243d62498f6b0a22442410584c504a2088c0f090f4a45f48b48ddc5a109dd053e00e814e9e5f0b8c79751a18b0646ea016c0c1005910be038842ea01308c48d04dbf856236fa0ddc05703753ece02c90089e9302dc7d94f47819e3d220bcc1731e8d00160bc80048fef16343fb485994fe21648798a8ea45b110426f88f30b521b9c35688ef16c2239226cc57109b148ae483862b122946261938ad29d6f45ac75b4e9386520c9c43042ef85d2064c8c4425f84be0bbc749522985b24462913c5131b852e265c483d9174d46be16c9188a0cf111c8d7503392223e844904f1b8b0616145174081846202021fbc3f71e352fce20f9032829f009400990671f6a08440a78720945b1604516484d821a21325afcb5f08922fca912c19f05f9488e2b384ae945b160c2c28a2c8edf09ac3b75217a42e0892910cd5105f9115622a89eca43f166416c84a3086e3fec2e381c5831a07122a7c225044e10fc2a7521d8d4229a28cfd19f0361486e86b8f250a7a0dba75cc2631d71486613c8faea40f10fc9034c4580be230a0e9c1db03a600a2144c5a70dce1a0c3258c4505113b6e0548edaa42f153c11352159866333c09e8d62a427111c5dd50bb892642ea908c26700b51cae169872a9e373c6c5c643dd87ba15ea907c2e105c61c82906d10502a9482e689813b186148262bf84491cc1481e08b8ccea40b409c1d783e2a4070b4c17d47dd875e301a2a1c2c90fb915062a185410e41300e16982af180533560ca82c919a9477e22580b29837477c6f746598aaa08cc06986588a73085c8688bfb0a7114ee86885398a7214ec6a88c1b0e413c062878f00a4030db428351eb8a7214ec3904f2f84f2063416142ad81fa0ab2777c52b1e5e3bbc2b9856f23d60b0a8ffc593056a3ffa88cd1190b8d47f635586b7218d47ee2cc8ffe84b309641328720a3f302ac05c81a8a3ef052413451f58346067c7208003029a0b128f9c26320d9320e8f98c8306f60de463f4c839bae0dfc64151f3990a37ac1be8dd8a0a7172482985c6a3e3065c74644d98aea15e426c4fad856a3eb289ac26f0edf10ec16c905b05fa3f4c0cf85352022428c2e5856f07421dbc89a501185b240447fd41c5820a055414081c4a2db069c390461f80be22d2001c0030c3d1e0600187809fff000c7ff41c1800607020e8c00303a1186e001861a9f5b000c7d6507f800645b20c5c00303153f560018fd48a5f000c29741478006051a05ec0030179301e0018c068f5b000c3d65067800641fa134c00304d140f6001903c8a6b000c29a4cf9800633e2657c003195d35460018d5093bb000c4ee4f4b80063d2a81bc003206d3ed600190669e7f000c7da46c980061b2268fc0031a3d3b9e0018ee69c8b000c722426180060982014c00300510f8600183e09c0b14ac10b91f099c30d8470242a18a561fbc10b85770ade3cfc16382a10b8933661bc8e60993b33646708403193947c67c885c4a3df05345f451e997d218cc15351b99df61fba1e8c44707a11b4636891809f8b166c7e250a986563e3435186cf0c0e42a48c0511b86be446a7e2c00305b646e27c8cf3f23d2435241dc32b06c220ec8548f909e833aac17f4c3998a630e21d3c5711f8a0e9c7a0501582ce1f8a146c59905193c56245912c8123085c78a861c808f024480a804722e13bee0018efaa3db14dc86851eb8542141a8f4c49f21e1479e0438bbc8daf1b5c8c041578302055c0d4400b8016168a3fbc4930fed3f9e2ed90e10aa937de6f28d99097e37da4e2c607230211144e24123824605fc7f34c638652122c63151e5883a0dba884c5810a2243226e7cdcf1a293e76245834509523e740dc463f891618fa7ffc2d920b63ffa63ed1091e161cba4a0c4f90aa924a6494891f08a225023c0c0790f01319e6338c8501a631f2633c0c5018e36d2217c06f00ea319a1d3c42f074e3f128f1c513162547861958fc897a32ec45ea8bd1179a1be45cd51df9bee154c6db44658b8e11928eec4930a2242ea2b2c6830ac9476e30e83a90fdd476645a81d901b3016c8c1917101b233da8ebc7ef238218728eac3272165474e1e28560a3a32ebc5ba844b17a540ce86e90332391473e0be90e0a2af455c6144bbd842e089a4b7c96f177943361d490cc8c3f01ec30f51cd95a20ca45805099814e426278dcf1b176513e61bc84f8a3970b641604f6b9d0a3dac834517ba2f620b28e4c02f019204f403446459bee35ec6f78de50c8a36628d2d1a7234945fe1958d2722fd434e72e90d306b5471e249856c9d2f47142458e96a38b122c81244d9a31a136282ec3d9088e41728e1c587089216e23fdc48b0ff53ac61de85589d4f1c147538eb09ebf14dc7af51c187520dba8dfc077044520c6418891a9d53013c75441d183a2075c01451bd81ae))) (q (q (ReplayFast.packedGroup 6 0xbf2126ce17008e085c682421b80860cca023c4e9118e086c1268047116e16a437685db0e96231484e88ca849b231c45b85a904361bb437785db0d4e09342cc89c5117d093637685db0436011c622900b0a22231210dc8c709be0934023821b137d093670b8047243e011c51685a304371bb435e88bb11861fdc46240bb877e0eec57f404789d245c418f84df008e16841f7859f01760f744df41758aaa461c1df900b024e2b3205dc497228a0cb419790370435011e21b84e9092e0fbc8b8843d09be16842cf8e5b00a2316c05d8c43057202e409a85792282385c08a8cd7008e0bec17c848108ee0814562404789d245c41f7843d09be28b424b909b0b42167c72d805118b602ec62182b91c2e02e409a857922820e24126811519ae011c1018207082e0bf4241847719e6302c463817517ce309c03780c519d232fc74641759816168c37685db0a1e429c8648555085e26c40ba43ef89d245c4873926309be10dc516831f0b460f7637686670dce1a0c4638ce907de0f72931c43921cf385c8b890e71cb6110c88890c108ee055425e511185b2444481150e7a2e2385c21e832d09be28b427485a30dda176c16c8ed11f12143c46390e70aa9498647f88fd1c3a24026fdc049011a37046fd4e1787a645c445a83e1a28601248c143dd9346267c70b89a6843715ec1ee83e118b6086c05d8c42801306d48048008a4bf1aec8c0835f0a1e3e22156c2ad05853fce5bb8b9b179a3fcc582525d8ab6313292dc3251cd549668a2853ea4af0e8c1d085ca9c83430421e84391ca6390480885990a9147f65828b9b06c22f328abd1fd1fed381610b91571c0949565388ac306c22a8229fc53f0a7a1c82349c5910d2521e658f88791cda2cb2840d08114792bde59a862b15ed420650e862b14191c6e38d855910c1400e2888361183d0b768c090030c0d097616e9080848f02a412e8247242d3c6e78d886f10f218ac45046938d2639b2929d2531462163452852538b1e16445bf49b9832a0bc44dc846c9c830bc47298e410b95494605b82fca49f049c57646d78dae458a900c0f51f7d09c613891d280a3014425b4bfd97fa0fb2261c3bb0985478e5908345169946767198c2aa1cf0efc8734c8d866210441e38c8ca32f486c1878f24a30b103c71e51578ade4352889c34d1899441e284850b093e0dba1b5c36b0a7a141a878d143008a460a7d9c12715a9014674780509e1316f487885069da30dbc8898ed09c2314bc2844dfd864a0ca44814dfba47601ec77d9201005136862c2862a9aff049c4c8417582ea36840da8d7e9b77441c2ab4d4590e630e443e4d1d831e0b0a66bc3151e12141a61dd1e3161905d661d8da11b7635fc66b8d1d1bfa35146fd80cb006208c407481751f653236708914d1c0d2f9e6468be6a19710e44474ef38656242a281c4a10a0537161a28de48a073bec281807b2475339e05d8ce698130f1c20d8c4c9787432c5e14c059d063bca400c801180a302250dc8590a3e286a6e0c0a901561532281c05d1df6140c0578dc490032d644008b5496bf2d7c6e0514da29a2d14192832916094536193832915ad286e50d8b4e87c315d48a683e0a08b13b420c4fb9878e30aa768c53d0b9539367688b9c962f116c58b4dc5893e48ec726854c9653116c5944b17962e37d2594cb631be9286e50d8b351cf22ca25c0cff112612d7e5af8ba1088e2e026e0cb5f17752c5e58b9185232e111c5c5446f877e11ba696d1571a19325e1938329159932366468c9699b70fe408a461b892e186a62dd0452339316662d8c5919b5303e6968fb9181d309e6138dc506ae3702926c3291f05492e2208330854730f41698633054532361ab8c8ca4930f1c2605243a486226c1dd8866a48f392c7e78f88a2eb45d460e524582723442921c3b9077e21ba56dcb63230e0efc56d52419aa20be291fc3311029384670c8b1116ae38445e044c19bca130461951759b260d5c6cb4c43a2ea14220a0cc430282312291ed23b1c6e45d424f8e4ca4771424285807d1df548e60d38534a46f0cc46264dd19ba2345c1478d9a816f02a405b81aa8497092c17c509596ee2e6c2288bd4a0bf144c3664c2ba12a30ac82f8c3083d306d480481e896db144c2888b8096c72d8c5b652359e4e3f3c2805179a46a376a693c3291a4e40aa6d5c5891b5542361dc8b109d5f0f1c6f74b918a223aba5b6cb6d178611445c84b6396c645e45c84c2ba11a0d4c6155063a0c637c291acc3306aa37923f8c329216a1fc2919cd27212548c61dd922ca1a70eec19290d2a45b0c941a290d29b7336e42d2522b94ce0cac53c4e9d8d061a822acc3bd2302458c303855921ee08d40b98e9ca43b072425551c380f601dc114515d80f601dc8ae8226a2132a04537908b153d43d6530812714c9438e1ed820d9ede274c7948237041940c6289900a9e170b1c8b580f697d74874545484f91320ef4435444d97d611344274a1b943a287c51391c314352d262898fdb0fc23fe4871855493e708d48f84859969247145694821a456251226bc3bb070d130e1df8af487a7130c2d486e707a621621d2c131074a3c2c26b44c3a0620f4c2d186e70d06130c4fa89f70d4227ca261c3d30b4240c42d186e7082e1ab426182b709be20844c98a7520562a2a410c84f20562152261c3d3104229d454690310b46) (ReplayFast.packedGroup 6 0x2cb44b38b1e88ab085c04882c50bae0ea48fb4443842e1fbc8b591eb18850fbe8328d5724110d6e28785d6865f144c4a0432d926e251c84e8944854f471415342f78a32402a153cf3b07720c9c5b0844908960e041b4835a853b25d44ce8da1135d0a6e19584b084c339f4373902111710916011815484330984920416584c24882028d07b0b461b9c356868300a2424c7c689a680a3270c09389a48063137c005c16509d2014400582a70062166c1728ed504324462083ce55000501460b2800b006245c424b859b04f247bc2208e5b00a1002e0b2844100160a9c0b285a109d2091430f86f708360f1c0188279053a12dc24d857509320bdc115808900d605840b4802919f2041c14d8e1b09810bde102820310290a760058165054e168427482450c3e10ec02e85a90dce1a0c20d83c700620bdc88489e9053a081410184c0853b09e41158c1b02c20a7416142f7854e002c2d486ed0bb61b9c341803104f20594274861f08760c7c7828089045609448848557076620041df8d6a848b059468082a7048a168c8b8831f02ca13a421d83ee854f10fc0b241f5a01642cc28790ce83230b948218d2522310596005803109d2059447988f10b521b9c37286c11c4a064476a820b1ed623d20c8c8f311f24864478416581b205920bac3a70a0d059600588b4822b120417e40bb855e0b4c7b4400b8176098c05d800b00620b4c7d28c3d203e059401182af1986062483b40bb80620b4c764400b89be07d4018811522e20cb48a2832f1e9605d4157800b05b6166c1f1902724360a9c72a81910005002e08a84410062125c8b884e902ea07d462d80ab063e33dc3f182450b461bb42ed86e70d2e30f40a182f706be3e24287800b178602ec2aa42f7848a168c37386970cd6231c8599260801709142d186ed0bb602cc5b1855500162b6a167c357186507d621c8115a2e2396c01882af09be13a424b9145022a3f1421d8c5b01720b3c0fa909e859f016c8b88031228a04547e284e9087605d418f83ef0b5104560ba8031088604540fa82af054504568b88e5b2136137c2748031022a1f8c86c8dfa822b45c472d8031055e04540fb82d3198618dc17b41158b4205d40189171082204541578c3d0c6640ec40e4293a48637ba0bac43d02e9084e0d0916c82eb45c401882af1cb630f490181a12239047e16d859b1fa900c60188441006205d4109811f117e0f4a11dc20b1ed5047e08f81750eaa13a40188213087608ec2d486e70dda1b9437786830d82176c71286a7052611547ed8ff90fc2144c128823302fe3de42aa8225059e034c1c7820b0cae13f4050877106c21dca22aca47144e285c3c287831476174c2ac42938efa28843bf8a1114b228d45208ca50ab108ee5118a551426290c52e9087146d084e0ba80310eaa017a0bac0311a02047c4b091710fee084c018811f063e1d54274897105b216a437386ed0d06176c888817502b6143c2a24213823e45c418f87550fee13a44b8821307de39f2109ca47142e0f742d4411f8062110401884550ea60f4c45f823b0b0a00c43aa84550ea60f4c3fb85a50dca194c68287e300f6084c0448293096e15d42bb84990f5a33e40a582c902d2047a149c7e300fe341410584df0b0a169437386830cd60c7c1498f6b09ae0e141c38361077a2e3a26bc7510dca389437685db0f562d245854293863e1f8c03f84d7249e2b4a11dc03108aa1d4c1e988bf00621d5422a875307a61fdc27487e3011201fc682807b04c6137c2c285a50dca194c0b4816702c21b1416482b9047612dc2ba87ad023f041c08f8277052908ee2c285a50dca194c37386830cd6168418f87070b3e09dc1498385070e177c2008e27052e08ec03a83b1239e25bc20d8d58917f098c3f1816720d91d4e0188d0108ab1d54018805f006211048b887f70b0a11543aa84e90b4a1b9c341831f12fe261c1ee90f488ab4514018845522220b640d1819f02b614fc2a244558fee161401884e90eaa16948b8831f08820fbe37386830ea611541f747f7887600c23aac43f00611d4e4ea899913920ee490489ee8e0f3ecc57746c582d6087c17e459f974e049c5ac445587ba35fc4c643ef9eca268a1eec6ed0bb61b9c335925e86130b6486f425781be08aa126c2d91ddd07960d09238808f069c29740319c2e12942d080470fc6341426f8263033a387c27481e5022e09341e3841b042e0f748bd8c0119d632f46628cb7019a00c40da82310612095a1eec20b04c608441f783b585b20bf472990c11a3d09360f284e9086e09348bd84550b461b9c3418b81122d093670b80470fc6341426f8263033a387c10b8209041609341da82fd05920f744ac8f6b12a50f763f08c4b12990ed638981a1034e0bc425b86c50e0d093602384df1c2e341413187e309d2085c10882d922320bf42b78713096d079670b80470fc6067413184df1a0a387c2748209087a167c12683c704c6137c1ee89ed0b46017437686ef0d7a1a9c3aa893d11be25743ab890912aa20b44a78efd07723cec0f2851f076a113c0cb8e8d1b8d0f7613183dd1a09167e70b80470fc6067413184df1a0a387c274843d0412093410583dd07df41ec3a583ef120e3dac48243ef8b521bbc35386ed0bb61b9c33583bd1ee246048b186071f8243dc11a8b9102e6033c3a98e8c87bb10e47d582d91c82)) (q (ReplayFast.packedGroup 6 0x389437386ad0afe065c252908104ee0a5c258851522b6151410b84d70a5b072416485630955145673e86e51c4a1bb42ed857f0a2a18ac3d28b4915f114563df8b49166d135e73e86e70d5a15fc2a282170bae07245fd82c51f4605248f58af689632bec6298b3889331bbc35386ed0bb61b9c3358f710ab1124661c8eb11ee2460430391630e3608d422791f0853b0a74247c441032d0a7602883ed0b521b9434686e7053a065c21d902108b615fc2d0841b094a0cc424c8b150caa325c7054051832e014489a819704de01441dac1a520d901460cb844100a10ece2cf8b0e80a3065c02883b31a8a0ed42c282770b461b9c37286830ca612441648e7308762d9c8628b228767065c028843b07da0ecc271848f059212466d490df03fe4052247ce7d0dca389437386ad1c4e408450d43ed887e065a1d9c3b300a10ed650b8c39144d0ece0cb826b0a8a2ef40ff81671ef501460cb826f09c641ec1d9843f1cfa1b9471284a50876014464b8329064e0fbc56543b38eaa1ff2196c2c91d750a9e2258606808f0684023427f9ffa3dcc8bb90910a5a069c0a3419784fe065c08a81c9054e36b448288b71212240419690d123da143c7ae890c84ff065c19682a7032e09fc467858504ee04540e486f1052e127471685a5091e124437386ed0e8222dc48485692272176c21e87ef23da00e447d850f121a042c71380b31f0215542e8817f05960e3c06985fa865b233c2c28115039238b42468906854f138c13fc197022a07246d6890484bb0c9c32184b0832f09fc08a81c9032e0f4c47c8dad11e247b445a4197822a072413f8197087a097408a81c911c6235c6d688db1166166416c91ed1d16171c46e88df0a1e1b447fb425d8b0a09742d24197822a07240cb82a70b0a169471686e7091a314c48a4197822a072419688cd0b0a065a196c2a70b0a36b419685a50dce314c1098912865b478448d42a791a20cac25886b30d12341c469427f822a072473e825d8dce1ab419384b0838f0d7c80c41c584fe071a0bac57502e9045608a803111de071408a88e4838b04540e288e88447114466e41c5822a22d419391470f6223cc26b88e683330cac1f641978c56239a08ac1150062065c0cc88c104c60b6417e90c10356035c3f14199832e0a9c018819904c609742cc811523da0b648d783b50b8e0bf422282230a1e06542d4820b0dce1bbc36086a7218e11b449d41998b320b648d785c70a6e128c0cc843903890a9e1538263032e045419682d900b63c3c17e80b71ca616a41da85490dde088c353820b137224e449e8f6b12750cb61538197061342fc28a8cfc854f065c16c8115006216842d486e70d5a1d4c4628eef09dd065e01881971296065c0188903032e00c44608309022a39f437685db054e135c19642a79cfa1b9471281970062230408a8309087224ac13183ef126d065e1848115032e0a9c3a5895d121a1d6c3ae88cb09ae0ecc4ac42a7832e0c2448688cb09ae1cac85f843912b2238c1058935091a16141b08f6c832f0c2408a8e7d0dda1b942ed8e250e96199c0cb82a712121d0439f8b4909ae241a389c2351d29065e73e86ef0d4e1b9471286ed0bb615fc46387370e7222dc28d855922c63ac48c0819702e2360a333c1150e9639f43728e25061209bc333843907de23fa333c1150e960a9e73e86ef0d4e1bb433386e70cd61ab415346f78836333a184c0310b521b9c3418771022a16a4373874b06122434629891a861316a437786a70dda199c373866b0d5a46dc15388fa83cb122c750416590d20c9443a411582ca0794601811482cb1cac08ac43d022a00c41848165122220a42ee892082cb066413181650dee15fc67646f78b4a1b9c35686f7104105968c8825d05b20592184c03121d60662109c2d90519079601891ba833322e4460819917d9045601885a109de138c08a4165a0b6084c17e411584de00c40b28ffd217e33f408a826103ca0c22130cffd1ee6474c1e1903d0b9611f486f411584c20924287907b00d609bc2d187730592437c08a81a10e26347c1d6925c8ee71bb4713894b2156085c4ac411584de0452130cffd04de3dcc1e191d3090648820b2c26102ca0b64137905b03ca0bf20b2c261006210f451685a30dce1a0c0b28771a06a40ca0b2c6ad02ca408442c86f7891a1bda0b2c26f1fd63f848e983c3207a172c22c8164838f12840e3461ba28a186a1b5c49f06d51c1e1d791f48a9f029c2a746c58b1241ca0b2c47d02c90986362850f0e0e09843b888ca8eab1ab43aa4771a0f6168c3728e250e96419445e46c58e0e1b14164907b0062168c37386ed0dde1ab433586670d4e0984460875508021d2c22482a71321098683d85a30dce1ab401888c10eaa10e4130475593ce47144ce46c58eaa1b147e38d868d8b09bc36287558e0e09bc6c38e9b05f91c1e21e87068ea72d8445b470780621c1c13088c08e0f0a744a546f789520c9c6fe88fa8d8b068417e44d589aa46ca2efcbab178e46045804517842e01842f5451585b2084486f90c11a3e14cc92b8f7287670ef42d483b30dda1bbc2ed86a70ab2460430391630a2e14540b991f08b3f30e45aa454580b6460c4028077011211546a891db0aee3bec0a58f8a89fb219c6528ae689af085c8a18013002e10e48eb857719ea3e2a24dcad51f422b8a24ccf1b1446) (ReplayFast.packedGroup 6 0x12ce11884b285df0bbc81c454d80a20f4a22ecae908a22b721fbcc2f186a107c608429f853e0fdc5bc43b388262b12091c2d90246145a1b7cf8b0aee1872171c48d1c5235a434c429f87ee3932149ce831b821f442a642419d061baa0f6cd8506dd07061208e6e82e30d3c1a680ab18bd02060f6827b052607b404081c1053e05c20e0c0810b3a0a4c2d0841903da366430082a5001606b417183b322fa070408a40818526168420c81ed1b321804005808108ba05c2300c28b00d608141008c871b6e35ec27cc2310e35117620c875282e3168420c87128103168427785510832366402b81ad11f2358c0b8808122fa0d346f2845d00d61c241028c871bde319c6db806f071a180222ed17d069a168420c8e2f22f1020666782e300d608146438db700660202171cccf1ac60a2c61991c90bc618243188d150c6619246a1429383da09ec149429f84f20b8a149c29300160a7c149835b8b2e16ba149c41909ca0a4c175c44108250a4e149800b00d622d4151c205040208aa149c413088207b420c84f90546104c21c82928547386c3ca429380161064276873683db07b414985a1083213bc0fb8c3306b6166c15191791bca0d5c6f7855b2086171417583a108ba1d5621c833086b70a4c2d0841903ee07b41ad87130ea711048c78cb1069a45e2389cccf088210ec389435b83e60452149c35b05250a8e7938fcf0b890a4e149800b09da106414fcb17087623da149c35b001607b427782930b2e1104857429383ee0f1c0f6829322fa0d347178c2a852706b41e3829f08264854149429f835a1d4c1a6829f08723054151475388721cde1e387368e7f04f46b2473788b623e439b90f912511cde8318c348547116c1e39243111e37c213ec3a30a9909ce13e827280170abc151873703da0b4c275873f082e045c7e2800b055e10fc2759137162d1cfe0f682d300160b4c21e84eb055e10643958739884a3aba39bc2d309d60abc39b8417199e1ce416981ed00151ce62758417055e44947e2843f226e1c4a39bc2d3087a07b427582af083210e47e28b17001707cc005471ba01212ca389c45b1bea223c0868b1516623b8459e46f1982a2072152c57105490b4e29b82d3055e300c6d484ee8bff08c42ff46e3a2f620c428c91668da347f45e846c59a3e08aa0a0c141189d199e224891c828305041ab83591c01190e8be904c8c7b082c8344613868a496a25bc201096d10162cb84048bbb2dfc5a686a1161116ee24986b88b3f017c4654579892e310a2bac3c71c1d127e22d8cf08737112c2358f99182508fe11f923c85c716741cd42e184f2099c5de87c51f16085c04382e303a2384211cc2790f8a10047c582e103a2110c13291e683a3127c0a58efb03a202248c1401b9f46146475d801b0d561ab411c8e250d9e304c2aa8557089e43822b4c2310dc5156620d914d235914de13c82d31b7d14566c2837489fb223443e8c63115513e62cb82a58aea15e415244d787b23d32258c3270b7647121d9c27d01ea0eca24dc3bf0d89124613c87c4832309e42008190891f112c77a446d8b0e0d142258e6a88bf0ee47c1445596260cac5ad427b8b3609ea216c4a5064e4732212ce19211a2f02200c27905ca1f121dac3bf21d90ece0f68d9e873748046cf435b8b3609e417291e8828f48ec28683a9028d0b76194832714c109ee172845e83d701ec8df4023804609ec0f58fbe853b030c795428d82960b1a0e6c2d9085a05147fd87dd0b8d072e0ff9176824711545de409597f63542028c1970882065c04a812304c616a4373805103961bbc353868320da10ec0ca81cd0b0a0a34236844502b612f2146c4fd1599073650388410ba6282a028c1970882014404a85a90dce1ab437685db0dca194c0918c53051a098c37786a70d1a1b040cb82d920da416c21d8fd3033e0a742c28277052e0d6c16e8b2507362cdc2468ff720520d8430981cd0646438a1cdc53f0bad0d6e43c8b38853b288c16e8a1c851b098c1da81968247065c091828d08822632146c98f0bba20d2091c051012a065c22085a90dce314c37786a70dda176c3728197135625943b1876504ee0a344d186071d6246048b181230ab10a3662982d9086e27ac14689a1134e109489341238736048c4f941cb84c60ed204ac48f00a20fb42d486e7012a0a740cb81cb15b2285c1ad83b3091a184c1eb843b15e50d6e56c8545039215a40868d44839716a437786a70dda176c61c8b590f961f3459e8a270c0e458c75891810ab209dc1cd81230e250256247829d04c60fb473e86e51c4a01440cb84b10936124404a81cb0592100471387a31d8a11242878ae121a210ec57541cb9cfa1b94712843b03962b2c569835b20c9072e73e86e70d06135c27c40959cfa1b9471286ed0bb61b9c360857f1fb63f2c7b7918b03962d2404a863c89f321b42e98aec89af39f43738545042e02440e482c506be15a40a68bff021a2192248ce7d0dca38942bf851b0dde1a9c37685db0dce19ac62983bd0922482421d87b8893739f43728e250afe014424d82c91d8a2c7c3158ae28937014473e86e70d06135c56a886f021a126a26bce7d0dde1a9c3728e250dce1b042bf819718a6288c26b8b511b1a13e473c843b165913e624682fd032a11b423885b309f1135e10b85d7058a143c0a69065165912c673e86e50ca6))))) (q (q (q (ReplayFast.packedGroup 6 0xb41fd8f170e12403a055c88710fd00160028d970156353c0168d99090a04e40b68441083505b6242815789da0f1a09cc4850356411484c40ff80d63072002c00501fe0dc2002c06b000903fe002806b183a03fc1ac8d9081ff00140558d4f055632e409c8d03030600d409982a51c9e27a2002c16d1b22001405c8f1306e205b46c880e3805a0062002cd9902da364407f81791a0631bc0558d4f005a006460e81391972013419e837701c6055c23d8d331b3603bc0028d95061e3ed21bbc02d0156353c0b68d9101fe05e46818019183a04e465c833d07f20ddc7c3811686ef03fc0558d4f02f2340c016816d1b22006460e813919720cf47d381aa867b0bcc0d4843f01c505e619e817906e30ec48ba433d8156353c154c183025e0074099802d0016391a0bcc0ab1a9e31bc3198d33030604bc073816d1b223c7c7258d9b000a365208cc0f5023103fe0b68d91076202ac6a7802d003230748ba8209061a3aa46cc83f107f232e409c8d03006a03fa0b6cc6f018e00b41bf835306b2364c60e8201036208146b980171b161c140bb85f51b3a176411a8fb081ff393c1a640df8c6e340a055c02d0156307406f8d03026e1b5465c40df8156307406ac02d21f600b4020806b1ae631bc1028d8b0de63d546c740ab8156018c0ca919501aa347403181950679035603181950c664652055c063032a04f465c919504f23be2054cd8f0572362201ac0ff0c6d00b66cc803522e600d40558d9d005a3c4c6c8402d8152366c0168d97072202fc1ac8c1d01be035406e8d8b18de353c2a9837f099a11a435740a9805a365c1c88035017e02ac0538f1f1c9636446ca834906b201d41bc8025002e307471f80df01aa04bc6a78d8b18de340c266823500aa05bc7594035805a365c05f91751b26037c06a80dd00b20e341a98d8b18de353c6c8806f09fe17bc01a8d9d046a17ec0b6816f1a6618cc681403581be362c02c802d1b2e0e3406e8d4f01aa31bc03784ff0bda3d1c6c785f70cb6197431d8043017e0dc40548d9b006a36541838c5506ca1074278830b0a96119c2a8838a806b037c6c580dd1a9e0354637806f1e8e363c18781791b1200d423a40a981be362c06a8c6f008600b46cb80dd1a9e13fc2f6863b06e217dc32d838d017e11a40b983c10aa202a20bcc50505720aa42649046806b00d431d806f005a365c055822f041e1b740bc84f11a66366c219837686e300b46cb80ab06f6365418790cd06e20cd46c484f1096a083c6b944ff808613341bd8d95061e1c7419983f9197113363828475840235ca054c02d1b2e0e3402c80a91b2a0354637806f01be362c1008d7308ea17b431c4475861e02fc2fc822f219a3622054c04301aa31bc03780dd1a9e037c6c5802d1b2e0e3402c80bf015602a41bd8307040235cc01a87050bda1b8432e8f47045e0d946c78d8909e21ca42a482b90b7e137c2648e8f0e6d00b606d80e118de307401680e1183a03946a780a7067900b60168f3c867b465409e833c805b17942f780e1183a036c0168c6e88cb0af46c4433d9e4232e2001cf3f000611920decabd12a20cf428789e5037a11045a684e911522f2419485e10392484485f84ff17ad0cf64f281bd08822d342748b0917923afc8bf8d2709121fbc5eb41bd837a25420a7c14f0e42055483c4061842e175c0488061067a0ea46e0825b9c6e485a0dec57913ca06f4108825b058a11d40ac822688eb15e44f281bd04b60bf20dec57913ca06f423a8bd70f8a085c2bb8c4288eb06f43ad847517ba2f645dc86f9099911d62bc847513c906f63ad843b173e2dfc1ec81bd0d321a1422085dc8eb715e44f2835f012210ec5eb8b9f06c22c22375c58b08922fc22bccbd913ca192452882c905aa0b645ee858b0dd62f242bc8bd7234e3e5438085db12a210fc60b8bb88af3085c2bc46eb85b20b544f288170dd6085c6218577058e07444a846eb97b20b645ee864914a2162c1648bd7234e3e5437e86c113a62c241b08951099b10ec5cf445d9f2a1c042ed87df1e9e36ec82f435b9a3e33f2096c0c90c450296243876306b61dc4096875b092a1d8c2d784cd1b821dc410084871d5610fc0ce9173086e10f4052801909d6081411588b505f244f43758c830ee640d422e8cf08ee733a46788c9d08a20ca456540a58b5e13342b9843f1b8206740d8801900260294161913d190623f23b8c76322e613023b1d173040e13ac21e92368eb710f42439173087e1cbc71e8ec109d648da37dc58f0b0e297a24ac43f092a045421e86fb096a0cc237dc43f092a0454100811503fe205224ac4ed087a1bec252914d092a072421b843f224a42d448c902d12651bee21f8949087e10f448c86fb087e0c9448546fb892a10fc21e8117224a12d466f449589d2157421e8331087e13b424a8c4d033a08ac4644495887e121c0bb80171ca208ac24a466188961bec6e145f38be6198208cc3f902311d4e14581250b5a1d6c3a982071d4a3be46238d6d027a33923adc17113d20d3488b80250262303a3a9c5ad1a511cde1f883368c7f160431f8e848e37296c0288a488e27107422d46eb9062333a324c2791fca002a318cb091622304c58946098856116a28bc3d908a23d3206ccd0101b10ac628b9118823f0ac408f45179a02145a300c1d9006116761e98eed1ed50e6625f839920ad) (q (ReplayFast.packedGroup 6 0x37fc6cc4005878200b4186803d069205dc4f480391a9e037c00280351d4a0a947274005805a0eac6cd8f451b2e0e2425c8d03000a05f404d8c1d019a3674029819b1b2a01d46c484f5046e40fc2fd869f0cda149c291845107760d9a002c02d0756366c681817d013630740668d9d00a6066c6ca8075000a178c2f386170bfa363c15e86df1a65001604d8c1d019a04e465c802f000a01a201ec09d007a365c0cd8d95005a45bc002830d06f605e4637843900920c4c055409d800a218a01ecf45005b00e46a7803d055200e46a7802d02ce058c637402d807a00e46a78183005a46d40d4403d807a026e09c838b197100f604e813919723074017803d1a0603a40cd8d951b260c1c1c980590072353c03a800522ea366477b8d9d0136366c0be80ed1e32182c30881b30cda198c1b2834709e213d42908ea3019603046c58c6f043e407a04ec03d1a06066c6ca8d93072600e46a784031b3636640c3847b22ea0d1471d8e431ea6154420e85b11dee0dc462a8d9d0a4a19ba04dc0391a9e00b4054403d8336365404d8d97013a36441be8c6f201e00e46a7803d1c910276681809b1b2e364c04f809d18dd02a623e8f36813b00e46a7809d1b32030409c8cb901d2066c6ca83930072353c03a8005005a12141e38f37067a366c0be83711d45027e04d8d970072353c0b390508137066c6ca83790136364204eceff1839026e1d88390807300e40718c6f0136014c07f409b81e600e46cb846901a2066c6ca839502e601d400286230136364404f916f1b3a08d404e8d8a813f00e4266409d8072038c637809b1b22012411b84fe813700e40718c6f1b2e0d6407f4039875e364407981730336365409c8cb9000a026c01c80a918de0df4302809f0be217bc223860d013a04a46c98d03073e062479640a9875e02a4035900e807300e40cd8d95075e36441828139197203cc1ca80c318de02a46c9809d0cda0c941b140a9805a02a2061c30506fa181465d8362815338c400b8f17087e023204ec09d03363654079839502e601d402c80c30bf5026e01c819b1b2a0ebc6c8830501e604e465c8d33083e43743108671064a3eea01cc13919720ebc6c8803901e6066c6ca8005013634cc075841f0152044204dc005027232e40cd8d9501e605cc1d78d910136119c04f8c6f00d6032204fc37d013d0326233809d03363654079839502e601d40028c1d00a604b204dc09b078d030e06480cf0991026e7e38d99075e035404d80c3201e0e7c1a784e10821030e061819d18dd030e04e83af1b22066c6ca80f3072a05cc03a81391972030c1be837702d9026e6c8819b1b2a04e465c8005005a10e40aa801301ce023404d40d588820ebc6c8819b1b2a00140b08c6f06fa2182054c5c121b902760548c1d013a00b406a919f1b250356079840301a902a603183af201e0e7c1a784cf09a236748c6823d046e02a204ec3af013a340c0c5900f045a00b41cf8e31069e00847a18d8f099e08f46ce418b813a340c23a802d046608bc11a8d8f1b12367403d8ec2813b02740cd8d95075e36441828139197200e4079817300ea001407481291e32086c60e833318de06dc6c58371031506de01e81f91ae606dc27f418b833636540168233045e08d46c78d891b3a062c1d183cc8437183c2f4821a86e3157c2ad8370875f11946818139197203cc21981290c1a189c00283af012e464c233802d066631bc7b183c70792099c1d18370875f03cc2328d03086604e465c80e9033636541ca817300ea001475180c9075d10ce201843288cb066c6ca80f3072a05cc03a81391972001471a8c1d005e03242828d3303121b4c03c802d045a1c841d18d9d047a08dc2328d8e8a0b307409c8cb9033636545f980f2813731bc1be809a82db44ac2fd40f39b32366c079816d099b038c266917482db05b46cd44ff9fba36220b6c02d21b503ce01680f309fe10f40b644ff9e4e139420c40f3875603ca1bbc0050e19066e0cd837681ab035468140df827232e407380e901bd1336637802d007a06c2264cc1d08eb08146c5419b83363662219cf451b25105e2af83c687e310f419840e39b2e031c09c8cb9006600140718c1d06ee36547db8fbc86ef0ddc071c0e31b2e0f0609c8cb91b220d6460e838b84020a1c6b94163983a00140b1433d805a3c5c79b90b6866704e465c81290c1e17ca10dc139239232e20cdc39d005a11fc1e4418b805a01ec7228d9b027232e4002907f0746353c0c580cf02e634cc20f819b0c3243720b6c16d061a086c6cb816d061a392c6ca8179183a033409c8cb9005e119c002833307163b8c33e433382da3aa46cb830d1c9636540bc81771b3a27a41a49191017200b4198861b0062137461d417986f60ccc0248c6e82db36646c88d9706b2307420b84e502e104e66cc83c1027236441fc8178827300b409c86d5183a0cf46378467000a05b46cb848508f2353c6cd81730e16001431385e71e790cf6016833d1ea10f0619e83c119b636421e0c02d0daa403460e43af9c6a30721c8c0e322e90dde725917486e3367411a8d8a867b10fc09c42ab875e1c8209cc02d0daa307409c8d9105560d646cb42ab82721c240168f17201d04e66cc802d003204e420882ab066245d427383c6855704e40bcc04d1e2104e66cc83f91b2204e46cb816d805a1b541ac8c1c8273) (ReplayFast.packedGroup 6 0x1aac33f8dab235244cc52a41e384c604742728e7f0662005412580dd088233dc11541e181560c7c13b80c3091604242d7857d1c7a44b484986ab0d6a38943298651195207240f082c9052a078c276895d08762e220f1c2c90212030c2d7857d0b6e16e428f83ff09da26ec49285451705078608485af0ae60be40f083d909da3da44638e09139107862768263137504260618109063e078c28c826d021238f40f084eb0eaa0fc414f41e183c2030c0f18c130e02176c28c84eb20162b720f0c0c303c6304c37f86a90d22098428c81090aa216bc2be84e513d2131c1a281e10372159c20691031bd23c746f342618212098415384a507e10a9e272810913d2030c73f84eb1b8a28aa130c4eb03c6042418f80c31cfe1464130826da1261aac3568e250d9e4212130ca2b043628f20f1c1090186139471e89e903c609846e28b7084c315440f183bf1d5d078e055843f199e10f408b41c3840a070a084c109015613948bc834d222e009400b904f1819070e7a083fc8213081405582ff1d56333a061c4eb0212078c2728e3d09da030c5e58bbb13ce2f6c08e83bf032a11c43519021169e10e40e1845b16be382a061ce3d09ca16bc2b7857d021213b42b9826d04c2030c4ed8b731ed20b2424d426196fa278c225811d19aa3da2061ce3d09ca16bc2b9856f0afa0424276826d09da16bc2be856f09ca09847b482c901860efc366850f09361fbc5bd426d8ffe2eac4e88bb71ed20b2449c80c304da0b542218bb483c713b40f1810909ca2744130c10909ca38f446189e3136e279c21d844b077e0f1c22d8e1483c7042427284eb03c6492c49c41e3821213b41e38e3d09ca04747b482c903c602ac13083bf19d509865be8bdb1f2e3b1422587030d4e09845a58439093d09860ca846e83c713ac1fd918e821310f4275843f0156139408486b30d1209840f1892307aa06644824261887e13944894109887e1394489843f015613940f1843f12460f544618905065644fc084894d039243c41f08cc883c713944a14109865642d40cc40ab821202ac27281e315a2043443541e3821202ac2729167087e078c71e8261055222ac4538899109e0a9a154c10d169e2d2c01a83bd054f112c6f7865f1be9098671e84e7066209840868b3f085a376a130c8771156079444c410989da16bc2b8810907fa10e421e8441015615bc2728e3d12a624e4482892d129e3f7c4a68c5b23b6230a0f1c0ab09ca078c58d82358882248a0f1c4e5015605e60868884815713b40f180ab0b5e04242b884e51c7a05e4220843d07fa0f1c4f484c1040206743f188ba82f32c8c2758b1f163205e41648f69133d078e08484ed1c7a13942d78571015613ac0f1823507fa27a46e24235806a08d410d8b4709622b6211acad509622d0a0f1c4eb09da38f421f843d22f640d411a8f9d106102ae1f2810d03c6139471e84eb0155078e15383d503c610fc1f282610b5e15f42728e3d04ee043427684eb10521b8c071848b0d710a9e0f1843f021a2092152c2c902f1078e0f1810d09da13ac440888311120ca41da41e3854a04341f284ed09d6226c0f1846c854b04342758c630436225a130ce7f054a098446982a9054e13ac46c42a7a356233a130c2a504c239fc46842a58552098427682a71cfe10fc1528a191446086c01a42a5887e13b415482a71cfe043442182a510890aa613084e51cfe287c086884684c3139473f844111b616bc73f8439087a110427682a70afa098446f82a904362822154c519077a199c73142a79c7a39fc4718e3d1cfe11044268a26854b043473f821b1091041e2cd8be905ca3b54690818d020e171a096ce2b025a10843494243949e0d1451741c184860702130ca0d09d628f419384ed1486139473883bb147e38e48768a46847b25b40288972846f0acc040417982f21e8a065c481019508d681a8327065223ea117c24d00bd08b61a28e0e84370efc1cd409fa28a027a0fcc3110e6d0796192845e823709ac13040f981f2046a0eeca2d24a507567688374836f15bc78441b3834a1c1a0cdc49d0a0506460b08bbc8317124c7fa41898bb619e43589025064e12240fa41798916146437e86ff0e021ab435488ec82ef164c0c840d99fa60bf40c38540813f027c06c416d999a16b46754163821a45fa0a9c5191f0105168928197206904e629f91b8825b42247364129912e220c43488a1054e2292088c51903ca32d42aa40ff8c920142079c3b9070e406c8e240ed80fe2ef2073c3451709038e8b383451049037e1a2875281ab255c49983611215034613b90b0819b09e415640cb890611dc24a85608193076445a40c38a261172060d1eb21a102ae27e88a48153076406c409f892e18740ea81dd02a60db4014409d8a1e455a04dc5131eb5014e1a28926807b16046dc84c48073022411340358072268c53c84ed04c60ad427284eb16663c3c01a4039967600e401e8b3300a229e201ecb3b0c02268a01cca791676268c897872b166e0a2c3de87bf167200e459e8e7d1fb6144c37680b31c4e176c32c403993461f041f182db240a166c4878279028a48a41778c06806b2cd459e87bd0f7e2ce428c89a3006a2cec7138c511cfa3e0431f817f0dda08c47f34035966a14642c39041056a098c16490130392117402d8b36805b160437d4005800a365c01680391a9e))) (q (q (ReplayFast.packedGroup 6 0x273208dc89516ce046c59883d5154613945d090f30b1a0d14347840b024a192451d411b888224d2076d149133502d62de8506813f164c21d88c88133416c0a7407592b6255c289895e8037006c220882e803720bc43d8075113a006c456843b112626544384093864e35c48ea4075887e20ba00dc82f0036228c680883c8037006c458885d0e6620f4417807185b2048c10b85eb0bae021c162818d0a7d006e0008071115e2174399872d107a20bc10b854517f6072403a81bd087e006c44e4075842e14ea038c83d00ea12740de885d04d621c427488a300e2227419380ed01e501d643884e9114601c444e84e3037a1c541af861c80e313a4451887110ba01d444984e3037a01c44588587091619244258277064e44b421c887b07aa222a03ac85d0c9201c445884e91096162c13b84e3037a21c44518e9707b2222a038c85d0a56046c41e406f816e3b9a003c09f19f50006000800700de000404980b500a2001c26f8e230fa901be7428750800f024c08f806f027e001c04c843b0e9d001e3738697000201c403a81470e56014400387ea828f1104324800100a21d3a09fc00101fe2032037c6e70cd613a403a806f0eae10fc3d98f771005047e04980b50dce0004028866b00ea01bc08f874f087e1fe47b387a8823f0004300811f0ed21d8403a80710dce1a5c6a387650cd63dc421e876a823f1b9c33587611ee210dc3b540b58c92024a04cc0ff0001024e04986e70d2e1cf4038807508821e246a3843b0f1d024e2d4800080e7111c70e83d90b1a0d14203406d97d210ac6904001823e1cf408f879d023e10fc3af843b0002051c039859320de41c40f6821700da0aec3124073828e026421d800100de01cc05a80931cca04fc3128c790576057c1b981ed177a165c4c2415f800201bc62b8073073a3a0c63b8c6908d2110401a810d0e4504fe15e821702d63a0c1b94093800210ec0a380b51c6601bc04c8c5700da0c741ba837308820c6c1d48e830f3e1e540b58093057e14542ca87511c3e04fc447810d1629024e037807318f631e42d98c7280db01b45de82170bae18941d48092816b01c4037807320c202d410b8c64828f0004037843b00ea01cc63a842f057a05246448a29028e3a0c636879f02be1824649415f80ea01bc2d98c95074632442348792828f00040378075085e052421d846119261e7c3c784490f250266000809902be10ba04cc43b000202640a38375088232c20a3c06d042e476c0e88624813301b41b98bbd042e1894049c14904b1001e6a387c28003051c0b080870112024c0038001013201b4038807500e608fc21d90711a6a088410f819b1a6234ec25281cf0c5a094a0cdc161028e10ec3cb806d0112021c11f8441033508fe7c5821705020b14174813883371e1c3c7878910761e620a3c147088210ec3cf84e70f0e1e5c038807500de066c3f380351a8e0cac7c7419b8f1e01c403a806f1efe1a6c33c838506561e220a3c43b028e202411f87b4828f058421d879b010e02243c9806d00e201cc0cd8f8b042e15dc14083c7247634dc16281471c8a34bc2348d38833701d40cd87a10df21eba11fc07100ea01bc40c87f50fca3d9c7ba8ed2833701d40378f6704da19cc34a8602804f021c044843b0292052c10b805b0182009c0cd823e827f31c464c84bf191d047e08f843f023e04fc21b870f021a39ec3a4413f823e04fc055840f0e8504fe09f875883cb476c04ac217012904fe21f811f823e079409f873103ca047c09f87f31f261f1c2208758827f04fc14a80750552387405582a708250aa634c869109ca1d4415483d9088e3a02154c7b7054f11043a2429580ea01c46a386990d0a2fdc2e98294827f1f3c38f813f0f7611043a4413f80ea01bc08690590d0e1a2c33c86150a6e1dd40928e69027e0e0c3d041e5823e201c3f387d300e214dc15387790b263fec22281e4854f202429b87790fa601c422881e588121c8a08fc11f03ca10ec3a641e588760a9c3ae874103ca1d12153c43b08721d0a14ac3250e2d09b603a806f00e63e147b3411f823e10ec3ac411f80da10ec08f84390e761d0c38785931ff6111473487448497065c220800f8a9a0144125826d14c227d419385850772003c2d38a7d0dce1bb433581890702446c540426d80a20b745f6424b80a248ac5f68034843310ec53290ad1c3a050c1af836e828b0b549284113852a13b420c84e309da0a5410c84e91b520b5c7bd872b04de09b472990e5028a0a9c00a9105049604d4027811320750a9e3218351098109b610c84e904de1104136923e843336a416b8f7b04de03940d59121088213a410c841306620e7c1369178852b3dec13780ca828b045c0a286f684db08040fb841300d61bd203dc07b00fa02bc0588f3284c323dc10ac19711dd009e01384a1042a14248e0850c84af01ac12b81b084870be487482fe830f061c15541e389e646845c541e1937a01444da41c3830e4392055c2b5015504261928f028187015c88640ab89da030c08485af0ae2139471e80ab087a0ff421c844103860f1c5b1845b22fa0d340a040ab8156481c08484ed015638f45948ccf0876045a061c4ed03c2042406184e509d627a46e28b7483c3042473f81e109da25c408481e11cfe13b45178e3d14ba030c24584a5063e16bc2be856f09ca078c0e48243095a) (ReplayFast.packedGroup 6 0x9dc2cc81bd0afa02d482e8493161a039c92d40b5823e164c2cc81bd0822491c05a411f8b2609542cc81bd0afa00d457e811f0916124c5d88bbf09d2104492383c7084a08b208fc277064a15b207bc48b09262f32072c27720b902d61a2856f088e01cc1af80b51c2502665188b7704ee1fea037c7c50b7e1fba005c2d920b6002c21b81a5034e01bc7fd85c71e92061a037c00b034a47fc06c8437027e0b640d390c10ae6396407b8155002600940468375087a44940ea80990e6a495c19c8c591215002e0058441001643048ff81ab1ca64394072806f023e10e4808411f85b23a2c2b98e5909d210641a78439241a3132037ce53027e002c21c806e814309e426a406f85b2047c829400b801612f40ad82d90016172c2f58249235e47fc09f80d91ca6045c892854909d21562005c2d920b6002c8ff80d905b204fc037805f0ede06cc2e385731cb2056439a8c8c80df3a9406c801b082a0b6482d90c10b623b940e181ab00de045c89280bf1d9e328c6628ceb00aa05ec11982d10cae191c2e780a0827f084c0d0843b027e06840d282f1028e457c0cf823a8343051c09f82f122be068c0d0853f08ee172a0eac0d91191068e0a390c10355051e09f82f501ca3f840d182b501b2457c03888c8827f07540a3813e83ab13ac27480d903aa069c0fd41d589d6036432484e903c207ec21b81a124b2435c1088f891c3e12d4187820905e60752108c4971fb23c3a0fdc4190e71078624b8019096d05161e890ad1cda20e488f40d981b200c40ff81fa81b3051406c819f05be0bec1019224836f3c9c91b40d9836e09a42b982210422014406c8e590286273c02889c30b4242b40f041b7846a0b640db4235846a09a611080d9202108d611a8221028a036416c876f24ae047a11ac22101b20b648f9905301b2088416c82692146143c0a28211036e47cc0d1819500a216842be85990b461b9c37686e50dde416c36085db0d1a1a9c11a85df04de2e3457a818b175909a60a2821104420b640db91f30346065402880d90b4202c413482350b3216a437386e50dde1b0434686a704de2e345d78af5175a35345d5426f84de1c6c4508b991cda2dd2155cb8d15ea2da47f68bac84df458c9178a0e84d340042e441b781b209bc7f482fd04d214f41b585c7036e172a137c145044203640d1905b047714fc2e385cb21460dac0db42358a6a3dca110c43f028908462cd82af1ffd05160a2811503fe47ea0a2c5a109de051415781ff00a20c2446041458b4204fe277826f1e1d036606c82d920b63f1402882110876230206cc2d904c60bf40ca905b1f8a014421b82111f3603642e5843b0441036616c905b01b214ac03840d985b2098c17e813f086e036421d81451ca6347c2a481cb19f9036610882d920b63f1402884371f36098c17e8195235e0364110c44519c624da0fdc1fb1e1d084621d803103b210e410888b90a8e22ea108c4390c0233a209dcc491a5604ec6b7417982f22a320eec2b3080a02020bcc9b702f20ad4131811d03ba2dec4918167177907760bc84ed16fa0ad408e8195042207745b58b6d0dae2b7a0eec179056a08844db4179837a07745b9805102f22dac4db82af04433ae449141dd837a18044db4179846a06f458d822116e619240ee8031039205e41444221837a119c4db80bb049508463ed8fac831300f453e84df11ce29ec53080d3150629d42c181891dba29fa0c4c18912f208442008a848423084421d8a768423034c54185a90dca38947cf8979007a29f41088a810a1e144c15540d3807a139453e403d92f20844540803d0a322a142888a7f0802062201ec0d3150600f42758a7a81a7034c542818904222a0471382c904f225e43e282c1047629fa069c221150625e401e860114f500f60c4828b04222a0424582b1150616a46d686ed0bb60ab401e85570aaa034c25982311cad0ab61568a8504222a040c489790a22100453f42b1855a2a14110c211097206240bb897882a71464245828b0b5200f462881531b5a389c37684b30d7a176c31a81b91efa0e340698220855b122c1088a810a320ab20c4c2bb031229f41588a7b091627d453091c50d5610dc53a915514ed0aee53a8035056229ec0c48a7d09622982158c2a909d62a0a154c3d312f20ac41548a7a8563062453e89f50b1e169437386ad05ba424a0c4c2111502137c53d84e5150627d42c28a610b4a1bb40c483d2855b43bc53042aba1a229fa154cd0111cd08462768a8309d229ec2718dec8187137c2b984e91a0a0b6410882b080cf087c03340018002030a153c00107310a560008c24837700040dd426d80023a7a129c00121c10486000812084430004388421f80021742050c001014107b60008e8c839f305400d400388ae000a0cdd1230379053e2d68c2a81bf16c427680df029e2a7a06fc0df029e29dc08d88eb14ca42a40afc43f152d037e06f815e8327103c055415f8882209a0a7d1ff0235037e08d80df230a053c3c8815f18fa139491a8a8713f23af454d415f894a02020a7c0df0236051e2c98ffe81bf0ad415984e5150e27e406f8a9a827f43048364123821a0a2208fc57323963eac2cc82d90a92172c0c990a280e30b6403891ed00c1046e49a811b1752047c08d8ba91546048c0d289b300a1048e551811b175227343008b9d05a6092a08fcb9d0c02)) (q (ReplayFast.packedGroup 6 0x272c0a2c263016903ce07b89cb0392049c5cd8267045601fc578832709c606f4079843f172504e60938b9b01ee110459785e10035049e4e58af101ee34042748ba3174a2a8421f8b93077a137c03881bd0d821b3c7eb41018a1e14640cd40fb8656488c0cc40f7917a23ac07b893309d624ac07d84e5125903ee06f811b09da4104152893081ef03dc45e8197125603ec054892e81f703dc0cb892b09d224c447580d9023623542c287471fb6144c0598e270b4a05fc16586ed0bb6094c10e40f78c9223aa064c21501920452076c28b0429009e1e98217058a460c013811481cf03841d1900681cb1b0c068c3d71f5102260438089092209e49078f8b23b6052c77d409f83920452039c51300e5025615786f6811f457417040738d861bfc4b4407189be341431e81bc80df025424e91da803f003c00f806f00e216a437386ad01b240ac4794071801e0364473406f801e036447780d909d2003c47a801f00de003c06c88f30b3a23c200fc5a101b2003c00f80d9001e4762037c4df001e0364477800f01b246dc473401f84c2100445a400f80e201cc06880e501b2027c07381bf001e076c21d801f004a01bc18f8caf1f12143c4c385a90dce1bb434185db201643d2037c073013e003c24b806f01a2007c1b585a1096e137c1a78c08803f014c0378073013e0394073801f00e206fc007849703b610ec06c85a119f2074c81b82e901f615ec08083a702ea3d7c29f90490b8603b40478eb5056e12d461540ed82d6037415b83b280e301c400781db006101c60738073013e01e40a58efb029a03440378053001e074c1e38071096e07fc07682bf233a3c92076c0d100de16840298317181101c674782bf232d003e039806f001e039403840e780e601bc00780e501b200c44c040e5813e01de10b807704522ef413281d701ca0dbc03e823e81cb085c03b822903ae2ef4132807901c901de03b8087011208fc072c14b029204e2068c073013e033406c806f001e13a44c040cd88763812064c1f303fe09ea039c06f00e502f61338df9017901ce21d810680e303644c0406f887e036403788b4803f007c008914503bd01be0378053086e04540f982e5019901be0cb860101b223ba029c07300de032402980d900e2166c2cc857d01a203644c0862b17da263c4b184a71e71034614489812262260a064c007087e014c06c8099819200c2029c5990132001c2c984e9037a01c421f892712b6242c02990d28133164c00384370b3201cc71c856f0a56141c18a859b21aa387c04c8255037a01c48a68331068a368c72e8e0309761a042ea80d12356285204cc593000e10dc12a8599037a01c42cd857d013101ce2cd809f00e6164c2cc81bd01ee001c21b825500e215f48a680d101ca44b413b82850fe228c2068ca4b01a22dda072c437013e0ca45fe90b90d021754841409f81b20f4a039c00709d201c421b85930b3616640de825500e62f7c52d8b870926175434086a1162101ce003859300e610fc4ab40738b26001c21b82550b3206f42cd857d013e1444249843701ca09dc36c86bf20d2405c10589c71a0a03b403940e5887e238204fc4371406124c13b86d90d7e495480b407397460d142dd40718b26001c038843f123101c62cd80d90551001e038859b01b20aa403880d90b36003c0038aa500e2166c007800701b215f42d386e70d2e1a0c039809f024d01ce038859b001e001c0398b5d08762482039c0710b36003c003857d0b4e1b9c74e80d914d1001e038857d01b201cc2d386e50ca61b9c34b86830b360f4c2b980e507d6203c0738283028e051414b8499000e25fa0a3ca6711ca08644bb41458eda12644fd40e79512298c3c5849881cb00c40e483d505120f9c54483dd14c501ce038859b001e01cc2cd80d91dd603643418beb01b213a454f843b11e901ce2cd80d90afa01cc27480310392169c14486e50d1a2aac5488145140101ce1eb80d90afa169c37386830d2e0fa4039809f94d22a2c2238cd91c3901ce06c8aa480e301cc2c98599037a166c0388a251462285404f923114b501c62c9807101ca2f0457e8b6f006a166491881bc81cb027c039407180e601c404fc593013e099c21d88f7016b002c8364071816a09dc03985930b3206f40728071013e10ec03780f721623bcc4a440718b2601cc56b809f0b2616640de8b5701ce01c45a9406f8ade15cc03740718f9201c454140e78a221b5c4d68a83032a47ca072c5990b26039456b8b57077a15bc073809f00e5039e3bb89e90822478c2ba40e5816a09dc03985930b3215f42b783d501ca027c3bb80a901cd047e005902281cf06f420883c7084a27a470791c701cd0396039856f063e1ddc04f40b580e6164c21d892680e7164c2cc81bd0b3615f42b7825500e62dbc5908b6515ca0c9404c899507d22e1434384e90cf2176c0fa8b8680e7164c2cc81bd0b3615f40398a25148a28e450a84470c2501ce2c98599037a047c03980b509622bc205ac5930b3206f4039848b01ca047a039c11f0b26095405a8b2f168a2b5c22385930b3206f42be91e300e63a04833835f0d222d4c85286a50c0e2d5a05ac11f0b2616640de80b515e20ee491640b5823e09dc2c982550b3206f42be856f088e02d40a381590a56141c1af807282b3204455a807113bd051e8fe80f71e9902d62c9811f088e) (ReplayFast.packedGroup 6 0x9dc083815d02eb10fc4a4415d801e085c08d8bd50b122ec40ad850f0a160d7c3f784890a2d056e1ec8dc309b61bf40a18697038e0dba08dcab5028a277a083c43b129102ce0e8861c81433a2c2e485c7037a111428790ba8137028404d8537156e14dc059800f1fbe29a2059c537087623ba050c0a1016614dc55240a18b362fa4172814302362ec40bb8e6f0e5e041c21880a0823716a43738697055647bc49b40b381362ec45d98513023602ca04dc09b17aa2de45838583077a046c730409b8a26026c5828b77077a198204dc51323be2b741de809a829f37746eb841f1a7902960a784730b263fec0528832829f10fc09180a5814a053c0ff8e3c829f0294100847f02b6103c0a781d9014b029413280a502ba080c71e415d814a11cc280847f0b2617240ba83ad09d605720bad1c303820ba4390415d840a103c0a7c331029d0296052822a800710dc22c8002829713ac19840a583d610fc21e8225033a05740ba84ed09d605fc0a580db036e02920bfd10b08b202920a5c14b02fe115c28083a3090d05fe3908f3f218505d6270919109ba0cc489491910b26313426784cb09a639bc26c82b90af50576239850108fe10fc0ce843d09d60cc40a784cf2469056e2729234829747fc8de40a5814a1402049c82507b2024a091c0ab1169024e40f8825105220ac13b85911e29023e0498a8f0246023c2738a8b14c623a421d843f0882003c544818906c220ec54a84491a4613840bc4093811e25ec53188e9087610fc0668441001e2a2454a8f610311023e474814b1516023c547848d1522298c0ad8a89086e003c1b0809282b7023c21d8a6315220ef40a58a8b151e1234091800f200613940bc408f952225ec531878d087e2a241de8217087601dc11c8a9513ee023c7e6858b0aee14242878e62829725ec0a58d0111d1052e474843f14c62a4454483bd151e137c0bc84932006034a091c123152504e636086ad091a0cbc814412382722a2c09191b7031104e6300897a824711044744109886e003a067c15b029604e4028801f0392033c4f685a303b21b9c341810913560c948458f03001e10ec416410995aa048c43740cf803e07242d486e70c96033c084857f02ba048c0ec898c82bb076441a4109942e2b646558872819f07240ec85a90dca194c37685db0dce1a0c335864b021215fc81882f702ba25942bf827719520a5c67480cf087e00d20aec3bb064a422c350817506d20572084c5a90dce1a0c00f89af021220fa0bac3252165057e08685650511056e21e814b00a2076409c8441116a231c06c874b11960efc90481598872003a0a5c03100a1051e2cf88c51f5e311209cc4e900a1049e1df8e5f0892112c007843b1175014602880ed87da092a028c051151601444fe80ed10aa168415b8419132503b602889fd087e03b206fc52b0b89014606f812700a2036407986e70d0620dc4d290591369049e02880df01b2168421c800f13c208f441b8e210dca1a344b389b481e739f484b40df81e6037c06c80511296014473e86ef0d4e24dc4818f3b0896248206fc0f301b2014406f8a4d17662c1c2c283b90b4e39843738683160e22940848b47023710e414f40df81e601442bf811b0876003c2d386e51c4a1a3406f8a3d112e259c5b4411b81e6014406c8e7d0dde1a9c08d8baf1606474479d411b81e60144261811b15ea1e9c067411b813639f437685db05ee402c287811b1d9a034a08dcbad21a22eaa07bc72510d2126444b40f3887e014406c843d086e003c4a5857f1222423c48140df84d60fbc069c43b001f03cc007812701ee29941dc815e801f049c54c8127001e037c08d80f7150e04e4069924d02bd049e07b800f01560bac21f80f681e713ac0074089842e1244044852d0451023e10b82c11d6e339c1279106804f02248c1400f804e03cc07b811b0882003a013c08f024e2a640a5808f004e13a44e1408f81e6023c07b843f0495023e13c80f30b521b9471286e70d82023c7d781271536138c013408f828e023c09cc44101ed023e0a580f30b521b9c0ac808f02722bb2047c027011e03da0acc02701ee45741708b9682971804079402781e6051c30080f3024e009c2d486e70d5a2a6454e8b6114c9051e093897c804f009c0938a9e804f049c0798147029625f40ac80271c4e312c28790d11535009e09387910b6203cc164802682b303dc093897d0f2208e20a5c0f70236049c03b897c828f03dc0e4844101e6007c08d857f028e049c54c81891f920cac5324147824e03cc300897c8273314c5954127824e03dc0798139087e1fb48a7824a827303cc0a581390176014209cc0f301b2046c0a38e7d0dca389409c814b04c6049c07b8b95195a2e5c6d38e2705923b1c14f41478296049c07980d9023603dc07f86490a8a28cc0e48e7d0dce192c654814701ed052e09380f301fe270a09cc0f3180601440938139172e28cc3f480d90236052c2718b98829739f43728e250dda176c2bf8f951fb608744cb82cd0596094a0a3c44111220434593413981ee14e40798c0300a2270c093c0f301ee18043b3843f1382049c06c811b019f15fc73e86e51c4a146c37786a7077e3d7432a8fc108e2147422780cf03d9049e079860109d22722079c139024e2e6c0798aa115e22e941dd83270392272c07b8147023613dc2a28ba2828f)))) (q (q (ReplayFast.packedGroup 6 0x10fc21e843709d2006c0d08065044e08940ce809d04f20a0407c81ff026a070204ec2c71e1603f40ff81c080cb099c023843f048e13a4083820b042e0ae401389dd17de26a2023c267086e13a4083843d087e153c10582170342009c81486ab0d6e0354794401b84ce032c009901d22b6006c0658185002606bc74180d702ba089c5de81c90416009c2748561013a041a00dc0cb030a0cec009c06504d6004c06590de802713a400981a100ca09ac05b801b034e0bfc0e7826b0ac2143c2748107041626a410b8026803709ac05b85610a1e13a400983310342019421f81071ffa485c10589a9004e011c297827f031e081c00d819b022e19045fc40b780ca3ff41e183c51aa10196009826b09d2006c20d80b703420cc4032816702d205840358d4880cb09ac6de811319fa322c0fe81f1188236940328568816f004c20d84e90336045c8d68107065200d2009c72b087a006c08981cf038e33f403584e30026484413585610a1e082c05b84e9020e009c4d4831f01b60b6477440db887202dc13585610616003c2208533075a05040e1844900cd004e05b801b0226071c67e806b05e2110406d862f1f8e02340098135083230620e3c01b03fe044a05bc44121be071c05b81ca839f07fc85f41cba1be072c729835a838f437c220826b014e02e40c082c522d2085c2b084e3242e002c77441c3888203da08dc4df0379007e00f811a820f007c08340a1803e0282080c01f020101c600f80708383007c0e74075803e01d200dc01f003506fe00f81e281ab007c06a41bd803e06f20dbc01f0c6106ce00f84548357007c46441a5803e49520d1c01f0849068600f914c833f007c12a419b803e44920cbc01f2349065600f8e88830f007c6be417f803e23da0bbc01f103505d600f8b8682bf007c5b74155803e2ab20a9c01f1505051e00f8ac68273007c50a4129803e266a093c01f15c9045600f8a708217007c5884105803e2bf207fc01f121503de00f893e81e7007c4ad40f1803e280a076c01f1359036600f89d6819f007c4c440c9803e27c204fc01f1781026e00f8ac88133007c5f14097803e2c4a04ac01f1715022600f8bc480e7007c52f406d803e2d6a034c01f14b5019e00f895e80a3007c493403b803e238201ac01f1231009e00f803b001e009c5f08035087e2efc5f28b0d1d0e11045a9403b803e10ec4ab4035803e255a013c01f004e255a018c59b05ca346c7978e8b04f20b0c274810500da09cc0aa4027887e007c02f81451585007e00f8073004e0264477401f888200c43008027006a215401a8027003e00ec477401f806a007c0138ab6807700d4013857f0876003c6528a7a806b009c03380890b5200d407b88a0806b00d42d486e51c4a022437386c100d2009c018801f229e014489b8279180602545a0803b1f5e2cfa01ac08900d2009c00f80f30dce00d44508095168500d6013801f00ce03cc37786a70dce02240348035012a04a201ac027003e019c07986ef0d4e2d1c01a8acf0c0e112c58c40958d0604347f880d281131cac0674069804e019c08b90350b4202540674067887e019c013891080cf019c2bf8027206a027c1444067804e007c4a5405185c208e2018c0310516033a018c09b006216a43728e250dce1b04044801f0c3e09e402f8c03028d00c6028803100a212d404d80c901b215fc028808903920a24087810b0b521b9c0af84970dca168425b8fd903fe07cc00280670822376a033c05707ce0c84078821f00ce179404b823100d2308a06cc01f0c92262a064c64912f1026e0288089003e25d44b584e9024e25c2044c43f0136022473e86e70d0610dc45b908b001d026e00f845281130624039c649019d014602880270c92260201dc027087e003c5e98bcf0b521b9c34b8c3d0136050c5a390a1160d009e013803b0882045201dc03b0392097201dc02702ea00ec0398197022a16a40e486e70d5a3fdc21e80ff14e6298c5368a670a861242039c441004d00ee01380d9094a1104064402781da01cc013803b02ea16a43728e250dce1a5c35682790922085c7c582c90286389c2b1850f0a160d7c6a3800f0876487408a403b827200ea039c0890b52009c09c8c390dd209e45368a6f007615fc0394139817605d201dc01f02fe009e013808915aa007c56c815315a215fc2d486e902ea09e40398ad309223c0486840278112007c2d4818704f2009c5ac803b001e30fc58f403ba26e2a02013c187004e003c89b8188804f061c0138279003e16a437386c10d2e1ab40bb81390f962d54246902906c23fbc01d83230416083416383db1f8504e613c85a90dda176c3738139187e2c720bbc18702ee009e13c8175229e16a437386970d5a3e2c013843b028602cc0e4800f06be18a4255418781fe239a044c5a90dce1ab40ca81c901fe066c14d85a90dce1ab47fb86e51c4a05d425288e5030e45740448a6c833703fc0c4419581fe16a43738683032a003c8628188832b10ec08a4187803e06240bfcc3914e505de2d486e722720ca43568ff7231244e20bac0ff106622d44bd80d312fe092c0ba8f23215905d64c58e7d094a25ec61f827900a105760c286c90d89046e52d8a571fbe2852083c9df020e057408d909516ee05d45d88ab517aa1b447f9869d0d2e1c0c3518ec51b860b24287834082bb2ddc55a86491496) (q (ReplayFast.packedGroup 6 0x1c0138be90142050c2cd827900620b9401a81070016123400f8d20804f10fc003802705b2002c0018035005a034c083811506c2051c0aa818907ae0cac35d86770cea1a141488287033100b6003802705b200d4083800b02b200e40aa8447011d009e00381450016001c01a802d004e00f405082c30ae6171a01ec003007a17342cc8059037900f60838445007312340788115011e09dc1b0859109ad009e01a810700161234013820b09f61b0c078808f0cd20f542208188805b00d4083800b0a1e034c24680f100e20452013c035020e002c2468007058a0b040a180a10ae6172400fc5c7088a143c061400b800e01dc0134007887e034c00f800b005a085c1b78f8b058a01f42bb800703ca051a016c01f007200d40838027005a004c0038441016a0b141059055091a3ca407880e5031100b601a8107004e002c00f8039013e042c1b0802d00d209e4163820b1e521b1c34e80d4805b042c1b08035020e123401e856b04ea4064161869d05921c0c73c400b8072007c0168027001604147ac815e8017009c01a8107091a3f7c0938fdf0aa20f642c4800b0dfa1b0436d8429020500b601c8551003e085c7c5807b058a04042bb81e502aa056c047401f8072050c029801f013e04140168027042e040426d815e805b061c213401f80a6050c01c8035020e011c0168027091a009c00f8277007a3f7c28984db024d00f60858361013a05d2016c047007211240a48143042e00f404885d706be143c7bf869d0e0616d4016858b037a03c45fd8064807b011c0a4803d130a064201ec079007a0792023c06d008e192434b86a30072014c2248607028d011e036814300f200e47bf804706be02cc013406d807211240298143024e002c7658e7480a7050c00981150026001c01c8035020e05540298027091a011c34c869b0d7e3fbc10582c1088209e40a980d101e1014e22480070a5202442eb8491037a0d7c287802d193e3dfa023c3611efe33bc0af403981a6011c04b8035020e00e4013848d06c2026c61e807304ee032c04a81bf09ad00e60238039042e0b14037809a808f00e40bb8149008e085c24e806523b6021c12c8226808f02840a18035020e009c220809700da06cc060403981a6014c01380d7006a041c04b81bd091602240bb8099015200e436786ad095211040d94039842e011c2aa8eb10a1e094401c91b880a7025c01a836100a6035e009809a80a713c408381bd091602640548197183d00d626f80d3006a13a40298d01004e06f40cb81150926026c111808e8187276408a405381a6046c68084e9006a12e40cb8027092610fc05d8d050e6a082c03f81a309f61b1c029867b20d502a604c83bd0111014e085810502721bac04b4035815211040698053006a3fea054c0d3006a348468084e9004e02a406940b586c20452054c11509be06f4249814701e21444038d149011d018606b8dea806b110408d84e900c211146808027006a051c8ee83d702a501862208053018600c202cc511028d00d60a28114803710fc02c81ab00b210fc07f8059087e03e40308071017600ec07e8059087e03e405a80670026009c03a80a9020e137c21e8109037a006c01a40a980b2004c07c843f016a01d401380bb00761234084914900a101c621f80b5002603cc32686bf0152009c03a8071020e274c1b081088153193c344864d0d6210fc030843d00b602a401a81c901f6041a07ed165195103e602c843f04c606aa045ce9302c90166275843f0156064c27282b500c2045c07c8cc901fa05b423c8485222e334408e8ca719960e5c0b9805906aa2fd4045820503ee315c66085ff000903f61a98359199605c45fa40f983260cc2030c43d087e03e40308ce881f310fc21e819b056a03e41648f6919d103e621f843d033613948b3917b014a20c437185870b6e1bf437f86ad0d521b3427590350916424c1a981b881bf019c38185b70a1e434403a40db9a2604dc6b040d79be2107c6a040d5813e38740ba40cd85da339c1e740cb830e0224223809481830f5c171400f886a003a05ec151001d02de1b6800e81430534007409d8b12145a037cf3100dd01c6275807080cb3cc4060406189da004a01ec07903a100c67f281cc8037124c2c3818b06c20f5c36190bd18423a62006c26300b6072410b8d05020e15440de832d00c1002e08580970896370c91381b70a1e4344013400389da000c06784ed0006002c220815300a6045421d8007019a003c01383d70141000e0058003002608ba005c00d116a0034001824d05b2128c08f800b20da15742e385cb085615cc0c6824504bd0036006800305410036274803109da004c1304003814a000c09480a5002610fc0bf4003800610f402980a509d2041c21b800f004e12341b0819f001a171422284231a161a62006c0a5086e003c013836109d2041c287853113a606f436186752389000e2958437087a014c06f8f9104e2000a003c007002611040bf4007801a354c006801b002600f417482e7000e13a40bf915d017900f6006801b059201942748013013640140de8107091607240098587022a00f419584af02fe1aac21d8e25032a16e2032c013059205fc27181bd004e10ec04d81a51d31011e140828c801b004c0bf80d3042e13a400d8013004e1074006817f08820684198841b19c2045200dc267008e) (ReplayFast.packedGroup 6 0x2641e580db07423742065c02703ee00e400b80e1003e445c00a83cb074637da04cc4510211009e04780990072009c012801f0192445404380950222023204cc039002e007c00a807f222e37140474097878e005a021c07f077e02e201cc01f007227a41d88015019237941678043040207dc3228dc1036100e605e83b1004e007c0648ddb1ac60d4c6f2834f1e4e0eb406d8df5090e2aa42348066804f009c01c80c080eb375400c8c2c8073009c21f80d4804f007c00a80c9069e45a4009807501ca03ac7788027030a060c05e80f303de373c6fa8df70071009e04b80250192032c62680cd017a463c752903b004e034a03ac0750ae6037421f809881bb06140c082c28133007c1a7801322d2009404c80dd246d00ae061802a81eb374c00240f3a136313410081f7038a313410381f7002a017432240cd8fb23852052c03f01430ca419280a08037006c0664007814a001a078c1dd000d03be00d824081db006c18c40eb80364072074c01b1309039600d829281bf101400340db8036339a06cd235000d035e00d844c81ab006c8fc40d19cce001a067d153000d032e00d90fe819338f400340c380360bb2060c01b1d0502fe00d8980817b40bc00340bb8b2e001a05cc01b154d02de00d88f0816b006c55c40b3803623e2047c01b011d02ae00d8a668153006c53540a7803629ba050c01b14d1027e00d8ab2813b006c552409b803606ba04cc01b0351025e00d81ac812b006c42a40938036216a048c01b10a5023600d885e8113006c56040878036215a042c01b156101fe00d8aba80f7006c4ff40778036280203ac5af000d01ce00d898280e3006c4c3406f803627ea036c01b155501a600d8a0480c3006c55b405580362afa020c40f000d00fe00d8188805b006c602402b80363d5a00bcdef000e00ac0a580070056005c6ec84eb011500ae00d801f0056378c00b877b0036005c428402b800e103c00b8f27246a432c6f840178036001c00b8d611bde00ac2078441035900ae00b8d610902104a00bc017186204f49058def199a046407a8c2b1db2392c3198f2100c202e40ac8cb10691005e00380170056036c6668def005a103c21f8116805b001c00b802b01b6333401f8f351b6a01ac64286d5017e344c6f7841307f2376401b84e503ee08040b880051af2378c0da81e90462402418183430242079a015c007005a37bc0158ccd0c663504075801700d6104c87e8c8502d6029414584ed006620c48bd84e503ee08040b89167000a35e46f1833f037646c2016c0071bde103c8a890fd09d608da015cf21014e1b5200bc017051644ec03581f7040a35e4642800509f236d200bc00701ba0104752913b0daa01ac0d880191a2635e466680170056376402a80e91bde11ec6f8817d00d200b46f1406986060e5c0fb8205000a36d463381b5046209b2020c0dd008200ac0d84041808207dc00240418036440468990ff030a373474180dd203a1e046a080ef1dfe376403480411af101a614781bb06020c0c1a48de280cf006c55740658566001a00dc01b000d01464f491171fa1013e1949232809b161c2c48178804b13ac003400b80161cfc61a401b804a02ac00d841280972fd41ab8cca80930d747c68664808b1144224891e804b001c05583f5000e02ac01282050b5a11040c98242804b001c0c984ed078e001c02284e5015616b4220819318560d3c1a680b91ca60094097811d0de1011600380ab0b5a1394220917d09da0d340c98fb8807b377c6f983531bd100a6014814e807727a488b8dc906b23732013c0271d22227a013c451004d00e60bc8a3f0896294a014c3f706aa0142013c4491101004e00384eb0025007e27280068027004c2208123000d004e0098007004e15c42d783df087a00541e3803a802b13b40034013800e10f41f9914b220a005400f8029061a004c01e8201007100f60038013220a452c1f9801f002a00a4186843d04ae00e6276924880270fcc00f8441000e05641fd843d063e02ac15981ad09d6081c27280131832024a013c43d08820ff401c80268077001c10384e52225009e00384e5004e0674151403982ae001a013cc4d22fa0d3200fc007087a005c01383fd007e007c016c4e50699009e21e8049004e32841e34027800e013c024822b0086009c10185ae804f001c2ca85ab13d2130200fc04d0096011462684170455004e0038335220a04c42cb802d053216ba006c34508a204ea005ccd11e4241f2003c01f004e02ec005803b0072019c2c5801300d2001c10b80f70aa2098c0068227093a01fc01e861d05920d7c06f867b1ece03fa009c00b003e004c03240698036007a009c0130355019600580f2803f007c0bf4039804e051401c405f86ae4914665405980c2014e1fb835700a3379c69f841f1bc1011e0bc84512425001e0038039002601d403380f700a20efc330403d842e175c04883a9058a01ec01e8047017a023400b91e4808f085c2eb80910752019412d403d842e0b0414082c50122029c042910f016e40da01cc00702fd00d66e483551b9500c6614803106b20d5c05c8dc90696372a018cd5b1852456409e8f07198d00b67478642804f06ac005c43f000e036400583b90251002e0038129000e002c06480d3088203b406c8449064a39da00fc007019d002e003843f00be033c09f9110800f))) (q (q (ReplayFast.packedGroup 5 0x202c040400980b2003a000c3a5000100161df83b9014d0006012808f005e00cc00a8001003e013400480050086493404240058896086c1a28005013d002605c8c63013900161948e6a800300fc00a80010066007c0178005011e021c0498091068a123a002c0950003009c01985b1003e00bc00280c100560d3c004800123323aac6154001802e009c060834f0b6200b402f801501ca002c0358eff007200047f1400ba0ea34b42d98c36801300bc0774005806616c401781590e2600146b28451011d001601985b1005e056438980051a2e11040224005806616c4017800b000a1c240ac8713003e05c409b8cd1002a07dc0738099008e006c07a4005802e007c005817100d600cc2d8801503ee0814100800518ce00c401a803d006e35546ae8c6b1a9600640048dc11acd00f60358d0f18c2342467f80190012370468c4037802e0e340b8806b026e00dc6d88c7f199235d400486d51b8200f201bc16f004e05c41fc8019198232cc04c8dc10186374c14a4035804e34446ea8d5f07f204dc665403180ae0d4c6888d5f190236cc6bb816f06fe00dc1188ea7076e1b82005c027006616c400f8c1523323174005801718560d64793834f1f9e30d461b80db0b6600c2005c015004e007c88b8c15233200cc2d8802f21323b6c00d827d1ea600d48d185b3001500ee20980268067023c01d808d000600bc019403b805e00ec0378069000601dc1df80968077007c0178027024a00ec20980d91a220d1422080b680770154033806104ee122c059812d01a500ce1e39243002d00be00f8051000e00bc0b8834f01b600ec614402f804e010421f804b000e0144233803300c601d40718c2d1b9600bc06180ed0e32357a03ac027008210fc08b8007010634b406180ec80c700cc0258051087e009c02080071a22343407180c301da020a019c027008210fc025805100f610fc0138041000e119c688806b00c6372c64080c3006603b403a8d5f026e05bc4118325053901ee8b38345011d012e0288027008210fc08b8007198e326c06d80c3069e03b46658ca702de012c0358201040a07dc62b80151966330400280c51e1a06d41538cd28097009c020843f022e0144663800701b60d3c665804b193501460138041087e045c06b8c9b01322fd40288027008210fc06b811719360264665804b8096005c23c807b19a102660358c57040208140fb8cb319824584002407b8806023a000c3531a2232046f3817b018e1b2c1c781f70bda000400240399b920d4c6e54035806a30a2013c0bd002a00e400b83c70072005c00a910b0266032c01381f70072005c070808f003e0054064805500f6) (ReplayFast.packedGroup 4 0x5400684b9021a013c0528e0d017e016c02e400f802a00340078013004a0184003809d077e0cc41e380a51c0d003e009803f0652424c35986891e060ca484986b30d4e023400e804f00320efc238810f02e63b5c007401d800e024200dc013007d00661df846a802700340094005800a02ac1dd806c8017006428c800b002a01da00cc28b0a3e14642d8850f002a0044044807100b6175c3f7821701d215dc8b54001840e000200bc203000100460ff8000801b04ac000400b80ca0002004c00102563132000c025002e0cc400480f10001002600b800b000e000c01380790022008403e80a301620f3c01281f9066e033c00683490011005e00c8017004e01e4010807d0162033c8a88159069200a200cc00b000e00040128080802f002c003803a8017005400c8017004a02840058001004a037c1988117002e007c66486e31bbe45cc6ea810d01c5006621f800a802f000400580df007d002e00f800a801f0ca4024400b802a0f1c00b800b094a000405d8023001e020400c807900220074010807d22a2412c029400d80024544040400b804a002c39380810001002e000800b10260202005c00b000202ec011800f00320204008801d0042028c05680af016245443eb904b1d5a026c0064019804e0564209400f8002118c040400b8002)) (q (ReplayFast.packedGroup 2 0x141e380d08013000400f80848003000400a8025013e004c0048001002a122c01f8163014d002600080150125000600880170002005400684b9001e16c4005801900260094198808b1b7a31046c08e0d1dbe01742f184f10c76083c6d7919b07460eb400440198036004c0128331001e002c2d88011002e) (ReplayFast.packedGroup 1 0x12801f0026002401f8003000a0ca400080a900aa0eec00b801109ee02d402d8072800b000400a801f00fd000e0098003007e001c00483290662))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25121 : (runProg 6 (evenMask 217) (s25121,get4 s25121 0) p25121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h44 h64 h76 h84 h90 h93 h100 h102 h107 h110 h116 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s25121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4662,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5440 u32 32),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2204,(R Z6744 u44 44),Z2204,Z2204⟩,⟨Z3388,Z7800,Z3388,Z3388⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4869 u76 76) u107 107),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5614 u32 32),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u110 Z2493 110),(R Z6994 u28 28),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3707⟩,⟨⟨(R u65 Z428 65),(R (R Z5005 u14 14) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z5738 u102 102),Z1659,Z1659⟩,⟨(R Z2745 u61 61),Z7208,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3884⟩,⟨⟨(R u71 Z733 71),(R (R Z5241 u22 22) u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5810 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z7542 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,Z5469,Z1108,Z1108⟩,⟨Z2313,(R Z6814 u44 44),Z2313,Z2313⟩,Z3449⟩,⟨⟨(R u7 Z317 7),(R Z4891 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1387,(R Z5630 u32 32),Z1387,Z1387⟩,⟨(R u121 Z2551 121),Z7048,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3758⟩,⟨⟨Z496,(R (R Z5023 u14 14) u107 107),Z496,Z496⟩,⟨(R u36 Z1714 36),(R Z5759 u107 107),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2838,Z7265,Z2838,Z2838⟩,(R Z4022 u76 76)⟩,⟨⟨Z794,(R Z5269 u22 22),Z794,Z794⟩,⟨(R u71 Z2012 71),Z5831,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z7601 u44 44),Z3071,Z3071⟩,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4802 u76 76) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),Z5490,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z6859 u44 44),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3545⟩,⟨⟨(R u7 Z335 7),(R (R Z4931 u14 14) u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5647 u32 32),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2633,(R Z7118 u28 28),Z2633,Z2633⟩,Z3803⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5041 u14 14),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u36 Z1770 36),Z5775,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2868,(R Z7357 u28 28),Z2868,Z2868⟩,(R (R Z4079 u14 14) u102 102)⟩,⟨⟨(R u65 Z847 65),(R Z5285 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2054,Z5850,Z2054,Z2054⟩,⟨Z3256,(R Z7714 u44 44),Z3256,Z3256⟩,Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4849 u76 76) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1217,(R (R Z5598 u32 32) u102 102),Z1217,Z1217⟩,⟨Z2451,(R Z6907 u28 28),Z2451,Z2451⟩,Z3645⟩,⟨⟨(R u71 Z367 71),(R Z4964 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1590 93),(R (R Z5721 u102 102) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2697 116),Z7149,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3840⟩,⟨⟨(R u110 Z687 110),(R (R Z5209 u22 22) u32 32),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1879,(R Z5792 u107 107),Z1879,Z1879⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7448 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R (R Z4211 u22 22) u102 102)⟩,⟨⟨Z917,(R Z5302 u22 22),Z917,Z917⟩,⟨(R u121 Z2119 121),Z5871,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,(R Z7748 u28 28),Z3341,Z3341⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),(R (R Z5455 u102 102) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2212 u44 44),Z6756,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3422,Z7809,Z3422,Z3422⟩⟩,⟨⟨Z290,(R (R Z4873 u76 76) u107 107),Z290,Z290⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5618 u32 32) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2507,Z7003,Z2507,Z2507⟩,Z3713⟩,⟨⟨Z440,(R (R Z5009 u14 14) u102 102),Z440,Z440⟩,⟨(R u1 Z1674 1),(R Z5745 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7238 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z3931 u102 102)⟩,⟨⟨(R u71 Z742 71),(R (R Z5245 u22 22) u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1977,(R Z5815 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3030 57),(R Z7568 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4431 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4745 u14 14) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5473 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6839 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R u71 Z321 71),(R Z4896 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R Z5634 u32 32),Z1391,Z1391⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7074,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3763⟩,⟨⟨Z515,(R Z5029 u14 14),Z515,Z515⟩,⟨(R u36 Z1726 36),Z5763,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2852,(R Z7274 u44 44),Z2852,Z2852⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5273 u22 22),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2019 71),Z5837,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7614 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4810 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),Z5496,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2404,Z6866,Z2404,Z2404⟩,Z3550⟩,⟨⟨(R u7 Z339 7),(R (R Z4935 u14 14) u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R Z5652 u32 32),Z1553,Z1553⟩,⟨(R u116 Z2640 116),(R Z7129 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3823⟩,⟨⟨(R u93 Z628 93),(R Z5045 u14 14),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5779,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2874,(R Z7373 u44 44),Z2874,Z2874⟩,(R Z4091 u14 14)⟩,⟨⟨Z864,(R Z5289 u22 22),Z864,Z864⟩,⟨(R (R Z2078 u100 100) u102 102),Z5855,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7733 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4584⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4853 u76 76) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1222,(R (R Z5602 u32 32) u102 102),Z1222,Z1222⟩,⟨Z2463,Z6934,Z2463,Z2463⟩,Z3658⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4982 u14 14) u32 32) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1595 93),(R Z5726 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7158,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3860⟩,⟨⟨(R u110 Z696 110),(R Z5214 u22 22),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1897,(R Z5796 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z7461,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4223 u22 22)⟩,⟨⟨(R Z940 u20 20),(R Z5307 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6731,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3355,(R Z7753 u28 28),Z3355,Z3355⟩,Z4625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1051 93),(R Z5460 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6769 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3430,Z7824,Z3430,Z3430⟩⟩,⟨⟨(R Z298 u102 102),(R Z4877 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1361,(R (R Z5622 u32 32) u107 107),Z1361,Z1361⟩,⟨(R u57 Z2516 57),Z7022,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3719⟩,⟨⟨(R Z462 u14 14),(R Z5015 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1694 65),(R Z5750 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,(R Z7250 u28 28),Z2826,Z2826⟩,(R Z3990 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5260 u22 22) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1987 7),Z5820,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z7589 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4440 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4750 u14 14) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R Z5479 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2334,(R Z6843 u28 28),Z2334,Z2334⟩,Z3498⟩,⟨⟨(R u71 Z326 71),(R Z4903 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,(R Z5638 u32 32),Z1427,Z1427⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7079,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5033 u14 14),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5767,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2856,Z7314,Z2856,Z2856⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z810 u76 76),(R (R Z5277 u22 22) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨Z3211,(R Z7689 u28 28),Z3211,Z3211⟩,(R Z4542 u102 102)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4829 u32 32) u76 76) u107 107),Z88,Z88⟩,⟨Z1182,Z5501,Z1182,Z1182⟩,⟨Z2413,Z6877,Z2413,Z2413⟩,Z3570⟩,⟨⟨(R u7 Z343 7),(R Z4956 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5712 u102 102),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u116 Z2647 116),(R Z7134 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3828⟩,⟨⟨(R u93 Z641 93),(R Z5049 u14 14),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1817 u107 107),Z5783,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2878,Z7416,Z2878,Z2878⟩,(R Z4103 u14 14)⟩,⟨⟨(R u84 Z891 84),(R Z5293 u22 22),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5860,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3319,(R Z7738 u28 28),Z3319,Z3319⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4857 u76 76) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1227 84),(R (R Z5606 u32 32) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6968,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3670⟩,⟨⟨(R u1 Z401 1),(R (R Z4986 u14 14) u32 32),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1638,(R Z5730 u102 102),Z1638,Z1638⟩,⟨Z2719,(R Z7167 u44 44),Z2719,Z2719⟩,Z3864⟩,⟨⟨(R u7 Z713 7),(R Z5219 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1920 u102 102),(R Z5801 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2956 121),(R Z7479 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4325 u102 102)⟩,⟨⟨(R u84 Z998 84),(R Z5312 u22 22),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2164,Z6735,Z2164,Z2164⟩,⟨Z3375,(R Z7760 u28 28),Z3375,Z3375⟩,Z4635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1064 93),(R Z5464 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6789 u44 44),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3443⟩,⟨⟨(R u7 Z309 7),(R Z4884 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1370,(R Z5626 u32 32),Z1370,Z1370⟩,⟨(R u121 Z2541 121),Z7035,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5019 u14 14),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R Z5755 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2830,(R Z7256 u28 28),Z2830,Z2830⟩,(R Z4010 u76 76)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5265 u22 22) u102 102),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u7 Z1996 7),Z5825,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),(R (R Z7593 u28 28) u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4455 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4780 u22 22) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),Z5486,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6851,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3505⟩,⟨⟨(R u71 Z331 71),(R (R Z4927 u14 14) u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1484 93),(R Z5643 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2613,(R Z7097 u28 28),Z2613,Z2613⟩,Z3786⟩,⟨⟨Z548,(R Z5037 u14 14),Z548,Z548⟩,⟨(R Z1763 u102 102),Z5771,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2863,Z7340,Z2863,Z2863⟩,(R (R Z4055 u14 14) u22 22)⟩,⟨⟨(R u1 Z825 1),(R (R Z5281 u22 22) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z2041 36),Z5845,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7698,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4557⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4834 u32 32) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1209 84),Z5505,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2437,Z6893,Z2437,Z2437⟩,Z3611⟩,⟨⟨(R u71 Z363 71),(R Z4960 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1583 93),(R Z5716 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2665,Z7145,Z2665,Z2665⟩,Z3833⟩,⟨⟨Z680,(R Z5053 u14 14),Z680,Z680⟩,⟨(R u36 Z1831 36),Z5787,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7440 u44 44),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4115 u14 14)⟩,⟨⟨(R u84 Z903 84),(R Z5297 u22 22),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2095 57),Z5866,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,(R Z7743 u28 28),Z3326,Z3326⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4865 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5610 u32 32),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2485,Z6979,Z2485,Z2485⟩,Z3675⟩,⟨⟨(R u65 Z421 65),(R (R Z4990 u14 14) u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5734 u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7192 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3880⟩,⟨⟨(R u7 Z720 7),(R (R Z5237 u22 22) u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,(R Z5806 u107 107),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z7526 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4343⟩,⟨⟨(R u84 Z1008 84),(R Z5435 u32 32),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2177,Z6740,Z2177,Z2177⟩,⟨Z3382,(R Z7767 u28 28),Z3382,Z3382⟩,Z4651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5441 u32 32),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2207,Z6745,Z2207,Z2207⟩,⟨Z3413,Z7802,Z3413,Z3413⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4870 u76 76) u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5615 u32 32),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u110 Z2495 110),(R Z6995 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3708⟩,⟨⟨(R u65 Z430 65),(R (R Z5006 u14 14) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R Z5740 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,(R Z7217 u28 28),Z2758,Z2758⟩,Z3885⟩,⟨⟨(R u71 Z736 71),(R (R Z5242 u22 22) u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5811 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7547,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4365⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4741 u14 14) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u94 94),Z5470,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6829 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R u71 Z318 71),(R Z4892 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,(R Z5631 u32 32),Z1388,Z1388⟩,⟨Z2556,(R Z7049 u44 44),Z2556,Z2556⟩,Z3759⟩,⟨⟨Z499,(R (R Z5024 u14 14) u107 107),Z499,Z499⟩,⟨Z1718,(R Z5760 u107 107),Z1718,Z1718⟩,⟨Z2848,Z7267,Z2848,Z2848⟩,(R Z4023 u76 76)⟩,⟨⟨Z798,(R Z5270 u22 22),Z798,Z798⟩,⟨(R u71 Z2013 71),Z5833,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7605,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4526 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4804 u76 76) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),Z5491,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6860,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3546⟩,⟨⟨(R u7 Z336 7),(R (R Z4932 u14 14) u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5648 u32 32),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2634 u52 52),Z7123,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3805⟩,⟨⟨Z599,(R Z5042 u14 14),Z599,Z599⟩,⟨(R u36 Z1771 36),Z5776,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2869,(R (R Z7358 u28 28) u44 44),Z2869,Z2869⟩,(R Z4083 u14 14)⟩,⟨⟨(R u65 Z849 65),(R Z5286 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2064,Z5851,Z2064,Z2064⟩,⟨Z3257,Z7715,Z3257,Z3257⟩,Z4567⟩⟩,⟨⟨⟨Z141,(R (R (R Z4850 u76 76) u102 102) u107 107),Z141,Z141⟩,⟨(R u84 Z1219 84),(R (R (R Z5599 u32 32) u102 102) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2452 u107 107),Z6910,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3651⟩,⟨⟨(R u71 Z368 71),(R Z4965 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1591 93),(R (R Z5722 u102 102) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7153,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3854⟩,⟨⟨Z689,(R (R Z5211 u22 22) u102 102),Z689,Z689⟩,⟨Z1893,(R Z5793 u107 107),Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R (R Z7449 u28 28) u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4213 u22 22)⟩,⟨⟨Z928,(R Z5304 u22 22),Z928,Z928⟩,⟨(R Z2131 u107 107),Z5872,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3351,(R Z7749 u28 28),Z3351,Z3351⟩,(R Z4618 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4676,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5456 u102 102),Z1023,Z1023⟩,⟨(R Z2213 u44 44),Z6757,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3424,(R Z7812 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z294,(R (R Z4874 u76 76) u107 107),Z294,Z294⟩,⟨Z1341,(R (R Z5619 u32 32) u107 107),Z1341,Z1341⟩,⟨(R u57 Z2509 57),(R Z7012 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3715⟩,⟨⟨(R u26 Z450 26),(R (R Z5010 u14 14) u102 102),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1675 1),(R Z5746 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7241,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u71 Z745 71),(R (R Z5246 u22 22) u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1981 7),(R Z5816 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z7578 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4433 u32 32) u107 107)⟩⟩,⟨⟨⟨Z35,(R (R Z4746 u14 14) u76 76),Z35,Z35⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5475 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u110 Z2325 110),(R Z6840 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3489⟩,⟨⟨(R u71 Z322 71),(R Z4897 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R Z5635 u32 32),Z1392,Z1392⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7075,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨Z519,(R Z5030 u14 14),Z519,Z519⟩,⟨Z1729,Z5764,Z1729,Z1729⟩,⟨Z2853,Z7275,Z2853,Z2853⟩,(R Z4038 u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z5274 u22 22),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2021 71),Z5838,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z3106 116),Z7615,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4533 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4811 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),Z5497,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2407,Z6869,Z2407,Z2407⟩,Z3564⟩,⟨⟨(R u7 Z340 7),(R (R Z4936 u14 14) u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1571,(R Z5709 u102 102),Z1571,Z1571⟩,⟨(R u116 Z2642 116),(R Z7130 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3824⟩,⟨⟨(R u93 Z631 93),(R Z5046 u14 14),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1814 u100 100),Z5780,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2875,(R Z7401 u28 28),Z2875,Z2875⟩,(R Z4093 u14 14)⟩,⟨⟨(R u26 Z873 26),(R Z5290 u22 22),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5856,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7734 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4585⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4854 u76 76) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1223,(R (R Z5603 u32 32) u102 102),Z1223,Z1223⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6936 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R u1 Z392 1),(R (R Z4983 u14 14) u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1598,(R Z5727 u102 102),Z1598,Z1598⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7163 u44 44),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3861⟩,⟨⟨(R Z699 u94 94),(R Z5215 u22 22),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1909,(R Z5797 u107 107),Z1909,Z1909⟩,⟨(R u57 Z2947 57),(R Z7464 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4227 u22 22)⟩,⟨⟨(R u84 Z945 84),(R Z5308 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6732,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3357,(R Z7754 u28 28),Z3357,Z3357⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1054 93),(R Z5461 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6774,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3434,(R Z7827 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z302 7),(R Z4881 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1363 u28 28),(R (R Z5623 u32 32) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2518 57),Z7024,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5016 u14 14),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5752 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2827,(R Z7252 u28 28),Z2827,Z2827⟩,(R (R Z3998 u32 32) u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R Z5261 u22 22) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1990 7),Z5821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),(R Z7590 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4443 u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z5482,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2336,(R (R Z6844 u28 28) u44 44),Z2336,Z2336⟩,Z3500⟩,⟨⟨(R u71 Z327 71),(R (R Z4922 u14 14) u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1429 84),(R Z5640 u32 32),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2589 116),(R Z7085 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3782⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5034 u14 14),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5768,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2859,(R Z7322 u28 28),Z2859,Z2859⟩,(R Z4044 u76 76)⟩,⟨⟨Z811,(R (R Z5278 u22 22) u107 107),Z811,Z811⟩,⟨(R u36 Z2031 36),Z5842,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3231,(R Z7690 u28 28),Z3231,Z3231⟩,(R Z4543 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4831 u32 32) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),Z5502,(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2417,(R Z6878 u44 44),Z2417,Z2417⟩,Z3572⟩,⟨⟨(R u7 Z344 7),(R (R Z4957 u14 14) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1580 93),(R Z5713 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2649 116),(R Z7136 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3829⟩,⟨⟨(R u93 Z644 93),(R Z5050 u14 14),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u36 Z1819 36),Z5784,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2888,(R Z7419 u44 44),Z2888,Z2888⟩,(R Z4105 u14 14)⟩,⟨⟨(R u84 Z894 84),(R Z5294 u22 22),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨Z3321,(R Z7740 u28 28),Z3321,Z3321⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4858 u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1228,(R (R Z5607 u32 32) u102 102),Z1228,Z1228⟩,⟨(R u110 Z2481 110),Z6973,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3671⟩,⟨⟨(R u1 Z402 1),(R (R Z4987 u14 14) u32 32),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1640,(R Z5731 u102 102),Z1640,Z1640⟩,⟨Z2731,Z7179,Z2731,Z2731⟩,Z3866⟩,⟨⟨(R u7 Z714 7),(R Z5220 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1921 u102 102),(R Z5802 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2957 121),(R Z7491 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4337⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5432 u32 32) u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u110 Z2167 110),Z6737,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3376,(R Z7762 u28 28),Z3376,Z3376⟩,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1067 93),Z5465,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6801,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3445⟩,⟨⟨(R u7 Z310 7),(R Z4886 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1373,(R Z5627 u32 32),Z1373,Z1373⟩,⟨(R u121 Z2542 121),(R Z7043 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩,⟨⟨(R Z491 u90 90),(R Z5020 u14 14),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1703 65),(R Z5756 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2833,Z7258,Z2833,Z2833⟩,(R Z4011 u76 76)⟩,⟨⟨(R Z780 u14 14),(R (R Z5266 u22 22) u102 102),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1997 7),Z5826,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),(R Z7594 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4459 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4781 u22 22) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),Z5487,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6852 u44 44),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3517⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1485 93),(R Z5644 u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2626,Z7102,Z2626,Z2626⟩,Z3787⟩,⟨⟨Z551,(R Z5038 u14 14),Z551,Z551⟩,⟨(R (R Z1764 u100 100) u102 102),Z5772,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2864,Z7347,Z2864,Z2864⟩,(R Z4063 u14 14)⟩,⟨⟨(R u1 Z827 1),(R (R Z5282 u22 22) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z2042 36),Z5846,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7701 u44 44),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4559⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4835 u32 32) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1210,Z5506,Z1210,Z1210⟩,⟨(R Z2448 u107 107),Z6895,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3613⟩,⟨⟨(R u71 Z364 71),(R Z4961 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1586,(R (R Z5718 u102 102) u107 107),Z1586,Z1586⟩,⟨(R u116 Z2693 116),Z7146,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3835⟩,⟨⟨(R u110 Z682 110),(R Z5054 u14 14),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5788,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u116 Z2910 116),(R Z7444 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4117 u14 14)⟩,⟨⟨(R u84 Z906 84),(R Z5298 u22 22),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2102 57),Z5867,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3335,(R (R Z7744 u28 28) u44 44),Z3335,Z3335⟩,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5611 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2487,Z6981,Z2487,Z2487⟩,Z3677⟩,⟨⟨(R u65 Z422 65),(R (R Z5002 u14 14) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5735 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7195,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,(R Z5807 u107 107),Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7527 u28 28) u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4350⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5436 u32 32),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u110 Z2180 110),Z6741,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3384,(R Z7778 u44 44),Z3384,Z3384⟩,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4666,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5442 u32 32),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2209,Z6747,Z2209,Z2209⟩,⟨Z3415,(R Z7804 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z285,(R (R Z4871 u76 76) u107 107),Z285,Z285⟩,⟨(R u26 Z1296 26),(R Z5616 u32 32),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2498,(R Z6996 u28 28),Z2498,Z2498⟩,Z3710⟩,⟨⟨(R u65 Z431 65),(R (R Z5007 u14 14) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R Z5741 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,Z7220,Z2761,Z2761⟩,(R Z3895 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R Z5243 u22 22) u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5812 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z7548 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4367⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5471,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6834,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R u71 Z319 71),(R Z4893 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1389,(R Z5632 u32 32),Z1389,Z1389⟩,⟨Z2560,Z7050,Z2560,Z2560⟩,Z3760⟩,⟨⟨Z503,(R (R Z5026 u14 14) u107 107),Z503,Z503⟩,⟨(R u36 Z1723 36),Z5761,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2850,(R Z7268 u44 44),Z2850,Z2850⟩,(R Z4025 u76 76)⟩,⟨⟨Z800,(R Z5271 u22 22),Z800,Z800⟩,⟨(R u71 Z2016 71),Z5835,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7608 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4527 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4806 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),Z5492,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,Z6864,Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u7 Z337 7),(R (R Z4933 u14 14) u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5649 u32 32),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2635 u52 52),(R Z7124 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3806⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5043 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u36 Z1773 36),Z5777,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2872,(R Z7366 u44 44),Z2872,Z2872⟩,(R (R Z4087 u14 14) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5287 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2076,Z5852,Z2076,Z2076⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7723 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4571⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4851 u76 76) u102 102),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z1220 84),(R (R Z5600 u32 32) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2453 u107 107),Z6920,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3653⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4980 u14 14) u32 32) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1592 93),(R (R Z5723 u102 102) u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7154 u44 44),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3858⟩,⟨⟨(R u110 Z691 110),(R Z5212 u22 22),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1894,(R Z5794 u107 107),Z1894,Z1894⟩,⟨(R u57 Z2940 57),(R Z7450 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4215 u22 22)⟩,⟨⟨Z935,(R Z5305 u22 22),Z935,Z935⟩,⟨Z2136,Z6726,Z2136,Z2136⟩,⟨Z3352,(R (R Z7750 u28 28) u44 44),Z3352,Z3352⟩,(R Z4619 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5457 u102 102),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2215,Z6759,Z2215,Z2215⟩,⟨Z3425,(R Z7814 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4875 u76 76) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1355,(R (R Z5620 u32 32) u107 107),Z1355,Z1355⟩,⟨(R u57 Z2512 57),(R Z7018 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩,⟨⟨(R u26 Z456 26),(R (R Z5011 u14 14) u102 102),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1689 65),(R Z5748 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7248 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z3973 u14 14) u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z5258 u22 22) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1984 7),Z5817,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z7581,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4436 u32 32) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4748 u14 14) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R Z5476 u107 107),Z1129,Z1129⟩,⟨(R u110 Z2330 110),(R Z6841 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3491⟩,⟨⟨(R u71 Z324 71),(R Z4899 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,(R Z5636 u32 32),Z1393,Z1393⟩,⟨(R (R Z2584 u52 52) u58 58),Z7077,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3776⟩,⟨⟨(R Z540 u76 76),(R Z5031 u14 14),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1746,Z5765,Z1746,Z1746⟩,⟨Z2854,(R Z7283 u44 44),Z2854,Z2854⟩,(R Z4041 u76 76)⟩,⟨⟨(R Z807 u76 76),(R Z5275 u22 22),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2022 71),Z5839,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3117 116),(R Z7623 u44 44),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4812 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),Z5498,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2409,(R Z6874 u44 44),Z2409,Z2409⟩,Z3568⟩,⟨⟨(R u7 Z341 7),(R (R Z4953 u14 14) u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1572,(R Z5710 u102 102),Z1572,Z1572⟩,⟨(R u116 Z2644 116),(R Z7132 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3826⟩,⟨⟨(R u93 Z635 93),(R Z5047 u14 14),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5781,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2876,Z7404,Z2876,Z2876⟩,(R Z4095 u14 14)⟩,⟨⟨(R u26 Z884 26),(R Z5291 u22 22),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z2080 u102 102),Z5858,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z3263 u125 125),(R Z7736 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4587⟩⟩,⟨⟨⟨Z194,(R (R Z4855 u76 76) u102 102),Z194,Z194⟩,⟨(R u84 Z1225 84),(R (R Z5604 u32 32) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6940,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R u1 Z395 1),(R (R Z4984 u14 14) u32 32),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1604,(R Z5728 u102 102),Z1604,Z1604⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7164,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3862⟩,⟨⟨(R u7 Z707 7),(R Z5216 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1914,(R Z5799 u107 107),Z1914,Z1914⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7470 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4317 u32 32)⟩,⟨⟨(R u84 Z952 84),(R Z5309 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6733,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,(R (R Z7755 u28 28) u44 44),Z3372,Z3372⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4702,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1056,(R Z5462 u102 102),Z1056,Z1056⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6783 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3439,(R Z7843 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z303 7),(R Z4882 u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1364 u28 28),(R (R Z5624 u32 32) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2525 57),Z7026,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3733⟩,⟨⟨(R Z488 u76 76),(R Z5017 u14 14),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5753 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2828,(R (R Z7253 u28 28) u44 44),Z2828,Z2828⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨Z758,(R (R Z5263 u22 22) u102 102),Z758,Z758⟩,⟨(R u7 Z1992 7),Z5823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z7591 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4445 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4773 u22 22) u76 76) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z5484,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2347 u125 125),(R Z6845 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1438 84),(R Z5641 u32 32),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2602 116),Z7090,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3783⟩,⟨⟨(R Z545 u107 107),(R Z5035 u14 14),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5769,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2860,Z7337,Z2860,Z2860⟩,(R Z4046 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5279 u22 22) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z2035 36),Z5843,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7692 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4551 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4832 u32 32) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5503,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2430,(R Z6880 u44 44),Z2430,Z2430⟩,Z3579⟩,⟨⟨(R u71 Z361 71),(R Z4958 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1581 93),(R Z5714 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2652,Z7140,Z2652,Z2652⟩,Z3830⟩,⟨⟨Z647,(R Z5051 u14 14),Z647,Z647⟩,⟨(R u36 Z1822 36),Z5785,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7434 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4109 u14 14)⟩,⟨⟨Z897,(R Z5295 u22 22),Z897,Z897⟩,⟨(R u57 Z2086 57),Z5862,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R Z7741 u28 28),Z3323,Z3323⟩,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R (R Z5608 u32 32) u107 107),Z1235,Z1235⟩,⟨(R u110 Z2482 110),Z6976,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3672⟩,⟨⟨(R u65 Z415 65),(R (R Z4988 u14 14) u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1649,(R Z5732 u102 102),Z1649,Z1649⟩,⟨Z2735,Z7181,Z2735,Z2735⟩,Z3868⟩,⟨⟨(R u7 Z716 7),(R Z5221 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1922 u102 102),(R Z5804 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2961 121),(R Z7523 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4339⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5433 u32 32),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u110 Z2173 110),(R Z6738 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3378,(R (R Z7763 u28 28) u44 44),Z3378,Z3378⟩,Z4647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,Z5466,Z1072,Z1072⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,Z3446⟩,⟨⟨(R u7 Z312 7),(R Z4887 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1374,(R Z5628 u32 32),Z1374,Z1374⟩,⟨(R u121 Z2544 121),Z7045,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3739⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5021 u14 14) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R Z5757 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2834,(R Z7261 u44 44),Z2834,Z2834⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R Z783 u32 32),(R (R Z5267 u22 22) u102 102),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u71 Z2007 71),Z5827,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),(R Z7596 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4463 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4782 u22 22) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z5488,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6856,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3519⟩,⟨⟨(R u71 Z333 71),(R (R Z4929 u14 14) u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1487 93),(R Z5645 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2629,(R Z7103 u44 44),Z2629,Z2629⟩,Z3789⟩,⟨⟨Z557,(R Z5039 u14 14),Z557,Z557⟩,⟨(R u36 Z1767 36),Z5773,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2865,(R Z7354 u28 28),Z2865,Z2865⟩,(R (R Z4071 u14 14) u32 32)⟩,⟨⟨(R u65 Z843 65),(R (R Z5283 u22 22) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2044,Z5847,Z2044,Z2044⟩,⟨Z3254,(R Z7708 u44 44),Z3254,Z3254⟩,Z4561⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4836 u32 32) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1212,Z5507,Z1212,Z1212⟩,⟨(R Z2449 u107 107),Z6896,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3620⟩,⟨⟨(R u71 Z365 71),(R Z4962 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1588,(R (R Z5719 u102 102) u107 107),Z1588,Z1588⟩,⟨(R u116 Z2694 116),Z7147,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3837⟩,⟨⟨Z683,(R Z5055 u14 14),Z683,Z683⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5790 u107 107),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u116 Z2911 116),(R Z7445 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4119 u14 14)⟩,⟨⟨Z909,(R Z5299 u22 22),Z909,Z909⟩,⟨(R u121 Z2115 121),Z5868,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,(R Z7745 u28 28),Z3337,Z3337⟩,(R Z4607 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4867 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5612 u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2489,(R Z6982 u28 28),Z2489,Z2489⟩,Z3691⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5003 u14 14) u102 102) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5736 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7198 u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3882⟩,⟨⟨(R u7 Z723 7),(R (R Z5239 u22 22) u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,(R Z5808 u107 107),Z1931,Z1931⟩,⟨Z3018,Z7532,Z3018,Z3018⟩,Z4353⟩,⟨⟨(R u84 Z1010 84),(R Z5437 u32 32),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2186 u122 122),Z6742,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3385,(R Z7783 u44 44),Z3385,Z3385⟩,Z4655⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4667,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5454 u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z2210 u44 44),(R Z6754 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3418,(R Z7808 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z287,(R (R Z4872 u76 76) u107 107),Z287,Z287⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5617 u32 32) u107 107),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2505 u128 128),(R (R Z6997 u28 28) u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3712⟩,⟨⟨Z436,(R (R Z5008 u14 14) u102 102),Z436,Z436⟩,⟨(R u1 Z1672 1),(R Z5742 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7223 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3899 u14 14)⟩,⟨⟨(R u71 Z740 71),(R (R Z5244 u22 22) u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5814 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R Z7557 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4427 u32 32) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4743 u14 14) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5472,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6835 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R u71 Z320 71),(R Z4895 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,(R Z5633 u32 32),Z1390,Z1390⟩,⟨Z2570,(R Z7072 u28 28),Z2570,Z2570⟩,Z3762⟩,⟨⟨Z514,(R (R Z5027 u14 14) u107 107),Z514,Z514⟩,⟨(R u36 Z1724 36),Z5762,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2851,Z7273,Z2851,Z2851⟩,(R Z4028 u76 76)⟩,⟨⟨Z804,(R Z5272 u22 22),Z804,Z804⟩,⟨(R u71 Z2018 71),Z5836,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7613,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4529 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4808 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),Z5493,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2402,(R Z6865 u44 44),Z2402,Z2402⟩,Z3548⟩,⟨⟨(R u7 Z338 7),(R (R Z4934 u14 14) u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5650 u32 32),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2638 u52 52),(R Z7128 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3808⟩,⟨⟨(R Z625 u29 29),(R Z5044 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1791,Z5778,Z1791,Z1791⟩,⟨Z2873,Z7367,Z2873,Z2873⟩,(R Z4089 u14 14)⟩,⟨⟨Z859,(R Z5288 u22 22),Z859,Z859⟩,⟨(R (R Z2077 u100 100) u102 102),Z5854,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7726,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,Z4583⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4852 u76 76) u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1221 84),(R (R Z5601 u32 32) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,Z3656⟩,⟨⟨Z387,(R (R Z4981 u14 14) u32 32),Z387,Z387⟩,⟨(R u93 Z1594 93),(R Z5725 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2703 116),Z7155,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3859⟩,⟨⟨(R u110 Z693 110),(R (R Z5213 u22 22) u107 107),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1895,(R Z5795 u107 107),Z1895,Z1895⟩,⟨(R u57 Z2945 57),(R Z7452 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4221 u22 22)⟩,⟨⟨(R Z938 u20 20),(R Z5306 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2145,(R Z6727 u44 44),Z2145,Z2145⟩,⟨Z3353,(R Z7751 u28 28),Z3353,Z3353⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u29 29),(R Z5458 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2280,(R Z6760 u44 44),Z2280,Z2280⟩,⟨Z3427,(R Z7823 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R Z296 u102 102),(R Z4876 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1358,(R (R Z5621 u32 32) u107 107),Z1358,Z1358⟩,⟨(R u57 Z2515 57),Z7019,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3718⟩,⟨⟨(R u26 Z460 26),(R Z5014 u14 14),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u65 Z1692 65),(R Z5749 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z7249 u28 28),Z2825,Z2825⟩,(R (R Z3975 u14 14) u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5259 u22 22) u102 102) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1986 7),Z5818,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z7588 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4439 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4749 u14 14) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z5478 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2332,(R Z6842 u28 28),Z2332,Z2332⟩,Z3495⟩,⟨⟨(R u71 Z325 71),(R Z4901 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1425 84),(R Z5637 u32 32),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7078 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5032 u14 14),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1758,Z5766,Z1758,Z1758⟩,⟨Z2855,Z7295,Z2855,Z2855⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5276 u22 22),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2023 71),Z5840,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7663 u44 44),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4828 u32 32) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),Z5500,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2411,Z6875,Z2411,Z2411⟩,Z3569⟩,⟨⟨(R u7 Z342 7),(R (R Z4955 u14 14) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5711 u102 102),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u116 Z2645 116),(R (R Z7133 u28 28) u44 44),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3827⟩,⟨⟨(R u93 Z637 93),(R Z5048 u14 14),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5782,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2877,(R Z7413 u28 28),Z2877,Z2877⟩,(R Z4099 u14 14)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5292 u22 22),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2081 u100 100),Z5859,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3317,(R (R Z7737 u28 28) u44 44),Z3317,Z3317⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4856 u76 76) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1226 84),(R (R Z5605 u32 32) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6961 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3668⟩,⟨⟨(R u1 Z398 1),(R (R Z4985 u14 14) u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,(R Z5729 u102 102),Z1637,Z1637⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7166,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3863⟩,⟨⟨(R u7 Z710 7),(R Z5218 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1919 u102 102),(R Z5800 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2955 121),Z7471,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4318 u32 32)⟩,⟨⟨Z969,(R Z5311 u22 22),Z969,Z969⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6734,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3373,(R (R Z7759 u28 28) u44 44),Z3373,Z3373⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1058 93),(R Z5463 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6786,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3441⟩,⟨⟨(R u7 Z305 7),(R Z4883 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1365 u28 28),(R Z5625 u32 32),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2538 121),(R Z7027 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5018 u14 14),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5754 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2829,(R Z7254 u28 28),Z2829,Z2829⟩,(R (R Z4007 u76 76) u102 102)⟩,⟨⟨Z776,(R (R Z5264 u22 22) u102 102),Z776,Z776⟩,⟨(R u7 Z1995 7),Z5824,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R Z7592 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4447 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4778 u22 22) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),Z5485,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z6847 u28 28),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3503⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5642 u32 32),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7091 u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3784⟩,⟨⟨Z547,(R Z5036 u14 14),Z547,Z547⟩,⟨(R Z1762 u100 100),Z5770,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2862,Z7338,Z2862,Z2862⟩,(R (R Z4053 u14 14) u22 22)⟩,⟨⟨(R u1 Z817 1),(R (R Z5280 u22 22) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z2036 36),Z5844,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7693 u28 28) u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4833 u32 32) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5504,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2435,(R Z6891 u28 28),Z2435,Z2435⟩,Z3610⟩,⟨⟨(R u71 Z362 71),(R Z4959 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1582 93),(R Z5715 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2657,(R Z7141 u44 44),Z2657,Z2657⟩,Z3831⟩,⟨⟨Z679,(R Z5052 u14 14),Z679,Z679⟩,⟨(R u36 Z1825 36),Z5786,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7437,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4111 u14 14)⟩,⟨⟨(R u84 Z902 84),(R Z5296 u22 22),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2089 57),Z5864,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,(R Z7742 u28 28),Z3325,Z3325⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5609 u32 32),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u110 Z2484 110),Z6977,(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3674⟩,⟨⟨(R u65 Z418 65),(R (R Z4989 u14 14) u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1653 u94 94),(R Z5733 u102 102),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2738,Z7185,Z2738,Z2738⟩,Z3875⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5236 u22 22) u32 32) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1923,(R Z5805 u107 107),Z1923,Z1923⟩,⟨(R u121 Z2962 121),(R Z7524 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4342⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5434 u32 32) u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u110 Z2175 110),Z6739,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3380,(R (R Z7765 u28 28) u44 44),Z3380,Z3380⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4736 u14 14) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5468,Z1105,Z1105⟩,⟨Z2310,Z6813,Z2310,Z2310⟩,Z3447⟩,⟨⟨(R u7 Z314 7),(R Z4888 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1381,(R Z5629 u32 32),Z1381,Z1381⟩,⟨(R u121 Z2550 121),Z7046,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3756⟩,⟨⟨Z493,(R (R Z5022 u14 14) u107 107),Z493,Z493⟩,⟨Z1712,(R Z5758 u107 107),Z1712,Z1712⟩,⟨Z2836,Z7262,Z2836,Z2836⟩,(R Z4019 u76 76)⟩,⟨⟨Z787,(R (R Z5268 u22 22) u107 107),Z787,Z787⟩,⟨(R u71 Z2010 71),Z5830,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3069 u107 107),Z7598,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4467 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4783 u22 22) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),Z5489,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6858,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3521⟩,⟨⟨Z334,(R (R Z4930 u14 14) u22 22),Z334,Z334⟩,⟨(R u93 Z1490 93),(R Z5646 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2632,Z7106,Z2632,Z2632⟩,Z3801⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5040 u14 14),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u36 Z1768 36),Z5774,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2866,(R Z7355 u28 28),Z2866,Z2866⟩,(R (R Z4077 u14 14) u102 102)⟩,⟨⟨(R u65 Z845 65),(R (R Z5284 u22 22) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z2047 36),Z5848,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3255,Z7713,Z3255,Z3255⟩,Z4563⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4837 u32 32) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1213 84),Z5508,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2450 u107 107),(R Z6897 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3644⟩,⟨⟨(R u71 Z366 71),(R Z4963 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1589,(R (R Z5720 u102 102) u107 107),Z1589,Z1589⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7148 u44 44),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3839⟩,⟨⟨(R u110 Z685 110),(R Z5056 u14 14),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1871,(R Z5791 u107 107),Z1871,Z1871⟩,⟨(R u116 Z2923 116),(R Z7446 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4203 u22 22) u32 32)⟩,⟨⟨(R Z915 u90 90),(R Z5301 u22 22),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2117 121),Z5869,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z7747 u28 28),Z3339,Z3339⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z4868 u76 76) u107 107),Z247,Z247⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5613 u32 32),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u110 Z2491 110),(R Z6993 u28 28),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3696⟩,⟨⟨(R u65 Z427 65),(R (R Z5004 u14 14) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5737 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7205 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3883⟩,⟨⟨(R u7 Z725 7),(R (R Z5240 u22 22) u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,(R Z5809 u107 107),Z1937,Z1937⟩,⟨(R u57 Z3019 57),(R Z7535 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4355⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5438 u32 32),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2202,Z6743,Z2202,Z2202⟩,⟨Z3386,(R Z7799 u44 44),Z3386,Z3386⟩,Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25121 ok25121)
