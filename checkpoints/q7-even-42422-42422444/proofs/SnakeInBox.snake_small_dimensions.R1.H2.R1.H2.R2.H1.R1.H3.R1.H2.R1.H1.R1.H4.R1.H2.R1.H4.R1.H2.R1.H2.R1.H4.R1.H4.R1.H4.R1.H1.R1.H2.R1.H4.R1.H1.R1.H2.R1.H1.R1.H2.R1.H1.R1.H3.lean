import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 8855274910680699322396) (lf 1335331) (lf 1335331)) (node (lf 15638143113) (lf 8486457149184428113996) (lf 15638143113) (lf 15638143113)) (node (lf 128108474179749) (lf 7453367386077380771848) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479093893) (lf 3457387) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 125356808634426) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 8855446079352376918102) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1080994217999302828) (lf 1071975465952673824) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 86321931657363) (lf 6641530511643681980440) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094074931) (lf 8412553061706957799468) (lf 4094074931) (lf 4094074931)) (node (lf 9076798002144061571222) (lf 1130534357481406472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9224480056518695862450)) (node (node (lf 32437673631771) (lf 9150539907251877609496) (lf 32437673631771) (lf 32437673631771)) (node (lf 2097342) (lf 7896161325630509187124) (lf 2097342) (lf 2097342)) (node (lf 53332690001999) (lf 1103509463061299236) (lf 53332690001999) (lf 53332690001999)) (lf 3318163))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 9150539909450900865052) (lf 1351717) (lf 1351717)) (node (lf 113263389532354) (lf 8486511192379956658252) (lf 113263389532354) (lf 113263389532354)) (node (lf 16577798375) (lf 7231790286609372577804) (lf 16577798375) (lf 16577798375))) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 123159530176596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966672) (lf 8486529214475047567450) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1080995317645164718) (lf 8560262121186212380714) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 6641530511650192507012) (lf 117657945423896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16577454231) (lf 8412670155297269645356) (lf 16577454231) (lf 16577454231)) (node (lf 14564384981) (lf 1130488178797658132) (lf 14564384981) (lf 14564384981)) (lf 16712130791)) (node (node (lf 120409073868947) (lf 8855464059666025971736) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 8412697181293080428596) (lf 1613893) (lf 1613893)) (node (lf 1008928926708973726) (lf 1130534359763107882) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 9150611967044938924060) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713566560397) (lf 8486466160781729382484) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361844068098150) (lf 675621310113693716) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 5436088337) (lf 3473791) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 14630600794) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 8191291228506517274698) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671546515) (lf 774702705905336344) (lf 10671546515) (lf 10671546515)) (node (lf 33539064422427) (lf 8412724198492798189612) (lf 33539064422427) (lf 33539064422427)) (node (lf 9150593986187843240088) (lf 1130517865746268182) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2056379)) (node (node (lf 85837127663781805736280076) (lf 10469851164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14295801989) (lf 1116991671688314932) (lf 14295801989) (lf 14295801989)) (node (lf 140752589668560) (lf 1130522267282505802) (lf 140752589668560) (lf 140752589668560)) (lf 3277083))) (node (node (node (lf 10268778629) (lf 3440993) (lf 10268778629) (lf 10268778629)) (node (lf 58827831861283) (lf 136350985551916) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712335) (lf 8855464092651374805076) (lf 1712335) (lf 1712335)) (node (lf 7584194667) (lf 8191327228716233981974) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161191059) (lf 16643981319) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 16643981418) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 138004682154094) (lf 52232775720983) (lf 52232775720983)) (lf 13651122103079349665842)) (node (node (lf 1677893641) (lf 8043618169236979400728) (lf 1677893641) (lf 1677893641)) (node (lf 4094074925) (lf 8043618184630142189620) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967331803290) (lf 137999715434528) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 210014640652350)) (node (node (lf 4228112407) (lf 7527082315773431414812) (lf 4228112407) (lf 4228112407)) (node (lf 1908933) (lf 981886980462428218) (lf 1908933) (lf 1908933)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069)) (lf 3326247)))) (node (node (node (node (lf 548869) (lf 3277113) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 8265060165114212745244) (lf 3422904355) (lf 3422904355)) (node (lf 50032947060803) (lf 8265105227498765598796) (lf 50032947060803) (lf 50032947060803)) (node (lf 9003056068993060733092) (lf 8560262102494514708488) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918820095555379332) (lf 3408241) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90673421238057828838834188) (lf 136351925076026) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178595533) (lf 8855464093750886432854) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 7969786163542802956324) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108525670547) (lf 7895909108658213191704) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557072917) (lf 9150422824656682041388) (lf 3557072917) (lf 3557072917)) (node (lf 48934106603545) (lf 1130488178260787212) (lf 48934106603545) (lf 48934106603545)) (lf 958517)) (node (node (lf 50031738740763) (lf 8486466127796380549144) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 8486457135990288580660) (lf 5033730115) (lf 5033730115)) (node (lf 6376087639) (lf 1130507971215212582) (lf 6376087639) (lf 6376087639)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 8265123215508996046876) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1026932872340865100) (lf 1679437) (lf 1679437)) (node (lf 15504007335) (lf 8191020978444014092300) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 1035947768177016922) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 8560262124484747264048) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 126454038577176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135252682358934) (lf 9150539918246993887276) (lf 135252682358934) (lf 135252682358934)) (node (lf 123709622509721) (lf 1130507970007253012) (lf 123709622509721) (lf 123709622509721)) (lf 2023655)) (node (node (lf 981886983818403986) (lf 1116976278525526040) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11953940561512599404548) (lf 9150566944242804670516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843297) (lf 1130522265537675312) (lf 1843297) (lf 1843297)) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3342681) (lf 13221666949) (lf 13221666949)) (node (lf 1324114368157466630) (lf 1116978477548781596) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 936861435992506508) (lf 8265123246295321624660) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175145191) (lf 8191264177221939052564) (lf 16175145191) (lf 16175145191))) (node (node (lf 14026940557) (lf 1008889885857349639) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 51132995510293) (lf 8855473108646722584676) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107210014928) (lf 8560262142076933308496) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1253401) (lf 7822230218754297856024) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 9150593961442522431532) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 50033349713947) (lf 1130534358420930582) (lf 50033349713947) (lf 50033349713947)) (lf 761917)) (node (node (lf 10537353364) (lf 6862963500321660567580) (lf 10537353364) (lf 10537353364)) (node (lf 125907840311429) (lf 8855355991966666555450) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 1130525566220091472) (lf 7181475939) (lf 7181475939)) (lf 3178785))) (node (node (node (lf 221195) (lf 3391845) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 117659824472116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 9150621005030519259220) (lf 14966972619) (lf 14966972619)) (node (lf 7584194661) (lf 999883785980084250) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 981883680853491723) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 7822230229749414133804) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856315822102) (lf 1130488177992351752) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 2007251)) (node (node (lf 5972959257) (lf 7822338305145354944536) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 837768493851426868) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 138001460477984) (lf 6241869909) (lf 6241869909)) (lf 17249018081)) (node (node (lf 12819095707) (lf 8264952078723155656732) (lf 12819095707) (lf 12819095707)) (node (lf 1712265) (lf 8486511182484352008250) (lf 1712265) (lf 1712265)) (node (lf 59930430971973) (lf 7969660047360073564168) (lf 59930430971973) (lf 59930430971973)) (lf 3457325)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 9150503880653881835548) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 9150548943038434689100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029942616163) (lf 5534689831825006821388) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 253969) (lf 3506545) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 123158993305676) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206733) (lf 1080981565830152278) (lf 15101206733) (lf 15101206733)) (node (lf 7449960527) (lf 8781623046772594769956) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525703317) (lf 8486204919017992585240) (lf 117108525703317) (lf 117108525703317)) (node (lf 134152566751380) (lf 8265060173910305767468) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769429) (lf 1130496974353940492) (lf 66526963769429) (lf 66526963769429)) (lf 2007221)) (node (node (lf 85232590957989897477251082) (lf 981868288764755992) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 8043744285419708792884) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 1130525563401519142) (lf 123710025195727) (lf 123710025195727)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 9150566931048665137180) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 8855473095452583051340) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 7453160222693544607756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140957193) (lf 3441021) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 125358687682646) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 1117012562409242714) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 8560262132181328658494) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517438318590189256710) (lf 6641602569237720039448) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120606745) (lf 963864885371519020) (lf 8120606745) (lf 8120606745)) (node (lf 15101272277) (lf 1130488178931875862) (lf 15101272277) (lf 15101272277)) (lf 8121147481)) (node (node (lf 18143888236557) (lf 102265050841116) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 9150593965840568942644) (lf 15369543875) (lf 15369543875)) (node (lf 53332689952801) (lf 1130517868430622782) (lf 53332689952801) (lf 53332689952801)) (lf 3211543))) (node (node (node (lf 188423) (lf 3473755) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 116559775957036) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 9150566961834990714964) (lf 1695823) (lf 1695823)) (node (lf 16712081641) (lf 738672804677025814) (lf 16712081641) (lf 16712081641))) (node (node (lf 936845489248239752) (lf 11543085063) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1369121227842879504) (lf 126459138850916) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726246480931749908) (lf 9150666049822886068324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464106941382832) (lf 8781695132953935151192) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 18143619768329) (lf 8412526029114077249560) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 8855473077860397006892) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765561280206010400794) (lf 1130496975293464602) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 2105589)) (node (node (lf 1302559) (lf 8043555121041219354652) (lf 1302559) (lf 1302559)) (node (lf 1761475) (lf 954865382698156090) (lf 1761475) (lf 1761475)) (node (lf 6913024067) (lf 1071975466422616152) (lf 6913024067) (lf 6913024067)) (lf 3326241))) (node (node (node (lf 42334217805837) (lf 3539301) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 126455917625396) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 8412697199984778100822) (lf 16040845519) (lf 16040845519)) (node (lf 7315693613) (lf 8560262112390119358490) (lf 7315693613) (lf 7315693613))) (node (node (lf 29139004465171) (lf 1080962874132037639) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 8412526040109193527340) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 1130496974085505032) (lf 122610110881943) (lf 122610110881943)) (lf 2023635)) (node (node (lf 119307280507017) (lf 918817893981454360) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325103) (lf 7896125296833490157620) (lf 12819325103) (lf 12819325103)) (node (lf 6510321741) (lf 138003608223776) (lf 6510321741) (lf 6510321741)) (lf 2105569)) (node (node (lf 14966841503) (lf 8855247889082935050268) (lf 14966841503) (lf 14966841503)) (node (lf 14564335813) (lf 1035930175990972474) (lf 14564335813) (lf 14564335813)) (node (lf 107598678076771388835266596) (lf 7969669054559328321544) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 981896876067078220) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257891) (lf 6124985642184786214924) (lf 15638257891) (lf 15638257891))) (node (node (lf 385055) (lf 3252619) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 131955086458956) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 8486511200076538052698) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192058063) (lf 8781623047872106397734) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626117) (lf 98966247473176) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819259543) (lf 9150503889449974857772) (lf 12819259543) (lf 12819259543)) (node (lf 12691792317210438565912) (lf 1103500665357533196) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 8121147479)) (node (node (lf 102814874558611) (lf 1008889886529028120) (lf 102814874558611) (lf 102814874558611)) (node (lf 1728707) (lf 963869283418030132) (lf 1728707) (lf 1728707)) (node (lf 122610245099727) (lf 1130514568553513002) (lf 122610245099727) (lf 122610245099727)) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 8855446047466539712540) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827939109294114947140) (lf 9150666036628746534988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642343) (lf 8560027917512914272268) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731785) (lf 3359103) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 136353804124246) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 8855464099248444571744) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 8781623064364780814404) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893331) (lf 7895981166252251250712) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399027) (lf 8486484153190006341676) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711950553) (lf 1130496975025029142) (lf 16711950553) (lf 16711950553)) (lf 1153058410315284712)) (node (node (lf 33537051025421) (lf 119857237147676) (lf 33537051025421) (lf 33537051025421)) (node (lf 14295867589) (lf 1035926877456089140) (lf 14295867589) (lf 14295867589)) (node (lf 12986944727638820388896) (lf 1130514570298343492) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326231))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 125355869110316) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 8855446078252865290324) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475754) (lf 8560027923010472411158) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1812127763) (lf 15435874315) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 15435907174) (lf 11879702701) (lf 11879702701)) (node (lf 9002984002601856041108) (lf 1117024657037197418) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 974931)) (node (node (lf 48929945346057) (lf 9150395792063801491480) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126002723126591642) (lf 9150666019036560490540) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245001371) (lf 1130517866014703642) (lf 122610245001371) (lf 122610245001371)) (lf 7986864223)) (node (node (lf 6375612447) (lf 774704904928591900) (lf 6375612447) (lf 6375612447)) (node (lf 1892567) (lf 8412679170193105797178) (lf 1892567) (lf 1892567)) (node (lf 15369789603) (lf 1130534363252768862) (lf 15369789603) (lf 15369789603)) (lf 3211559))) (node (node (node (lf 95118293082253) (lf 3309929) (lf 95118293082253) (lf 95118293082253)) (node (lf 102266125508770) (lf 112162668904506) (lf 102266125508770) (lf 102266125508770)) (node (lf 62128917192781) (lf 9150566962934502342742) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 972888576092618784) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801155093) (lf 1117018059967332359) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 9150395803058917769260) (lf 1466515) (lf 1466515)) (node (lf 14430134423) (lf 1103500665089097736) (lf 14430134423) (lf 14430134423)) (lf 2056371)) (node (node (lf 972861642219094152) (lf 8265096191712208519192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325087) (lf 8486421107193269551156) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1130500274499485732) (lf 6241755165) (lf 6241755165)) (lf 3219847)) (node (node (lf 53328528777233) (lf 8264979100320919928860) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564237449) (lf 9150666026733141884986) (lf 14564237449) (lf 14564237449)) (node (lf 130307497681093) (lf 972852292208558088) (lf 130307497681093) (lf 130307497681093)) (lf 3375413))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 9150422815860589019164) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874766004360) (lf 954875278302806092) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 130307497435301) (lf 7674728314962298044424) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 126456320278586) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 9150593984532266614870) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 1044957166320730144) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 6862891440528599253016) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187605) (lf 8486340038001930223660) (lf 3557187605) (lf 3557187605)) (node (lf 1777753) (lf 1103463281961631756) (lf 1777753) (lf 1777753)) (lf 991349)) (node (node (lf 50029859676187) (lf 8043744270026546003992) (lf 50029859676187) (lf 50029859676187)) (node (lf 17181425840) (lf 8043735278220454035508) (lf 17181425840) (lf 17181425840)) (node (lf 6510338135) (lf 1130534359360454692) (lf 6510338135) (lf 6510338135)) (lf 3416479))) (node (node (node (lf 106663500726404) (lf 3293509) (lf 106663500726404) (lf 106663500726404)) (node (lf 55528894341157) (lf 8265105201110486532124) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593524939) (lf 1008918473831350348) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638257831) (lf 7453151215494289850380) (lf 15638257831) (lf 15638257831))) (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 125358553464916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1026940568922259546) (lf 1728595) (lf 1728595)) (node (lf 131957436039342) (lf 8781623050071129653290) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7822122132367603810436) (lf 119856968712216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16577257623) (lf 8486457131592242069548) (lf 16577257623) (lf 16577257623)) (node (lf 136903762043093) (lf 137998641659924) (lf 136903762043093) (lf 136903762043093)) (lf 16712130775)) (node (node (lf 837756402579759250) (lf 9150611964845915668504) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55531042086981) (lf 8486484157588052852788) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926708908190) (lf 1130507971886301232) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1035913683316555804) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 963886875604074580) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404901) (lf 972858889278324756) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 1080987063388291168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507191877809) (lf 8191327257303536304202) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429642899) (lf 9150359763266782461976) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 8486511174787770613804) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1130522263792844822) (lf 1794139) (lf 1794139)) (lf 958557)) (node (node (lf 85837127663780156267462668) (lf 131951865233436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369543813) (lf 9150666023434607001652) (lf 15369543813) (lf 15369543813)) (node (lf 140752589619408) (lf 1130525565817438282) (lf 140752589619408) (lf 140752589619408)) (lf 3391773))) (node (node (node (lf 10268844169) (lf 3490145) (lf 10268844169) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 102266661453876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 9150611997831264501844) (lf 14966989007) (lf 14966989007)) (node (lf 7315742821) (lf 8560262110191096102934) (lf 7315742821) (lf 7315742821))) (node (node (lf 10403111059) (lf 16643981323) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 136355548954736) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856315822162) (lf 1130480481410842632) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2023669)) (node (node (lf 5972893717) (lf 8264979098121896673304) (lf 5972893717) (lf 5972893717)) (node (lf 4094074909) (lf 8264979113515059462196) (lf 4094074909) (lf 4094074909)) (node (lf 1126020317460381850) (lf 137999849668640) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 210014640521278)) (node (node (lf 6375596055) (lf 7822230220953321111580) (lf 6375596055) (lf 6375596055)) (node (lf 1613961) (lf 8855419042361449857082) (lf 1613961) (lf 1613961)) (node (lf 59930430972003) (lf 7674476113383164837896) (lf 59930430972003) (lf 59930430972003)) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 6644129827) (lf 8412634117704157593628) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 8412679180088710447180) (lf 58829979623499) (lf 58829979623499)) (node (lf 9003074083391570215076) (lf 8781623031379431981064) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401540) (lf 3441009) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238059478307602444) (lf 116561923440716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15101206735) (lf 9150611998930776129622) (lf 15101206735) (lf 15101206735)) (node (lf 7584211023) (lf 8191210142822503530532) (lf 7584211023) (lf 7584211023))) (node (node (lf 117110136283283) (lf 8043483061248158040088) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 7822338316140471222316) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 137998104789004) (lf 66526963769431) (lf 66526963769431)) (lf 2040053)) (node (node (lf 50031738707987) (lf 8855401009271242670104) (lf 50031738707987) (lf 50031738707987)) (node (lf 5570650179) (lf 954862084163272756) (lf 5570650179) (lf 5570650179)) (node (lf 6376087631) (lf 1130514568285077542) (lf 6376087631) (lf 6376087631)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 8412697168098940895260) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 8855464088253328293964) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577847527) (lf 8559955859918876213260) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695919) (lf 3375485) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 8855473103149164445786) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946281) (lf 8781650074967428808752) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957885309060) (lf 10201415704) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135251876954262) (lf 8043744281021662281772) (lf 135251876954262) (lf 135251876954262)) (node (lf 16711885015) (lf 1130514567077117972) (lf 16711885015) (lf 16711885015)) (lf 2023639)) (node (node (lf 981886983952621714) (lf 9150666008041444212760) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11953940565911115702276) (lf 8412724202890844700724) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332690051153) (lf 1130525564072607792) (lf 53332690051153) (lf 53332690051153)) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368627269638) (lf 9150666010240467468316) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1062963875027697804) (lf 8412697198885266473044) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712016103) (lf 8191327227616722354196) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456905) (lf 1008889885857349643) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 15033253984) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 9150621013826612281444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014896) (lf 8781623070961850581072) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 18143619768341) (lf 7896017195049270280216) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584825526706189451290) (lf 1026915280154820652) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955625001034) (lf 137999044313114) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 1711431637323710524)) (node (node (lf 10537353356) (lf 7527046286976412385308) (lf 10537353356) (lf 10537353356)) (node (lf 125908377182341) (lf 9150503897146556252218) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 1130534362313244752) (lf 6778806339) (lf 6778806339)) (lf 3211553))) (node (node (node (lf 352267) (lf 3424613) (lf 352267) (lf 352267)) (node (lf 96218878664867) (lf 119858847760436) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 1080980466318524500) (lf 16040714443) (lf 16040714443)) (node (lf 7584194637) (lf 8560027925209495666714) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 1008905279020367883) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 7896017206044386557996) (lf 3959840787) (lf 3959840787)) (node (lf 14564384979) (lf 137997836353544) (lf 14564384979) (lf 14564384979)) (lf 2007219)) (node (node (lf 5972893705) (lf 8043699234030272217112) (lf 5972893705) (lf 5972893705)) (node (lf 4228341791) (lf 8855274923874838855732) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 138002265882656) (lf 6241869901) (lf 6241869901)) (lf 2105593)) (node (node (lf 14966579355) (lf 8412526031313100505116) (lf 14966579355) (lf 14966579355)) (node (lf 1908953) (lf 8855446063959214129210) (lf 1908953) (lf 1908953)) (node (lf 57731139018789) (lf 8781316786604770230280) (lf 57731139018789) (lf 57731139018789)) (lf 3522861)))) (node (node (node (node (lf 548899) (lf 3162431) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 7896161312436369653788) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 8265123241897275113548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029942616103) (lf 5682263784414951669772) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 125358016593996) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 1117010363385987158) (lf 16174948557) (lf 16174948557)) (node (lf 7449960495) (lf 8560289139485441769508) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190661) (lf 8855139800492854706200) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098977826827436180) (lf 8412634126500250615852) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332377) (lf 1130507969470382092) (lf 53332287332377) (lf 53332287332377)) (lf 2023543)) (node (node (lf 85232590957989897410068490) (lf 9150566928849641881624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 8265105214304626065460) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 1130534359494672422) (lf 123710025195679) (lf 123710025195679)) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 9150621000632472748108) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 7674521151578461880332) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 126458199326806) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 9150666044325327929434) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 8781623061066245931070) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777027746147745798) (lf 6862963498122637312024) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 20938391576) (lf 9150548925446248644652) (lf 20938391576) (lf 20938391576)) (node (lf 123709622493337) (lf 137998775877654) (lf 123709622493337) (lf 123709622493337)) (lf 8121032793)) (node (node (lf 33537319477275) (lf 112160655638556) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747289283) (lf 8486529193584326639668) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 1130522266477199422) (lf 53332287299617) (lf 53332287299617)) (lf 3227927))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 117659287601196) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 8412724220483030745172) (lf 5436465227) (lf 5436465227)) (node (lf 1117024664621465828) (lf 972859988789952534) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1204243) (lf 11543085067) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 15301689444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400518164) (lf 1080990361923174502) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818463007429755056) (lf 8781695136252470034526) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2214797335) (lf 8486313005409049673752) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 9150620983040286703660) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765570287405265141786) (lf 1130500273828397082) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 2105581)) (node (node (lf 2214846491) (lf 8264916049926136627228) (lf 2214846491) (lf 2214846491)) (node (lf 1892547) (lf 8855392020763685584954) (lf 1892547) (lf 1892547)) (node (lf 6913024035) (lf 1130534362850115672) (lf 6913024035) (lf 6913024035)) (lf 3260709))) (node (node (node (lf 80999653353768227677749252) (lf 3359079) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654370) (lf 12080463924) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1712209) (lf 8486484176279750525014) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 8560289133987883630618) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801122323) (lf 1080962874132037643) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 8486313016404165951532) (lf 12148170899) (lf 12148170899)) (node (lf 16577667287) (lf 1130500272620437512) (lf 16577667287) (lf 16577667287)) (lf 2023603)) (node (node (lf 84122707067016) (lf 9150503878454858579992) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819325087) (lf 8043699249423435006004) (lf 12819325087) (lf 12819325087)) (node (lf 6510321693) (lf 138004682096672) (lf 6510321693) (lf 6510321693)) (lf 3162371)) (node (node (lf 999903581552459926) (lf 9150395794262824747036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15638077637) (lf 8855473085556978401338) (lf 15638077637) (lf 15638077637)) (node (lf 107598678076773038304034852) (lf 8191029983444245594120) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3260721)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8486457122796149047324) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 8855419052257054507084) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608643239) (lf 6272559594774731063308) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 136353133035596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16175079633) (lf 1008926170412744794) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 8781650069469870669862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 102264782405656) (lf 117108525670533) (lf 117108525670533)) (node (lf 12013854871) (lf 7896161321232462676012) (lf 12013854871) (lf 12013854871)) (node (lf 12691900403601495457816) (lf 1130525561656688652) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 974951)) (node (node (lf 120407060603027) (lf 8855446045267516456984) (lf 120407060603027) (lf 120407060603027)) (node (lf 1859779) (lf 8855401024664405458996) (lf 1859779) (lf 1859779)) (node (lf 122610245099679) (lf 1130517867088445482) (lf 122610245099679) (lf 122610245099679)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 9150593952646429409308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 8043744303011894837332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642341) (lf 7969759128750899150860) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473609) (lf 3383707) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 123159932829786) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 8560289157077627813956) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118207768879251) (lf 8043555118842196099096) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638710399019) (lf 981879283881033772) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272217) (lf 1130500273559961622) (lf 15101272217) (lf 15101272217)) (lf 1153058410315284696)) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609413) (lf 8855473082258443518004) (lf 15369609413) (lf 15369609413)) (node (lf 1153045214564909264) (lf 1130525565414785092) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162395))) (node (node (node (lf 1188959098322862084) (lf 3342687) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827026571307) (lf 126455380754476) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 9150593983432754987092) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535279146) (lf 7453367393773962166294) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10134659219) (lf 868359) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 131956831289446) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098995421161226388) (lf 137998776573974) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 811091)) (node (node (lf 5972893719) (lf 7527109335172172431384) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 7527109350565335220276) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 1130522264061280282) (lf 120410684874907) (lf 120410684874907)) (lf 7986864191)) (node (node (lf 2080595991) (lf 8855211860285916020764) (lf 2080595991) (lf 2080595991)) (node (lf 126458200178882) (lf 9150548933142830039098) (lf 126458200178882) (lf 126458200178882)) (node (lf 15504007363) (lf 1130534363923857512) (lf 15504007363) (lf 15504007363)) (lf 3227943))) (node (node (node (lf 112710479126669) (lf 3359083) (lf 112710479126669) (lf 112710479126669)) (node (lf 102266259726498) (lf 116560715481146) (lf 102266259726498) (lf 102266259726498)) (node (lf 53331750395921) (lf 8412724221582542372950) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 999910174259494944) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 1117018059967332363) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 7527109346167288709164) (lf 12550824099) (lf 12550824099)) (node (lf 16577716439) (lf 1130522262853320712) (lf 16577716439) (lf 16577716439)) (lf 1859795)) (node (node (lf 118757524684936) (lf 8486457120597125791768) (lf 118757524684936) (lf 118757524684936)) (node (lf 17248542897) (lf 918833287144243252) (lf 17248542897) (lf 17248542897)) (node (lf 1826911) (lf 1130507971080994852) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 10625473221738958618640) (lf 8412553052910864777244) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15637979273) (lf 8043735291414593568844) (lf 15637979273) (lf 15637979273)) (node (lf 130307497681061) (lf 999873890375434248) (lf 130307497681061) (lf 130307497681061)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 7822338307344378200092) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8855392030659290234956) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229124) (lf 7674755336560062316552) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 12483117114) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078755344) (lf 8486529212276024311894) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856929895) (lf 1071978764487606304) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108257235091) (lf 7526974227183351070744) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074917) (lf 837764095804915756) (lf 4094074917) (lf 4094074917)) (node (lf 53332287348821) (lf 1130484879725854732) (lf 53332287348821) (lf 53332287348821)) (lf 958565)) (node (node (lf 50029725442067) (lf 8265105198911463276568) (lf 50029725442067) (lf 50029725442067)) (node (lf 2097328) (lf 8265096207105371308084) (lf 2097328) (lf 2097328)) (node (lf 6510338127) (lf 1130496976098770982) (lf 6510338127) (lf 6510338127)) (lf 3482023))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 963856089278496796) (lf 55528894275589) (lf 55528894275589)) (node (lf 119860459299010) (lf 8855446073854818779212) (lf 119860459299010) (lf 119860459299010)) (node (lf 16040911075) (lf 7674512144379207122956) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695889) (lf 3506553) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 8855464095949909688410) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317645164718) (lf 8781650071668893925418) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7822230220957885309074) (lf 123155503644696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 104465551376534) (lf 954857686116761644) (lf 104465551376534) (lf 104465551376534)) (node (lf 119311441764505) (lf 1130494775867523092) (lf 119311441764505) (lf 119311441764505)) (lf 2040055)) (node (node (lf 981871590655615122) (lf 1035911484293300248) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 55531042021381) (lf 981883681927544884) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926440472734) (lf 1130514568956166192) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 1324083581831888902) (lf 9150620974244193681436) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 130305886822541) (lf 8855401042256591503444) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835916005) (lf 1071938082556870676) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731940489) (lf 10200743943) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 1117015860944126048) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 8781623067663315697738) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429708439) (lf 6862999526919656341528) (lf 14429708439) (lf 14429708439)) (node (lf 32439015923739) (lf 1008900881645305900) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 1130525562327777302) (lf 51133398212635) (lf 51133398212635)) (lf 893021)) (node (node (lf 85837127663781805736230924) (lf 136349911810076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377247941) (lf 7896125300132025040954) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 1130531063375659082) (lf 1859683) (lf 1859683)) (lf 3490077))) (node (node (node (lf 83572548509828) (lf 3514795) (lf 83572548509828) (lf 83572548509828)) (node (lf 90068884478223274941366282) (lf 112162266251316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1035944469642133588) (lf 16040730831) (lf 16040730831)) (node (lf 7315742797) (lf 8781650060673777647638) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 810742494416699399) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 6862999537914772619308) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 1130484879457419272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056437)) (node (node (lf 2214797321) (lf 8855274908481676066840) (lf 2214797321) (lf 2214797321)) (node (lf 4094009373) (lf 8412553066105004310580) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956382669815962) (lf 138000118136864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 210014103650366)) (node (node (lf 6375858207) (lf 7896017197248293535772) (lf 6375858207) (lf 6375858207)) (node (lf 1777873) (lf 9150566947541339553850) (lf 1777873) (lf 1777873)) (node (lf 57731139264581) (lf 5534689829625983565832) (lf 57731139264581) (lf 57731139264581)) (lf 3244331)))) (node (node (node (node (lf 286731) (lf 3391803) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 918820093004709916) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 963882477557563468) (lf 58829979639883) (lf 58829979639883)) (node (lf 9003074085041038983332) (lf 8781650052977196253192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828892453732493) (lf 3457393) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292645) (lf 117661435084876) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948559) (lf 1035945569153761366) (lf 16174948559) (lf 16174948559)) (node (lf 7584210991) (lf 8191237164420267802660) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321931657349) (lf 8264843990133075312664) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025196665124454420) (lf 7896125292435443646508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348761) (lf 1130493675819008012) (lf 53332287348761) (lf 53332287348761)) (lf 2007269)) (node (node (lf 85231410240267290920763402) (lf 9150548914451132366872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644392003) (lf 8855392017465150701620) (lf 6644392003) (lf 6644392003)) (node (lf 105784551419033653416149022) (lf 1130517866820010022) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 981870487788011548) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132727140427) (lf 9150611993433217990732) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911015) (lf 8781316788803793485836) (lf 16040911015) (lf 16040911015))) (node (node (lf 113261375897744) (lf 3391869) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449485359) (lf 119861129461846) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 9150621008329054142554) (lf 6107619411) (lf 6107619411)) (node (lf 62129856946257) (lf 7969876249829001691198) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (node (lf 135252682260630) (lf 8265105209906579554348) (lf 135252682260630) (lf 135252682260630)) (node (lf 14564384921) (lf 1130525562193559572) (lf 14564384921) (lf 14564384921)) (lf 2039929)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 13758931139) (lf 8486511179185817124916) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 1130534360165761072) (lf 53332690018385) (lf 53332690018385)) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 98967589650476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062962225558880396) (lf 8486484175180238897236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175145189) (lf 8781623037976501747732) (lf 16175145189) (lf 16175145189))) (node (node (lf 14026940553) (lf 774704900767711239) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 1080989262411546724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 8560289168072744091736) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13745439023113) (lf 8043591147639215128600) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 8855464070661142249516) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287955625000986) (lf 1130493676758532122) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 2105595)) (node (node (lf 86321998758028) (lf 7822194192156302082076) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670172895966150788) (lf 7896161328929044070458) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806307) (lf 1103509466550960216) (lf 6778806307) (lf 6778806307)) (lf 3244321))) (node (node (node (lf 614411) (lf 3457381) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 123157382692916) (lf 102816082665643) (lf 102816082665643)) (node (lf 1827023) (lf 1117009263874359380) (lf 1827023) (lf 1827023)) (node (lf 7584194605) (lf 8781415875692177211418) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 1026919677798285323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 8043591158634331406380) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 1130493675550572552) (lf 119311441748119) (lf 119311441748119)) (lf 2056439)) (node (node (lf 84122774184073) (lf 8265060162915189489688) (lf 84122774184073) (lf 84122774184073)) (node (lf 1432179320012783646) (lf 9150422829054728552500) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6241869853) (lf 138002668584992) (lf 6241869853) (lf 6241869853)) (lf 17248952545)) (node (node (lf 12819095703) (lf 8486313007608072929308) (lf 12819095703) (lf 12819095703)) (node (lf 1777801) (lf 9150593969139103825978) (lf 1777801) (lf 1777801)) (node (lf 107598678076773038304280644) (lf 675614713043927048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178801)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 8043735265026314502172) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 8412697194487219961932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13208400242012188368994) (lf 666609712812425228) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 126457528238156) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 9150666042126304673878) (lf 14027432081) (lf 14027432081)) (node (lf 7449927759) (lf 8781695104366632828964) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108257235077) (lf 9150287705672744402968) (lf 117108257235077) (lf 117108257235077)) (node (lf 134152566636692) (lf 918828889097732140) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526426865689) (lf 1130514566540247052) (lf 66526426865689) (lf 66526426865689)) (lf 991351)) (node (node (lf 102815008792731) (lf 8412724187497681911832) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 8412679166894570913844) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162959) (lf 1130500274902138922) (lf 123710025162959) (lf 123710025162959)) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 8486511165991677591580) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162629) (lf 1080976068272013388) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454243941) (lf 7969732107153134878732) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 14362165334) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 62129722695761) (lf 8191327254005001420868) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777031044749778950) (lf 7527046284777389129752) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 20938948632) (lf 8265123224305089069100) (lf 20938948632) (lf 20938948632)) (node (lf 16711885013) (lf 1130493676490096662) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164312)) (node (node (lf 51129505521691) (lf 116558702215196) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907840311491) (lf 8855464075059188760628) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 1130525565012131902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (node (lf 126455515504802) (lf 119858310889516) (lf 126455515504802) (lf 126455515504802)) (node (lf 6376005711) (lf 8486511196778003169364) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 999881586956828694) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675923) (lf 15301640199) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 131956697071716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098997070630109380) (lf 1117019159479009382) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 958563)) (node (node (lf 48930482233367) (lf 810731502924365848) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004372998078618) (lf 1080958476085968940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066955) (lf 1130507970409906202) (lf 122610245066955) (lf 122610245066955)) (lf 2007277)) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 1761487) (lf 9150539925943575281722) (lf 1761487) (lf 1761487)) (node (lf 15504023779) (lf 1130531064717836382) (lf 15504023779) (lf 15504023779)) (lf 3309861))) (node (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95669055742114) (lf 131953475846196) (lf 95669055742114) (lf 95669055742114)) (node (lf 53331750412365) (lf 981902373625217110) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177957) (lf 8781650062872800903194) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004497941) (lf 1080989262411497479) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 810742498040643628) (lf 1532083) (lf 1532083)) (node (lf 14564384919) (lf 1130514566271811592) (lf 14564384919) (lf 14564384919)) (lf 2056419)) (node (node (lf 972861642219094152) (lf 7896161310237346398232) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564847) (lf 8265060178308352278580) (lf 1564847) (lf 1564847)) (node (lf 6241820749) (lf 1130494776941264932) (lf 6241820749) (lf 6241820749)) (lf 3187075)) (node (node (lf 53328528793629) (lf 7527109337371195686940) (lf 53328528793629) (lf 53328528793629)) (node (lf 14027366537) (lf 1080966172667363386) (lf 14027366537) (lf 14027366537)) (node (lf 128108474425541) (lf 8559964864919107715080) (lf 128108474425541) (lf 128108474425541)) (lf 3309873)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 954848890023739420) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 9150566957436944203852) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040927463) (lf 6493920523659648335884) (lf 16040927463) (lf 16040927463))) (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 117661971955796) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206673) (lf 8855446081551400173658) (lf 15101206673) (lf 15101206673)) (node (lf 131957436235982) (lf 8781695105466144456742) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136348821) (lf 112160387203096) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819161239) (lf 8043735273822407524396) (lf 12819161239) (lf 12819161239)) (node (lf 12691900407449987498008) (lf 1130534357749841932) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 974935)) (node (node (lf 120409073885339) (lf 9150593950447406153752) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 9150548929844295155764) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973774) (lf 1130522265135022122) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260685))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 1026906484061798428) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082885) (lf 8265105231896812109908) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621357445551800420) (lf 7969786150348663422988) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5435957257) (lf 3408255) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 125358956118106) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1035951066711900256) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 8781650085962545086532) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671562903) (lf 8264916047727113371672) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399003) (lf 8855419034664868462636) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 1130507970141470742) (lf 136904298930329) (lf 136904298930329)) (lf 1153058410180968664)) (node (node (lf 33537319477269) (lf 125354795368476) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931077) (lf 9150620987438333214772) (lf 13758931077) (lf 13758931077)) (node (lf 123709958062288) (lf 1130534361507938372) (lf 123709958062288) (lf 123709958062288)) (lf 3195163))) (node (node (node (lf 1188963496369373188) (lf 3375457) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827831877675) (lf 11543593004) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 8486529211176512684116) (lf 7449862223) (lf 7449862223)) (node (lf 13355929156955920744490) (lf 7674728322658879438870) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 136354877866086) (lf 16174686383) (lf 16174686383)) (node (lf 1098997070629994644) (lf 138001460928574) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 811059)) (node (node (lf 18143619751945) (lf 7822257240352062128152) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124077) (lf 7822257255745224917044) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967331868874) (lf 1130525562596212762) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 7449862207)) (node (node (lf 4228112411) (lf 9150359765465805717532) (lf 4228112411) (lf 4228112411)) (node (lf 1712325) (lf 8265123232001670463546) (lf 1712325) (lf 1712325)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (lf 3260711))) (node (node (node (lf 112711552868493) (lf 3391851) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 8486511197877514797142) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 999917870841004064) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801122309) (lf 85772107743256) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 7822257251347178405932) (lf 12550824083) (lf 12550824083)) (node (lf 14967038103) (lf 1130525561388253192) (lf 14967038103) (lf 14967038103)) (lf 1859763)) (node (node (lf 118757524668552) (lf 954846691000483864) (lf 118757524668552) (lf 118757524668552)) (node (lf 1556656) (lf 8855355988668131672116) (lf 1556656) (lf 1556656)) (node (lf 53332690034775) (lf 1130514568150859812) (lf 53332690034775) (lf 53332690034775)) (lf 3252619)) (node (node (lf 87046200935750735069642768) (lf 8486340029205837201436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638143185) (lf 8265096220299510841420) (lf 15638143185) (lf 15638143185)) (node (lf 125909316706469) (lf 1044909887320227848) (lf 125909316706469) (lf 125909316706469)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3227961) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 8043699236229295472668) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 9150539935839179931724) (lf 50033081294923) (lf 50033081294923)) (node (lf 9003074085041039229092) (lf 8191327221019652587528) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 774704907479523460) (lf 3375473) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90673421238059478307651620) (lf 131953878499386) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448525) (lf 1026938369899003990) (lf 14027448525) (lf 14027448525)) (node (lf 7584211051) (lf 7969759141945038684196) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516339626131) (lf 7822122132363240767512) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074901) (lf 8855274919476792344620) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882133) (lf 1130485979237498892) (lf 66526426882133) (lf 66526426882133)) (lf 958549)) (node (node (lf 50031738724379) (lf 8412679151501408124952) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8412670159695316156468) (lf 1597507) (lf 1597507)) (node (lf 6510338079) (lf 1130500274633703462) (lf 6510338079) (lf 6510338079)) (lf 3514795))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 9150548916650155622428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860593516738) (lf 9150593979034708475980) (lf 119860593516738) (lf 119860593516738)) (node (lf 131407143526567) (lf 7969660049559096819724) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 14227947604) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 9150612001129799385178) (lf 6107603027) (lf 6107603027)) (node (lf 131407076245678) (lf 8781695107665167712298) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7822230218758660702340) (lf 125354526933016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135252682358950) (lf 8855392013067104190508) (lf 135252682358950) (lf 135252682358950)) (node (lf 15101272279) (lf 1130496974890811412) (lf 15101272279) (lf 15101272279)) (lf 16577781975)) (node (node (lf 981886983952629915) (lf 9150620972045170425880) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11953940565911115702338) (lf 8855419039062914973748) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1004422578034032798) (lf 1130517867491098672) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260687))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1080949679992946716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963875027697860) (lf 9150548947436481200212) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15638257893) (lf 7674755343157132083220) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456909) (lf 10200743947) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 9150666047623862812768) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506789224625) (lf 8191327260602071187536) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963857191877664914) (lf 7527082313574408159256) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11584834534455804051498) (lf 8855446056262632734764) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909840411) (lf 1130531059885998102) (lf 52232909840411) (lf 52232909840411)) (lf 892989)) (node (node (lf 86322065875085) (lf 6641602571436743295004) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 918836585679126586) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 1130534361910591562) (lf 6913040483) (lf 6913040483)) (lf 3522845))) (node (node (node (lf 106507) (lf 3375461) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 116560312827956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695947) (lf 8855473099850629562452) (lf 1695947) (lf 1695947)) (node (lf 7315742765) (lf 8781695096670051434518) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 810742494416699403) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 7527082324569524437036) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419557713788950) (lf 1130485978969063432) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2007267)) (node (node (lf 48930482233353) (lf 9150422813661565763608) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 8486340042399976734772) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 138000520839200) (lf 6510321755) (lf 6510321755)) (lf 17249018097)) (node (node (lf 10671579287) (lf 8043591149838238384156) (lf 10671579287) (lf 10671579287)) (node (lf 1908945) (lf 8412724206189379584058) (lf 1908945) (lf 1908945)) (node (lf 55531981545509) (lf 666607513789169672) (lf 55531981545509) (lf 55531981545509)) (lf 3260715)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 8855355975473992138780) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 8855401037858544992332) (lf 58829979607107) (lf 58829979607107)) (node (lf 1892455) (lf 8781695088973470040072) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390292621) (lf 119860458373196) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 9150621006130030886998) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449960551) (lf 8560262117887677497380) (lf 7449960551) (lf 7449960551))) (node (node (lf 99516339658901) (lf 8412417942723020161048) (lf 99516339658901) (lf 99516339658901)) (node (lf 134152566751396) (lf 8043699245025388494892) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526426882073) (lf 1130494775330652172) (lf 66526426882073) (lf 66526426882073)) (lf 2007253)) (node (node (lf 85232590831888008332066826) (lf 8265123213309972791320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1614019) (lf 9150539922645040398388) (lf 1614019) (lf 1614019)) (node (lf 123710025195735) (lf 1130522264866586662) (lf 123710025195735) (lf 123710025195735)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3490125) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 8855419025868775440412) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162635) (lf 1035940071595622476) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781927) (lf 7231799293808627335180) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 123159664394326) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 1080983764853407834) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913489) (lf 7969903271426765963326) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256524826167014998022) (lf 136349643374616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989973884518550) (lf 8412679162496524402732) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136903762043033) (lf 1130534358286712852) (lf 136903762043033) (lf 136903762043033)) (lf 8121147497)) (node (node (lf 18143888236565) (lf 98966515908636) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 8855446060660679245876) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 1130514569895690302) (lf 53332690018337) (lf 53332690018337)) (lf 3162391))) (node (node (node (lf 73735) (lf 3440987) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 102266124582956) (lf 11745419427) (lf 11745419427)) (node (lf 1062963875027648652) (lf 981901274113589332) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712016101) (lf 8781650059574266019860) (lf 16712016101) (lf 16712016101))) (node (node (lf 14027202705) (lf 774704900767711243) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 1117018059967381604) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464107209818288) (lf 8781650096957661364312) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677910037) (lf 8264952076524132401176) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 9150611975841031946284) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287955624935450) (lf 1130494776270176282) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 2056429)) (node (node (lf 10537304204) (lf 7895981168451274506268) (lf 10537304204) (lf 10537304204)) (node (lf 1695939) (lf 8265096210403906191418) (lf 1695939) (lf 1695939)) (node (lf 7181492323) (lf 1130531064315183192) (lf 7181492323) (lf 7181492323)) (lf 3277089))) (node (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (node (lf 1958095) (lf 9150666041026793046100) (lf 1958095) (lf 1958095)) (node (lf 7315693645) (lf 8191327230915257237530) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 98963160465419) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 8264952087519248678956) (lf 12550840499) (lf 12550840499)) (node (lf 14967054551) (lf 1130494775062216712) (lf 14967054551) (lf 14967054551)) (lf 2023651)) (node (node (lf 119307280507029) (lf 8412634115505134338072) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564859) (lf 7822338320538517733428) (lf 1564859) (lf 1564859)) (node (lf 6510321749) (lf 138003205521440) (lf 6510321749) (lf 6510321749)) (lf 2105585)) (node (node (lf 14966579351) (lf 810733701947621404) (lf 14966579351) (lf 14966579351)) (node (lf 1908873) (lf 8855464078357723643962) (lf 1908873) (lf 1908873)) (node (lf 107598678076773038304280612) (lf 6051207670890045292552) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8265096193911231774748) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 8486484170782192386124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108203214782563847118798886) (lf 6051198665889813790732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385035) (lf 3506547) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 13691076684) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353741) (lf 8412724223781565628506) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 8560262118987189125158) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819259559) (lf 8855355984270085161004) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769369) (lf 1130517865075179532) (lf 66526963769369) (lf 66526963769369)) (lf 8121147495)) (node (node (lf 120407194837147) (lf 8486511163792654336024) (lf 120407194837147) (lf 120407194837147)) (node (lf 1663171) (lf 8486466143189543338036) (lf 1663171) (lf 1663171)) (node (lf 123710025162911) (lf 1130507971483648042) (lf 123710025162911) (lf 123710025162911)) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3293521) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 1008892085552283676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 1117004865827848268) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 8191093036038052151308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 131955757547606) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1026943867457142880) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 8560262135479863541828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777031044682629126) (lf 7822194189957278826520) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 8412697176895033917484) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1130494776001740822) (lf 14564368537) (lf 14564368537)) (lf 9445854497302812360920)) (node (node (lf 15944730714125) (lf 117658213859356) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 9150611980239078457396) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517664) (lf 1130534361105285182) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293463))) (node (node (node (lf 9739988966106397196292) (lf 3277151) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1008922871877861460) (lf 7449747535) (lf 7449747535)) (node (lf 13355938164705535475786) (lf 1044917583901622294) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1812111379) (lf 15301640203) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660497424) (lf 136354743648356) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1098997070630109332) (lf 9150666050922397696102) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 974947)) (node (node (lf 1677910025) (lf 8855247886883911794712) (lf 1677910025) (lf 1677910025)) (node (lf 1126004372998013082) (lf 1116987273641803820) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245066907) (lf 1130514567479771162) (lf 122610245066907) (lf 122610245066907)) (lf 140754267570412)) (node (node (lf 4228128799) (lf 8486276978811053899804) (lf 4228128799) (lf 4228128799)) (node (lf 1892559) (lf 8265105217603160948794) (lf 1892559) (lf 1892559)) (node (lf 15369789635) (lf 1071978764957499486) (lf 15369789635) (lf 15369789635)) (lf 3162407))) (node (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102266259734699) (lf 136351522422836) (lf 102266259734699) (lf 102266259734699)) (node (lf 62128917192783) (lf 8855419057754612645974) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177933) (lf 999889283538255904) (lf 16175177933) (lf 16175177933))) (node (node (lf 46731190542357) (lf 1080989262411497483) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 8855247897879028072492) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 1130517864806744072) (lf 14967038163) (lf 14967038163)) (lf 2056403)) (node (node (lf 118757524684948) (lf 8043735262827291246616) (lf 118757524684948) (lf 118757524684948)) (node (lf 1564831) (lf 8412634130898297126964) (lf 1564831) (lf 1564831)) (node (lf 6241820701) (lf 1130496975964553252) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 53328528777241) (lf 7822257242551085383708) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638143173) (lf 1116994970223198266) (lf 15638143173) (lf 15638143173)) (node (lf 128108474425509) (lf 738665108095631368) (lf 128108474425509) (lf 128108474425509)) (lf 3326257)))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8855392004271011168284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300482) (lf 8412724216084984234060) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407277777063) (lf 7010429357724455305228) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 3424633) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 119860995244116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948497) (lf 9150593986731289870426) (lf 16174948497) (lf 16174948497)) (node (lf 131957436235950) (lf 7969786166841337839658) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136283269) (lf 116558433779736) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577454247) (lf 8265096202707324796972) (lf 16577454247) (lf 16577454247)) (node (lf 123709622509781) (lf 1130485979774369812) (lf 123709622509781) (lf 123709622509781)) (lf 7986798679)) (node (node (lf 120409073901723) (lf 8486529178191163850776) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 8265123228703135580212) (lf 15235375299) (lf 15235375299)) (node (lf 8265145767599913156766) (lf 1130525563669954602) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293453))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 8855464061865049227292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082829) (lf 8412679184486756958292) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361843598311524) (lf 8560262104693537964044) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 3288604689) (lf 3441023) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 126458467762266) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 8855473106447699329120) (lf 14698569923) (lf 14698569923)) (node (lf 13577312604388730732592) (lf 8781695121958818873412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14429659287) (lf 8412490000317058220056) (lf 14429659287) (lf 14429659287)) (node (lf 33539064487979) (lf 9150566939844758159404) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711884953) (lf 1130514567211335702) (lf 16711884953) (lf 16711884953)) (lf 2056411)) (node (node (lf 85837127663781805736280084) (lf 126454307012636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369674949) (lf 1080962874132480052) (lf 15369674949) (lf 15369674949)) (node (lf 140752589668568) (lf 1130517869235929162) (lf 140752589668568) (lf 140752589668568)) (lf 3244315))) (node (node (node (lf 1188963496839159814) (lf 3408225) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 58827831894059) (lf 131952938975276) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1026937270387376212) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 7674755344256643710998) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 16107044875) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 16107044970) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 138003608412254) (lf 1761367) (lf 1761367)) (lf 679987)) (node (node (lf 2214797333) (lf 7896044216647034552344) (lf 2214797333) (lf 2214797333)) (node (lf 4094124061) (lf 7896044232040197341236) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967331868826) (lf 1130534358689366042) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 210014640652382)) (node (node (lf 6375596059) (lf 6862999529118679597084) (lf 6375596059) (lf 6375596059)) (node (lf 1777861) (lf 8486484160886587736122) (lf 1777861) (lf 1777861)) (node (lf 1035953273856082082) (lf 7231754255613330292744) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309863))) (node (node (node (lf 95118293049477) (lf 3441003) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 123157785346106) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 1008923971389489238) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906480301) (lf 1044953867785797664) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980732527781374738436) (lf 6346382606463792283672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 8264979109117012951084) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 1130531058946473992) (lf 16577650839) (lf 16577650839)) (lf 1728691)) (node (node (lf 1269787) (lf 8855392002071987912728) (lf 1269787) (lf 1269787)) (node (lf 17181425840) (lf 9150503893848021368884) (lf 17181425840) (lf 17181425840)) (node (lf 6510338139) (lf 1130525563267301412) (lf 6510338139) (lf 6510338139)) (lf 3293443)) (node (node (lf 10625756950164884619280) (lf 837755299711893532) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15638077577) (lf 8412670172889455689804) (lf 15638077577) (lf 15638077577)) (node (lf 130307766132901) (lf 7969732104954111623176) (lf 130307766132901) (lf 130307766132901)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p36255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec46af400181663e3403381fb0f921f2c3ba87790f5e1e640398001000a00940178027025e34bc6808f9f1a913f060a4815f02ca3efe6978d01008e3c9a7dec8a90f793ece12c8fad057e1d04146827b003200747d58d8304b209f437c86e5061e34740188d7301663e340338d5f039606c403989af0f320c243bc8d2f0f9604840a481fa9f5b1d3c3a0829f05460b147cec20f04f520a612c82df0f071d341c24261813e1ef445487a284b309847c88da100d635cc7c68783014207c40f681e91bb235246af8f7b02a63dfc06c8259016602e40608d1d1a02372c01c808b085210fc2218dc71b7a151c1c4818f08221f04441882884b30364028806b0e821cfc7ce809f04b2096c0c68be10f7615fc3ba87c903f93e7606c80511f591e0e6b9874d1f3a1e0c7d983849f3b35cc0a4815f02ca34bc6808f7580763dd40324f979f2e1ea27bac74d1ee91e0e7c88da10f060c746c982af040e014c6b98f8d1f3a02bc7de4f9d9f2236843c1831d1b260abc1038d731f1a3e740298fbd848a07ec3eb88a70f913eee05684511f7307ec7dbc09f1f6b3e043e44f9d9ae602cc05c80c1017e34746808dcb1b5a00e415f8f9c8f0735cc7c6874d0df21bb46a4805102a60cac16483850f0604bc3d787750f923ecc0fd80af016602e40608d1d1a02372c01c82e70926022a7d9c1ad1f62357c7bf81b1018e34727d8c7410e7e069a7d7c0d9013e3eb63d087a30f4a1dd43bc877d0f921ef43d981fd031e15f40984fab83d23dba7d4c05302a204bc1228fa78f6a220c3ee4fa5825e015c7d1c7af1f43229c3c54f9f82da3c9a7cec0ad090e022a7cdc43f08451e0e06980d90f053e663db82071f2f09147b5c7810fbd098639f8a5504c207c40f48dd91abe234e2a38f7891a30b24195487d917a0cfe457887c84c3234c1308d490e8223447c7833f0e9a1cfc37c86e51ae60e140a982bf1ed606ac00b801d01ba08ec69783111b060c245264f6b9ae606b46af81cb0392036402080c7025e02b404582e70f5e12243ba8dcb0f9203040fd48d38e82293c39f8a55135a069c7b5426194ba1d045278f911b42097c13088d111a61cfc52a8f8f0e9a07b47c98d5f030e26b46b981cb039201041c281ed057e031c056808b05ce0c7422884891b26372c12280c11f2b1f7c04f87810f513e4e3a0873f1f113e463a08241858a09da11cc239003209027c7cd731f1b07443a0873f03a607546af8f891a913e2e10382449f13038c0d54f8785a23e1604f8f838fda3e0645387a09eff06b40d781b11a5e34747bec041010d3dee39f84591ef33c946e3433f867e1d3437686e50e72193c19f4f77859233861068254867f338419f8a60911b1aec3c2c78511190cfe319833f0a060d9c7b64f7581960e127b6c7150ec23da676f873499c30cfc372874f0dea0f7c302433f86ce3da419f47898036008411b47839ede357a19fcce10e821cfc7b88f6d0c9e19343238b2916ae2cfc5848b5916a615a425386610e36173c3b088b9117a1e243c188ab10fa22543a58659067e1b827b6c74f0e9a1cfc37a86ed0dca181439b83bb07622d5c59f8b19084a102c6e34f699ba63da47b68f7114a2141c5294f718dee1b947b84f7388e6111a7b8c3bf09a93db627e8f6c9edf1d0439f81aa9edb1cfc7928dd30e66376c7b683e71b7a37646e38dd30e9e1d342dd8dcb088e16b42158b109edb374c39983e11bb53da67b48f669ed7061c6af4f699ba60b243998ddb0e9e1bd4372864704aa08341f0860a9ecf1be4376832a9ecb1cac09f82f706513d8e38783b909a9148e38785230e753d8610b82190e011e1e3c388a49ebf15cc0fb85b69ebb04fc19541bf830e06fa7adc7150ec51fee45787fa9eb3043c7abc71105da0c427aac7251e953d4e78680229ea316dc38384a510c220fc2664f4f82220722787c70f0962149408884d68ffb1d2c78787fc9e9b1c8c2958f4b8ed63d26385873a907f228441f4f479076212e45d884a9e8b212c45d889a908722ec4214f438e820d541ab82fb04e93d0645087fc9e7f0b9416e80ac9e7b007400f85de80f701ec0e54f3b858a09ca79cc2c304e93cde3af86b9117222ec4434f358b6a3cce44f88a110c13cc638684d49e5f084410783589e5b0d541ac820f1e570b1413a4f2989fa13dc0764f278196019277dc3971df53c962338397084d3c8e388830e9e43036c0904f1f8242007411e4f1d85a63c6e3eb88a70fd90d663a083589027229c4094f1991061ed2310c6190c421c0278bc2ef061d3c563348f138e0a17cc788c74b10d63c3e45088b09e1b084410987009e1711a42134f098d921b4c1608f0788e202b2782c0e109851cf63b5873c90ab229c42a4f0381b6048a780c8a710613bfe081822900453bf616086a49df7119c20f45a199ea151c67e459d8b4202a42ce46e9897612f437f86e9061e3be611a822d00453bde37b86e90ead3bd62b5840b0cca152c779c74b10963bc645d88aa9ddf08541394eed8cca102c32d4eeb913a21a645788689dd30a1c773c74b0fd2223c4594ee58dee1ba433f87568b171bfc37881e703d20ca22a9c58b0aa6116c3af4ee38ad6102c2a84ee18ace1532245c48b093a02b276fc89b1dbb22ec45c4edb81d6069276cced918b2141c6404ed98a1614446224ed7896a12dc0114ed58cce2b7a39ac7030e69) (ReplayFast.packedGroup 6 0x3c0038fa4a1033fc46cf4fd9809e1e4c3db8fd8a0ff11747bd4fc99f92092a83ecf251ad541ee44188169ac335948348d609f6b027c7da81fe9f3b41d46834d958e7e11647928d3e9af31d046bc8f9d1b2941e616086a6a0d3083c834507783de13c40a350758e820a3c13b50739ff2027a838c20f046d41be3d1809e9e03027c2418f010f4141b616086c8a0d70ec477c50698e820a3413c4d6fa03a07ea6a1cd6f1a85419e023820d046d419602780b100e60164831d01b0f35418606c812ea0bf159c256857d0a993dbe7b780dd039d417615d827aa0b71d0482950599f261be4376817320620ca2406c8af1019415e02780b903aa07ec09790419f9a1f320aecf6f01ba3e4c8208d1f02ba34ca82ac4df0b3a3572800c0c7052a4002829c215058609ea3bfc8590efd3f563a5889d115e22b26b7cd6f1a66059c6734d6f82b205546754d439a8635bc0a88cfa9f1b02847ea4f758d861a8a3c3c7871081348e45e884d915e213244fc8a1113d34863d4809e8a7b35547c98d3c85d71d34175852986ce0e02175c741150a1b9439f86f920a20bac6a58f93206207a47d581a71a66348c00b81cf0a5214f418888bd14e622bc1ad82e9101a0d22294c92b204e053467542eba0a23dd449582eb0e822a1437286f90a7a22f4457880d109a14a40778311209e29ca294c5290e7e2b043a68f8d1f2604fc6908ab502de12b42c48ee11aba2b2c2d384630b853dd617590510292057c0b28f8d1f2634847ba8ce89f1b34c48188d1e91b7211c43288c2907b22bc41e45298e7e2b043a681e903e214a46ae42eb83aa1d0454286e50df2054c495853d117a22bc40682eb06be0d6c4e08a73021e0c42175c741150a236c1a482eb05d23e3229ec73f15821d3429e8ae11eb615ec294c57f0b122b2c55a85290b7d14f637286ed0e9a1cec297853d156a412c56550518e9a0e02827c35b05d20d22826c27b1b2d1fbe13487e50fc6226445487db0fde3fbc30782d70d521a72825c71d0b061d8a824cdaf08b636da823c02d00b541163a6837e9f27079c7c950438e7e1d0401380291a2634a406e81c7035141060a8814d1a4522e645d88b91eb540fe6a886551aad16862d08ce8a07b11e42058dbea0772cfc2c48b32a0730b3c1c25037859e1e0a81ac4650159405622c9014a06703147fa503181ba3eaa7bec0a11ef940be81790311a0a06bc6845031837606c4690502f9a46352c0db8d0aa05b1924369502b9ad6075469f500da01a34c40e98d32a05307446b281d303aa35447c98d38a04f0314032477d8e7e3c946cc477580a60ab404f87a50efa1f6c3d087750fda3fbc34482d6a04b0b143a0827704fa3eca811c8990fb5408669c8d2719e2407e0a6812ea03b1f3480dc8990f1d3fb63a0806900d6353c6c281e91fd9404680880510e7e04c426f81ff0b5216742c18d90a03305440fd50178e7e116c80acf251b15404e028809f1f9604da808c0d301b24042405c8bb101540467d58d4ea01f1cfc792500d83aa076c6a54fd78fc63f5c169479991521e62778c6e10e963bc4449500ba00e1d8a804c7031eb6401e3a58ef11171401676e8866a0073fa46e450018086021a7ffc8a90fc53f267e487da9ffb014c7f74fe988da3fa27fdc1d30362027c03a8ff98f42229c3cb4ff7808a022a7fac039010d2fc63a0868717e13e6e22f8f9a9fe71e9404f4ff1840209ea7f7c207048d3e6e39f8f9a9fd31cfc7f44fed9ede0b147f5c01d04f53fa627e85a69fcf1cfc22d8f251b493f963d9812e9fc7034c06c8fab1aa13f867928d569fbf03647e74fdd80a202ec0ab8fdb813e1e843d287750efa1e2c3d98fd980ae001409742d585aa027a7ebc8a90fdd3f5601d80649fa7117c0564fd19f96027a7e7c7f5013d3f3644c87b29f971ecc7e4c8990f491fd63d38f19025d0b563d482d50f031e043fa4fc79f8e35740f18d309f8f076c0ef8d449f8b19545604fbf8caa34fa7d7c06900d635427c6c333025e3e064018f67914e1eba3e0c0511f5d1ec6028802b017205443bcc05704b3027c7c0878a8297220c3e040018e9e1d0412c814b10520b24000829d042a09ea000c2590002052c6c1828f1b420814414831d1a9201446b98f8d02a63d9c09787b10ef21ddc0358fbf1b9610fc7e28037005636f41fa8d009f8b1cfc00a8387084a371c1c483dd1b7910fe102806b088610fc6de8dc7006e0e2400a4fbf905235cc7c6831d1a92054c0288f67025e1ebc3ba87c901821cfc0ff85a90b6237640f88f8f88da168a7b3c0d301b23eac6af48299f1e052c6c18d930406014c000882904b23efc6d682bf051e368403582af1ece3f1412287db11321e940568451013d3f1612c8001051e3684157806b00a607c46ec8f7b1f87027c3d2877d0fb63e2a7b3cfbf1b5a35cc41480c11b963f0c0f68f669f870afc7e0c46101593efe0a58d9304b209f43a78741059e0a74162827b003a3eac6af80691f7e3ecc05f8d729f7f0b1441484511ef602b40f88dd89f670aa40298f869f433e843eb4fad83b604ba7cfc8a70fad052e0008259052a1e0a000cd1d04b23eb46b980b300ce1d3c7d982a1000207c40f681e91bb235246af81b11f3e05240a8814b1f7d3e7e06c80511f1a04bc3d787b10eea1de43e487bd03fa15fc0c7400184b23eb46b98d1d04fa3f0400081ad0362)) (q (ReplayFast.packedGroup 6 0x3434849874d1a1e0ad415482af0a7a35a46da8d971b4641d436181cb1a2617046a38db09a1f02a405381b50d46336c0f6879f21261d346a78d631b12364415882ab1b0a361c83a86c30396343c2e08d8d1a8f06c42d889ba836b336c0f681b511a7234c15b82b91b11234e6c982b51b6d06d66a38cdb03da1e7c84981d1014e013c3a081b51b26357c6b98db71bb23dec034809f0f42229c3c588d31b4209ec1078d8302ca425a469d0931abe01a40e8804f1ef6027c3d188a90fc61ef4050873f0686081c131827d1efe234c0c841b59a8e336c0f6879f21261cfc0da8d911b6a35746bf8d9f068642ac22d8feca15735fc6cf82072126357403481d1009e1cfc04f87a311521f8c134904d8caa3fb67928dc29aff424c6ae806903a202a4053804f0e7e1d0413d8021041e109c6bf8dc30056116c7f341b599b607b43a6838308ba351c849873f036a0bac7f68f25207d3fb684981d1014e013c83a8d0900ce009c7f3c09f1f3b1e84453878b00b506d666d81ed036a1d746b441b588ba351c0e8804f00d2027c0da87a1114e1e5c66d81ed0eba01a405387411b2e09dc83a827d1fce344a0dac45d1a8e07440278069013e1e8c45488270fc61ef466d81ed0e7e3c94034845d03a21cfc3a08d250eba36248268cdd1b5e151c32a8be104ca105420b8341068a1d640da4d258e7e1d046928d689b2b19545f04d4799b607b43cf9093014e1cfc3a080b9017602c405e8d4b1ad235c46b98d671a1635b483a8f9b1aca34966b583430caa151c5f04cdb8f3e343484981d1014e013c3a08d311a6e35140348fed1b2a336c69c827b004234946a482b71a8e3e5405d80b11f3a34ea6a3c0a90dda1bdc30786131a8e0f6c1f585009a4b34348498d310f3e3514054873f0e82029c66d8d3904f600842138d3f0a8e34dc6ca8fed00d20744027874d0d4e1a8c3078d251f2a0aa469d86c31a6635042e085b115753e567ca824699b734343cf8d451b2a34dc7f690931a6201a40e880a9014e013c1578cdb1a921a9c351860f048e1f7c42c87a9013e349605d80bd1a761b0c6a04cdb9a1a34dc157879f1a8a36547f690931a6201a466d81d1009e1cfc3a0900f1a7e151c32a8be10eb20d041a28d330172027c3d188a90f7a1f8c4138265082a105c0dac67300220e2c1c68ef1036a063a3cfcd0d03de34dc7f690931a6201a40f88d3d056a34cc05c81d10152029c027873f0f3e091c30790ab0d4e34ec6a48f251a7e116c04f87a10f46229c45487970fc6349469c83430caa09a2855c74d1fe30b3c1c14fed814e1d04100820704f634e23cfc1f10e9a0e0c0f78d0d1a6602e48498d3100d234dc0f88d3d056a074402787df10b21ea404f87db11321f943cf80a9014e1cfc6928d39040e0d0c13486911a921a8c3618d411e4a114c69f4d25a12607bc69880691a6602e4053874104ee41d413e8fe71a0d34360e880a7009e34346928fed056a42ac85a80b1215e3fc468587db20ea22646b28815214d42d615a81d12167055c7d250b18e7e116c83e50af86ce4112856d0a3049542ae8498d4a9fdb3fb46868d68a1530aa405480a70d4e1a8c30786a9048e428e78d82d69fdb029c68690111ae234940548fed05520abc15b8d671aca35cc7c882e10d453fb68498fed1a95426613d8d64a02307c46b44895915e22543704fed809e403c6b5845900d204b40e880551fe21f7c42c87a90f6e027c83080bd1a860f946b64d7b82ae41826bcc27d04c534966b18d0da126074405480a7009e1cfc3a080b902a234940f88d0d1a9e364480a87831af2364c6bd8d8504f641d40108d0f0396109c0d88d8b0a8e26e26bdcfed0566027c3d087a5114e22643e487b3202135e66c880a9014e1d343a086a305c21b0c13b8d8d0b8236142d88a5714fe09745654d0d82a202e484981d12136343484c8d531a9a41a46bd8d509a1b074484d81510172013c03480d920c2415c3d787b50362229c441878b0f4e1f7484b8d0d1af1425e027909c9a1b054405c81d1212e34348348d111af70abc7d24d2582a202e484981d1009e349484d90a31aaa368c06c906120ae1ebc0d681b1114e344c3c58059200200ac6bd50a383a234940a880b91aeb0ad47d24d25825a424c0f9815101720744053804f1a9e362406c90612146415c3d98d0f035a06bc44c8d25102a3df46ba8d850562429e1a1836c9aeb09f402790750526361c6ba82ab00560b4402b90a5a0361fc2851d0931a9e01a40a880b903a2029c0278741036207ec3e587cf0686220c6c2879d04ee09f401380728f97036403487cb0319428612c805ea09b029c3a08201040e41323e5c73f0f7e1ef444c88a90f661f2c098909f83fa137c2d4859ca13b00ac02b4fe7804e3f9a84cc1510172424c0e880a9014e013c1018fa51fb20adc42c8d5f0fbe426284dc15101720aa47d250998492183c3534fe7836201ca6d6cda120d2360a6bcc1d10152029c6bc8207055e027c1268fe70c1e1a9c6d6509782a202e40e880a9014e013c7d2805705520abc15b8007005635e412490750c1e1a9c6d05095809e0162849c1e920a1424605480a708b63764847c62d0d4d423632a8dc2a1171f2c0fd5089809e00b402c50158e7e4052843c2b91b41421639f8f251af9420e2d884829fe3029c3a08f8b048a3fc46b24fa5809e3f6442c87df048a) (q (ReplayFast.packedGroup 6 0x6d402c81f1178e07bc82d8d790f8101660f99093036a416c7d781d10152029c85e8059178e07b400082b31aca34e47f18151035e063c3de88a9211506be0da905b00b242f405380a9178e00041598d6503da34e40a887830efa42440f990931f5e028402781ad217206c46889001008235dc044802b0852015c3c588a7104a1a4c20a4059a17a06d484881f32126416c7d781d1009e1cfc04f87a311521ef441381af03da000402c818f0022036469c8f25215234fa02cc73f1e4a1e0c21f9093036a416c7d781d1009e027c3d188a9104e1e84453878b03e615246998d6b02ae016485445498e7e3c940d69093036a416c7d781d1009e027c3d188a9104e1e84453878b03e61e0c0d88d3502a201648548d1520021ec46be4059809e00260048058887f06b484981b520b63ebc0e88d651a7206c468890010f6235da0d7c7a31152209c3f187bd1f5e074439f81af0322063c008843f068636dc79290a91b5d06be0e880a10e7e06b421f82630a9235a479281af036236bc6948d130caa010420a84290111152639f874106862f84792875d2119098e6b98db71efe0d0c13e8193001e098a21fd0811b2d099e3d5809e841315b41a186550a8e1524009826704d2104c66f875b06ca0822203cd450a8e34fa0f9c1b503a202a4053873f03e607c40f78407178e1e3c6838f25211e41241a18d830f9610fa6c1cd4908b634fa3e5c04f0f95341e82d908f1af12f1e5e382b10566423c6db4bc7a0b6365c847907c8f1f101c0f981ef212606d482d8faf03a202a4053804f0e7e027c3d188a90f7a1f8c792908f0ef61e3c0c6800f01b209a47df8d488f1f07cc203877b0f4a22643d987a1114e1f240f8857b03a21cfc0c583431b111dee3d088a70f9206d482d90871ac9101e0f981ef1a0e42f4203843fa16235ca203c1b520b635e404e8187035a1e0c8498faf0142013c0d781b1080e116c8078d3f1a5634540a890011efa35f413e802b040a098c3f288990f1e0162203c1b1013a06140c387411ef23dfc68e8453081a101c13e82951b962f1c1338d83087e1f9444c877a9af31df422d8da09a0f07cc0f881b520b642f46838d1fa0fa4272683c1f303de42f40c381ad212606d482d8faf03a20284027873f013e1e843d187a5114e22a444c87c90f7a1f8c41387b30f823c946838d73202235ac00986550826099c214807104fa02346854d07830a061c0d681ef0f06424c0da905b1f5e074439f81af0362341c0a890b709be16742d481fe9a0f347c68390011af11f0684981b520b63ebc0e8804f013e1e9444c87b31aca3e0c69c41f3a12606d482d8faf03a2013c84f9091209a07cc85e80010566027c3d088a70f9242143e08d45203235c23e0d085036a416c84f9093209a07cc85e8001056642447d781d10e7e151c7928d6b1a7e05443e05085a12606d482d8faf21220744027909f209a07cc85e80010566027c3d188a90fc61cfc0d681872186061c0d69093036a416c7d7878321220744027909f209a07cc85e80010566027c3d188a90fc61cfc2a38f251ad606bc0d88d2b1a2a40047be827d210941360da909120b6427c8498faf03a2013c39f81ed21760d0c158809f21821e8c45487bd0fc642f40c6800f04d242fc8268dd8a12302a4053873f211e41fc8488feca18306b40da905b213e07b485d82b10686424c7d781d1009e1cfc04f87a311521f8c85e90c11bb2430e6b88f25035e06c46e18d2d1a3619547be827d04cd430685d90bf8a8e1d747bcc73f1ef142f60da80a9014e423a85dc73f1b6a3c942a38daea13f1df42a38d9ea13b365c1598db69b1340446c48151213e42da69ac04f1a0e0594800909d1a69421684981b520b63ebc1318267040a360c32a9084a10342046d050b99aca06bc6934d799a72341c69a8f7d040a35e285bc04f02a204c240bc04f0417027c3d38883102e0db2104c20b041219cc77850b5836a416c84990ab85d640fc6af50a98caa105a84cc75d1b8d421e0da905b03a207bc80c8d38a1031d746cf507d8562421a3e5c1510f953c062d88f00a0af40446b8440fa03620d2009c2b1068600440098193081e09a27f2c15101b222647f2501582a2415a7c1c15120c136266da81ef1a7934363d0809e99b71e3c44c87f105ad1e7e7cd8dae848f013c02f41b58e9a336c0f68383048e358c05c90931a9e01a468681d1009e1e7c6c89015013e1e8445388310152029c0da86a30d521b0c8418d8c848f343405480a7036a1a9c307879f2126013c3a082471aba35c403480b91f0641f46d590a90402081c6c4507d8152029c351873f0d8637247e4cf2508a6370a7c1c1d1013e1e9444c87db014e1d047ca8fef2101362613d8d9e848f343405480a7036a1a9c307909303a2013c39f8741048e352c05c8d891f0609ec0108201084e3e540368d569f073ebc6a88f7b840e3e526c4c73f08b23f82123cd0d0152029c0da86a70c1e1a8c0e8804f0e7e01a41238d891ef63e5422c907c9ef702ec05e8d670d8635b26c4c0a70e8208041039098848f01a468680a9014e06d4353860f0d460744027873f0e8202e479282470402081c13d877d08b235fe7e4809e848f1aa47ca824708aa11643eb8dbf114e1b0c3f682d71b49351e04f8f8305ad2f761a18bdc9a1f1cfc22c8f251b5d343605480a7036a1a8c66d81ed0f3e) (ReplayFast.packedGroup 6 0x164034804f0e820aec83a827704f6346c13e8201004e06240398409030a00523c7c16520c235023bec49501591dee0b281fe8eeb0e44348c0c7089d152622f8499819e02b202cc73f1e4a0162206c6870d122fc40c38a42835f00046db4189804e01da02cc547030641fc0ef80691b8e01640c48d99035e36bc16482bf031610320d7c547030642620c4c0590306151c0d740598306151c6e380591b320acc83f81df00d2013c0c4809f031702e46b541898306151c6e380591b320acc0ef804f0f4a22643d987db213236bc0c4818b1b1501660c185471b8e41fc0ef806900b202ec0588da520ea3452206cd8b0eea36920d7cdc7058a1d746d7418b863a101c7c18d6a80b3013c3a0905b04f6362c10782b700b106260278f8a83071cfc792818b031201a40278dc3030611940d782a505820b2c16682c71b5636446da8d9f0176081c0ee8499081a1fba24cc04f013e1e8445383dd0f16411c6dd41af830611940c58dc3031201a400486a30d8636ac1318d9f031e0a9c05d86a70c1e013c8478d91040e3fbc7ca87db081a22643f282688307062c6e18069009e372405e845303060a9416582cd058e36446da8d9f03ba3f0a0c1c18b1b863724229846f0306367c0c781ae887f0b5c78d8f8a835f1a9c307818b1b86114c05e8069009e423c6c882af1ef5060e35186a90316372405e818900d20024027874f0e82416c13b827b1b2209f410780ad05c636ac15182a905aa01e40c189b0831f074c6b8418b8316063c2a3873f1e4a0b1c16582c1054a013c6cc8da51b1602ec10383dd1b7200b402d878b114e1f5c122418b831e0b3485d818f05960a942a381df00d21cfc0c58f25035d07ce04f87a1114e20c424041af809e36fc6c580bd08aa3f0a0c7c5470012013c0c784650d461a9c35486c30c1e098c21f8d991b4a02ec15382d70fe222643ed81ae831f002439f874d0e9e11bc35186a7031e108c2138391015a1e7c227418f88de1a9c351818903e6063c2a381df00d200243c7840701b23cfc3a6874f0da6369430f82a71b16081c7d48d6a831f151c0ef806909321a8c0c787411b5e36fc6cc80bd08aa416c13b8d8b05c240946d2449980d205fc3a0845108d636bc6df8d99017a416c6c590251b4a41d468a8d6b039606c44d841f383e6119435186c3215d10fe39f849884c71d3c3a0827704f602b4107843e83e71cfc0c582b11e4a151c0ef8069009e36fc05e8455013e1e9444c87db08de1a9c30781afa11e3fbc6c5418b8a8e077c034818b031f098c3be418b9b7e11540d74189830e062c2a481891a8a40546b84189830e0624034804f03e61dec2398691054a0b0416682c7031e365c6878da30162009c140907300e51a463bd846500121cfc351869109331264211477b83e61dec16690ba8ef71d3c348873f08d6108c21383910f56113a348c5470a92062c0c38407202a35aa2a4c1870312013c34885491b6a0b3418e8d910ef6119435186a70d521b0c30787bf1b551dee00482cd009e372405e877b0f62370a3bdcdc900d2114c4c8877b1b3d26466e48453080a01a40bf874f204a36ac83a8d1b0896072c21889b28a9301a4004874f0e820d0c6cf905b058e09dc131827b1b22370c100820f056a26442a48dc89323013c05e84531f2a1f2e30787c188de1a9a348c04f0e7e151c0f990bb059a0c7434884650d461a9c79286a90d86183c6c58da50f7f02ec15490ac8d2307cc85d82cd0012151c0c480690d221e3c3d8c46b015a1a8c17287828f1f36fc22a878e8d2307cc2a3818703121a4484f845504c636fa3d5c0090e9a1a8c05686a70f3f031c816478f809e36bc6df80bd063a362c3bdc2af1f851d6e7cb809e89331264056469180121cfc3a7869108d6108c13184271b2e0e44166844f015a031c3c1469180d205fc3a6874f0e8236646d78dbf058a416c13b80bd1b1609f47d98da520ea0b840e5844b138617044dd8479136507ce2a3818900d200243a787410686427c82d82c704ee09ec100820f04c607cc2a4c4610d4602b4361843f81920a8a131c741058e09ec010873f08d6109a0f9c04f1b7e362c23780bd08aa0ad4353860f1f2906be02787411b3236fc82d82c7017a06ba0dac2c704f506be13d8d8b041e0ad402ccd7d013e00ac7ce4009814e02a48498009017602c405e80591aa634246ac8f9b1eea42d20c7cdb51b62344c2a3879e80b3002405e80b1017206d482d80550e7e35946858d6d1f3635ac85e8d730caa01641b381ed20ae34cc2a3815713220f940bd4059801202e40588d0b017a35b47cd81b520b6359485e8d730df21bb46928d7103de0ca2004c1b50152029c39f80091e4a423c85a400983e6424c0da905b1f5e074405480a7009e1cfc3a0805903e207bc5e390bd00123c940d7818f0f7a22a43d1809f1b0641241a18be10f961a446b9418f831e064406c83431a7906be05380a9036a07c45e3909320b63ebc0e8804f1af21dec04f4009a17a01640f781f103e6424c0da905b1f5e0744027873f0e8206bc0048f251b06412406c834317c2064c34887bf1fca35ca004c1af217a029c05481b500b207c45e381ef03e6424c82d8faf03a20284027873f013e1e843d188a711521e2c3de87e3104e098c792843f01b2064c1a18d691b5e054400490a8887f34f469f8013215106be85e80a70152)))) (q (q (ReplayFast.packedGroup 6 0x13c009836717e60c74237800104c6345c159809f0f4a22643d9846d0307013c0c1426380d2013c1c582b3013e1e843d288a711321f243d98d7b04c50e2e0278d0f1aca34e47f287cc868b41040ff42638ef634ca009c01308da098a009c18920b611bc68f805900d2013c39f8741013e1e8c4548827002633746cb81af1e4a11b46d78db5032319540c88be1082a0e2c1c6834506821d64216842f1de1004e0c4905b08de347c034804f013e11cc02c873f0e9a1d3c3a080130eba345c1a18be10d0e1a3c5f18bdf0c461b2268bc46d1b3d341e0ee8bf284c707740ef8db48313002437c86ed04c60cac0c484f10f7a3fa468347bd857e000483f845b200615247f48dc289e3114423984f10f79062613182bf0012345c0c48d1d0932363268ec1891a2e098c15f80091a3a074c24c8d6c9a3b098c68b8d3d1a3a000269ec2bf1a77002469241899a2e098c15f800900b21cfc3a6847309e217040c48d631b2216c464d8f3f0d46327434380008313063c15f800906ce062469bc1af1a4b3cfc3514d179a4a345c0e9818f08c635b268bcd2504c611bc00080691a2e11846c6418d809e063269ac1b11371349613182bf001234943eb818e9a4b11cc131846f00021bb437c800906560164034804f0e7e1d3468e8d631fd205942e08d910b62326c0ff86931f6d34760348d17809e0adc04f87a10f4a229c44c878b0fb634740c6c16500ae001c1224189856e01a4027809f0f4a22643ed8d1d08e61d342e08d17031a06246cf4d1d809e09147c582031ac1345e034804f056e027c3d088a71062016439f85b119361a1c841418f83be063a68ac2af1f15343e6b2877b8b621dea685c2c11ee9341e228873f05821a8c79286c31b9211646df4bf59152209a3f1c2bb01591ef639f84551f911e7e027809f0f42229c3c5805b000e3e52171c2e30159064685484111b2e10c40c28d1280271e8c45487e30f7a07740348f790f3e004c3d188a9104e1ef40ee8451014a01640348f790f3e10441a18429085610c40c88dbd1a3a06b45eec0450111101e239874d0b82016439f87411bb235cc3cf85b117b9098e37c86ed064d0166004805904c6101c05780b9017602f46b48d67057e35b440bc4630159101e3c184070e7e016400488170b46169c5fa80cf0fdd2fd63a68208880f1e0c20380590012205c27882bf0931101e203868304c61cfc5fa8f252091101e39f80590012205c2d185a704c606bc203878297eb234c5fa44f18e7e168c2d386f90dda1d342e184f10655337e04f8fcb02612fd602c873f0012205c2d3826300d2013c7f484ef1a7a36cc0ed815921412fce0bf81d3201a0c746b44bf18a4e170a4c8cadb0d1e2b7a40bc46d00b11eae3d5868917e91eae3a08bf117e5098e02c80090df21bb41b38263015e02e405d8d6708da1eac3f7c2bd01591f966b281851a151ec668b81851b35098e80782628d231cfc213839108461d3c15e85490d2202b2131c1dd00b20024027873f04c611442d385a309be16a43d88fe909de34fc6e080d902b204c43d788a70f9207fc6b547b180b2098c39f800908a2168c2d485a703ba015422d87e50f2e1ec47f484ef0f5e229c6b98d430f9207fa3f2c00906ce1be437687aa80bf017c80e81fe8f631cfc004846d0b4e137c02787b109de036409881591ba51ec67f48d4884c7098c158834300d2077440b47a988c611c46e542638e7e3c941314409a0c601da131c1dd00b2002420487b104c6116c6bc8fe920b6360c80b8d6b21361f946d242638f620ae40ee805900d20024027873f013e1e9444c87b304c6416c7f4846d1a72169c06c84df09de04c40ac8d9c84c71ec402c87a90fde01640ee82b900d2013c04f87a511321ecc1318009009e1cfc7f4846d1a6e169c06c84df09de04c40ac8d8e84c70ae4027809f0f4a22643d987a1114e1fb4004873f0e82098c05585a709be3fa42778cdf132209e413e82d093231e9444c87db009e264266fc04f1b5234ec0ac813493230804122426380121cfc3a6846d0b4e168c13182088fdf016400487e585761f5e39f874d08da169c2d180ad09de033c2e147a9857201a40ee80090e7e3fa423687a91a711efe23185a68f630164204836700121be43768da120b61eae7f4832e8f53169c06c84df20251e7e3d288990fb6368482d8d9306ce234c0278dad04060912204c47108121e5e165908e88131cfc00484710b4e0774204879f1fd213bc3cb8d851b3a34e40ac8fa48f3f0aac15a8d868f2f1d343a782c70d461a9c30e82630da5102639f84710b4e168c203c74d05821a8c361820989de170a02cc73f1e4a01620c1cd711f06351202cc059030602e46b84185857641d20c1c18300b237646e1845b00d205fc02781851b6a06246cf82b30412364418e8d7102ca3f1c7ef84068413060c02c8dd90312367c159818d80d2013c6b881d31f850626034804f0e82416c1628d9104f60adc10082450fbe21643d4818f013d06160c180591bb2116c034804f03ba0ae404f87a311521ef43f18827030a416c6cf865506860824134800f031906160c180591bb2116c03481dd009e0ae404f87a311521f8c6c881851b3e19541a1820704d1061602c81831bb2116c03481dd009e0ae404f81851b56062435986b11b920f9c6ea41898572351a0c2c7a311521ddc3d088a70f2e) (ReplayFast.packedGroup 6 0x27c3d288990fb60e341268201040e09ec678438d85821f2a12fc13901d9096e106823a84130b1c35341af80a609320c5c3f50899060e3d3809e82bb14ec2e1414d819e3f02099c0cf102d02c62d88c9a80b3002467580c119ed004e0b680648013002402c80b102660b2418e80130f0640340a684690719004e3a6838502ba0164099800905920c7482d838d00260534238800082bb0164099831d201a02c2009c0b100260bac81486552055053639f8741001206ac0698fb1035a3e4c058814d202a078c6b8414d9a6607646a241338162004c00486f90dda0cac7c98d4b03b23fa46ae40b1a01e016400982eb00121cfc3a0814d20b60c7409984070316060c7d881ab016206b4069838b0d221954000413380b20534164831d20b604cc3c1873f0e8206bc00481ab01a63ec40d680592062004c17580550e9a0e340ae90590d22073c159825f04b600044b08933071611c404282e10b82256c4b2903d12c506be0048013082a35441538d5308de3492099c14d0e9a06bc1c2873f0e8200240d580d31f6206b402c82c9063a416c027838d02ba1a44052845100d63eec04f81331a6506be02c814d063a416c0098d57082a3ebc6988157035e354c7ee84510f2d06be009804f0e7e0e2c6a58d5908a6027c3d087a5114e22643e487b303fe04d42d485b120a9053637c86ed029a06340c1c0b90026352a0a6c6f90dda05340c1818d9f260caa0c1c059012e004c6ab8d4f05520abc15b8d531aa2357c83481851f220e2c6a58d4d1a1209f46ac81650056425c2188408829b1e0c02c80130012013c37c86ed057e0cac7c98d571a9e352c036814d013e11442788d3b0f7905363d087a5114e22643c587db031904ce02787f481ff126c2e140b1817202ec6b34059a08a004c1758009009e1cfc3a0842d00b2355429e81af0356410c00f80dd1a520534058806b056619546d7842708a2117c23484071b6a078c3bc40b180b202c415d8d9680b310b4004873f0e9e060c02c905b057a0e342a4841508e6108c21387750fdd016639f8f25085a234c0c1801305d60024027873f0e8210bc7c98fb103560e340d680d301ba0aec02c85a709be082421f86551b1634fc695820709de00a40a68dc102661ebc3da88a711061eb43ee80ff049a131c3098db907c2371221fcf931b3234e40f087588413013c6a48da11b2607847cc843e80b30aec009805909321d643ae82088eb31cfc3a08009035603740698f9300260bac027806d08b619546938d39029a04bc3da88830f4e027c05c8d648933004c02c873f0e8200240d580dd01a63e4c0278da11bb210fc035907f0f6a220c3d38499013d10be00980091abe105415d87d7085d126605c8d72871b1cfc3a0838c882b004c85541838932060c055842d20b610542a446919a7240546b2454980260bac0048d591abe152481f4183802612643488059015610b4004873f0e82234c3ac8f930356007406980dd04f63c940c18461080d1d662308d588d2302ac00982eb00121cfc3a084630f5211a46ac8dbf0356195400e827b1b351266216801308da0164348905b20fa105424c4691802611b402c842d11a602f405580090e7e1d0424c8f930356007406980dd04f63c940c1c45100260bac027818300d6027c3d288990f6610fc32a8d3f203e34aa21fc04f087d060e22880ab009e01540c1806d013e3f2c8104499817a1144055801305d6013c39f87411abe3c9481f8d5720d2061413b806d1a9a342413e809f005610c47fc8076887f352480f8d2e885f1d746ae442d858211bc69d44159f261be43768328871b3ec40d580dd071a02b2203c0b9017a35b21c6c0c7039d0e2e2328d0a8163004c004873f0e8235540588d968307004c004873f0e82355c6cc80b19fd606aa02cc1e103ca35147c98d5c80271e0c02c8013017a02e40578009057e3f046b64059880e016400980bb016202f41c5838d0e7e060c68981af1f363f146d741838e821cfc02c8183080f004c05d80b91ace004c05880b90fc90e3639f87411b4e36c46e587b106862f8432a8f251b7d0e2e1c584651a1641121c5c013017a02c405d80590e7e1d046d38db103061ec2131c04f087d082639f8fec83231acc16b401380261e0a0c4c73f195e1a3c6554183868629f2009c0090312416c15e801308a2060c8478209035e116c24c8190841341fc1c641918d2236fa0c1c45108ae114c3cb8f7880270624683801303120af482d80690012013c0c1831d0322423c00082090566027c3d288990f6612641314209801212646cd419180d2013c0c882090566027c3d288990f661184131c04f0f1e35b20c1c01303120af482d80590012098c847838b0306101a1c5c4991b61098e236846f0412098c3ae838a84c711846d8420988de11846e5419188c2366a0c1c75d015a033c6e540138312341c00984730312416c004873f0e9a064418e82630f2e00040c185a70412168a0c1c069009e367c0c182b31fa1098e0c8818900120af418e83670026416c1318d368323004c0c482bd001206443cb84070fae36d2203c2bd20b60e3602c80090fae0e2e39f87411b3e376479283431b2a370a0c8c069009e004c0c482bd178e027c3d188a9104e416c02c873f0e820e341c58cdd1b2e06bc79281911b5d0e36009879703110e2e2bd875d080d004e0c4905b00d2)) (q (ReplayFast.packedGroup 6 0x343e33f844c9a1b012c11d8239004204741e64d0b814a028c3514d098a7616f2683c0e905de068a680c1e1025d33fe25c858f0ab933f611c823b05e20c4267dc7330c8133de0d181a701d61572132c27f040a09923adc06900a60ad40ee875a99eb1894315870099e70e6c1cc870099e33e840d74cef85da3c8a676c2e719d71dbc1c04ce988da0f6a3fec7fd0619339e0f680ac99cb1e2c7cf879699c7009c21b909520c601d266ec7950f7a120a5f9c2c10d820b9a5f1c40102ed2f861b980ac97bf0c4411e4bc783f601ca53ec2bf03e204ca45ac1f1116925961bd875692c314842588f6291a711c445748bb86420c6438048b78552184c3588696916b0b347834897912e1e5a459cf0d047507f62d784e103fa410409848b18552184c3588f1d035d22be16686a4915b1d4c1c248ab9e5e08da454c38f07b5229e26f860f07b52286786823e913311841ed48978fba1ec4199489389361b4a447c2cd110b11bc056488389261b4a132c2a71fae0992440c6690f5121ee40c86e08f3b3d9c3c741fb8f3a1ebc0fd487985a2218c3f84395872a0e4c3804877a12a21d67d1878e90e71eac41085b490db05443c7486b828e0cb63958326864b0c94379832c90cb1ccc19a4863a036016a02fc04f00bd216e0298f9490b3014c6bf42638552098a42bc1131dfd214e05e847e90931154841484785560b5a422c06d2151019e03390649083011c78f48398e823cb2417c1d5216d20b60ea909a80b7013c02d405d809e01722f8c7050be10916029824480ef019c03b426580d609920c9c069032501ce0338072882701b4209424980a60922125c053049504de028813682630144098413580a204d2097c051025d1046036841080eb019c03a430d8e120c32267c707099d134e38384d289a31c1c26844cd8e0e1332134c06b04d1105e036841689971c1c26545f38e0a17ca2f6c7050bd917be38285ee881b1c2c206482b91422112414c8a110d51ea645787a88f8722bc3e14827913221da403c899100d20964538d0c8ee7229c3b9481d914e2092408c81d1021200640e88008fd720743f547c7903a1f1a410c86510c5206e432885290332194423481590ca2102404c865105d1f1643287c48feb223c44047e9911e21d23f2c88f10591f7e447886c8eef22ec3bb47db917621ea3ebc8bb10e51f5640d88848f9f206c42d47cb903621223dec81b10711eee42c88788f6b21643ea47b39106215a3d8c88310111ebe44187ce802b22a400a47ad915220823a5c8b70e951eae45a874a8f5322b43a547a791561d2a3d2c8b30e951e8e458874a8dc3225c370477791261b8200ac77700291dce3b9801480af02e402780568f430d0c0ee82b106d91e5e0298d148f1f03640288fac8a471c8c291473d8e161cf2303c70d0c0d0c4e388831286ab1d041aa47378e161cda26bc70f09ad157e39f855e8ac31cfc2b045638e7e158a2aec73f0ab9181638686048c1b1c3430646098e1a1822305c70d0c15137638784dc89b31c3c26c44d58e1e135226dc70f09b50c463888310862b1c4418a47398e161ce21abc74106ad0d4e3a083528acb1cfc2b2409f880a027a3bfc7111e2d00260048d008ef7002467e4775801233ea3acc00919ed1cee0048cf48dcb00246794691801233c22d0c00919dd15260048cec8a8b0024675453d8012339a278c00919c912660048ce8887f002467f40579ade015a02fc5b300bd10be44787e8882b1dc43ab440d8a561c8c39b430f855602fc16842eb8ee20dfa126c039204d063642c8818831702ec8594189856a014c0ee90a71f161f6c44c8814813f1be4376818d013d06160c482ea8163160c595409fa0a20d9c372873f0df21bb43a687410656027c06580b120d206147c8824d061e072c1708019002601940c5902f02e21cec20682eb141a27fc51689ef148e29242a385450cd60d6c804440d881a1cfc4dc440d881626ca058c09f0dda1be41958415016210ba0c4c73f031210fc0c3840d148d10fe3a087aa831306243448ca8885f072c0658013205e270220ac0cb0dda1be419584151fea004c0e44415a0a207b415f80cb015a00e437c86f5052a409c10f813907170f3c01140b1a0a21bb437c832b03da3fa40e5809f01961bb437c832b0e9a1d3c0588d4b1aba42ac684838b089635642e085b108622824009902e8163414404f80cb0dda1be419581ed057e02b405884151ac9063e40d882a8163414404f86ed0df20cac0f680b120a21bb437c832b03da0afc04f80cb015a072c0c784158caa11bc41441b1807a3c9a009c03b0025063e39f8d351a2102c615f80cb015a11440c7806d0a8e102c6c88d9f1a36014c15781b101663fec7dd80250292019204fd051057e1bb437c832b03da002439f8ce919d6027c0c28f910396338c20a82e105be06c405689b91386168434384711a01027e82882bf0dda1be419581ed013e1f5c8288009057e16840a6800919fa33ac39f874d19ee17040584415a0a200246758ce9057e1d3c0e58ce3082a06c42d0813319ee112c2188a0c813f00246748ceb03a6027a216c493088d10560048ceb05d61cfc0e58ce3036228b2204c8a70f75027e0048cef19e20abc32a809f1a01062e3a7818b0895101e00a877f0fbd0e3600f83cc849b1d0482e409f80da014c004874105820e2c67b805908a6) (q (ReplayFast.packedGroup 6 0x19a2abc0eb0aad43f610182b5048943ee146860121f3083c11d50f78966157a87ac1eb025506fe2b681bea1e71c041ca90f18bba008a7b4c7151ed21d7a877c56f0a2234ca876c76f0d9d10461c4842b08213ce610a8f38a1d70ad442c50e9806e17ac1d4469f935a26f411189ae8d3b1a74055869e9b7f171c7d886891b7d1b9e37786e70dea1bec7b090e7857a0952872c045010d438e284850d0a1e316a870c66f0bd9437e2b484a709953e2e7c585b8a1bb15640d24bc781662f1a86dc4c30e01436636282e6a1af1cac19750d58c0a434e37d84da8c2b1a2430a50d1840e216a7fec2af1ff938160aa81d503fd1cee04f873a9bc738142198de2a163067485850cf8ad24042866c5c90cc617ba865c5d50c0d43263b790869b0712c46c150c78e2a1d7a862c67f010a113a2f9c2230ce217ca861c6750c0943062b3900aa08f1c8c82350bf81f2134a85ec4a5099537b60ad8dec9c83054c6f24de79bda053c6f3416182ca05840ab8e409f4f06bc7d38136a1771c948234d9d8cfa08c46ce8f22a17303e46e150b78552216a85ac27b21630bd41aa50af84060adc0d750ad88fe218e4318834a157188c67050a9814a028c3534fb983ae3ee22abc5570355429e2a38192a1430e7c380509f8ab23bea368c2af035d1b3636687530da1427620c8d12a1370f2c023860aa133072c0e780dd03554246235839f0841423e0bf84050ac142363fa8850a117101432b50878e821d5a842c7170e69420e3398438a10312c483fc72b0e01226644c8402a0fb17242f650758ea60e0a78ec6610afe3c7436d86d920e7195c43e875e80030004166869e9e3b15fc3308f1d20c541a62f786db099936e62b78db8a0cb072c0e48041011539762ea8e5ca0c7159c2bf854aa0c31a142e78656a0bb19fc042829ea0b30ec41e18022871b005c1c65057808a023a82ac67d0ead41361ad888ca09320a444547218e42411e3b5873899e333c402d50459076403642184e49cbb191c3024e338cca4032717ce5d1c6610ac7174e5d886210cc72e50438ed60e02439c47910e541067c585b69b3314ac6cc4f498a723d22370c6e1207f2054265503d899a20543704db59b6a045c37f902d8a6e135a815c6830ec140a63d4889d204f1c5439a50258fbe1ffa810c51f1add407e2e485eea03b102c2a550178a26404625384cca01f129428484cca01b172412e840b0cb9400e3d287850d71203e333825d069619643fa880e911b22343d24ffb8f4a1f7c2f64ff98fea19626a0cd410cb13fd68038760868f0d741a34fef8cd61eaa7f6c57f0a991e1e3c384cc9a97352c3d14f4b9b36132a699c7031a6514be391852f1e953fae161821504a93fa68448fe59f4604ba7f1c2bd19c13f7e25883e109a93f5e333868f0f523f4645e8fbe868f199c12e87a710160d1a10dc21b043a1c027e5c0cf09413f266d984269f8f0ad40f28ff282b3056409a4e799cf63b0c2d88e789cf716b42d98e7a9f8b031c147808a9f8707a41a881a29f7f1c6c3b04fbb85760a3410782729f67007c7bc8ed702453ec63348dc49f5f22e444d4fad87a2008a7d4c4b91aa53e762e485f09f3710c42158e209f331aec7cbc78511453e5671381591c21348e691854c84cb19541324f91808e049a7c5c8210f553e0e16280ac9eff035406c8e1299bf014466f4f7b8096008a7bcc5db1eeb1ca43804f5185be19fc03e829e9e5b0d4479d4f27857a0b9a78fc65906ce095c1a94f1d9036230c42887f50d0e195c78dc6d70ebd3c5e14c8f07818e022a77fc36f05ea0d4a76fcedf0ec5376653a8a770c7629ba6eac42b0b69374e3a48dc30b0620ec6e5cedd0ebd1cf629f873c9b8f1d246e34dc98e9214147a84dc78a5236e26e2c5c70bdd370e2528505099936fe30b87d710cd36e62528db89b7b16dc6ddc821118536e6282904b099a20fc45f4db7821e0c426dac11706211d9e3b387389b6712e42af412b81ba068a092c12b002e04926d8c6870ec11f0e3e1885e9b5f0ee426e4dad8df618126d5c4b31ec5358e3fa8d629b5312cc26a4da78ed61d5a53ec5c30b7e0e1453e83809b4b17b4414887e9b4719d43694da18f4a1e1435f4d9f8192022a6cec6fd0c15366e40a87aa9b331c8c7a44d978afe36562b385b69b2712cc26b4d918ee2170a6c7c3b909b5363641e88690bda1b6c2654d638cc2358a6c5c4b309b5362632686049b0f02140e74d8585de0c426c1c3c509b535fe39583289afb0efc6bdc4b109b135e61df84dc9aef1dc42dd40ff8eda03fa6b9c7a50fea19726b7c4b109ad35b629884d49ad70f143054d698e5604fc1944d678ee2359638887569ac71a1c32d4d618eda1d5a6afc771070135663e287aa9aaf217c2da4d558e5604fc29285009aa706742af4d51877e3cc26a7c57f0a9d35364278d4b907e13326a4c3bb089d351e3b787569a8b046c26d4d438bb2175c0114d418fb61e9a69fc4730b690b8e259855c85b70b6c1714d3d8dc61d5a2a8c5690aa134ee08884d69a7314c42dd4d3785c20e1269ac7a705d2202c1a54d339faa1cd2698c2ef06a534be174834a9a57083c13a4d29823a0c52693c7351a4b227c43f4551894e154268fc06d08b620920ddc017046d01ce0dd80729a3b00b468bc0bb00b5082e155820a9a2b0b0436184650d41344e2cc84b90ab934460f380e30345) (ReplayFast.packedGroup 6 0x3d1413a445f97062ba45c28b890cce4892211c6750846109422f846b21da475a915c27524530dcc1a95227963a159c58f52258afe488a50aca150ace15b450b4a15989215cc50a4f359e6a409a911d1e310fa483a81fc6710f5121be81f886ea443129c90fc4a518f128a62bb8a28a43b15a42ba8c14a2ab03e42664f458bb24552778c71522d215fc2888f451036213431988c310be20263af88090b6917962f28ef0a43715a42b78c9aa43319bc1d18f4aa42f03bc1864a298ad215bc5145215917a483a909c8c3241d48463d58ef1102a0c0c266520f8d1e1c6c3af520d894e3d2a905c3a31b1948260bf9148a4070d84901520781823ee2902c5690ade2e7a609c5690aea15bc6095203844623ba900c8291b8947fe24d8d08a393472443751fd85ea3bfc1b7872523f73ce419351f98b061d7a8fbc725064d41b683686d2a0f341e43694441833a157c37d86ff1072182c22081caa3eb1bf441c51f38e520caa8f8c55b0e013d2e3838f4aa3db1c1c8f687aaa3df3bfc1b78d72a30f461c18651ed902a44628f5cf3f070947a63478bbca14f125c3644d739e72446a404c4730d061b2221dc3a30cca1c1c3d587a31ae62024414843b0506429a850c39d2141479e3d287f523c54796283851118f5476633191d8a3af008400d91d6a3c7173c3478656a3c3199c3328ae6a05718cc81586c8a2b3126c3645129a25245628efc829214d452617a9148a3bb0dbc394911aa3b716c465b4c29985219c43378b1498532d2c3398c28a3b3199c3328b12a3af0e7c1c891d5846e182a504c64d0c0d281650491d5140a15c450b51d58ae615e45fe4a098aea15bc2bb8a08a3a7010c04451d1944215e460351cf8c6e42122ddc45f0b75473633286631859472e0648088a393205426951c78c6e40a28e2c5d50c86181a8e1d0590c09470622f84209b37366c26951bf8e820bd47bc51bd872e119c21051bb894e129463851b98a0e288a8dbc7150e36332a479c50718fd23be2e4866311d73c442f748e991d223bc4758f1d11e510f621e845f09aa12d42598426a36b04240114d279a4e41828d9c71d0b12402a8d8cdbb0b6946be1988998a35b109c22f844e84bf041412f4f338b6e3ccc39a51ab8b0631c28d4c3c71a89469e3818705176d46964268d56a3471a3c65051a1803608f28cfd19323222afa8cec4bb004545f65e1917d1761466e3ed8886a27b1c346a349efa27a27ba8ccc81510dd465e10e820f0c0d46561b39134a2e72e0c8b98b8aa2ff45fc42751938c7242128c8c3bb1cb9463e39a84cb0c660e84302518d8d1218e47b6518b865246260f380e30349461e36f84cca30b18ec35d518388d61a8a8c0c0c305563e1a8bfc83f060e1332779cef3196135368b484a70a2235328becf1d175145ee1b3917982fe0d527fdc5c70c6a19a47fd4ef39de645a28bbc8890d7119163228720a2eb1c6c344875ea2e72e3478e8b84a2df45bc635517186f20ca28b7c68918c945b62c184e4a2d70d8c4dd4cbf8d0e1a3c65f4c678d0e1a3c63351318d0e44c28b4c4a720c53d1625390630a223d148135167897a1c027a3c4a70aa23d1c2654c7d8b1231f28b2c0db0655458e3478f68a2c31a3c7b6515f8eda170289ac76f226934be1ad8d2e97d32fac7d88be8a2bb0cc4495515b85be0a8a6d3c70b1b4d45660ce81caa2af1dbc1bf511f8d0e447a8aac20f0c15454e40a88a5204d454639f8756a29f04b4272514d8d0e3db28a5c04b089d45261b78354a28f08cc30551458e061c1c5c751438baa191c30351418d123efa876c2e121d927e61ad836313f144fe377832e9a4f1c5431c8d26a27b0d6c1b189fea27727c41af8b6aa27319846685137913a1cd21fcc17707f205ca89ac2e106fd44ce06e812892eb142c4ba4d738cc635ca898c68f177534d61ad8d349ae717246b9512f99b219a4667512d96ca0d7c4f54b698a2214145ce49ef96d20d7c4f7512b913e409a883c5110a262562856c0bd215907f60ec81fc80bf02f402f50fb88d63f226dfc6351b7d42e638d8614901f0d744074191818606427e3c0531f8d374e38e8dd29fbf14947ef418b8552062a131c0bb04c5429e3319106837f0d7c0df50818ade42e280bc569202d3c763438f1c9a9f077c85340738e1e4202017c02f00e5338e2b38d4e91271db444948838cee220a05bc0b719c521260608848908f02fc42350dd809643ea208c4530821424e0f590dc9a6f1dbc69b4f9d8cc63e72830c66120c13c9e0658f269f6318d47d84dc38ade370a7f0c0690e7e01b47f041a78e7e1d0484981a68aaf07ac2ab46e78c361b9a777c2c31ddd44a6891808b0032006c13a80ab0841449e0ce8560a24b06742af86ff06b1448e05180a504ea0084210512188f216d288fc63b1ed14476384835b0f490a261118288a2370bd4193511981f2403a88bc52109a9445600e80170479444e33485ec9aeb05446ba51119f464252887c6ff065544361778354811b0324046430f84fe0c3a885c46b058e1a822d1c1f10b4544260238128940f15a4503510787463e72882d105220e19ac3348c28a20f4414666866f1869441633086650cc630aa881cb250cda31aa503c5770aea281a6f4c36306ca2be26f2c1611be2053c6f4415b82c2056c0b18de4a2030d641468838a1ff03ec6dc406798d20e8c6194027804e))))) (q (q (q (ReplayFast.packedGroup 6 0x2aec2a8912517f60bd42888b0f0e121d043d387db0ee62c9c25186db094a30641b78eff04ae3ce432c911b0d1e1cac6394b27961e144438487ab102a3d2c26683a10e122c3c3d3871520520c0c31987770b8a1824302875306de3bfc1bf881f841e4aaa3b9c7090f46227c3d588150e2a0dbc77f92771e720e0463a92910ea61294377918e8aa3449454f432da24a22ac5fd832d0aa2482459343a98ee6207c1d45209a29205fc8bf4b278aa244945fd8b26a34b17543044ee3899a03bc6b1c1c902fe3fb2593c2f50a22129c593865f162a19347ba817f1fda213c41f84cb07424a22593c70916231eac40d92091fd915465938ee306c22c44205914906de3bfc0bf838104ae15443b788511ac62d1a771d12517f61c2488187a70fb61eac40d8b27094e0bd48a4817f0a9a3b8c5888c010b1230841ec8c08982719d48e24c019fae1a3c2e78f1e964f44945fd870922062d141b087ab1036129c17a914906de3bfc0bf8f390a9a0c9c2c4872b18fd2c8e33a860c865b30046099125235a2fec196840b0e1215fc32e8f1d24460d845938b2322923bfc33a864d246a06648cb9058865b0bd43848b2506c21c542bf87ab2016206c1b3835506a605fc79c905f065a310a600cc13224a1c245fd8b0b06c246b43d38edd18061c542bf900b0ebe483c1b386871802301491a867507864b9c8e24c13a24a2a825fdcc1317f5418e2bf91a520c5478663692c7180d46b68d686730cca2c928d6cc030cce2c2a57ad1e1257a2bd286bc13f21ad45fe253851122fe3fb25fec4a71dc52fee5fe85710ace2fea5fecbfd0ad631227bad2e31072181a60cc70d0baa3dd2587cc190cca199c5874fed894e3fb2881d1030cca199c5885103984619cc5a24f45a20619843338b2691573d14971867b0776182c4558081008e07327a2c19d1e890f2633d801b01020f248d652e7a0e208dc17d8352a5cb17642eb92b4a5c71bf42ec9248a5c315bc2b48c9e9bcb159c550415b82b6379296fc419088d4b7623485a49e8b0eec7a24f478ad23d1a96dd19725694b66957835284e3087c13880aca3ab159c6284f458cf647548d680811e8a3bfa8eac0210036175c8ea52d7a2920dbc0ca814706493d167a2827125694b563868fbea5a715fc5d252d18a061374088894f17622e742868958a59f173c3428658a59b047418852cb89aa1d4c6d64b918b0615fc5c852c9a516182a963c40b0cb9253e962894f0a1e2e4a962c5170a16252a961c2cf06f94b0615d80c705cd45f65e08ba916fe102c8be52bf8d0e3da295ec67316f52dce2b8856716e54aee9578354a573250c2868b32a56f264c2868c78a56b4abc01192b383324922958cb3f20be2cca957c2fb05fa008a956c5d9043d25ae2b8856712d546b68d6844ca5570aec13a52a98f4e212c77148738ae221ca953c687218d4a96384840b0cba3c741b08b58a547102c78e51178962445a58acb150cca199c3308b169f7f1c9c8794caf8b9e1a3c78f8fbe967b4a8c657866716794a8e330866d167549d693a86670cc22d62950d2a10cca199c58c52a196ae19cc61b51b18b06142c8d890c6a53f0b3c94ec36706f94a6e088853709b94a663a980431e2e0e0a79bc7150d1218e479b5297a2923bfc0bf8f3920be446c395872919194a5608881cea5271a2479b4c19967619cc60c529186de446a947c68708163bb493c865704ae0d9c36d835702fe3b8a8fac60523ea1832892c3bf22494a363308667168d44968929288a5171d4c1c052899dfe0dbc7a282bb06f94a1e2c490c6a50b1a2431c86b8a5070efc91a4f43814e07c47a152818cf6464293fc70d0cf6421a91cc72b223519762b387a710961e943fa857f19c6418c0bf86db0db219748058257247149f62c1850b1ed149ee7868236a4af0bd492b52798d0e195c36b8760a4ef0dbc6b9ceff0e5635ca894c0ef03911c863258720a24b1d4c9384441a24a44a433d8440a4eb33643368b56989f15bc2b38c4ea1e71d0401182fb21e549ce1118f12a1731ca48f74c358b063d7a5aaccc3168a32dc111863b06de3bfc79c911b0e5232f42e38fb110ce1f5c85c4b15962a30d43398b54a4e30dbc1c0526f8ae615c4506526d83ee4102935c7a71b971c6c34485831b952c56335866d162949a62bf9174999b20ac4274b4b999a19b43348b4aa4cf0d9c92b4ccd999a19c45aa51fb8de21bfc77f836f23f549962b88567183128b62b98567145948ee3a0923aa35715fc8d552638446295a930c2bd0d95497e92f856b0ace309a92fcc9f0ae2307292ecf4124b71b74186525986c2277292bcd7306a5495639485dd0e01494e65385671975494602080c7010d493e2c4857f190549365188c9f0ada28ea518c5670ae628c28f1cb750ad62e7a6d2c5c923c618dc6d2524b838e136a924c3591e560d52923d24713d215b45cf52478ace15cc4f3524586c60d844ea52438e1e490633b90c8a47f3bac39a523d8446295291dc2f500e548e61b38356a46f162463d45f18f463d04414830d246617c291ac6750baa190c3025233874203bc26d5231a46228442b88a3aa46315e42b98c26a45f478c6604c1f983e15c42b98a0a983f307c2bc8a32a45b48b45ba857913d148b62b8857313c14896259804b008e136a8bdd17b1eb5475e34791e310fa3efa3b3c6510ecd43b633a90c89e8b) (ReplayFast.packedGroup 6 0x3bce00e92b29cf72a442b58aba810302040e745238ed6148a6dec52920152e863f1837e966f2e841b08b369ac736f43b14d57974a0d8459d4d539e36196269fc57f0ace0d4c1ac836702fe402c671c6d91dc12d2e5a586610cce198c5a64ccd8afe160c63b4c498ade489a058c57f016130a603781ca977315fc2c18982967b172432c4b2b833a354c2b18f4325b92c76788907c958315bc2b38c4a955b15bc2b38b8292fb1e942e48ff891df0ee494d48ab999a1392448c46b2142109a3bec4870ef9217684686569013008426147e5a3be1e8a39cd1d918511c8e67983da8d271c14477452f9f1e140225dc3a10aa1117e0e481cb0082049a211c605009608da17ec0a50b4906560ca819d08be1a4c42e845f032a44942118693033a4b8c386874109761c8c29784b90b321c042b182fd177112ee3b5819d1e86169423485630de2193c39c445f832a06746b1440d9b722cca1e4c4bb1df10cb644885b4832b0f243968195065a117c33d9191081a0f24396819505de44946db87e51936312464e8b3d1932263c40486390a2a44aa3f2cacb224a4a345508569094e1f92427c4051ee51f961778db70fca202643f88bf195e2b2222fc3c90e5a0654196840d15761034565840d224a2a841e4840d220644945fd872d032a0bbc2538db7159a117c3f2cd890dd31454492445f909e21fc45f928f152110361e4872d032a0cb4206867b23220f24396819505de44946db845f158215fc73d8c6b18ca25f431c86890a2e3da222fc67b2322117c54f8b3d0cf60bbc2888ac3233e227444d833f1dba32bc55f445f8cf646441dd857f1cf63d145548f1d080a111c2398f37154910361e4872d032a44942068ac11cf62a9a206c70d21da44945fd83c90e5a065458a840d15861a1c54f845f08f22a3a22fc51108be46c41778ce30e1a1d045568abf25ca1ba2206d12507921cb40ca8e7b1de50f261e48acb0792103493f876b15c110368fe8195065a0f248fe819505de32c42bf912518da30dc6278cd908f236dc4d48513163a355a1e4c3c915760f2456288ab081a29aa321c85f117a2022206d125153e0bbc327876b081a0c44077838106ce36e455643c9879247f456743c9a24a190c93f83c90ed6065455582ef1b6e49fc3b5876f24ea19ec8c883bb0afe2cac78e8687080a1f9422384730d7218cc97286049803150444c4b2b8afe159c66b89ab241e144c4618b2b104234fa321d12523fa06549508c01180e102c2bf8642980347f40ca870d1dea43b46004ef58afe0bbc6db85671e3a1a1c20589730a262c7445e875f0eca1c4c9334c0185de36dc61c89ab081645a4427883f1802405a196c64d0659190e78e922318de190c1964ef395164a8c554432d85de338c9728675065a1544303819920d53bc67cb90269dc712ec38046e98e4e1ba43804e7b8afe129c2b782ef0a22362442788bf1fda3d6c0bf83672219362641f8d889bab10141d084469657483c91188bd080a20f459584468c8731a43218c6e963b129c58e4d89980213326b1c2ef10721dfa6a6c84b0a99338e08c8c33846a0c4a600c0ef06212efe5938fec9773108400d8127039122ae17f8693115642ea404c71d0b0620225bdc58322e92246410889096570e8486f4b279036484a478c3c30c1123a62ba8c249157193c349485d8c9e19ec1dd91f48fcb2224443833f1dba1d7c3b286d71e3d1dce1dd84468d27065423dc19d229111d63d488bd0ebd11062348420884706742208560832b06542118a6a88bf4a147cb91928847065422f8bc111562dfc2058af9176244945c78af517f645f42bf9169065a488c428817f03322ef43f2923508460e841e183b11e8e420c5b48e7b09ee4b5222fc8ab032a44945368bfb035a1dcc22f885d164e102c474840b0a22129c2bf91691a9a3c74831881b109a23c423a847b1186217c7ad90c70b6e1a4c0af8fb8964f14442538b7d0afe1a1c86388bd163b20f44268ee2961f03bc593485d8cea1dbc532840b1de1117e8928b6f081615fc22f91730c8e48d433a832d07860ec40bf92af25b6338c1a9881b06ce230c7ad477395ea2e2c5bd92d3094e144438a8773177e11e42da8f3710be218442e8bb9107a213444f8edd0baa191c26690df231e3fb47ad80ef074205fc1b38609253207323b9c5110cea1dbc1968ef102fe3fb4427884d107e217c6ea90de8aa319d46c4443981f2405a196c64d0cea3dd48fa82fb05fa41620cac8ab065a2b14950912517f615441b08b2916922c645ab840b254a15fc8b486750c9a1dbc911885116a61f9472e91c507420f0c1d88439256a11cc79786d30d92065434c8f3e8aa344945fd85510ee62c3c25387091656141495087ab10362c7458c82f525421e9c3ed8c1118020f646194b2ba24a2fec95087a70fb6309c2058ef5245e0f649274b0fa5421c243d5881b198a144c28289a919263fb40bf82f50e560d6479c8f5c8ee715448928bfb0e124a843d58815094e1334077920d07421e9c3ed8edd10361dcc6b18b0e964f05fc0e44b1d881645a2587cc2708164a3c9179235198d1dce90687ab1042331461b8ef30afe37522a8d1250e124a848f08c5a865b44944558bfb065a2aec2a8912506c22c741b78eff1e721dcc252923916551dce38a836106de1444183911b064a1334395812d10762cac421916c8aa3)) (q (ReplayFast.packedGroup 6 0xbd41b78d731dfe3ce403a8ef304e34a443788b4325ad0876285898680eb02c40ca80750ade15c45608bff033a0874595883906aa49241ac807b0df60dcc79c8271083211b48934075a4ee01d405881950f3611ec6db8eff1e724a44371864123564524948872902fe0dbc3818b3716aa0e043b78b990f522cc444e8c89232632125ccc36122fe2c825aacb87177e2eca59bcb3719421ea490a49878a2e261a3cdd1e50617142c61f407585ea02c48fe8195169e0c2c5db83610e12199c03a879b194e494c2bf92c70f521e943d38c2d117a1fd442592431a7e334412b86871aa50c2e177830a81630bd40584b43822240b232ec76f23d50c062888a66816347f4058865d06022d0c6628b551e1e46ba5aac65d01622d0c180870518fe2d141b0879b193647f466281950e1e19045aa858924862cc45c5c56b18452d0e93b85c901620c043cd81950e1e190477f82571e724a44389872917162cb459a8b430b121a3c7ba875e97170654180870f0c822e6432e80b11dfe3ce477992910e521bc412b836f17164b5c08884db039e0df40228fc49717088c2e49243197e196443f8829203e0cc431d8b8a973349dc05891fd06021e6c64f8c83095a19745a483610446065438786410e0a3bfc8a48f3902fe2e64948924f184e1ca49218cc1198e18d46e29005241d2e662b592a89717490c477899a8e4f1c9c3808b518bb643c2216c677077210b2598c4ad0f5646cc40d836722f21532180c65d0162065403a830116aa25563b7927086030c0403a80b124ee2552180c47b00ea197405887150b92198c3828aa106022aec2b484a724210c0617f874906020c1c78d84a7207925565508507155d1e6e10e879a8fcb4954011465d9b6e02c453645f18b122f021d2c8db09c90c2e9668074816317c4058856712aa197428585170a220c2c2bf83a5166225047878b24874b1c54382867104460d8480587a30f560d9c414881b06aa05fc2a686db0e6617ba185c5f10cba255405885670fca49dc2bf86630a2e142c2b385430e0a2c9c2ce89392536044447783a11e9e0ebc586842502fe102c96383a50616392259cc6df0a991f9638287e48cbb255405885f10cba29742bf85670e0a19c41b0902920121eac31b836710364a5a32ec955016217c493b857f223e159c32e8a53095a2f048e7836f24ae0e04394876f16a119762bf87150cc6159c382822306c21ea43a5865d201222f43f583670ebe0df432a906a92ab17c46db8bbb0a16145c2888b39173225547878b8a967302c42bf85f11b6e2eec28585170a222ce433885031de647f461d8ca91e1e299a654c9490e1e12c46b7896109aa046c4a383a1075e102c6d28fbf12a530ee28585030a8630ec96292d10b3a044447783af0782073c5b884251b3e102c73c8ec0977736dc5dd8a72989b129c5e0c89d1136213476e917b0a992eee05885f11b6e15fc88f836f24ae0e04394876f177644c46574ba5895a04b44554ba3818207ca59ccaeb15d23c3c49847e58e66480a058d2770be236dc0ca87e50e1e1e6c3208a6b0162140c206811123f6135a058ceff1e724a4439480b1167632a411185c70c6e473c77585ee81631c545d18f43044602c48b18b38974718dc55f47e58be236dc382847b17822e8c77f8f3925221b8c39487e5189e355c59d8ca90ce2471a3f2cbc10e2a1f940588ee116711f96331822306c23d0c31b863b189a32ac2b787e52482305a5d1cbc117222e9477f8f3925221ca45d18ee18d1e32be31b8f689877142c5b48b809783142c2888c3a964f142c2888b1a9623403444d45f1a4ee2c442b3854300ea47f48318db70e0a3bfc8a48f3902fe4a4437887290afe2c9c5e0881b25623b8411183610db61b7c2f84bc191861eac1b08b57241e2d4a593c57f17822e745de8b2720bd32b61d084dc962349dc588421d833a20e492483591e720872588c07523fa418c3cd8cb118f217242c18eff04ae3ce49488729195a1a3c7ba920e90a323bc92f479b89662caa320c65f21922d2a2a7c6631e851036285851713050e967ce840b10ce212c2a740b58a4235ba03ac19523fa01d46318707199e2d3c3338cbb0ade11ec6538db7016a2eda03ac2f523fa01d45a48db717620d8466290631ff21c1423d92e10f521e9c45e87db195e42e46604075a3fa418c7fc807505ea47f45ab856f074a2cfc8a4817f1fda214440d87f5118632bc85c8b52874b47f40ce835506b220e492483671e720e9410ec19d06b20874010835506e63ea425c85990ac609c403d8420874b44a4206407585ea3fe42b78db723fa418c382847b00ea2f0465880b586c22c4203ad1fd20c615bc38281ad0b923bfc12b8f39016a0d843d487a71f1e22f43ed8caf00e902d68a4817f1dfe095c2b78ba91fda21443fa865923ba47a203ac2230e0a15bc1b087a50fbe3e741d287a70fb61d2c3f592030b92196414482870d0e02d403a879b104e1902835c2cf050d3e3e2b78705258e1f941118ba89ebb1cac7ae4db785de36dc7798f8ea0c719c43318b569ff347f45554f8f9dfe0dbc79c92570e564b5a7bac87d0cb13dce31b8ac88fcb1c143f24f478ce2198c5924f438e6a3bac80f4f378a2a141c4c24f2f9056139278fc4ad11553c761118a6c915722ac2a647b383061ecc2c64f1b973e0d8459a4ef58e3a12b42c48d230ec5) (q (ReplayFast.packedGroup 6 0xad41254cab8de232aa425c57f1dba212c671875ea58f1c1c2bb87a8a58b4af456b8ae30c6a2b7295ed2bd15aa18e456852bd8c6e18ec56d52b9807a49ea95ac2cd0d454ace3d787f29be3054c0b281691be14ac606c8130a55f32840904273843609ca455c4ad0ad622aa954d0a505a14a960d38498a53314c426b529783d6068a720c15f02c23902947c31d06f93e161568f8503210d160ea8345025d4a3615382d6a51300f411e82370cfa1812211c0e308453c8601d8f20a4ff119c1cb83daa4ef08e412d927385da011c18852678dce3f8c305525388ba115c2da4d318d7210445df468b8cf20a722c2c68b0b0a1d7a2ddc5910b7615725d0c371174234c2927c13f02f536561eb8ce68afb15f46ca524186622b9a91cc453090148be178802302060c428a9c4a50a0e454c2664e9f85da3a7c75452238e0a34cc36b88eaa43f045c29b84d8a42b04747ab439f8df6157c2b1839f088131de63b893d0a2224da909cb291692144c4a14c778a2e145458f4b1b963631da744c7111d112cae3438b2b219948465d58db0a41f10ac35c520d9dae13528c0c45503ca4602904c37706f9480e1b38243064d47ee8a090051f61465e1af87a89f0f030c22a8f868fbf17243ef87f5232e17ba3cdc6870e2a0e041b38db111821e143cd51f590be22f42da86af0ebd25f6382897ca3d34aec0718022a3c7477c56f91e18cd62a5a8efc6610cca2a627f3c04f1fcd3cee11b8d851e7543a621590e8902f03340f88816a127038c84951dd83b604c28ecc3bf0cfa39728e7c7912129471e15a836c895f15c43d440d581aa12bc27251218ae2448282fc18720bd47161df8550a3673c4487051af8afe31328d3c57b1f5d45f629b917ca33f1bf4377832a8eef0ba43bb5197967a088412b829ca32319e43b782e10d95463e41e90bca2ff14fc7aa50d38cfa434c305517d877e36a28bdc3bf1cb945e63168d56a1fb3d5c11e44078406101c87e4dbf8e3636fa0c8c2ad032145de0428d0e977f198c5df4b3d8cc62cf2514c7710b8128565148a14a0fb198c83e4d6b8cf635aa017c0b3005d40e633e9038a2e71c248d34fb380423eca0fdc15f03f53f3e0288fcea2cf1dc453e420b83ae082a8b1c03d1ea540fe382903ea2b716d46dd8762a28b1c143d4512b85be0b640564be18c722f82894c5330b7d41e683c86c8986f44a466c866b186d44a6330866518713ebe7d79026a24f0a8c15082d904f5449648f833114cd447e03c915aa1e3029c05486a2a1db050c1954e799ae639e2864c13906550316062808a96e72dcc8f150b98bae0edc302508d828635fa841c6fd0dde0ca261dc715187541fe0eb8bc6a0d715ec2df503d896612dc0d550398bb208ac30341cd81c2073281bd19704f540b60e781cb01ba3e42093c049024d3b8e17c81aa98f3493c63c8c9e98a331440114ec58bb22822761c02303324aea760c72b1dc53ad611a8ec09d5b08dc74fc20d1eb93a261768f78850f09741434e87a5722d2271ec40b23ad38ee71d8c5b0ae2301a71dc56f0aea309a504c67514110a1675a8eac85071cfc762428185023a7c71e82831d110a06140827f050a38ea140ce3505023a1a757ceaf1d853b166b9902a8dcb40dc3724eb988c61692757cec50eba3aba6d9c57b1b653ad675a875d1d7140ae25c907e9edf1d5c7b781caa0530aec139442383ce051a108c6fd0422108a80fc1e9035506ee00e81ba87230e440114aff86c20d6c57f4ff98a2225727f8c2c504f53fb638a8d329f5700747d590509f8b1bfc1884fbf841a3ea6195832703da051a7cec6fb0c150f263868f750e1a39e41e446e381421b8a7ccc709228930ee38e8c3a9d57130c07083109d5304fc7ae8d7f1d2f0b2412a4e85a5ba158a732c2cd0d4d398e73f8e091d52398c4168e969c1b3aac7428e9b1c1a20b47324f8f9eb20bb44354f7585da41fa7a4c41b088d21ae435832498a313040cd8c511e8711042b14c518abe066c01140b18162487c6284197832e157a760cef905e23b0278dc7291ae61c02779c32b1dc3039c3804edf9ae60c9a760c107062139e6395916685e7041c01142f185e20bcc0114e498e2a409c1b38ede9ae70bdc6b94db789da1c026d2c13902e935ce17c80229aaf0b2c12a4d53838e05f263cc58318f1353609c83249a7f1cac25e82f90e0134d676b80230212135a691c085089532be09f832499571bfc1934bb98e1234d24c2cbb9131e16244c24ca9832e158a650c0df01c21c025f0c66b1a650dc61b88be098ff0d849394c7b8a1e25fa58dcb1b0a0e145449c4b1b9636143c49b4c7796522ccc284894298771c6c6474bf1844629825dfc5c90cad2eee25384a518ed2ece3b8927097570d9c7f84b998e2a227445e902b0e692d563948630966f1a1c7cc9026966314ec07f4b2b90d245da560c491132b1dc45f849879a9a1e9a41cc71d074a1d7a3cdd0390d751da638e8589095a348c3af46e3814a169a1b9c7691e9109c645e8760832b12440ae40b1894e12b4623407585ea0dcc058819500ea47f465d8db7175609c47878331132909c61b98ef31dfe3ce41384373816201d40ca837318a615a423d8c968c8326542878c7a86e70bd40588075032a0dcc93b8c7a86e702c403a819508f6325c8fe8cbb196e2d0433387030b122cc41b08db7175501d60ca80b115a6) (ReplayFast.packedGroup 6 0x1ef466d84831bba1abc9afc3ef1c554d7606085b31c094d6e3ae8e2ca6b30f9471250a987da389a447c613111e38b27d3c1e100a23e9c7f99013204642a27d3c00b001a3e9a9abc1d526ad4d569aa8e109dc3039477053579c22075c9aac31d1c3d1b461ef8e26840b08143685351815e032c6ee8e1526a238640518255015e032c6ee80cf1c4a38549a88e19042e08640108151014a341468183db09d6389c84b85b30f221ebc70253539a0a340c22984551c4638a427b927ea6a3075415790b281ff38ac35b82cf08e6034403183ed1c4e16cc0b480fea69f13f47144f0188aa3c029a6c0af1c4a03341f2934b9c2a37747138167048d4d262b185a6a3e30d442ab8d051a060c5c18f87010c523faa85ad0b31c3103fe49680ff124942a600781ae9123032c056405780d2025c0018e1306da015c2cfc337035a068a208c0cf1c4a385405780a5014238847cd90890f161e5440e87bd082211fc2a185a90b62167c7144627863a387c165831b06463e8409c813d02923414681846b015a02bc70a87a11c3608548548891216a189c8f847a183ae01ac15881831f7241ec0d687a106da384c19b81a2a66b01ac1588ff29f434cd40be93351bba025404e813f02920f94712845308ae388c71683df24fe3884307862d211238647d0824aa66b4cd49a2c3e91c494cd609f845308ae388c716839724fe4cd4394862d00c23b7a99ac45508ae38a4716806311693dee1ca8f7aa1a334146819097212a385c012820d005a008c1ca8e20a0ef05240b590771c4d428e18e8e188fa707bc0a344f388ae38b214dc20d1c2e3cac10a801907de38ac10c83e30c124c3c14d87ef1c4200dc032814907d20fb410084f304fa089c3e987af03a238947138e1501824cd2279c20d042a385c1f78e2b04320f8c304930f05360fa4712821707da389c7938a590ede385418985b30b8613ca14dce1b1c2e387414d827f14b13cae10c82151c3608840658e1d053609fc1f783e31c5618249878a589a231d747144cdb817a016a45bc7bb19f5030e06186b7090522c61c483e31c41216e03590d08fab0ffc7124697817e076413b42d585aa386c7fe87e10faa1a5c32a8e230ab23c9216ac46d03e2341468182c51f060d442ab8e1503aa3844688832100f209ca048c0910c263ff43f087d505aa195471193451e490b5635882a9116e115c22e8e251c520b5400382071c360b1440b8cdb1bb90b5635886130552428c0d742778d62184c16a806b00d2003470d8e1311620d44162827d04ed0b56154805310b60b54100820704fa3cac70d53218c2633c49905345a68a4ce29a3ced915c54d162ac93439c524d060ec8e14a67f161c241533d9c2a03440eb882d916a387a312ce250c1e0aa46788055059e3414681879f08ae11547168e291c2a034445a8e1f105a38440f7862499e3000c0068cf0a67701b4229879e8c4b0f4c1ec86250c1e338c7cf878b048e016c0a48025028e039c78d4fa59c223e547d250939c26073c84953399c264cde0e98e1499b7336c02d53358b6607fa999c6af0d62389470e82bf029901e603c81ce9a77135c69d812aa663241c48685111229484e7918f571e3b011c0914e53927e37e6339896e89f719bc49a44f39e3a2b1a275c4f309d61c0227bc4f709f63d826f6cded1bf2055c7294ded82d637b280cc0b9203131de63b92129c8f35cc6bf4433a662391c2198e24a66310dc2158e2290c702f44319238a65f054409a532b88de4caa996c70d0e22083411e532ba2f218b401083daa653115c98f532780960f32992c42b24721954419c83317ea104a991c049025148e62159238a6430adc3cf531f817a120c2079094a63b3fac7f182a0a21b067c88649119222286c07c89eca63715bc2b989b49c8303a40d14de7830e1da20b0c1611c82379a98cc3dd0c094c5e1dd92d08b7311e42dc5315894a141c26653138a6203fa6d6c3bf1b5a35b2988c3bf222d21762988d788a97102c332885d0a95368e3b78da2a61f385c2f58e20a61b19ec302413b820a04ec2928178a52f007c25f8563252e157291fd23f20f94b66510856f14754aee2b9856f143106860d0826f25b1068601181a12575499620c85910ab9326e20c844a971749945c58c9aa28f19f41e59146a6170a840638088945b28b451b856d19354c261b285730f514c063868711260146163349184a60f16c40ec81fea60b06c41c250a5933a11e44b94191a14a0642775ceeb1f6134660138d188493080c124530384da0d4a931d263158d4c0614a8238a4030c1c18492010f454bfe9488d108887110c5ee52fd89fa49fa97dc03902f92c763318b1ca5f3315428b897a932f144428a8996a5ef288407c89f2a5eb144428a899a80df01bc0e752f3893e1b4a978c69b0d954bbe24e85c29f0b030c7c2520f8e520cba1a5c2e904ba0d2a802cdb1200a4332830c685241e41823efc2cf0fbd4bb63878756a5d7328401152e98e1e0c9c19581ed1de601cc0a352e79b52263a972c56321ea1572143c35d050d4b8e6c69136811f010404752dd8cfa08c486552db8cfa181a96bc3c509a939e673c8022a5534aa484b425f89660bd40d0825e874b1c3c8a840c58e3a0e943b14039807203126aac4b11aa94086810851f25ab012426a501d895a4072969c6870cb14b4633d860ca59b0374070855e99c7)))) (q (q (ReplayFast.packedGroup 6 0xb40b386b3265104c61cb85b30a060eac2398d051a0638ac20186b70186121422b84291c5a424477d81310aaa385c01e81eb26ca18ac67a8f0d05e24a220f5c03d1a060a0a0aac3ab08e6388c219845308fd04c609880d987de11cc16780d8826311cc167813101b34cf406c41319c5608841f18e21261e04c470f80ff116904c635b85b3075611cc42387f10fe61fdc41387af0f7a18f470284850c1e384497e843281b337740b3805e813b11bc00782c11121025e160903481270eac70a81d91f6e4c1a008c00f054a0ab44488e1c801f027471283ab001e11547148011061e3772008d0a9013a389400784551c5207bc7088e1503d63dfc1d585b302aa0d12007c09d1c4a0eac0088e1903a2036470a80931bba025c0078e1f03da07a40f88e111c263dfc71485b102a61eb471384e103fa337c09881b3056e1ee43de87cb109211fc28e85190cd64b1c38a82708f5b024c1f68ddc801f027471283ab01b2024c6ee80971c2a004470c805303a20ad40c187af001e38440f78e290b6207fc1f693791c4d003e0088e1900a6027471283ab012e074415a8ff3204606bc00783ed1f9e05547134097813a38941d580111c3201a404b8e1303ce07a40f58e111c3e38a47d384e12151024e70a809d1c4a0eac04980690006002c70981e703d2384470f815122223402049c09d1c4a0eac06c80111c320744049879e8f1b21d4123440987c238821d5c0c11c29036630780111c3202a405380d91bba0fbc71586130f1903661d580111c32024e15a8e1f01b24d8404943ab8c1e1eb471393770812000c1d547ad802238640e880a9014e0fac715819f0f1b1a9c716409d813a0fa46ee409d813a1de61f38e2a813b027431fc0b91c290276874809c81b307b49ba409d81b2388c036830f1c5202742048e270c7e4224447463f80da004470c878b20363d9c7e38e1f03da07a4708878f1c2510260088e19061e38a4123878b20363d9c7e38e1f03da07a47088e1309c23dfc8ee40d980223864187809d03a20f941ee93771c42091c016878b0f1a1e4c20487ad0f76067c71683ab055e0aa470d8e1d01b234521d5d3770022386402981d10ef201a470981e71f49067e15b932081b30f6430783dd1c420f9471391bd1e4a10a4248928101b2083c987863f23ca0eaa06cc54303a2029c13d8337033e384c2af81930dfe03641aa81ed1c211f4610d827a813b025404e878b048e0f949bb430f802238640e881ef03e238444178e1e813b3e7c04e80111c320c3c307824a861f3d9c04a80111c3207443e88e1f061e38a40f78e11105f35d470a47d183da07a40f88e151c223dfc714882f08b2137c93f8e22861f025404e80111c320744054857b08b2388c1cb927f07ca3e940f38fc8853702fc70a40bb855a4dba049c1ed03d238549b98e10807f02ec15592a906da09f413f8e1b066e3bba008c0a1002207b40f78e1f1c5200fc6ee813d00ca0064187403f9c2a059401f8e15017242543c887af002238540f78e2903a2051409e89210b0607fa01fc011014e3414681802b005a385c710820d04aa1ca418d81411ef5004600883ef1c5638540498e2d1c220744054829b26ba387405f82ad0d62054c01f813505ae1e043db41598c460952008ce1103a237748748e150172004471387d102b24d8678c8791048d4d6e8558e168127024c8bc50b782a63852049c0a100324d8470a8ddd1c22054400880931c4d0de622a8fe6861f45e49ad40119bba02e40a883791c5a45e410682151c2e386c01590950f161e4c7b38781216e387c008830f26f542de0e881e926ce3dfc09843799bba054405c81d10d4242dc001800500563f3c70b82ad05664dc470e83791c3542de0a880b903a242dc84a800b1fc942de874804f03a202e443b87791c260ae40f48e1e8fa337740538e2726ee138471481eb26fa384c70a8e2b017242ac85b403f825a137c05083ed1c4e05dc032803d007e0fa49958e171c4a1f44716537d83de07c470880111c29024e6ee81d1041a385c01580931c3e07b40f481f11c2a38447bf8e290172138484a8fa30261024e70a82151c360d9c6ee820d1c2e00ac05c90950f221e4c3d78781061e38749be80931c5238ac0f780111c214df60e885af03fd4dee71580931c394de60b48e14a6ef389c0b38e14a6eb055c70850e982ca3852350c45726b1024e05480a70d82187c3504011812638b46ee80b903a24dc470b802b10ee4254709878b0f1a07ac7b387ad1c524cbc09784df09c20044713862d07be49fc1f28e211c4643a4712537181264dc4716537390da384a049cddd0172024c70981eb1a22387a9b8c62d26d73f8c1be4fe9851a0b9a049c0d901264dac22b8fe91c494dbe35882d69fd307446ee8fe926db0f74710536b81b201a40e88fce8127377404982b305720ab470d8e1f1c3a07b40f48e151c22384c0a88379216f385c015887686f30de47dd488f87be3882048c0ad1f060b2415f8e1b1c3238740358207111e02ec04890b6a67f0adc228846d08c2119c7148e251c4602f499f933aa6d302f47f353678c5a137c010936588de0f6a9b1c2b31c5a0a9c70e862d26a14d7606582bd04aa4d749b0c06507da05da9aece2b007a00fc8d2803f007a4c3c7088e1502a601844935307817a059498347d19c4200dc22b80c10b664d743e687d12036) (ReplayFast.packedGroup 6 0x39470880d3216e04ba0a5ccf110b104ce0728e1100a20b6c069801f02960b0415e82bf057638b470c8e1f1c36078403581331fe60eac71283e507ce38ac3098ffd1ed60fa43db8ddd1f2a34020a5c0e51c220b6c069800f015a22440578ddd1c2a05440ea812f1f9e3c6400191ce826f13fc71641339f9a408c09b88a71ff9039616d80d3003e038c70980690266063c0a58e2d05820b3416382cb1c3a387c70d8e1905360d0c02980e50c5e38a43528e231a9e116413040e5829638b407380e51a0a340c67a414b8266052c70e82bb057a386c70c81930fb2067c3078ffc833f04cc0a58e1d01c60afc70f80e50156007c1ed8f291a21064e0718e130266052c70e82bf1c3e0aec70d8343057a3864103818f01560b6c069801f1ffe3ef413481930caa109a0a5c1330296386416492c282970a6c0c7813301c6384c03482db029638a422e819f1bba09dc309935e84ef0a6c42d8e1b058a43ac70f419f831e038c709806905b63f9c0cf802d081238aa0a5c14b08ae1a843ad8e251c4e183c1ee83e907ce38846ee8e2b0d62347445b87928297014c14d818f0266038c709806901ce039416d801f1a421e040a58e1f04ee377470a88470d621acc3ea8e2a84ef063c0718e1300d20b6c09980ab003e13f41ed860f0f3d052e14d80ab014609dc71583ef029637720c7c0e32671052e0078d051a06024427e8e2b0c420f6a099ce15031e388c0998e2d0c7a038c70981d300d20b6c007814b015a02bc30c8e1900a6099c3de818f1c4604cc71680e504f6183c309868924fe38ac79483e71c522124712427b8c3238640718e1300d20b6c007814b015a02bc42c418f828604cc716845b080a003c0a580ad015e186470c80e31c26039c16d801f07b6183c0c793491c5104ce0a581331c3e039c0728d051a0633d4732418f80d2077c42c414b8c32386413d814b1c36114402980e31c2601a416d846d08ce11bc7148e231c5a077c2a38d1f0caa099c3c5818f082d118e31f8ddc84f70eac0c1c4611c49052e0718e13266e119c0718e1300d20b6c22886191c32014c0c1814b01a60074711827b066e353c2368e28882f114420b83891c420f8c1ef934a8267038c70980e501a600741b384630266052c3d9847108d618ac71447b388c6039c0728d051a0633d43d944278a86109c71147b38d4e118a315ce231a9e0d0c31546a5a1f64d92317c4fd26c904ce231862f01c6384c0ee86191c32014c03480e701ca0b6c0078d051a061e440c18451015a1ecc714813308a6388c27e8cf524fd04ce07284630f22038c70981dd00d20b6c30c8e1900a618bc0c1800f08a202b43d98e290fe61f741b3801d1c4a04cc70e82d70d521a943078ffd0c551ece22a934c8c5f003c05783ab015a11947124463801e38b431780af075602b471284631a2118ae3158e1a8f5b13f4688475b81ca038c22e845b1c52388c794927e8c5f38b40718e1303ba0d9c30c8e1900a601a407282db01a6007c00e862b1c36081c1a1862f04d21954711863d0306052c0c985431e16344231ec01f001e114422b84210efa3892317c06905b6034c3f38fff029641bc0c9845b0a863c94711462b86aa09ea30cc31d1c3e03940738d051a060c8c3808143003e18a49b283db1c5a11b4688458d8c5218bc380451da2f238b216dc2db0a3a38b41598e1b20a60ae41b78e1e8a3b0b6c152801d09ff18b412a42db854a00740078e19056e0aa41578e2d1c3a386c27f827505b61a8a27fce19056e11bc71644eb8b5a11541d587bd0f9e11fc2148efb0a864d042c6440f9bba16b422a83ab081e38742758e2b07c2388484493410f161e5442a87bd0b1a214c2a184291df513ae1d5824708ce11541d587950f7a120c35486af1dfa38b2207cddd0b5a11541d584eb1c420f847158247081e030a275cddd009e16b422a83ab005a4224275931f2036387c9a086a90d664cd4716910b1c3513ae233802d0b5a115498f86a90d6622bc7164259809e16b422a83ab1a0a340c412883110a60554214839708ce3bec2a187b309be0f6c12c8619002e130478d4259809e16b41d5800f1fe61ecc80d84e1211238440a48146842f0de46828d0309ee38a410b821909d6389c2d68e2d042a386c159806b08ae0eac1f083ef1c42377402784851e4a12e47b084ff1c223e540f182592111121622b84731c4610cc0aa8655071220ca1bcc02107b649fc9b2845108da388c7168e2900da121470c82151c3619541bc83eb07de0f847138ddd1c423e6c2d683891066214a1bcc2151c360acc1068e17043238a41d5851d1bba00ac1bc855583c607949aa451d9c5638a423983e307da38542de8609261e476a242c06d08da38a422883ab00a60adc2428e2b0d5e38540ec8f008a33184c15b81af0fc21ef499f448587d60fbc1f08e271bba38847cd85ad005a42b21a2c05100a6428c708430f88ae0534712427183c201441d5815104e20ab43c5901b1ece4cbc09784df001607f49958e2c855b0eac84a427183c201441d58003000a00ac0978e171f9a3f8c3168e2d03fb115c15c8ff283d7014c103806b07561d6c3cb8e1320463f1c99a8e2903c238440719077048d04c66728e1a81b31f3c2d983ab01b238a422a81d91092030c23f86b31c5610a47168efb0c3a150c93f84df0b19036671085b302620fbc06c8ddd1c5a)) (q (ReplayFast.packedGroup 6 0x37740158cda82633874002877881ff0aec7f440cd88e610cc431838919b61a143c5881d0825016e2d68cdd19b5013602d8e19000a38ac007804d0d821b1c16e8e2d1c4a0adc056846d08ce38a4711806d01fd013602d8e19000a38ac0268bf305ce38b415f82bb1c36387c0028e2b002237741f38e2508ae0332026c05b1c32183c0028e2b001e0b643bc8e25009a386c03582af01fe38a423680ac81ff0f8471083eb1c4e00446ee934104b101360028e2b07c20044028800f051a1f8c02683cf07aa0de401140cd826207aa04ec2030056336c11387b50f25016e307800f057a0274056400580223774002860f00b63864133809d857a00446ee82170305016e002800f0c2602747164005819a38b40088ddd001e016c70c82b701fe1f8c0568e1b000a0afc7fe8e1f1f3e1e2c1238149031e38447ca81e10d42052a02dc05b001e0f5c3f7405b80223774007805b1c320af40a682171c4906267b0825480b703347168011001e03fc3f180ad1c36001415f8ffd1c3e3e7c3c580111bba091c02d8149005a063c71083df1f2903fe15b80111bba003c05580ff029a11b42338e251c52388c357933b0a32077c0f282071c26387c70d83511f76080c70b40ff8022118a066c00f013b0b04442401187de0044716809d1c3a06240668e2501fe385213bd34f1c2106260088e2d08de003c0568e15002238b41668e1f058e386c04e8e1d07de38ac1658e1907d2389435b88470fe2408c3cb401187de38ac02880110c1e184c70c8feb1c360fa471283ab08ae1abc0c48e17007a08340118387071e0e5c71093251c4506261f78e2b0022184c70c860f0312028c795825483130fbc71580110c1e0fa471286af08ae0eac3098e191fd6386c1598e15001e0f8c1f68e211c4e16cc2418485106e119c3c087ef1c3a09fc169401180220fbc71584611c4a1abc70a846d1c52118471285b107ae2b6c8af8ac88023003c0088e19031238740d7c0cb0fdd06260088e191c2a06bc71481891c3e075c1f48e2508ae0fbc71586b1059e1a0c71286cd11be23747c2418987de38ac35882cf0d06385416488171c4a1b349ab834508ae06220d7c3ef1c561ac416786831c2a003c22e81d90eba387c16480ad019a0d1471286cd0313237c7c2401187de38ac0088e15031238a40ec82771c3e09ec70e829b0d6206bc423427b831238a470a81d908ba004400780cb0fc6386c42d83ab268909de22e83ef1c56385400786971c3a0afc448418987de38ac0088e15001e062404d81d703a6387c709933305a906261f78e2b0022062470e829b0d6209dc0d7c05300a21fc43f690231a3e06bc8578e230402385c1cb803d00450626008800f01961f8c4488e1b057e387c7fe87dd20f61f645fa8051001e06241b68e13066e06ac2a185591c46116c458884484ef0a6c16b4269853607fa132ce1503b2074c8498e2884c3387435b829b08de119c7168e2304aa083410a8e1704ca386a10bc1351c5211541d58fe31c2e00ac130846f08ce38b471182171c561abc02d88630f2a38843de84830b5a1b4210bc21702b1098609b800f015904d6007846d04c209a42368d051a06387413b83db09be13f427b8e111f2a05543c58f6704aa0b2409a81e11c3d09de1d58021070e0e3c1cb8e211c46114c7f58d571c3638b4359932484d311b41ef84ef1c4249fc1f5802d1c4638ac1338e1d0d6e218a133c00f04c304dc3f740b982ca4d5c05c804f00a2003c94f8e1d057a1e8418782611c5a389402f845308aa389c7118e290c5a13bc93f4261819e003c22887ee8317386c70e837d054e01ac0b293570536014418e831f062e38447ee90d108a2003c3c587911ece1ebc09a81ff09be16a42c085a51c5104de70a81651fc6385c0158e15019e389402780af01464d5c84a901b04aa3fac9a98e1b266a4d449aa405d80ba1e443d8816b10c90176057805c81b30aa480d902304c1030e0618136812b11cc14d862480ab388401684730a06015406c88631c46100c3ca87bd0a060aa414d927f07c2137c71084eb1c5213f4708819f1c3e03640c5809b03b60254709419f9c2207847d2405d82d6091a002cddd0536387415e8e19058238b430982bb1c363ff47cf878b057e387c1d58e25000a063c0a4805d005a4db20c7c051001e1eb40a340059c220a6c70e82bd1c320b0471686130576386c7fe8f9f0f161f7478c82bf1c3e055c680800500b904ce15e831d1c220c5c12a87290c1e01440078d051a0645e40ac8cf30b1a38b4715935d061e4ccc6ee814d0046055c712802507560ab443b87930f2a384c3dd87bd19f61204713842907be388421984670ab6107a04bc0cf012d03a607480eb0b1903963c0928c81b31aa435988d31c59025601683ab10c612047118429213d01460728e1100a20b6c069809508a211b4233846108de38a47118e251c5a078c03683ab04ce404c3de84e11c4e0f7c1f58e211c561abc91c409581ca063c78c879101b2377404a8e19026638740aa8f9507be347471041558536091a09bc3e11c5504ce00e800f02660af41878136812b03646ee818f1e321e443db8f6b05b609840cf8e1d012a04ca06cc18f0f721ef41f483e307da38547128e211c4e16cc0aa80d91c3a04cc04e84f2833f0b6c0cf805a84c3345c0cfc0070489063e0728e11031e064e0ea8e14831f) (q (ReplayFast.packedGroup 6 0x91c01f878b0f3a384a006c00b1c32000c0038e11000a003470f800f1c364d8c70b820d0265003e0068e1f001638640038e110022377470a8151000a02bc0288215007e384c43b80250056385c1468f3a801b00140678e25001600b470c400b8006014415a82af1c3e386c0058e13039e3f0a005c0071c2200140088ddd1c2a0544057878c8007000c04d80071c22001405780111bba42d404d80071c22001405780111bba003470b800f1c4a033c70a815100163f640c58f7f0f0208541f38e2b0a3a00140078e25019e387470a86b108ba211c71491f11c3d003e0088ddd08aa115c7148e2d0c5a04d2006c005014642ac715820d000e00446ee8255001a38743168e2d08ae1ac43508e251f2a05d424f892c801b0014051800f061e0132001c0071c2200446ee8157000e38440c98003001a386402a80071c22001405780111bba013c7ed4055800a014403580691c36384c10a803f9f8601e4796400d800e384400280af0022377470a81d52165000e70f800d00063862005c12f1f46425a001c03f0016000c0038e1103c2001405780111bba38540a88fe5212900fe0038e1103c2001405780111bba013c4128ff30f923f3401f80071c22078400280af002237740278051001e38940678e151c3a21b41058e130b3e406201fc0071c2207840088ddd005a3f7470e402d802237740038e1104e23852006c00704860c92003c0111bba38540b2803f1c3200b47cf87971c36001c3958005001a38540678e25014600446ee8d051a060b7c02a902904e6080427682451c4e026402f4055807e386401688131c2a0cdc1b78e1f03ae471a01fc02d102600140068e150022377409b831d26ae387c01f833706da0ae4026c62d1c5900fe0088ddd000a003470a831d1c3e02e470d813704a20b7c814402d8f16001470a80af002237740b28246801b00446ee8e1d001a386406c87cd000e13f471484f51c4e38740088ddd1c2a059c0ec85af04d100360088ddd1c3a014418e8e1f0636001c3958005015e028c27a84fd1c4e38a40b5855521a21e2c02e88131c5600fc9ad400780a2003c0a38fa10292001405780111bba013c00383df1c2a38840068e2501a24224208878b2036388c4098f9f24fe0994307802d1c3e338c02b8e1903fa189c716402d80a2003c0a38007002237747d08149000a0f7c00680d10822388c93f860f1c4202bc844878b1f3e0c7418c8e190f2e092470d8e171f760d44880400d87ca001e028800f028e00440be4005801a00142369342800b003402d8e25009a386400280111bba003c0038e1103c2078c70f8e291f0622d470d8e2d0d66098a003c02d00b638940498005009a386415480111bba01440078147029201543c58f9f0f2e09141258e1b000e183c93f88a9015a388c71082c7019a38b202ac0111bba0554002402d87b200b470f800d00b6389404980111bba00140268e190536003c0368e1103c638a427788b51c4e3e547168091048e38ac1f0805480db137c02d8e250126013470c8005053600446ee84f509fa389c714816b0b5a103c06c8e23106a11fc0618f9a805b00340f081e504ed003602d8e25012600140268e19055200446ee829b00da388401680951fce1e2c0068f9f048901b60728e1b012600140268e19055200446ee829b009e003c05d8ff300da388c23380ad058e38b407f860f19e103fe0268e1907c223643098e2a81cb024c002804d1c320aa40088ddd0536013c0358ff3017700446ee8005009a036470c4095805a336a02dc093000a013470c82a90022377414d804f001e118404a80ad058e386c03580bb1fe6406c02d40bb812a118400780ad059a039470f40959c5a00140268e190022377414d83e701b238ac3f880ba812700140268e19055200446ee829b001e11440498095033e3e5470f8f831c3603fc71281311c5a0f74710802d212a0f9c3c58e2b1f3e184c7fe40ff81fe38a4002804d1c320aa414d80111bba024c04a819f1c3e115c45a8e2c826303fc7148005009a3864154829b002237740498095033e20b207fc005009a3864154829b002237740498095033e387c007845508ba11647128e2d1c460b347e94095812a38a422a9358812b13bc9ac80111bba026c002804d1c32114c711809524fd024e0088ddd000a013470c8051001e3e840a384fd1c52115422e84591c4a38b47118fd3058e386c3cb8f9f0f16016e68e936c809b01341658e2d000a016c71282c31c360a9414d80111bba024c70b80111bba03fc0c88cda81ff08340088ddd00a2009401680231c420ec487e405b809a00141658e2d00b61ac43bc40e583ae385202dc2c31c3600446ee829b07ba016a049c02b04fe21e202dce211a3a03943c9404d809a38940078fc0809b0014167800f009a38ac05683d704c10136002829b0022377431190ab026a385c714802b08aa013471686b300b60fac713404d801e2212002c0111bba38740028e2b026238940268e19057a188c10b404d8262389470e804d00223774007814b1c2e03fc70d8ffd1f3e1e2c04980ad05820afc7168e1f08ae07aa049c2af00d604c471280111bba013c228846d012638a207fc1311c4a38740028e2b0022377400787e301fe437423386a91c42388c0168862829704c47128e1d009a003c0a5878b1f3e08148578e1b1c5a11bc3f1414b8022) (ReplayFast.packedGroup 6 0x15d45084791969e2d648fd8b528f1b04dc48980fb12ad1e2e1b28afc8f0312cc26081228ef3029c05081ed19d91d761d68f48892f1db424b86d30896031c3ae47658e1235640e241918aea0e8c8e481908aaf155c87a84d68ebb112c87284468eb71d6c6168673169d1d6e338866f16311bce8318b4f0cce333a373c4b702411b8696b86fb1ad51b7e29b8dae8da314dc6d546b78e0a2c72357c6af11390e3e23c86be81bf14b409f81770d6e007406f83d91d51086628890ce812712c4049911708260ebc1c786191ae608647ae46c798d6199460243f587ea493a360c01f003604a2076c14301d91ade09f8177249e00ec094438f80e60e3c6b946b3a072470a168c3e7263109a60c3856d04d107fe6b986b2817f02fc16892b303fd1ace39588d11c8d1ac625884d48d5f20f486740f78d5e4bdc07b80f5171d1abe4c0891501f62562352c5710af228e2350c68903d51a5e2b789e884ef1a1c13b468b8cd22df232acc030cc2301231fc6fd05f2470a31eca930cd22a62317c58d065518b637986eb0df21bfc3e8462ba2760d6c1b18a008c4f0d8c1af8b5e836b1bf437986f90dfe086c82981b50c6118964fc89e913f20d7c5b14621895a16242714619820a045401143978cde0e5a309c71d23f1183e20d92968be3198496942878cce0a1a2efc56b2039174e33d8d4885130d8414444138a6e104a2dcc7712251032e06580128b671274684418f823e063a2d7c28f258116b60b68f208b530b84345459f8a4235f22cdc4b12041079e0f38f888b0311bc95a905088870324221457d8e2e2f822aac7070dc1153617c8ef28a8f198493c451d8a66459a144c6710511146620692b689ff1c447ba44fd8e7e40aa27bc5a9189113ce17b925489df1dbc83644ed808e3d4a275c121024a01246d441db83b64ac2005c295001508fe02380231f2208fc1db920c89c31bc488744bb823604245a844858cf612443b943ff87fe0fec86243578b8e18dc2838356890715c41d1851125c51206088847f8a6e35e2233c4a30df612ec26544638ae216e222ec2cf08e61afa22dc58322b5116633c92ec88ab19ec1e290b921861bec2ec84db235246d2229c5c70ba60ea2219c2551fc6176430344318ede0b9433a864d25e50d5e1ab90bc884f22a4201441f8946453c05d43a58ede0e9220bc4b31685104e08a83c109b110467f5835283d719ac0f5440f8c9e411a10fc251043d10263838d4a87db0ebc26a43e996221cd21f2c56d030e261a1e4c4a720222c3c2a643aba05a0a8a1cbc57524150536383814c87130d9433687a286f31c3482a4357a33217b21a5c661166d0d161118dc4868717bc81282d286370c6c66b868f19b10c6e343868919a90c3e34489a4861b48bc0898f5683b307640eb8fae832f166c0cb42db86ca01c42bc8ee705150b5e339930885ab0eec2a8409b8d12026a169c2e906b60c32165c57324d906760ce924885930ca419582c9031106fe0df87c30af90b1e3448276858706f42db42b785da0f22159c36f05ea35a2156c51114a1059e09f878902ce35cc75642a98b5a45d2153ce9f19dd0a96338822310d21fec92d85ee85371c242b7851301f20a6c384856f01f21ff214dc6df1a9509fe007863084f7097469742778d76221c76e876484e71bf417c82f720b2430a138c14b0bbe3cf400c812084d33d6c45e880d109a2ce41a4426786ca0d7c58442658e0e366a131ce0308623802130ce2f1cb5096600c801d0245092e08c810716a10926488824901ee03ec4a9424992f603d45c442478ee2421a122c6871679090e12e8090816f38fc7648eb7016e3822113c0e12339085e1768e890fc904ee1e8872b09621c3c1e083e307c235cc21f813b1eba3d84011420b86be35640df420581ba0692020c0412395022602080888407130425f8ef88403164c0cb41fd803a005c11d41f19a8618220f5c4790d71078e33b8d6083c3198c4be41dfa346328a0dbc13d05ea45c20cfc76f0cf20b8436941938c121bf41894191874643820c7c6ff1865062e1e384da8307175432388f082eb49cc677416b85da3c8c6bf822f0286008a0b3c047007a05e20aac023020643f20a8c2ed1eb905362bb80f71a95052e00f801b024104de09b80f701f227c209bca1f01ea2e3209ac0f701f2279a098d0e30262145428b8c3c8267265c97c4131a1c6320c8718513188d04be6398583193103fe6668c9c81b303644ce89810a0a2632072c2f51dc5036606c8f3712f103662888974819b25a44b6851112e5030e0618e5502ae37ea061c16502a637ca05dc6f10dfe0ca205cc0a704a902be38587250ed642ec7aa91f706520dfc3738db70845026e33486350b8e1ae482485ec813337c46f6409585d2198c1b182230696097414481b70619024e2928d6e812319849674087877e136437d855080f319f4305406d8ede359202fc6f11aa1017625685f080b7141c02a405786ba2d8a02ac4a5074615d4265405183e21692027c22f023e0c4a026d2d90aee15cc62d403fa5c2475462d402d888e11340648086804b19fc691401198f21d7a007c6fd0dde0c9a006c32522360d5c39584228017031c6a382e6800f0af41068fe305ce49dc91a804b1eae08da002c67f089d000e0058e19000e38440088ddd1c2a05440018005015e01440068e1d054e0aac70d8e1f042a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237c46e8149035a1ca43968703094a15546ec871105da33bc7ab8d8901de2c7c1998861117e160c6dc8613150e200c2db82b906d6494c0fc88248aab12942b980fb099a20ec4218555150e0bd41b78329025a45b2455c729043218ec3968acd13862adc455892d16222aa419892151bb12c4628587190e5a15bc25283311bb20bb47ab8d8901de21842c184cd0b6e20ec0a9900c9157142c38c82190c761cb43818f591bb2160c5888aa90222105c4778537039205dc5618a9902fe04b44554b118ade12942aa8a8705ea0dbc8a490b1065205fc5d28ac28aab0d6c174855493371bfc6b983c11a89236e38a87290c621a0c27188db218d1aae3558c810a1e266a355c5170a16262a10cc6ab04322af629391668c431c6442186208d571aac56a477f8216008a355c6ab25791da6252814c8d572ac43bf82190e5a1c0c4de8769124e2c4455e856d095a16241988dd90e2233bc7ab8b1f0d562a02588c9270e5a08643b888a9073f1cfc394871105da33bc0ba8f570f02085c38081fd01ba21bc1cf47698ee218cc29d8195152619ac13f8593157a12b42c4885b24e22a022c9c5c30b7e164c245427f86ea094c13f837c8d57061c1af83e50d561da2371c589095a0c9c1958367025a03122d9c3af0c310afe37185b284ff1ca415f82c104fd21ee17c90c88eff4af439682190eee249c454824b8ee21ca438882ed19de05d47ab8381070a041c125836f06ee051c195825124ee1f6414a90988eef14ec8b346118b2215749328a29083a470210ccac704322b52272c2e90e2e1c0c25284e5025a05cc0778dc310763b743bb8611218d139641c84e50c2221ea10cc77f16221c441768f59257a249c28b8f57242a03bc1258715154615bc5938ab109fa2af42bf8b1d04312c9e2b78583201e2c7641e91f496231cb45888dd90662249a588c77f164e1cb495e8a811bb22c441ad8b390e2a1ad458e4b398ae215bc54988ef15452286387873f244a228235ac5830e061ad259bc5710ade2ffa593c77f05ea0dbc8a490b102fe4af455e87290ace1cb4399872f11520ca4493812d027e15fc78f8ab09623142c58e477f958e2b544de877f16212c7e023872905ea0dbc8a48eff06520374107918916a21f623bfc2f50e824af43948b1f0e221dfc6c2804706de452477f832901ba083c8c484c1042d2c7e39787330ae60bd4396870311523764493836306de35a455885830d6b47d435a87a896232b5495e89bd16222b1a58ec3d915612c4654083d913e22ac2587c7290c620f5c3514afd844203bc16949f18ae61cbc399870313e115362a68fa893f31ea48fa49f18b0647d48cb86b58d6a1aac8d849e7a57615dc51949a585da3d5c42b8f22933b037409149979dae22d24c6c68703d5261e28f86b092fb147c2df497586ba40fa4b6c50320d525a62bf90c092a71a1c5df47df8d0e1f7a489c7db1c65116622c80749223219c3ed8b3c885712b442d42638316008a022c4dd039e011478b426184c2055c1318de3085610dc6f0445d88ba4312478c04b19f92366211832890df19fc6b245e9894a141c6c445e587460d5a2f1ccf70ac115562f285e30bd2155236cc63b0e920e8c46886d70db221bc88948d38cfe369a241c5750746120c36b86d910de4382468c397226d22de7a082d2901319fc04282a08fbf1e1433487df0d750e4e00e880886a315ec51441cd84de02140e68393073a343a0e6cec300460d440e648b587661352179c11905e522c63b69158915f09445aa48a995ae0cc453748a781b6051a447cee1028d098e1318dde910f37d40b28e56910b0cc4539487982ae054c6fe4875894a1022436c67b1acd21962c1912090c71dc41c2485b86be0f921e4c56f0afe0f2242cc67700d91dce33d87728a7314e47aa4855810a19fc15144838cde120a423c577108d17962f28f4a90a719bc2e391b2909304747e284da8cf319e46b245d18cc21a1435c44538ba2114a423c507217921162e386350bd920de2598d8e906b1c147fd4833a48a2bc41b289ea9063219c438880b0fd6200404a482f89663b6a416c9db06c62bda413c35d06be2772162c2c50c59207633d83c521a9205e07581c88e6f193c1df853525961cda21ac4350d711ff637885351aa1021e29b80868fef176410686068fe72c9c5968507163d1fc665b825d17cd1d569318a6c8caf1d543a886c880d72e4432b8b9e80d301ac0348e6c8f7708343dd47ef9976322c6dc8c628fdb2a8c55e89bd15622a0450381871de91f9e37185bc8fcb1c143838c628fc314c426e47cf9dae136a098cec11cf1036609880d88f0708343dd820d07c60fbc3e78783007a0f4c91747dd852e0e123ecc73f0e02130626084bf00451f562888aa88f9f00f411e85d525111e5e1ce8e8881d30f4c074802284c338bc13087971c611f3677f81aa8f070fbc3c14797886e397a3c1c03d00ca028c670872903620f8c996820d0c520f4c9448d730f061e5c18847c98a0e144455747c3841a2f7a3dec16d01b63e340a347bba1ce1ede74b837c8f6b22f48ba47b386be0d6c4f947b18ae215e44dd47af9972160c64447ad997e330a3d0c50718f51a963528a0f0ae630921a7c1e9069e390232bc589172510d621a842b0cad1e7e8c98d2501211e764e28637137d1e5e01d92ea8f2b0d6c4e44501897214023c9d1d10aee) (ReplayFast.packedGroup 6 0xddc65191910126067a651c6751cba0f0c6098729046e1fdc1934c7b979a142c5e74c738202369234dc7290d36094c3184c5d82720cac3c181798eea32840bc4c49a372285a5f3c6751cba0f0c1eb8c130c6609cc2188d3717e608dc1bb813d0fee483a002c2d50bae1bbc3199317250209cc33a80051df211567ab80db121d001662482d50dde1bd437d86330776124c98b928104e61c34164845517ce100c126800525712f9e27a854088ab19d4319881d08aa2f9a624c2d50bae1bbc37a86fb0c660eec24993170e1a3124201878310f6458a624c2d50c664c5c940867512f614b416a85d90bae124c94083bb0272008c0218c41a4fe11225f3c0db0242011c1e54bd9a3a60a7a59bccef1eae042c77c497b8dfa25ea16bc2d70c850f2e319860d0c0e0f2c6a14a93864e09546ab82dd1891262633a87f71aae464411b4211a5a21814108897b8dde243a4b4cef90bae0ada493c143121d244e116830c921f0cac19487f71d2d237674b8d571fc63122366c5d90c3118f675487f71eb9125e31e86770d9a125a01cd0570072100a3f6c7ed1882143c4bd47ed8a2a141c4c4479d8cca102c8f346cd8d06422a361c36301f610222d9c5371b2616cc6d440c5894a160c0628db901de04b40b944e58b06139232bc3af1a69104617a841121ad11a62888aa488772cdc56342db8042006c11d414d88460c9201dc14d12aa00ea124c57917fd00ee01d814d0ede2374319849b033e09240ba8cef0476008451485c30a4e33a2045c0170115092646e814d00762cc41244287990a32d46e18c5c84e32e44725424991be18dc05aca71066224a2049c6c322ad00ee01d814d124e0ddc237865c808b48dc64b403b924e0ddc1b3814d0c6646443b788dd0e5a1c0c4a586c90cae1b3432f8677059e0b9479f803b02ea33bc7ab808b044208ec010804500ca024c90a83d502561a6405a8a93021e1094124809907be0982124c90f05b624fa087d0f708d2309205ac72d0e0618dc3ce8a9505b6296a049c3cd08060f542a04045829a18cc8c8892706ce0ddc46e894b0ede1b2432b86cd05ca3cfc01d8cef1eae03bc33b810f1b6a3a7c09580450fda49fc2368560808b18dc7b98c731b722a9201dc14d059e19dc3a7865f11ba011401d906502fe0f5421d871516721c0c3d488bd016a0a1a01dc8dd16721c0c3198cc30f5222f4049803b11be02d67b9904b18e5024e3818b390f4620fc13880b5080a237c8928d130c6e31cc1249314808b0b3c0a686770e9e197c46e809320ca05fc1ea89130a6e044402249138e2a2ce4381878112262a4c1438b370aea314a143c7a70f4a202c217900b12d2160c3aa8be716820a1c65b4969990e2cbc5ec827b1729244e31b8f7318e61f24552409391ba2ce466189130a6e024c65187150e061ea445e896920161d8463d923703bd31ee8d5900a92d31c0c31b8f7312d22afa489c8dd0e06037c38a8c7b0f5222f482587611ee632d43478cb68877237c31b8f730ae22a52138c27116721c0c46f86370f4e2a5452d8ad91506244c55f427196be449205ac8df224a18dc54a8a5b08762b6201dc5210e5602d401d8271255d330e60f86370f622a52651c4b31b2634ec972846921ed31ee5588c738c6e2aca0cbc4b9032d31263b790750d952ce659c836106b6293a61ec5330b8530ce1768cef24ee0c9a612c4b325c92fce3b786331e7e4bc40564be186de44d25efc52920112e464c2833100d52d7e2b7857515212d5659c833106c2245a59cca6306ba293258fd23d14d52c761bb838085fb028417e4b118a2e142c49041418e5205024a5c37706ea22aa0a0c3270652094c0a080ac91bb053446e892799d6053246fc72d115123761bb88db8ede0f5c8f548a99152249a46cc70f0e7e12cc380482b8e761b92273c70f1dae3c6a01dc3c1080600ec26e44cf917a22fc41e882b099e139c54e48ab891a127c05648a1a31e22f23e4c56f0b061c0c3d38843094a138a2c6c3d3098616323c0c7c90f010c2e1858c528f032a742858aa08eff04f419246e380363eca34cc2ed028e036c1884697823e1dfa1d9c3c709ae13541d98618878f12d476b8619078e137225dc6fb0976135a0fcc2f503f118f63b68677214d155696a84d6873f13b426d4337866e25242878b80866f141c28a894a84971a646734219896622820dfc5770d2d053639692c507b21cb496282190c7606fc39487770aaa086431d81bf0e5a05345548531156e1ddc496850f0ee21ca4381833706623764176824b19de3d5c4e1839f03520d7c56184ad0b121b8c0c383e524ee356c337886f0c791aae24585c2829b086431d81bf0eee1ca40a68555950e0dae17a836f03f323648a4414d843218ec55b84a5037e1cb43bb892d0a1e0cc46ec824b13860d7c0a6866315bd06a606e81a8837f1cb49628729043218ec39688ab035a07e43558acd156e24b42b9871903ee0cc46ec871105da33bc0ba8f5701de2c7c2c18a871ac606fc1b38ac306521cfc3c080db1f6613b20fcc8ab043218ec55b82190c762b340fc8aa90a6e142c0d687290e06160c2aa8d9306d62a1c412c2f506de462c8a445558e1e18cc08a810516a2155417b8251115e236c2c084a319e9155608a81050a6e3b5c1f6802288573f2c1c2436b8a6e1b7c6c98a99158619bc21541f98a161c642b982190c76)) (q (ReplayFast.packedGroup 6 0x59a108c007118617e405e803b0c6619ec986821111ba328c09f804306ea2a4e3be8c40918717e405e803b0c661fdc1e183b1077617f43018d7321ae230c4a59039131347a4192494ba0e23bfa461c007000a00ec31987c91a9a1aca3e4c715162a2ce4458863915922a943e48ab291632b3455487c9156d224e05583da8fef02f401d8633001e4a2c30245f999de17e23bccacd14ea24b45549081156d1db631c8ad88bf302f42fc836f017a0014003803b099e18cc2fc8367262e1c343b6867d25b61bec37a86ef06ea1f444b2829c8edb2c5418f45f9807618cc007876c89eb00ec3198005000e1824306800f0cbe19f41b3836f063f1c0c59c87a9117a1cbc3b089910c7236c456c42819542412c54e40bd800e1eec05e41f1803e006c3c4867d0125056e12a82bd053902f6677815b0c6600ec0038feb0e1a02f474b831f062e006400e85d920721fdc0f8874f0e02128c77f83a10c6600ec0028007262e2c54267912516aa3d2a05ec15b007618cc00380bd0e5a0a0427a928b0fed13d61e183b11ae618cc12a905901564234271c541084d0a0620186090a8213d4841415b99de00ec3198005000e4c5c7f5870d02b63a5c18f8317063a006400e90390fee07c458a874f0742138c164852d09463bfc38a84cf16723d2c5508a9d0d6a2aa20adc15b0076001c1e185f90ef1056e01d86332516183205ec005000e00ec05e83bb005209542ec820d017a001400383f109c600ec1e183bb1fd618cc30392db19de1d4c6cf887705020dfc74b831d003a049c0ad891690ef0af406782e689c700ec00383c30bf2138c3bc45f98bf2328a3bcc63300761db6945860689c70c740bd40bd800e001401d8633017a083412a80a30156128433d930d09c625ea3b1c1431801138e0038fe3251d133e1cf8639159215bc552439f959a15bc554412d9daa297a05ed3170c12176412a8029814602ac2504007800a00ec31987290baa001c01483bf0c1202f416084030a0600ec0028007005202f48bd874f0c6617541df860907b21ca438683d707a604b431880e90dfe0be41cf412d80761754014800707a645ec3a7825109ce005c00280bd0cfa0f6409681470ef24822096c03b0c66175401483bf0c12001c1e9917b0e9e09442739225002e010c394839f094608d400283d9250246f405e80bb06ce04b4130817986622992096c98512421c64271881911861d8a05ec3bf0c6609c429b8402805302f41f1872d00760f6409685410f0202f41e183b11ae61754394870d0eea00a42a640e98e5243c495a888f241d00a6394803b0baa1c3405e83c3076209441ec872d025a15043c08775004632847ab803b000e0f64396812d0a821ca42ea870d017a0f0c1d88d7304a21f643c087751e36008c0738ca101d200a2096c3d90f0202f41f1803b0baa18cc39481790c6202f400283c3076235cc386858119ea128c34183df07420f641958cab025a1cbc1b3817d01de133c3b04179807602f41e183b10baa1ca43868251004604e40bc83df017911561e183b100463284186c13907f102f601d8005000e0f642ea87290e5a18cc30480bd0a82100c160c03d00ca1e0c6858630817b001401d80bd04e318cc2ea86090e5201843c1863107ae0f4c95a8ede817b00ec31985d50c0a001439483d7017a18c458792b5058241d205ec03b0c6617543028753017a0c741c040bd8c6600ec2ea86050cfa18241e98251061a419c0b940298b3a056c13889851cde39847038ec7005202f443b439f8e1a18cc302874f073d001e01d8461000a4a0400382d18ea610aa003c5d505a100163198005000e01b624d819e800f001c01d86750c660014449876d093641b4139870d02ea3d5c677822d0126036c036843308aa0c94376896488e329ec1ae8a50800f00ec33a80050eda126c31988b1000e252c23885c0929718cc33a876d20f1001e21886750c66224c1398dad1cba1ca460983d717e62f9c0dd8377024e001c19343cb879618cc85c870d0c0a1bec37a86ef073d237600781ed12f5123628885071811024e3198988800b00ec04980050cea18cc0ba8f5719de08b446e848d1296262682c8d430c09252e3b78633003e036c4aa894b06491236677863304e619d4395845508df0f4477c409f813e15bc2b88a8a813f2d7c5504005813e00ec218876f01261cb400286750e1a0e0469b846f06ee3fdc7b7409f812600ec33a8633013e12341ea876f079e25569b286c8921f050c164409f9a6e024c04f890f0f120f6a487c03b0cea18cc30386ef1d8a024c139876f20f2252c549477f84aa355c930409f9a6e027a39dc143065d027e01d80930ede1cec218872b013e18cc13981bb0efe051479f80ad251e0dd443546e98a221ba23bfc63304e619d4487473b8cea18cc30683dd20f111ae2ec8255001d027e049803b08de0efc399803b0cea1dbc386809f0dda1d5a0b8c3770efd027e0498633007611bc1e18675194628244c489551a6e08dc13984310ede1cb4002870d121e0c9c1b3894b06ea339c6d186c908d62e64786873b013e05c46e04b99940a19d45cc8703107a119c8d68b390f51328e319897b0272350a237c4310ede18cc13986750c0a1bbc2ec897b1526252c1ba8ce708de1b22049c03b012601b61eb8675086201b45f9837720a1024e319803b0cea0f5c139843117e6) (q (ReplayFast.packedGroup 6 0x17546778235045a001c302853b01260f8c0818da4807b001401e846104e2084218ec76d0d0e264218bcaa50c722aa2138c777000d08de6d889910ec103ae5548507156d012e3a98a7c807b001401d8633007a012c3a7867d0f1203ac1ec8271008635cc11b82c184a203a62ea87290e1a18c41eb80e884e309c401d803d009603ac1ec867d03763e440e7803b00961d3c60c803d0cfa06ec0758f910c66001439485d505821e2432f92810e1a1c0c2a684c31e724a2c77f836706ee0c7459c81a3237a15842bd8161123e23f438a8577201509c601d804b000a17543a9863304fe0e0418b8b0e81d700f401d804b0cfa1e242ea80050c6609c46b980ea84e300f4023803b0096180c0028271000e14ec0be428183e22a74287891e83e3141c28a892080971ccc394803d00763974025870d076235cc2ea800503e20a043ec905907c600ec72e831f80760ec41d0831f07be1dd218fcd7300761754394870d1e360f6465080e7065205841b3891f1246248486f8589117220ea140ce5d0762012c6b985d50c6600320f8c03d000e14ec01d8e5d0762012c6b985d50e520014386863303e21acc3998c5c83e339741d8804b1ae6175431980eb801a08da050d1a501420fc40f8403d807a00ec31991a50742432c33d874f0cbe175496d8729000e0014386818307623c6c6b984a3001a1f6482c81311e0a03ac0e492490502140c0504281967244945038f4a83e3432c3a991a507be170a0c9ca8b0af226d2071c575136502868658753234a0f742e1403d8076001431990cb0e9e17548d287290e1a060c1d88d7308aa00363948251115e2c3c1668326800f00ec01e83bf000e064c11a822d1dae487c00681b10c662cdc1c287532171001e00680e30f0600f40028007007607c401493110142145c2878aae83e31e0c1df870d0a6e2d5402f8f71257211fc0b6c16d09c1038e002800708c200ec319803d077e11a429b8210807b001c0f880e30076003401e8783045a0a0418f8065036202941ed801f115a024a18fc0e31eae00ec002800701c607c40068783050203bc0b6832506ce138c31c8ac9154a36e455940e3800a001c23080e304230cc401440e3800e18cc01d800d03e200f400284a1076235cc301863d0bfa0eec3c1876d23be08441b7914912960c9407186b284231c54230831f099e0844543835b116112860028007001a07c43c1803d063e00ec5aa84a10f1241c433d8d731eba3bfc3e4446194e218e453a41f183e20f8c00641f1807618cc30486fd1e4600ec319860d0cfa18242ec8005000e133c00684f51e4e1ad2006c005000e00ec3868633001a140c18f83bf00be3dc4201846108d207c417684e50e4507c631983bf08d24c4444c802103e111a630486fb09a90c7e18f863908d22b2218fc7d51599003618f8f57063e00ec0068007077e064c1188633045a08d476b921f09ca17e490a810b01261d4c00280070eda0e041b3836f0e061cec31c8ac915662a0c4f889be8e772b6c5438a5f0d4a0d747eb46b59d2e41d2272c5210b3e3dc40858968832718cc30481930bae176434b44718cfa1aca18fc4710076001c00684e526221ad4050c6330076001c00283bf262217e401480a11b160c7c1b7833116e6084453a431f9956136a050c005000e00a401d8633008e02f4302867d0f1206ec6b9812100ea02841b3831f02f20cc42b88a6c81430c9443584230142419235ac20d03e2224c12a45f9a61a02f440e44e5877e18cc29b8b5502ce1e2444c4471807618cc003800d077e182437d84d509b64c4429b80bc85a3029c05082e6817b1bbc37e86f50df61c3416480db028e029c0f6846a805324a431c892c801b00a400280070bf200ec006822d017a1cb414082d120b211c4192836709ca03bc7ab44e58e2a138c31c892915922a945938ab289c7138c554447181b63d5a168c235045a18cc140854108062264230801f0bae024c98682d0850308d411682ed0e560cac0a189690e9e024a014c0050bf200ec0068235045a08c417680bd0c660a046c2922f0bae0ec4986836f064a0d4c0b78d2b0052100a140c00d007617e414083b112250a0600385f9001a3a7c38a803b046a08c417680050fee0d9c250865f0ea60a04188847101de138c31c8ac91b8e2aca271cacd1b722ada250c63311b9084638a863915922acc5af86b4801b08442fc80bd007618cc250836f001a138c81c823307622622271c2f5007618cc006867d207208cc30281f123d244fa006c1bb05ea003443580a71a55128600280070eda08442fc80bd099e00ec31984e507420f0c1d883bb0bfa180c6b991df09c61cac2508367063e43b435944a18e5617e405e8005000e00ec31984a10e761aca271d12509c62d7c31c872f94ea0cc449644e3899e1c0c3d58f4b102a12943bc86391565128639681bb064e21ac39580a10152128427144e5842217e40028007099e1cb401d86330fee0d9c18f867d207208cc30281f101261d8c4bd431f8eda0c7c330812c842302f400280070076230c1b3872f06de08441e183b1077635cc7ae876d23be0a045af8639159a29d45548a8709ca2ada5afca7106b62a0a3b6c76d15bd0a0626787030f5222c445e863905022b240628ab28423230c003836f0bf200ec1088b558c6619f411988dd99461812108c005000e17e410887c90a5a) (ReplayFast.packedGroup 6 0xd6645f8b810a162e1217dc11105f61862118c2311b3a3c8c1d883c305e10bee17d826f06b248a41024a1fa0b201e250ec4b31e8643da332c6670cca24d250cc64d262d285e2b9857712f1284e2b6898e92132434285890891e32b4c3348ade909311cc4f343b791e221241db89fc941f2ffc23c8c5294171a1c505411b823604246a149e7a18a0e4401248f19a520474478884888bb117442a497f8e2e43ba482cc030ae2315a3c6c9e7147904de3c6813712fd1a1634281ea8dd715dc48244598e821162241c511090506d637581b4854b0d84152481d8c9a2072230c35d08c122be3b88c3c908b177445747e58cd221121ccc5d707310d3638187e4858b0d341624a0b8cd234c2503c709240105560aa823c880f014c20342178e22085a500c2ed242510ce15e84328ad740f469d454b8ad6152a4ffc669165509ce326827293fb3ad418a49f7989214442858a128f1727dc1af878a93ef27dc1ae89cc93b327641b2835d13fd2766582835f13b127c650e9315144925764ae85070a2a257a4aec95d0a1e2f324f3c005141a234450e410f984a1084054812b021d012602483cc87830f046b649df98ae15cc50e49db8ace15cc51549c7a436271a4ebc5030b8603624e3cc4f18ad26463438889117a484435d4655a4de19542bc8c2287830f041d786971dae4a624c5cb8d06b62f4a3b1ca7506b62a1a22ac4550ec526260e780dd0395205e3a787011942205a4bec35b066224ca003c075000d25a63a491ae92973b5c5a14007800e2dac1ae8af68c831904500835d13b519061af8365160d087610e8640924f0a5478345bb8a6236a46d584b30b7617a41d7842087cb12b42c483e4922715ec68444f78a76364227ac4f70af213d2482c575120906563b881948f431e8462285151315196e32d89c706ba277a0d0c67f089e111c041807d08320682180c30114d906861b881a091d323a42b78577146923a662a85731435237646e89e30aea278246ec5770af22dba416c82d143a15d4506482d8aee15e460144cf899e20b2461c0fb262922fe2888507172522e633091e084e32eec13848b7981e199464848b182fa036c0bd4893a60602b2416cc050af2287a351c4650d4520761df8b228fef0ee422747d58782011c26e43ed8a6e135c29b83ed0c3101168d580448f9314442858c42893f127c17280d180c60342391d21d17fe15ac62542498e460922185d1e5061504be097857f18f9154682c85508f630b5437a87608493092450c442d92c249fc21646218c42275c1af8b028c430d941ae89fc8c130d8c1b089ac869f182431041e9869e07a43bcc12b06211db622a8a808ec726c41b28a4e8ec319d489e43159e460c5408c82f087e30fc45b2835d15e11cee17882f306211cce3d88a910ae626ca391c5770aea282a363cf23062207f478e46c38a2a285a35acbd70a1e258a32dc36506be2b9232ad26f146d18f629b8da883273d1c590866718bd038e0c9857701c518e695d89e718a51286250931b154118864d68363149900e604680388c130d841b289ae8bfb15ac2b88c98874b19dc1d245fb97b20a722f4cc251b25165e2cb897c8ac31a5c18844f7945615ac50544f58ada3052273c7150ec113960bf8c2889c715dc36144cf8aee15d450744a18aee15bc4dd446186ca0d844ef445586be0d744d643f186b60d8458043dd96a218c2197c0e5065d0ed627b92270ad22cd21ccc3b526190c7e74b854c82b73fac0ad431d9942048a18bc0e706510b0632a866b0d8d0ade0218047039d06fe0df89e30ae62e12140c6fd0591012e0258cd30cca30c213dc8b70f45084638684fd0bb231420cec571200e184a0c7c25d04f6423c32d40e9a37a33fa02fcaf306ba0d945b3807513d9012e330866b185d00f61b0835b06c62c0c03a89d6807700ec62c8571180900ee2b788e880534bd462c851712fd00365be8a7308162e9a003c36106b620b403a8b06800b00ec3198007005200f4002885d077e14c46b6846900be1bfc25a88990f061ef41954005807600140038029007a00342ea863300961d3c07482ed183212d40c782c109cd03a601d80050052001c01e800d009619f43a7863310ba0efc6b691a50dfe419c074404ba2f600ea006c5d50c6611fc1df8d6d022a1bfc0068ed6807b4c4401d402984220adc01d80290cfa19ec32f804b007a0bb4002870305020c5c3b6831d063e08b41cc863914b62acc54a84a50aea36243d18389117e0d744df92871506067455f439985da2adc56d8399153212942e782570aea362443f8658856f00ec014803d05da3c8c3a785fb056d00a610883dd0096001401e8007050200a418b831d07e2118431c8abf1566129c22a4461956e2b0c5dd84558b12188441c883b029e433a1f8c73f1acd0f76108872b007a0bb401d8633063e08b411a892701250c7e677803c8097001c29d804b007a00ec6778235045a024c00f8912842300f41768005007618cc3948211063e1d3c60c83d901d209441ee820307a63aaa1eec5d50e1a18cc8d2818306260e543ec8f0487330bb43818a5f15522adc54c85750bd21e8c1ae8eff150d0c7e01d803d0c66432c11a822d01260f6410882810baa181439483e30e1a0bb43ec831e84e3437c26585751835084601d803d05da33bc116823504221d3c60c8399245d084601e803b0c66)))) (q (q (ReplayFast.packedGroup 6 0x1ba489248479a9a4162260ceff22923fac8c4832483370f0c82c84c103362c9a09ad125204e227441e90df09a604d44234a8596723fb2257cb39095e2992342caf5000e2ebc2578b7c8b5329b45338b3921dd028632380a084130f0c1d88ec2833f29cc1ad8a8480bf304c0cf85a8807b017c1ad836115fe00f4582868515f5017e539805704121a1402f4c3d80f2046c8694b458cfa17646a1807f224d2c965928b45160a0d6c8774465877e3012104cae706ba2d6a0cfc64d2322067c232820880af015c5774c358742265a618c0051fd91f0660986750ede126e24d864d20da1f0436449e587f60fdc0be88b12645189e31389e4985f278c8cb8b5c821f052c08749e9855627a24e6cc2b0a2a30bc1b18361139930be574836513c530ae615836306c223fa615c93106ca2402607c9d306c227a2155c36506c62bba05fc2ab017d301632391a484231c3427e85d704211996332894097fb1dc48a84bef825e1a2407f4853923a214c4944beb98f2402a286c50d18692f9e3bb8a048f2f041c176871104520bcc7bd879722ed2f4e1288fa8961f295c2b78a5087d31c641f448f1961e23c2591c4c1042d2a7e3be844e932f19345914041849a01022d8c5b11b4122ce38888b2927324e474345c3871a265a046c08d0b852a1e2928d7a950729544978ab90a1a2b3a089c1030226008a488c91121992a0603180ac94f3294c98a8a50924f2fb45ea850517b518ee5438a7b150229fc31d8a788dab00145118a7b150629fc4458511113e464a1a0c84d067e1ea41a08bfc8cb30cfc3d487070daa31b454a86588087010c4934a998a2e3fe2527ca4f1cf5179656a85e515310d061a08eec8bbf2a745538a8b0bbe2a7a5e6c51512c50126024932706251b0e99885170d852f265f58bc917de120c5e949b5937a26ec4da8483136525fe56d8acd12fe2aa25e2ca9f21de2aea596cbcd0db22f124afc64725b91ad64af86b4911b1c0c4464b198cda19a452c49ad935a15cc52b4b1194ba2b2c98489c0951f2b1c4de8be715610d5e5538ad3152e2b6455a83a30cde0d5a511ca8714fe2a14541868514f1242648485171445214e1d188528bcb2aa455b85e515b5013e0278f2304520bc24afc5170a16257a511c50f144523ce4798c568aa308b42a84939951e145c2858938951f24f42878b2c94ab2c44557850f124926e62b389b8949f159c2b88a8e80cb4bbc03249838f022b3c55c8505155515466a1855092ef295c52a8a5320be293a423c98312ee211c48549db981e2c643358b58917f276c45f4be78ae628aa35ec7a504ca1e146378be70d792d1e5a38c04985344bc3319138984b130420d85630aba32a40e38eb90895082e2b6820a984730ec8054c219916318c6e18cba962f2c5c61c4c1b991e31a42828cc0982f14347af4b4f96ae1adc5a74c159b160fdc6c94c0f8ce619b461c4997872a436a08fc11f132e1a5a02ac735113a20f4434854f1b8a3234617805518c90d560a68354981347ec9018dbe909f1c6438b8c848ba317444278d2694b71ae42398a5a980f49fc2234bd798f6141c2888bd6980b32e43368b40823b12cc08e92e49807333c6168ccb194e473471e4c01a492300410247f78cee124c3fb4c01814e48aa2bac57524312ffe10080ac97e70ebc34b45bd88da16f2583cb0716b219a45a74b478ce219a45a34441a59a11049724bd9823e48325a6c0ff228204ba3d6cba70ade1eb465f8b4c952b31b454a8bd4974f319c8b74b21974e2f646684b0b964219bc3388b0a97cf316c6378479180d2f66334866f18712efe985829c96432c843398bfe8c7718ec24149ab9356269c8fd89a2977719c46fc49078ade241a5d3c66b0cd230b21e0ced707812e862e388ea973333042c18c8e9703059474048eb8e0a23aa5b7d22108112dae662858319252d9e1a992ab06f92d563078022802330ec0084b4d8d1232f259bc3d701592cae18d8ece863b3b5c18e4b279d0a157a58bc3a318dd2c4e58b866d0cd619a45894b17962e2d343398c2a962f19bc3388b16960f19b43388cd092070d941ae89028cab1954352834b2461209e456860a862b0c54114822f0e751906550857f153d099e4138267140518a65838d328a7b0bb4388831d062218a224cc6a50c8234ca0eac1d303aa12647c9853c815702ac05282e684f309e44974b0f8cc6198456a45618ac224aa05ec5d501792c1e4ec854f0ed92c0e3448ad884f324ac8a6892c84c32a6c130892e84eb09d413c80a3014e02ac5d04b019eee3f8c1bf4af3a0020e122b0c925123a24b4951892285e30bc42b0491f9242247c6dc892495e31dac1c24ae594a6454c528488781663ed243cc879110d0f961af83e495bf007c00d812295871e2c3d1493386be24ca55fc31b0d3a3b4240fc28d103d03fe66680fe8bb71bf42ed85dd0ac12a5612e8b2881ff32042c480fe865b0cb435f43119e460c440238f028c5318a41954a7d894a371c20441918c6a171c0c843798e7e0de22fec5fd182e159c6104a5b90d20cfc83e8dd5177d28fe51f8187194928d64dd856d157528ce7bc8b511e3512ee25d923a94571c642858d32944b141c69949df93be15bc2bb8a36920b24142ba856f1845136629b83bf0c161bec26c44d18bda1b6c26847799a0e1de2020c041080522fe64b856d14651216940927f0909) (ReplayFast.packedGroup 6 0x1ddc14e8257058a414c7ae87150f0233bc0028735013e478c44e8d33033e0cfc5af80910ec5003e3bb837d0d421e04044867d002e0df43ca8381001e1a8438a80050e6a2274451883d0f0a0014167801700f21ddc41687150e9a33bc38683a107860ec46b9804b1a6603ac26984cb01de128c0e781c907f20a3c0f38139027a066c5a292ad06461c02075cba70d76262a025c7470582012c85e88b70afa1984606400f8cfa3bfc8a4826f1fd60664104800f0cb61aca044c079002e1ddc677800501120dd407580078e2a1e0400382cf188503ae386852d0e5604fc927828100c6181c17388ac81130df435082cf0e2a1e04003cb15105a001c69940798cea1dbc3268a09132e3b143bf86ef10f6416200bc0eb002e30141df8a052286197c234836f19de175432392db08c230c41ec8780802f041418f83bf08d20dbc1ba870d091a043c33e82df00f2183493386fb0dea1bf437785d90fa2449c5df8089002e167c7d4410f99de0c7c1df846906de0414087881d06ce03ac11b448d99de0c7c1df846906de041408780eb103a0d9c32a82378f8222f467787150ac208dc4424105863e20741df846906ee0dbc1b380eb19de14dc482863d020a19f458a84610e661a92082c3bf09b2182c08a81051a850c7e2468469063e0dec167836f01d633bc00285bb18a21c542dc45bb88d20c7c1bd8c48891b11a418f8cef01be1c541bd82cf01d628141b78005189216e476c848d160516e65028c7c863f16e423485bb01d604cc1ba837708d600a43448715140a0dbc1b38cef0e060c7c89285110c4a3fd232ac67d18aa0a722ddc0eb0b7233bc06f878085031bec37a82808b7311a4075837506ee11ac502836f19de00143819027113a0cfc2dd867d053a095c8f18c4b0c5627bc0488b5e88d719d43b7864d11561b4a234c46b077e301432a850308d2199423583bf0caa140c2dc4665a516196e32d860a8cab001467786d508d60efc602881d01d61cb4813889d141a0b3c32a86650cfa1b0c306466580e61992506c46b077e30143df846b103a0efc0758cef0e1a1f0433e82a3053a01e437d86f50dde1f44051808921a51f0638187330b751b5623583bf180a20740758cef000a1cb429b863d08d216e416784c10d86195450f46c38cfa196c03c45b9a0ea3e7426a446b88d64a2c8a1446b81d611ac2dc872d0d8628146778005057a00a43df831f06fa0b3c187835f0da916e6075846b0b721a843c0448d9db20b04335848c8d4332bc7b290e68b7303ac23590750b721e02235c0eb140a33bc23585d50c8e450c96d865f17161184618446b88d603ac6778005057a409c451878523c6312c350837d059e31943dfc2f51dfe3fac88d872b06a91a865398363148e28dc52186a11419181e30583fb0c0d11ae3df846b07be3012235c7bf01d6281415e80eb19de00141be87c1143e0b642358c568f830df42968eff22920aec7f581711956003c1928c57231202ac17385a5224615723dfc0eb140a33bc00287c10baa191c8a1872925b6197c92b87be8f8303ac15e8a0519de0014381837d059e1f0438a8735113a478c63387a8943f2c543df47c19dfe3fac0b8800f064a04e43e0826f143d1f0615d80ab2556224400c812902f916ee58a84610f5116e609f8f651ad2420c17c90590c150af633a876f18b903ae6778771057a140c6af837506de0ddc07583bf262221747b885bb1ada301437886fb0dfe12d425b84250b72048400c825525d103ae0508d5f06de0af43e0877119de001443182cf01d6314618f80e318f60c3a075cd5f10c60b3c1b782bd0f821dc4677800501be038c07588b916071e6c4f78b0311190afe1738593057d25c68ae8a72899f182c0ad800e861f449428a830f12590c7e1608515125a19843358970861f2234628830e857b33bc38684cf077e14c4988885d1ee235b46028da90de21bec37f84b5096e109415e836f06ee16e40908019063d0af626783bf1ada1bec03c8531103a1dc462f82d10d560af46554c5f899e0efc6b686fb20ea182a62bc07907ee4b6a267cc5710c60b84167877119de001462f836f0e2a133c63ed1e31a6631ee4f7879b0c55317e62b8cef10c60b84167800518be478c6258c6793de31961a5862a98bf1c3462b867d17fa450c2604c498cea19346244c5d8c9a282476286fd0dde1dfc1934c5790c60b3c67780051abe0dbc23087c1162a133c7f64c5580f217647f84c518d0e22322b5d209022215ac0e44b2582224bec94a49058a5e17a68de85e88117407c0459098800f01d4003834b0e2a29cc1b08b24905b00ec1a58904807b3bc401e44cf905a0d2c26740738e820bd41b79257189e1bbc0394c4f85ea0dbc77f8f3906a9199633287bf88c23fb2332c7bf0cc91e56305860d0cb7499c007410f821e362a230c65b08c20d8c3ca4c4b81c63fb210fc2f7043d2e2e39482f506de3bfc8a48f3925fe483a57ad05325b640e47f8800e8bfb2e2c8b085fc8f7f2bd4333915c8b7314cc2dc88af0bd21efa297c4b10a4a1cac09f852e98931c3430386f50ead199657a83310cc9310e58a870306fa1c541b38735113a228c3c2803d0f5200ec8a68904807b01d401e800698830dbc7f8497b92f6181a5f7d0531fe20c9a582c7030e2a3fd2352c7150e063fd43528bef20111a9635286890bf907be0f790f68dd3)) (q (ReplayFast.packedGroup 6 0x71646388c5038a24a219bc13b222d0b066578f6504a9024604880eb000e1c0c67780050e660cdc39c8fed0a060b04288850b1e220e241a2872b23de0fd21a2ca53068a2aca1c4caa5068a2942160c7031e220b0219bc733000a11a419b87310712142c53483af06de10421d7c005066e142c00283370a060ebc53483f5896204fc1e88413120a0ddc72343af88d216a21c4c75517422eb219bc4691fd9024607580070e0633bc002873301223fb43d188290582145c48c8917068a24a2160c7551b8a2b220e2c689250a45048ba91811119017e38187a911121eac3e287a71dba1a249428835058245048ba888d086e017c0e24269905e0fb211bc223244505e60028715204e08dc451836f20ea1f7c53940eb81d614740bc42118a660fd44c34179800e33bc07581790422038c882877124e208241c08367000a1dc4235421181be1dc4938800511ba08445b28b95176a2ddc4f58b870e2a19ac1af8a248423037c3b89271000a084419b84610c4e218c1c0871905b20d9c29d82370a0e164c5c18b5d13c61624134423791ba1c0c39a889d185e0e5c11b4337842223743b8838104830d9c1ba83772012122c4894179800e03ac98980e31a6e1ce4677877124e211848ff857b17bd03ae0038179000a1dc4381871501d60cc4882891d11fa24b41b185790f5226448ae40eb99de1c540bc80070712237c00287710e0608441d7848d12ae251c4808579066e29cc4c887a901d6090219bc8df224a07c436c8336891b084438a849d14ea2994813889d114629cc19f87850b92041491f43af99de001c46f8179042200141d784ac87132c4c46f80050e0612d41988609122e247447e892d044615e41c48f151e8220a41d1848d224912d658988df000a12b41d789190e06127453a8a65149a26bc8138579113e0e22256c919224a145453a8a650db2312a246c2230be623ac1d086dd242e1f8219bc33711ba3fb20bccd3719de001c00288df012212349898178893b143c53441798e2a44940f88179189507c60f89124891b00141d791250e2a237c048848d139a05e661588d102f112368928c4b0a2a1bac1ec870310a511ae7f6896d20110ebe2988771130e165c2cd8d6f075e048406d81ff0d5511a6338866f15cd06260c4912c88b744142f24443844601c471c443586fa0d9c805405795fe015a1c1c3c5241907b60f68698843f177410f43418e7e2162197c4b511690c8e3fe8736863f0f142fc418f8cce063a187c3d90b19050617c814085d715a462642e18cd621ca162c3630ec90b0631b8a06857b19843cd42998a121da2148c71d08b509a61af826884e30bdc31f400ba602002a048c0910cde19c492042478532072c0e780dd203d0906480835f1289043e0878b7c846f27848cb8b5a842319bc345420986c60d6c4d8419f895a152a0cdc61117fd06261b1835b13f5060e55a9153154d046e5658a9709062a9a087cbaf09062e32082c687086903ae387877106de3bfc1238291070503a629b8b2481a30f446b940cd968224fc4ea850d165d02fe537836114b1028624e80d08123394c5dd84fa81172f7422187e681131f4c2df405f83ca02fa01ec4b10a4a354200bcaf5177d001e00b80070baa3014323818322861ca496d80a100ea4a2c120821f07621c346b9881720b1001e00b8007077e30f400383bf002e445c240881d19de001402f836706ea0dbc1bb871500f2295401e8735011217f444e88a306f612cc593880d0f0a05fc045904f1445022e58a870314e61e6c3424089802e001c1df804b104d01e63b885310d55017e0038017077e4b24025c6fb0236136a007c0ad20ca122c51485910115001e0078cef000a001c025805f00f20dec04480910052449445c85150a221e6c4cc4091802e001c025805f00f2022433e837b06f20ddc1ba911f015a0d9c002902711363b747d783d51699022633e870d22ce105437a8c5680f3001c025836f06ea19f414e865507c240da025c017000e19f4048808906fa0b84167800f19de00143968703013e012c09980d900521a2489288b90f2a145428886bb00f203344b1898f13320d04444404b800e0df4170867d0122027c04482cf19de0014813889d114620f43c28795074203a402587151a6603ac26990bd060e29cc1a58b9a81d30df4003867d000a33bc00780910f2a0ec41e183a1204e227441e809f05b21c343959051224a132c2518d7303120c9a048c70d20a21052044c00f0f7d001e007801719de0014048836706ea0ddc074837b020a0b9c04480cf000e1cb451489d7234d041633a864d0862265c762897b1fee416406d81ce81d302441bb8375001e005c677800508d6022443180068113022424589948123003c00b8cef000a1cb404882bd1abe027c06c803c81230244167800f002e33bc00282bd162a03a403a809f007a2ce418740e985a21cac0748995093a21dc5d9906503ce0cba048c01705d6003c677800522ae022604f86e9007901e61e183b11ae6084201ecb150e06409c01e8fd4801f005c3bb807919de0014044867d001e0d9c1b78091059e0dec1bc810503360e843c0871517f61cd444e88a3113620f43c28edd021d066e33e860d0c16499c377887b1689043e38a804b1a6603ac86f90bd04e236c463a41058e1a14b4395813f249e0a043034091801e0dbc044867d00f2) (q (ReplayFast.packedGroup 6 0x7e44f7400d8bc21cb432983d9052e33bc2f0872d052e0034065867f0292194c394827d0f0206840d6808510aa202427d83ff05761364040817b116204f454f877d2256141c0e683ad21e5068633f8729050a0bd40db8eff22920dbc136826f06521df409c91890eba008c1de81a0850b12843c0867f000a178447884831fd9032e33f86530e5214dc36f832f07721b447b183c705f6087c10a826b0bca2a7c03e8508801b0a5c01c85dd00b6178414b80391eb21cb432985dd013e00143c09105035a0524394827d0e823bfc8a4836f05ea11ec948927104ae06641be83290b3a187c30d87510b5e170c38081cf09860e74065816f004e409c7f682851d5e227418285e7001a0cfc2f88a72804f38d40138dfe80b7178401c8f59013e00143c091050e0a18b431b90271fda227444d87150c2220f476e83971b1a016c5ad8b710bce412c2528339112918de1828fec8c5b178404f8781220a488c38a862d0a9e0c1c539462d8bc244143c09027113a21a42f786db107a1334308c781204e229441085528bbb14dc2ee42978bc21cb432982970ab73d5c1e9885688d7198c3348c9122a631aa1c9ca15021e1c54813854f113a21a441e85ef13e21b6c266846a852f0a5c33f81490bc21cb4329872904fa445424e86110f0218540d6808509f60ffc6c38081039613643ba84ed047a0e4c2ad802507e6113230ac5e1222a19fc1108729000a44242df8eff05ea4a440db826d05261f0c3be914a8b7f12843c0867f0bc223c42df4611893a194c39485370dbe3d8c30c86ff041e09447a88171064e0dd4284c50901590a5e14b87810bf117f640f837c8bf3088400287150237153c08d417980fe04340e7410f97ae27dc1af86930af104165028221000a178488281051dfe207c3c092230bf205e408745f986c626d2082c5e1220a28143c0810524450a5e29b82970bbb4a5494d83fb1aa63d3a14bc5e11b6a1cb4329860f220a127488a853704421ca40028733034a17f43a982970bf20dfc26e836707423c4c2ee862b13de1cc480241a5a29206dc0d2460f8e7e03aa2fecdb50e6617848828221000a16fc2f0872d0ca636d43999105093a14dc1108729000a1c1439887d5047a35cc128832706ce17f430786870ec61a4a307c9ef20162ad42c18aca8bfb139c58288c10c561f7c4f745f98c3209440b8838507ae44aa2f2c0a7027a18b419545dd8c5645344f745bfa446120e24189ee8b77029c05486a684c71cfc38784b30c1e13cc30c8262875f0f440ff435986b2043c8c683af16f100ee38a873511363b7444e803b10d21c146998349060a2cb48258be8837f06fc1988a17120e24322dcc3050b25166e6228c59253a412a161cbad172e2e244f685830586370a2cbc0050a9e29ca2c9c83d10d237142f791450db60d8c18384cd1435164632b920c8b1b3b5c1f643438b920d0a2c4d205155a2e122bec7710e221f745fe45798f9223ca2b0d10500a9154e5508aa9153a2194545454b8f4649744754533a04e228c3f487150b8e185228ed027090e1a1c44e88a30ea61e1452d4515955a3cca287c1cf0396040480f4445888a492a284c3d70ca5141e0e5844b0832079a04bd0f1012e460c01244fb87ee0ff486244d99a3233e2265c0ad0efa4b7a25ac6ed1a7902060868080895b2d8c5ae83c916c1127601091a0892b2a645e68bce80771c142f0803b17920d261ad87a880b72e4c5c2805b16e90796775908483871eac40d874b10221f1c3d488bd030e216c10583490aa6070c0f28369110d12363b8886f032a1b1a243d02711363b7438a8db117560d2a241c715204e34cc45187df0c5511a62f984c905490dc6382867104463ba2177c67f08d20bbc243849506e24434449446b88d60d7c5e8446b8e0a277c4408c6a88d31d740d04443946a15cc4dc4437886e159c2b68a38886f32742b98a2e8827104c2b3856d13a5104e59a857313a10d962098afb06ca27d2209c35d06be272a208c83121990ebe5d6848317110e2611c8038827704ec4c3419f8b12067a144c6af204d03ae38784b309e616ca048c071051100e6003803919de024453783631379024601c800719de237c0758389220a02421c4c007007233bc46f80eb1a6e1ce4048c005151e2b1c002871521de0cdc5514039807233bc048834594ca0d8c4d9409181220014677803901d607141a28363060a270c23c89ff13810d1667781c5135e29d41af8a631dfe095c539824523362632048ccef012200e20e2d16b14d904164da835f0c75024669b834e807307140758733000a024401c8389152100e607580910e66071401c8105000a1c0c3d48a2b11120d144c683d915690d161ec8ab6820b03ac01c81c50e6600143818acd0f521e9c44487db1596172408286b6807334dc04881c501d633bc3998005000e0d1401c83899fda142c1ec8a8c8073001400380eb012233bc3998345038a3fb45158503071219241ec803914a6110c4db438987b229a21a2c7550d262b2a0e2c007220a34dc39c409181d6001c0488cef1a6e017e8828733000a09f402f81c5000a28ac38187a90e2a3fb4877834505522acc19b8aa4855322f444482a925090d160028ab7066e25fa0e2c7031fda1ea428b8889117a0714496405f8e660d140a48a6d13762a44564805f15990d1638187a9111222f45368acd0662) (ReplayFast.packedGroup 6 0x34dc39780310ee2001415e8970806300ec1ec8030807734dc00981588063004c69b800500620b3c39780b50e2e00ec374873511461e1434491848077004c01880b50b8e34dc39782cf000a1a248c28889111621a444f9113204e0e8488b8a54806322b4002803100b621540068d370026032c38780b50e5e0a74151807f049a10fc01d872b096214cc10d85030b2100ee12b803a80b7004c69b800500b60b3c39780b50b8e1a248c28889111621a444f9113204e0e842818a550d621ba202dc0131a6e001439780b500b61ba4299405b9a6e004c3978031007219fc14e80b504ae258401dca550f3e25c2018c0131a6e088400285e10e5e127405a81e50a062954374872b096215541664025897a03b2009c77700260f6401d80250026017c3c0807d05be003413f81ad0e52052413e800500b619fc40480851b0e00c40b7809706520bd40da409786de0ddc7c1850f0efa326a018ce7f1b9e3a3c6e68e3f12ca00c483f8eb080b70b7c02f87291a6e016c77f81b707ae1f8a03ec013004a00ec02f8d3706fa21541b7805a80bf4a5403f805f051e087c4a5405f8a6e0d1201dc01307b2178400980250076003413f8d370f02017c03e8081047a025c422407d8bc200ec2fc405f8bc2004c012803b0f020adc11e820f20ba17e201dc70f252a04447a7807f052a0a4c87e8fab24123bfc81e84f2804b004c1ec80131a6e009401d81a1007100ee01280131a6e185408240258026003469b8537004a00e436f832f022a18641428845043e09ac3514025802614dc00685e1004a0b7c0aa4025a22a14dc3948d37004a018c0bd817d251e045468583dc804b14dc0aa4013802604fc296924f00c20ebc160837700c60a5a009c0131a6e00142f08781038a017c38a8735113a21a401d82d9004a2b6c2e3807d0cfe20240428feb02e22a7c1d088f10bd901f62f0809f08b5009601d82cf000a1c5400987810e6a228c3c286690d7e11cc03e8809010a361c040845d004a072c7f58101072205c4137912b083206aa03ec5e1013e1e04002834b06ad00ee00987811a6e00142f0837d10aa0d9c1b7809f220a00ec1ac405f80261e0469b800509421c5439a889d107a017c167807d138629d455b88c3155101f600287150f021cd445187850cd2461434487150f021cd44528821113a227c161405f800a071438a80130f021cd444d8edd113a20f469b84a12412017c2cd89c314ea230c55b405f8942001438a87810e6a227441e80390cfe0a8c14e820d00fa21a404d87e50742017c1b7826d0996130202fc669000a1cd444d8edd00be30c2106c9bf156629c44618aa4838b004c3c08d37000a178411087150e6a153c44e886911e205b66e28ad8813700140f283bc80bf0c140e28b7b0c4d004e0028337001a017c04d801300724a5494d81111686105c1fc8f4f051e12dc09e87cc80270b7c29b870f0cfe1b7c7b183b9065e1bdc44c8965002602ea04dc537068a00e433f83b907660cbc14e8899042a05b202fc00d1a6e1784110849d0e2a083404d828d052a3bfc94a805f0c4a08242cb850b0c4d026e00685e1093a083429b8d3724120d1402f809b0c563bfc8a4820f04d1026e00685e1093a083469b8537068a017c38a8221000a026c0f2859706c626fa1a2c37d06de15aa106c53707720ecc44c820d02d9026e2f08715093a14dc0068d3700be026c2f08221000a0184031823d041e3bfc2fd89ef20ea0d9c802409b91320e841a281c50a1611e404d8ab2877b19a438a83bc858720f438288e90f4616e416143bd800a1cd444e88e90b26165a166cd7318110a161dc858d080609440b641558e5212743ea81551ae62114128832b064e0b346ca416d89aa05b426e422f9aaa11b429285a3195e1e0c92741f190f6008a006c00d157a07c4677800d1eae0a14114822f0e5a178415d872906d6091c1e083bc848f218c6af857d048e359c14a903103950ef617683110c4647ca0f8c1f1157a00320f8cd37050a00343b880050e5e0bec0f88339890e25c217dc53122cd0aee69b8652852f0f5405642858eee00320b5c72b05da3c8c1148f5715be0c440b58f77065507361768f23008e0f44178400d9a6e0032065c6e903990036396800d0bc20f64329400d819633bc0068159800a1cbc0ac8a55204e228c39782850cfe1f7c4b8428594aa0736813889d107a21a4892872f0e2a2344334809f039a18dc53241f98a3a25c20acca5502b229540029027113a0cfc2bd8b9105c610144a9897082b30014813889b1dba4a9c4b840cb801a178439686530e52032c38882ed045e08a47ab815901b215040fc81071f52186c3c187750e02128c3cb872d01b215043ba810701de0014591872d01b2409c4528821113a20f45fd84cd0aa507e617687110e520c4450091f301c2186c3c187750e0105660658f5704520bb4396800d0bc2194c394810b1f52094c0ac40cb844200342f0872d0ca61ca400291150e2a2954813889d10d220f406591251f220e5c0e6836b1b0e16fa0e6d1250bc2441404f8a9121de17bc36d84cd060e2992065c5e10e5a194c394800d093a445406581cd1082011c4cd8bd3047907361f58dae819700342f0872d0ca61ca424e91150196266c7d48251056e08f2065c221001a178439686530e52001452a91050e2a153c3998841244630545c88faf06ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2492018c4b30e7e1c3c01480310a06364c2aa8a550e5603940a584eb1ae6036c31782c881cb003401481110062140c6c980ef1b520e84002847b1b560392088ca4d0662245a072c0e51232145c536410f9262145c57740ed866225f435b894081cb0cc411185f3020a21c440082d312c615c44ad40bb820a29ca018c4b3005200340029027113a00c403984611fda26b40768a6d0ae626ba018c0050052409c44e84b3001a11ec07280bb00622a1205dc0ed017503960148005074a07e439740bb8e0a01062578a6c806300c41988aef0ae22b9a018c93d0ae224d2014c00d000a17840148f571eb233bc0ba8db501de43e493b8eff02a200c46af819517ce02ec22a8240806300342f0802919de49dc0a88f5701de36d400280310082198c33887f31e8e0a2459d4041805200342f08cef24ee05446da803102ea43e477f8f59142a0884002810f044200140204031805200342f08cef24ee05447ab80ef1b6a001401880bb06822d2a05dc66f0ce21d142f08b0b22a62c32018c0291eb200342f08cef24ee05c40ba90f91dfe1de40a882211b6a00140188341164e32ac1b380410e623b6480285788083178438a854f13be18a2018cdb517ce1e048138fed113a1e2c1cb8364805300342f080e5005208e40ca8038805300a400681548053039401484a1001a0014018878105661184180818306121a4c78984c7154d00c6072802909420034002818a805300342f0809b005219c405d80e5001a178411c80390052044492186710e8a026c0a48005035e409c0b5889d109a25da014c5e1001a026c0728239007200140148731035e110c01880410177295c2858a528063140c1d9801d065e01ac36f8f6307721bc40d2846120120d9c05d8cab027a1ef4128824f251e1df40188c0721b22262020c609044601040dac0ef02d90686111816c8053003407280050052110c0c5c34f1fd900a60029027113a039400685e1047200e425980290c1203b44d68fec80530014813889d067e062c77f825f2486095c01481a0835f178400680e5047206ba0b5c9d31392233c4e788cd02d506be3688038834329cc8988b3c831700142308fed0da248b2072c77701c905de06780ad091e0b9a072c00d01ca0556338866314b90446338866914bd0396006800501ca140c39881110f0204fc159817701de05540ac83010307178459c816d0eaa088c156416d8e0a152a0acc749178a159c2b48aa082ab140c09f924f0e56065c280859902aa0dd4540415586fa06bc657413b832e0a5a088c1111b5e2c92072c00d000a055438a9027113a21a441e884d02b205b47f6813b01ca2bb457483c915dd0396002800d204e2274434883d0e2a05b47f6813b109a0d7425682b301c904ee1b0813b14a105b61da85890e9221a42f982a5178a13246f24159800a003423d8159150905ae81388a51042226c76e87152096160c30983691e6616d4929920682b311ec002871502aa00342d48005204e22744348715001a2c3c11185f3054a153c2648aa682ab0034074c8ef01d104ee182830720d1046e17a8bc081cb16740029027113a213441e87150292032c4ba833300d6200c7b48faf10260ae41b681d103b2077428a8e69095a2e7c5c280e505d504568f980db1f5104163388c7e81db21a415292330be5032e3388361046d026e4b08f0f1b6a1cac002813b00720864117407d8e0a1cd42a78b11113901066998f130a0632b2018c0a507b500a6387873f0966098c01491bf09e61862014c70f0e7e12cc131818b05ea28ca009d13114e50036014801319de00340028041006219fc3b88d67260a10fa018c041006200a4009800d157a00146778771260a10fc7ab804700fa1ca41b582470a7901f669b805f000a33bc11085e10e2a158202fc50322cd0106014803b9abe218c1ba837705be122c056846d1a1100c6014801319de08a47ab8047078100a60098cef04523d5c023802900621cec04283ad1a1e106c7924031802600ec0188097007600c4009800d1a6e33bc1108f57008e03bc396800501b215046e7804100ab1ca429e40418e5a150406c869d0e2a3b442a787ad030500c60148013001a34dc01d8cef045208847ab804705da1c4400285e1242a0bc40858961006223c402f4029802634dc01d8cef045208847ab804705da00142f0807d0e2a010439d910500aa1cac1ec811b0266302401440558442001439680d907a60152020c005002600ec03e8715001a34dc67782211eae011c2f08a01133a0e348828041012f0f640b54041940a1cb42f080d90a82153c3c68d33008239c40dc8e3e80fb004c0068d37007633bc11482211eae011c1768711000a178490a82f102160734018910500bd00c639486e300623ea202fc71514aa153c39a889d10d205b201dc013001a34dc7ab8103022e3d6467782290442011c0778005007601f41468eff012e156c5aa8fe302e2017a04bcf59000a17845f39105021e0e4c02d871500a901f6002800d00263d5c67782290076269469b8103022e3d641108047241201f41d6805f05de2d5202fc0ef000a2854235805e80fb4824002800d00263d5c6778229007634dc08181171eb2088402385e1220a017c02d87150f02015202fc0ef000a08148a4839280b71cfc591403b8206011c17687111d3e0544113872700631e0c21f40138026) (ReplayFast.packedGroup 6 0x2fec042850e8063052c0188f55217614d41fe83f702d2431404f42198d0e24420a5d17f02950646105830714f9052e018814b1eae33bc114815385da1c943b590bb1b32192c05c414f829e057c0a990451b85053e25285b71b9221840a78f2e8297089c018814b14da1c943b3814b1eaa140c3b58d990e4229d45348a67123229c425285830d1206440a7883882973d5428190bb0c661dac6cc80af0e421c943b38219155e2b345508ac914fe129433485c706b6052a10cc76b1b3202bc39087250ece086410f80f903233d54281876b1b321c8485d87250ece178411b910514fa2acc55b8191151908de200870b0cfe13ec09284f10ead087e382892d12362484334835b041508663828aa914f62a9454e866906b649aa057c741015d082e2c1871d1b790796176811902c20c4c0fe80a79f523ddc6708329014e051a08cc2ed19de3d5c08c810704b63ea2090c6ff05ee0be42aa84d70b2204820b0c259017302e474b91651f5102e619483270172229a018cf550a7e00c2067c20b05a500c63b587250bc200c41768cef03fa49dc6cc8fa8806342ec3288161044e3d54295876b070a0e041ba82e7018e033c1b380ab21763d542008b1d0bc208e438585a50436192c1fb8031039e03bc48f821f1bee055c728403187020d9c2f08b4b0eaa00c40f280c3043245443408449080a08be2c191d7156508661178b1e83cb29cc1118a5c82c342ec3288160835f0ac49b4416195e20b4485d8f55080247f42f082390a0618cc3b587250e16089c092864b1b3208642a481e502c223f448c891b122e06bc49542198bc22d2c018821902c21cfc0f2422f8bc215fc3aa42278a6a3d5210cc5e10eaa1a7c01881f70bc21d5434f857308c22c7c2bf8218828b0ddc0a28324843f054c0b28dee8437229c0e740318062245a10cc7050bc241043aa42158e8e18d46e2868923f636fc4338869056a3b7444491750d721aec2c38f86841f2ecc0b5420da29205fc0068361060a2d244ee8b5916a611ec7d88689167e212c433420b8ffe1fe4217880b051613948274205a3de1cac627420185f243b20fcc98118b607dc51041ef98f2392a0f2c88f1e7a051a0e8c3351f021e3a057c2f506de02bc8a441c5998a26a46498b6b182e29220e1c29f0546083c62041bf8d3a2caa0dcc51f22cd06de3d590411032054c27441b5884607bc07241099b1612cc8d481090046106c61282e30ac632a42228eb9089106be1118410834b1c1478987a3061220a441f84d0832b0d841838b5316922ccc5ac86891ba5062e3d98b6d06c6280a0c1cb8f06b62f520b5c16b15f20d745b6416b86c20d6c5844169940a285439f88d282ab228430941518d12400a0a5c8eb06121022099cbb116d22e3a08dc26f1dfd03b66088c271796284482f8c1c81771adc2f080bb169d03962598b2681b73c94415408989fa017203eccef02ea08ec109927703fa0bb438880050e7e13f42a686f100ba14c43638d5f0402017e1b38375091601f202ec77101120c941ba83770d5500a617a805c801b00a402f800d0052032e00288631abe0d9c1ba837702ee01f61a88fae8063088c48c4029801a05540188cef0bc200340ba823b042643e477f82db04421c4401480050e5a01f40658c7701b21254141835d01b623ac2e383d90265036e398815881970034014803102ea33bc11085e105b643e477f823b042601f43988f5701de1c4438283b70196036c28b816914aa26ec53f820b05062aea06dc503000a1c1407288eb1e26036c36d86dd0742243446488cb12c6070c97340e5920624cc47f40db8a06001438288eb1e261b6c1d08da9222e242420686b5130a216a065c031001a0edc014807d14aa2584399407d806233bc2f0800d02ea08ec10990f91dfe49dc0fe82211eae03bc17687110052001438a90270a9e2274434883d1b8a17bc36d807d01961334528897514f5032e002815909fa3ea43948ad880fb001400683b700f900c60068029006219c40884031806200a437480310052003400280cb037e062a065c0cb14da00c406580db0b1200a4006800501ca409c7f6889d114a20f441080ed06ba046c17a8a6b12d24492076cae901da2bb208dcb5d16c203b680b815f1b2d03960028949129a039481384a70afe046a072c931128a0d747f640db88f6032c018800d000a1c542d440cb806200a400680050662036c07280cb126e24ec7f68307051103961da82230e2a153c4e340db806200a4006800508f6036c065897d1fd9036e198800d01b624dc2b7893c81b70cc400280db12f2409c44e886908d1036e2b79124806300a400680db01da00c44a785e112c20e22018c0ed01b600c4014800d066230ac07281110a060014111810502da0e840778d7b14a903960728a13137503b606d80310052003400280ed248e062a087c9e91fd903b61988c2b021e03b42098fec821f26ec4c7856d1fd903b606585670ae6242a06dc0310052003439680db0a06052c49c84b109aa043c1d08029001a0014198893b127a159c03980ec8297036c281803100520034002814b06620d841118923124a29542b381b51add052e2818005129e12c426a83a112c22dcc0398a730d6e0d7402b851712890396396856712d6258428c40db806200a40068005022201d406d8a6b14da159c54240db86620d847f689230ace)) (q (ReplayFast.packedGroup 6 0xb4c493406f801a00c403b86d10a6e17a2019ca611512025457040158062003453b80150ede01cc018800d0bc200cc1c28b1d1a6e49c41678f3f04722fc40b580bb00de38ec01f86771dee122420c91510ac6111c2258d8107ee0fec6a9406f8bc21bcc38286930e9605b45ab87eb01de01bc14540bb9a6e03a2019c01500e600c40068d37006501de38289c515122ae45708ac50cc60f92019c033009a06845f885e10de60412019c1a117e217843b7870500663bfc921836f04ae1d6c918837f0d260b3c7748b56806713145f885e10472052401984df027e3f7c6aa85251cb23a3c2ab8e6b03b61ee43e5851a8067033c0d08bf10d26178438286f301762fdc5248c9302da0e841f280ef1b1632c200ac00d006229dc00a8077035a09f40398149006200342f0811b034a1d0417a82b322923bfc1b7847b033249c42ce826f06fa30a401f8c790ea20b3c146828f039e04347618033060a2b8c0fa8ace80673a2c7498e771c6e194c0eb8bc70e5200cc1ca8e8c83eb1c146d0847308f2279c54d41a5806200340768073002a01dc08d8031001a0784039801500ee046c006803115c60034018870515562a241ad83490e960694444880107420e8c54d845d15fa361a08dd2951e9e01fc5a18ed7023607062c5903c80ef00c400680ed00ee0034018807303820acc1b780f103cb01344e281e51556260c55c80fb10e90706018800d00ee01cc4e28031001a0134382818b0f4620fc5678aab01f6370c06f8ab880ef0034018801500e603b4067807683032b3c2b989c481db19a457140778062003403b80ed06c6062c5258eff04ae086452440ed8e0a1a4c8a2816d11d63c4c44480ef0dae1b6c1d08d8b149203b40afc36f01e31304394882481db2a1c6c58c7901e22a1c6c58c790f56206c0c0815f071e1b7c076418197da216c64f415f859e10d203bc03102920034382830515c60cd44e287a5100a201c3fa8bf50f3201dc5448eff04ae091457040778e0a1eac40d874b0f8e1e943fa87a911122b3c47188e1044a09f40af8da10d760e3c23b847d0d1a3fcc03b81f5030207020afc2cf2412057c2a18ae114161ada0afcacf158a14bc82f8ab8802b00540188091801a29da00ac09100e600c4006815f035a00543a4816b06c2083417a82b322920dbc23d8b4916521ca4599817f06522cfc81d85050e3a2e9200ac00d00622fc42f08b07029200540f0cacf0ade2aaa00ac16d11d63c4c01a85cb0b9a0cd447088e315562014079801482bf02440068031034201340af41a19bd249620afcbf10bc22c1c082c16d138a03ec5554091801a00c40488a7681eb21449264091801a00c45f885e1047202448f787290ca61a7418d8e94812301cc074800d006205ac0398149012103c65fc8a4b10b632ca067d24d0da248c2048cbf10bc22c1c19a88e111c62b3c53089c5100a15cc082816d11d600d407885cb0b9a0052039c031001a29dc0398031001a057c0d08d37041e1dbc4978a610ce2088c9898aab01f2033c4978d370c6608145708a8914c209742e482230ce2271407a82d30ffe10bc3fa8091092e2a6a0d0c0731a6e057c039800d0062083c3b7892f14c219c41119313155603e40d080cf90c6357c1679271019d06864978aab01f22984338820f138a15dc0d0415f80e600c4006815f1a6e24bc5678a61155619c411b415f806201cc0068d370ede24bc5678a6102be271422c8a8915c2066c2b8856715360e94562419b84ba0ba41b08705068e2eac1b8415f844619c438280f503ee15cc1b0874b058a200403882d31536490c5444073806200340398a76829f15bc252871d0b06053a039c19b22ce00c40068ae3125e2b3c0398aab0a260782039c031001a2b3c0af8ae304fa066c2f08073042a058c018800d159e2b8c334870512c22a6c2b8847902a20f6456e42158062003447188e106c60c141ad89c5042a2a2425d8adc82bf00c40068ae30cd224bc0cd8a6104460d840af8aab0536459c567415f8336459c018800d14c20d84111819b00e612c4018800d0bc2057c0b1c3d92589057e5718acf0cd224bc3828f63153615c47f7816d1042058c0af846280e700c454180728337087c2818031001a29dc5718669047a2aac1278527125e03e43b88ab9036e129454484e306b6271443a857510c615a454d82df05b22b14772819a849f2b8c334892f14ee140c1078a610446149c55c80f910ea0a642b489c5158a218c23d8d5f059e033e5448367019d08f6298821f8a0600c4006821f047909062b7840902be410211ecaab14ee24bc5718acf03c315bc11e8a891dfe095c57085c90d0e07842f881e510fe2b1441f8438847b19a411b8a610ade03e41ad911d04ca0a6c1d185eb153619fc3ef8ae0846f088c1b0829a843f140c2908072821311f47dc4073806200343828a77125e2b8c55c8acf0cd201cc2c1871d021227140db8a8906b60b8454d867f07720214226840515c217243439072836f0bd41b58eff06de1ca47f5835482130d8c165407380620034530836104462b3c5718669157224bc38787050bc2160c1708a9b077206dc2b38573158a271439f84b3021220dc03984f301de2a2457092c5068506de38e858306c219a438281b683cb0d8c1ad89c508f62a22018c72506e600c20b4c2ed03ca3d5c05c822919dd054e0a98f568297) (q (ReplayFast.packedGroup 6 0xbb467787711602149c0a2832706ea1aaa036c2991555017602480150bc233bc7ab877107020dbc1ba83770916017403682470b820b6c674406d802a0bb43b88cef070207b41b38221260a00c400685e10d8e0aec03692c513561a7418d8e0f02ae399a02ec77119de2c047ab853102160172033c4bf1e923ae42ae405b8e520452024c0150bc233bc02d807b00b2178400a8cef00b61dbc7ab817505da00c40068067070218cc69b836706de0dd41bb82db03fa22ac02488db0e0a17840474049802a1dbc2f08cef07020ddc1b782ed006200347ac9215260a07b42a080d9080602c41a08048811f30ec69b877904ce023c6da804d15c21bcc8058ff50d1e2e62047c1fd02460244072924d17d501ee69b927680b3023c69b814505da1cac19383750656050c948876f19de041498281750e2208ec87c82db04260a0c0d58059084a20ac27c84fe80b322ac3b786a9085219dc03d8d65015a1a447f085a10eb2114402982af0a8a01640ea81f2811f0bb4395832b25221dbc6778105260a05d418885210962258469b85e901b622ca033c05b0ede00547ab817519de0bb42f080671eb2040c04787290c9234dc5a88c330476096c579869b108a47cc24f824a811f016c69b8031001a1784379801500ce3d64006803119de05d47ab8db501de03c2033c05b002a05d467782ed006200342f0808f1a6e025c12d809100cd023e02d876f002a33bc9828f5700621c4400685e11602023c0d69215020e2c747c7854101b205a40a3836f06ea1dd437888ab01620d048a88b27038e02641c286c50cf2343405b40b18b3a31e40d58e071cc239bc0ab81d0811f33bc17685e1011e34dc048c76f0d8e2bcc3fb875a811f1dbc6778b011a6e019e3b78cef044205d417685e121f207f43638af31dfe1fdc1339231011d016e00a8f5702ea33bc018800d0e0a17840338f591b6a040c08280ed012218cc4e292c50e52058c114805b104a2b1463c80b110b62a220b1c72902ea33bc2f0823b186621141eb92b4820b0f641534091801a00540338031012204141e989a4820b1ca47ac8db5009a33bc11081750e0a178412d8c3325220d9c13388eb0d261b5c5b5900a812300c400a80671eb200346da804d1eae03bc67782210122041477f836f0bf90246382809081e3013411087050bc243e477f8267012323ac3d186db0b8e20fc6348c1b0999019e00a8031001a178404880ed00ce4b141ec80978e5204641e9831480cf0054048800d006248542f0809702c603c41ec872b002a3d5c083921519de088417680310e2200342f08653032e08a418a869d0636376c7bd90a11d7e45dc58b8c0900cd065e00a8cef044205d4018800d0bc2096c619929106ce1e441ae8a8882c71cac90a817519de0bb4388803f1c761cfc23d84b9032e42744598f0d22562fbc82e40f19eae03bc677822105da1c4438288eb0d261e8c2e2883f09fa331463689a9202e32c204bc01501224854018800d0bc203640cc809702c60c541e9921501b215040784163802a485401880d90a8233bc1108175001a178408c90f90e523bfc32981631d420d7419d87908333485406c85411eae05d4677803f1c76066411483150cfe30920ccc1190e5203c63298abe812f3d5c90a80ef19de088447586930db6102463640918062005400685e101224b1404b83d919de0bb418891f30f061ca47ab81750a8203643ba853c812f17849628729138a3d5c0ba82ed0216176c46c882503522b14544818707b23ea42ce8c7904a2357476b821681230054018800d0bc2024404b8c2901e1025e00a8f5702ea02444ce914905da17843638031001a025c0b6c0d902c60d7c51d89151442053c513416381b22fb44b38bd5029e2f6a078c5e105da1b1c7ab804d01de33bc110914511d6217c36d8097009a0364204898118b628842868c46812300c400a8f5702ea33bc006810b012208a40e681b7020a03b4078923116aa4932082c031001a27141af8a8881e333bc1148f57039a0884349914510be071204ac92f159e27142868ab8812300547ab810b006233bc110817505da00342f0825b21f22c1c77f82670302023e8a288eb1e26217c2e383a1222e3ea439489a7198229142868c8e80e7023c0be4015802a1ddc0394077857e218a037c2d1241100ce06f8211115d005601880910066005403980310bc201bc3a082f522923bfc1b7847b24e206641be87510ede16bc96292950e520c3c948406f80660034018801500e617840378f0f02c634dc3b78a8914c207840cd8ae080df01cc019800d006200540378d3715120d6c03b8705159e2ae457181e113061c742c1866913f101de5a181c11e9d01be0398015006600340188705159e2a2455c8a610ce201bc3b780bb155607844c1819080df2b3c55c85830e3a298457180e903c2260c4ba91f4806701cc018800d0bc200cc1598eff06de03c40378be104de30a42d981e480df00cc1b78015006217848f7872919d64b12019c0150062178403781631a6e00340188073002a01bc2f0818b0e0a1bcc03b804d0e961fac40088110066271203bc0310bc2058c29283d9085a0fd2037c00d00620054039806f1a6e178461492c500ee183c0f2406f801a00c40c5807300de17843798bf10e0a01343a587a30fd62004408883f138a04145ea8b29012a31b2082c0fb230e) (ReplayFast.packedGroup 6 0x2554239915101e500fe52a8005204e226c76e88a30f0a1c5409b8111001a237c336803f21de34cc89283bf0082018405a4041a50a16ac8ba403f822219b452a8005204e226c76e889d026e003446f870306c200fc05a872925020dac02040619cba1d4c19c403f96f629a201bc055159e018401b803f0e5603b409f852d02ce066c38681c505022822078cb1d07aa1972076c061006e1dbc01f872b00aa003456b8a610e1a19d407687b101e22dfc07c820502d503e63398b8f220e25647cc91511752129c2bf824081e3298455580f10ce62a6a078c3610e1219d4386876f0f56206c078897322a2264c8b4840b135103c638487ab102a0a6c28990bf044230d2076c70d103a12c42cf85211ee206ec786823e80c30154567803f00aa00342b78ad726222aaa01bc055159e015453b8055007e1c2401b89db028e03c40a480ed0f4e3b74296813f01be493c031806107b20ebc09d811881e301545308361028e2aac01b89db007e0604571892f0a260a6c07c826504420e846028add040a2b840788a88828f015401f9311030104665718add24d22b1201bc05524ea015401f8181015e29841b0896115561c243d387d71dba1eac40a928115c624bc56e88e30a260a6c8aa90bf0e361a248a08221006e1b6c25484ab080e4c5c3198616815f0eec940867b0e1a1cac09f852d0502059c3054073a06601ca03ac53709020efc33d86e125021f54016843d180d00fe02a800d007e01d408c80af035a03a471d800b197615bc0a3411980ea00fc02a800d15ae09cc00580cf1c7501d601f876f00aa04640cd870d0cea002c0e281a50d0601d46138cc1198a320c2e7819f22a2327a03ac1c500164a840438f990cea1c343b781a10702454403a836718f205ac61141a18016021c7cc86750c9a1dbc0d08af9173a04cc5bf82d713e50686043800b038a4a847cc81a103810716218864d07ae304c91a85d503761a6c82c80ad04a205c20e0c087034a1a0c0f280118f5222f400841a58cea19343b786cb0d920b7421981711155002e33a864d0ede124c94083bb14320b5444186c909de1bd400585bb1525021e33a864d238a021c85c86cc833701540c0c00d15ad046601f876f00aa003456b8ab9159e19341398675019e0364321883d038103d62a080d9024a03dc6e181f91c85033e941881d238a06ec37780a6815f033c026403f815e046402a8acf0e861d242b9856f028e03d4026803f1c7611ec940816281eb45f407a4147801a29040748c62815f0154567805524ea01540068ad7015e0154940811901b63e645718ab914ee29844c18a9b0b060d8417040dba502191c1df84810a6e11948bd8f310ea61bfc1eb847f0856419c20185ad23e502be006805502322b5c0a38a7701b602ba0a3c3bf0c7a12040af816b028e2f0c5ce8bbd175227cc5b686891bcd051e1df863d0902057c0a3411980aa49d4567819b03c201540068ad724ea2b3c0cd81810e524a04232811924bd0606006805515ae0efc567927503362ae42b8856715c6060456e8a7715362b1403a804b16f635ac41b8a89117a088407787fb05a5066e0cd81a51f321eac40a81c1957224bc53b9119155506960cd800d15ae02bc8bd8753157229dc384820a8337313c0b540af95c62ae456e80af14ed066602b82ab00ea303a0cbcc1f117e1b4431c418f8e06063a0cac73511461e142e8418f9fda1ea41544185909e061433686730f5e23dc47a8c891992142c7d78f691e663cd415c869503b22e8a0c2c84f0e0634cc3d48a2b19120aa464240f18b9e1c6c34483610cda1c24174824304ba203c43f87f51a8205fc7a088c101e236cc3af41698b0215320b1c31b02c615bc6378b29188e31a45ea8c6d0c2621f41214163863649d43d487a5117a1fd461d84750c262e645b58c951666090c5ed4147a4ea1c243d3880b0f4a1fd43d488bd063630ec309875f00222ccc6498bdb0af6063a09bca6d06622492096c0f7024a07ba087c10f1fda11ec02b411989660462091c005204e3e5c00287450d12463494f86ba80cf106c03341198e7e1c3c912927a8137003404d88de822b293c2218a6b11de0cc4491410592d229aa07ecb3908f60d3a079cb911e6902fe58c80bf1fd903c62b88567007e28c460e8d83078a012c33d80ef0c1648ec11082d317c903b60b583610566250a06dc361032a2ca2061c64f0e7902c62c180b0816f03cc07e8303217a114c44a40b18b6a36ec8ba40af8e1249aa048c5f50095015639087250ece3d5429f90bb0c9e089c057876b00aa2c747aa8503217618cc0068b4b158e0fc429583f707fa100457882cf015616941c0836706ea0b9c063821b012202c42248405045e2b4a058c015087602c400a843b0f5241047c5885f0f5e118c507896f181647b45bb4055a176193c02a4001824a13c400081370d0e061202acf55001a14d4295904306ce0152058c5b10f5d025e6448687190d024606189a1058e267a02ec8a70391015653789bd158e2ac487f8aa2809304b4336866114b900563838709170d003600687770091003600683d900b9003602e8729009200542f0800d023200c67ab8cef036e091a006c05d009200541768031001a33bc0ba8f570ee24c1402d8251078206dc02a873f254a271456281871511023e38882ed0e0205d418e8f5680bb012400a805d0e56)))) (q (q (ReplayFast.packedGroup 6 0x3e6405280390466008c09c919f0c0a004c07780f197c605ca009c7810e2a1cd444d8edd113a20f43fd80390442139c5d380130412461a052c0c303160c6c61b87a91112029416780f0814b05c4061867d053a17ec11980a505fa018c01184210272178c07540c98006021c00580db00d603cc0769059188219f406184a101e6028c43d871302720f0c1d0836f06ce2efc110860107f203bc89980c9059e03ec07a800501f103ee2508f990f0204cc493818b186e09ea07cc4a101ea1cd444e883d09a62e9c7b640f59f32062c18d8c370d7903261b7813909c20d9c2fd81c3014a0bf403180c90abe109c0758503000a01847d740f3a072279405f40f18d7630e464a819d198d03b633e80a3064a04e401190590466032a051cfeb04aa028c16c85fa81b7021c06d837506ee1df493f877281d303ac0748fae81d71a742ce831b18f23832074c0ff231a04ba06dc003010e0eec05f800b019608cc011813926d60c9206acc79037d032e05f867d099d0256580815a810719f400c82330106449a005c06b010e031c06c80af00160254002872f016a409c34488a324fa1e140f58a8c812b02bc55c80f5107a217c04a403781b215042ce812d000a04d2005c003010e031c050806b01b219f41dd8037000a002c39740c78c9e42ea035c087262201aa060c72b1ae6243c01140bb828601e40ff825481630e041c28377225501ae00180b1010e0efc05f80bb07d901862218c7900d603fc38182091172018406740bf8cfa1764115860a81771bec8a38ed68163000c043867d016202de1df8d7909aa02f484d86e68163000c043867d077e0fac30286fb017a136a057c137159d028638a871d157102365c88c78810f021c69b8002810f021c006808d1e9a037c454408d801a148c45483d90a464b1419b4087801a021c00288df158e2b540a48ab10a16023439f809b032e03ac02b80ba81372b54558927d0d122b42046c00d158e160c002844302be0624515927d0a161ab479a4087830242ec1f58f5480f31cac1004077861614146314075907a1c7c8b98bb711f623e46318c210ade141425280b680e30c5c380406d88f202c202ad1b7185a322c5908ccb08f2160c949403781b204942a080f7006d00a665d8c8b1482268c6688ccb0a1a36ec5bd4003800600a48b38503019500f638a8d330a061c0c3d488bd02a245d4239857b1aed002e05a819512e1000e01487710006218c6af8b1d24e20dd40bb85c1007a0574005404195c609dc570403d8b1e165484c80c70159002e01480030ee22c746af837524e2010401e800b0862003a01ec0290ee2000c58e8d5f06ea010402a886302ee01e42e080ab05ce22442d380c7039e174c4c481cb0436049c019c55904c1000e01487710082000c01e80330a76191c0e2827f00ed00f600183d900061ca4020803d182648d40dd82731f7e416201ec00300520154107804100da2174298812108ca419c02d40038082000c038803d01bd01c60018029166201c2039cab915362b140cf8ae080e300a43b8800300e214ec039807510c60b9c1ba838080eb14ec05182bf014101c601484850081000e0148075037201543b88ac10a4e049407b8a61011a000c4e280711535009617c802480eb0154014820f0ee2010403a806d0cea126a036d275125e2ae403689c480eb0bec01440558a7200a2020c029001a14e456b403f99ae32cc61c879d19b100de18d869d1c9900a60148055006e15bc020876f01e100de01f8037001a449403a8aa280ab00dc0068ac700ea04da020c029007e00dc020805500eb14b40578167000d015600281110dd21cbc33690271fda0d840764041801a2b54551851100a900fe01b9311013500a601b8005001a00fc014804100ea1d1438a81590e7e1d84563856f154501d601b803f005201043c08005001a01d4563800b0332440c7f64075806e00fc01480410f021dbc0a48005001a021c03a80bba04e2294410889b10863b7455188ed172a1c5493e858322a6129482592531e6a3ccc06a83e9057203040ec8fce810f00dc01f802900821e043b78149000a003402b8075838a069434185291ed9015e5518ab111ae235438a927d0b06454c7d78f351e6603ec15c8457240d01063b780bb0a6e021c11c80390cee124c1dc86df0fee40cc9288403180e18743674029807e00dc02080bf159a00a402b878102462b24940809e80af45f42408442805300dc05f8acd00ea1e0400280db15de2e4c813866d1fda043c02b8029173d036e06d8a570cda3fb203ac037017e010401f870322fa01d42408b1502be033e5578a7f15760f944dd40bf817e15c42b78567008200fc01b80cf0f020e7c545812325022a92067c03722fa045205fc049006e02fc3c0803f0292001406780db204e03a4076c35d14c603f453382f5020903a6813889b1dba2bac57488e511ce2bdc38c927d0b06412c8a985850d1a3cd479981bd0211036e1b0830715c9033e3c08c30817f00dc020803f000a45f403a848101b6057c58a846100c328ac55b818f1565010601f800d15aa2b1c020856f032e03a45514041801a00dc52c866d007e01043c08055801a001405f4041801a00140748833151d00fe01b800500aa003446f813714aa1c34813889d107a00fc397876f0c9a09cc33a800b019e001c89285410f1215bc6e784671832) (q (ReplayFast.packedGroup 6 0x4fc3958003002a19f438686470502004c05f860b1d5208cc06840138a5a0fec9274009800e000c00a800900170f6481c867d001618343028233005d002e1e183b101764162004c003000e0054386800b0c8e0f8400982330bee00241e882828013002c00383e1222e1cac004814500f24a440d5845e8013000c0058015000e00941f08647002617dc11980bf0c9a1c346ab8783006e002469f8fac8027032c1b780bf0cfa182c00d807f005d001e00180150cfa002c00980070baa3974323802708e1001e0058013002a000c003903900463a5c0109059004f04041864023a07219f41be8433108e0082003c3ef0c660094001800b1a6e005433e870d004e0d9c1bb8023059e0dec1bc803900a6001c63c8c370081008e00580130006009c1b7817906ce18cc0128d37002a120438683850e9a00ac639817d02f6350c0778321063222ec25180350456180401187d9073a052c8bb89830b3a035438a8735113a20f442684cd0c82177a01ac855000e260c5678aab018a2ae2015c0030016004c013836f02f20ddc1ba83670c66009469b80150cfa1c3428183f7017e015412a85f7038600ac0b984e1038e2c9c074402b82de0c8418c81c90fb2079a013c633004a000c00580131a6e00542408f990cfa0df4167803518e605f40bd810d027a44ac228802b0196009c1dd90590f024d1c0998e3b007e354c8a48927063630dc826403f9c76072c150817f04ae09bc61b8bb9124d00ae115838a804f00540058149000619f40d6800d01960eec1f98007004e354c2d7869d06363acc7058e811d463a4476580690056075c0d7402784fa4c74013869d06363a64705809d1d9500d633e83f70196499c14a832502de073a009c0250006005433e870d001606b405780350e5217548a18e5d0c8e47649408471045608cc1d883e304e2150406c80d30eea01c43ec870100260d9c046859d17f6039c55c8e611c0e1c7480a8d62806b000c01280150cfa002c01f9039006a150406c804b06ee3a5c02b824d043640b44bd405786ee015c1bd8379011a167473e8ecd1c0e00140b2892e80af015c211805c80af02647318005125d00fe00181b7002a19f4005803f049a10041fd80bf003608cc0d88591075500fe001800b002a009401f804b06ce03642a086331a6e1a7401b82791702382a02ac0bf0cfa310414e404b81b23e6469b80a1015e06dc33e837d0096021414a800701962ae471d831b186e0e842c1847502aa060a025c37d03964c740a6403f8c66009400180150cfa1c340058091077e30f48a380bf0b221f3c281803f06ee3a5c025837b00a70a547b7404b86ee229c1b38d370386071c072808d1f5e03aa01fc67d06fa499c14a83250846072a01ac3bf00961812012c0c7002b002c00a8003001a3d34454813f0a5a493c0bc806307b20ebc1608377052d005601a800b0006003401287211a6e00544548aa3158e15bc55880770e3a160c01f8ad500a600146ec91f5164220f43d483071841014e0068ab1154615bc02985830cd611e4148929f0659014e551856f11520524616805716ed00fe6c3810101de02042b7871d0b0636e46e18367107620f41c0884310be1d343a8841f0b6a13cc42440398cfe02147b740358016000c0068025006a34dc9628ac7013600e4668842900a900e6962809b1916332c668858300ea1ed201ac00d002a1c943b390bb1eaa1dac28184fb0a7e10ec5638ab1154644140c8820b029e2542012c003001a089c08d88a8804319f430285d70071006e33e912680333fac74b83528017000c69b801907b2002a00cc06b003628140058003010e19f4386840f1f3200d400c801d00421764115903905ee04a41418007177e181c319815f031630dc18d8feb0d3a00fc8018f5d214a03dc0124035801601ac06f8003010e19f400d800b01461cac948840f00f201ac5029059006a08cc7d6403786361cbc34480b4806b049433e8f99000e032c07b818b186e0c6c34e912706ce3fd4126871b125200966f581651c89006e005806b010e000c94083bb017e006c01280d11d5100961dd9281017e006c017870d024a0f446b980230262069c012402f8e1a1bec37a85d70181006e119808306de032a005c003010e19f4005801b0456450a00dc06b010e002c32284a10baa1ca4001867d0e1a191c8a18e5d04e211c41f1823307421f642ce80370036328421f877b000a31e200dc13902e5004e0028d7300461f64038808d1c91002e00180870cfa004c1d885d70c16002c146829303860df2005c00b00d6004c3608003010e19f41d885d70c0a03c40108053014605c4305801f0036024c1c380c30e1a09f477f81a3014a0c8418c87d90b3a018401a8965052a357468d902f1ae234b40e980b303f600ba01ac06106ce12847cc800d0bf6018c0be85031f5e062c61b8035007e0b8406740a58016000c043867d0026008402980a302e20df41e7912a80a7000c043867d00260ec42eb860b0c0a01ac3608021001603c409e80a506ea31047a88052814b0df416c8295153d014e1e780ac806b167434e831b18f201a475e8e4f1cea3a9474d803501ae014c10383a8802701ac0058087000619f406d80f3014603b406480390c66310400940398cfa181430686ef046607c2009c087000619f400580db00d6030c25080f301da03241b783670146) (ReplayFast.packedGroup 6 0x55c44b401d9eb233bc1768f57020e029c39286ed242a1c4420a801b9c760092009c67b10da30942a080d90b3a0352008cf5919de0bb47ab8107014e1c940779215001a268c00592c50ca6357c3b881ed260a21e2001c001003a000c11a80110cea1dbc3268551003e0e041ba837711562552008c0270002006c0088715000a008c009801d000608b4077823100422f9c3bb802b130600a2015c2ed006900a658a8fed0e6a228c3c2889d067e20f444f870300521264310836513b2418426940218e2a0014116823100322c5407180210fda25743d080d916360d7401e4027802200140118013000200740018235045a006c11881170782006438a8a830e660082008c0230026000400e8003046a006c11880270f2600e44ed802d0a0600443a985ff0c060e041bb836f03d2099c01b803b00ca2b7c44c4011807200b428180230002000c118801b13b6009c3c98013003a08b4176869d063600bc037803b0022080c01a8267005500460af8267002100ee3b88d5f10c60dd415f402f86361c4406c8bfd005d00e60118013000200740018235003619d4218876f0c9a15441c080e101ba0dd41bb88ab1e121b242af8683005f2b7457085cf00e500b6011801b004e1e4c00080030462007400980ef05da276c016875307020dd41bb836f03d2099c01b848b09ee05845008adf0de21104017403786361a740088203164d00b6116823105da00b4133803586de2d9a016c23113b61e4c0778711005a1dc45fe838102be0d9c18d8b6f0cb23f44634402f96de2aaa016c793004900ae3c989db0d3a0c6c008812b164d00462ce8c790021009e0098001003a000c11683bf004e140c5ec40278002000c00e82350026042c2a88023003608b41e0923100490066176836f00320d52012ca9b15c62b7455c806d159d008e0098001003a000c11a822d003608c433d83bb004600940138103090a044c2a8800500de019c0af8983142a1c5401040299e8a2b0a013c67b046a08c41768161017a267437682d50e2a00146b3914901b2128401040258046000c1dd867b0026000400e8235045a006c1188025020612140898551009a01bc033859d18f2057c133869d24ea0c6c008cdd70021009611a82ed02c202f44ce86ed05aa19ec1188d672292150406c816d0d3a0c6c6e88163159d008e00183bb0cf6004c000801d046a08b400d823105da045c1e0838302160c7c34b802d079602e428183fd08021544202841b0e26113c60092511efa0df43db88a706ce03ac39a889d11360cfc76e8021145a151c21b40218e6a227c381845500921e8a00eccef0001006e001800100261c9419182ed01860582009cf570001001e56b8005156226f456b8aa30aee454a001c0030eee00040018db522fe3d5c077800d032e001c69b92c50016213c1858735113a226c41e8edd050e20f40098017a62a2ac2009cc53187e2dec630400b9976332c6108c8b19a2372c41d4007801a45fc0cb8f571b6a03bc677817521f23bfc3b680070ede0e041b387ef000a213c18587351a66227441e81930e724c54867834118e1001e3b6834d258a001c427830b169634ca003ccbb1996322c6688b0724d5000e0008f5701de05d467782ed001a001c3b8853916020e0498281ed06ee0dbc19584e10ef21bb438980030d8e2b7c24682bb04920f3469b8899258a140c93f8ce90aca2b5c551873523761e1a001c00119de001c3b88b0105da3d5c1c081ed06561bb41ba837709161384388800306de0d9c29c8175001a0f04298810b1a72359c11480891ec615ec32f876d09ea402456b400780023d5c0778cef001a002c1148153000e004c89a836715622b1c6dc8aa280274b1431c80291546454c55840078002002c69b800d000233bc0ba8f57001606dc114815305da02e4376804f0026307c96286530036005c8828006802f00a410e801680370bb40278f5719de08a405c86f1036e04740da841d01621d4c051832503d201442af40178b3a06a40228e731f5e3a0c0d9833d13f5004e1c3822917e6042c2628429023e2d5428188590b3a06a434e92c50ca600a40228ebb1da639cc7d783a703be077415c8823031a0db451f8187257e28f2005ccef02ea0bb400686c703fa0b6c87c8227014e3bfc37886ed0e261db40058c1f00261dbc1c0836703d2287439c8c03000a08746994013983e2c4c003400b8eda3d8c42c8503258a00a481388a5104203340058745030a2d1a005d2c5151d001e9628029043a3fb2001c6ef0501000600380010076000a000c007157a001c001800d0ee214e40db88a90e1a19f45fe800122ce218c20a8b1d21321bd414a8c568003000c00680070a7222a4386867d17fa06dc00990391a6e09c400087291cba4a042ea90590016022c00b81690c61005e1299053053e0b7c00acb3701520ddc0a0400b800600340038539115219f41ef8e5c8003000c0098d37001a001c29c88a9207219f4005870d0ee2025400a80010c19005600180070ee2003429c88a9002640e433e80951a6e002c38681b707860eec00a8001a60a000200ac67d002d004e00180070ee2004c6af837506ee122c2de80b0802714e400688a90c8e193433e800b0e1a1dc420083f7017e0254000c771082a12d437c8001064d002e29880b680131be482d8bef003a3ea2003c003002a001c00580070012))) (q (ReplayFast.packedGroup 4 0x3d5c08380a700160014392871301de4854009801713fa08c411680190036007c04f8b150e6a228c3c2889d107a0074699401f800a1dc46af8b1d00bd0076511835d14f1006e0839059073219ec1f38c06802f002c00080031eb233bc1768f57020e029c3898005242a1c940098735113a20f4077800d1546194c00b80310a821a7476887ad262a025a00bc00d0002002c0018f59242a2a8c67782ed1eae041c05387250026001438980ef002e0044391807d0875005e000800319de3d5c02390f91dfe03bc0058f5905da041c0538713000a48543928013001a2a8c32980110ade005c3b8849110c601f458e8a290156169a00bc54116821fc475040118e6a227441e8016801700040018f5919de0bb47ab8107014e1c940779215001a00441188031001646543f74011800600047ac921519de0bb47ab8107014e1c9400986ed01de011c388800d00221dbc2a88b01163a43e44358eff06ce0dd43f781e3001f218c172800e8027140c8b380d8802300040018f59242a3d5c677804705da041c05386ed0e4a00444fe822d0026006482c801d01261d4c5809305163a21ac45383750036218c24580431452426401981ca803b33bc008822d1eb20bb47ab8107014e1c9417f801d0ea617fc580930504ea2c7434e831b1c1e229c74e8ea71cce) (q (ReplayFast.packedGroup 3 0x36d47ac8006800b00047ab817519de000c176805b04a6001403d855108620052002c00300020bb47ab805b04a200141e982f2800b000c00082ed1eae016c1288cef0f0603bc39081750e521c44005895f017a191c94087d9011e057c3a7874d001210fc3488b1522f61b940028a950f2621dc13389d716dd002e0008f5701de000c390800d000e000467782ed00063d5c02d82510f0605d4394800d0bb60f0446c808f0b3a01143bd4003802e002c002800100063d6467782ed1eae041c05387250e261bb40778047242a00343b78551163a0e041ba836f10b234dc5518013001e10ec00840178002000c7ac8cef05da) (ReplayFast.packedGroup 2 0x41ec8002800300040018007000a33bc3a68b0100f211ba003c003000200146778e9f0e9a3d343dd930500b2194c962843e800b000c395800105da1c446778f570f7601e419584f909fe0e6c27640038002000c7ab8005020633bc00383d31df1001e006800100061c847ab80ef000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36255 : (runProg 6 (evenMask 217) (s36255,get4 s36255 0) p36255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h69 h80 h84 h91 h94 h96 h99 h100 h110 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,Z4976,Z811,Z811⟩,⟨(R u100 Z1864 100),Z5712,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2602,Z6857,Z2602,Z2602⟩⟩,⟨⟨Z291,Z3806,Z291,Z291⟩,⟨Z1079,(R (R Z5109 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z2053 u36 36),Z5799,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2821 u117 117),(R Z7485 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z467,Z4735,Z467,Z467⟩,⟨(R u28 Z1289 28),Z5229,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2238,Z6028,Z2238,Z2238⟩,(R u121 Z2964 121)⟩,⟨⟨Z602,Z4866,Z602,Z602⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z5373,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨Z2406,Z6394,Z2406,Z2406⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z5019,Z864,Z864⟩,⟨(R (R Z1920 u69 69) u117 117),Z5733,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u99 Z2647 99),Z6893,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R (R Z5150 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2080,Z5823,Z2080,Z2080⟩,⟨(R Z2874 u117 117),Z7683,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z487,(R (R Z4759 u20 20) u84 84),Z487,Z487⟩,⟨(R u91 Z1386 91),Z5271,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u100 Z2270 100),Z6108,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u121 Z3046 121)⟩,⟨⟨Z644,Z4891,Z644,Z644⟩,⟨Z1712,Z5391,Z1712,Z1712⟩,⟨(R Z2450 u127 127),Z6492,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z916 u84 84),Z5045,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1957,Z5756,Z1957,Z1957⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7038 u80 80),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z343 7),Z3884,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2911,Z7834,Z2911,Z2911⟩⟩,⟨⟨(R u91 Z531 91),(R Z4780 u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1455,Z5292,Z1455,Z1455⟩,⟨Z2291,Z6216,Z2291,Z2291⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z676,(R (R (R Z4917 u20 20) u84 84) u117 117),Z676,Z676⟩,⟨(R u100 Z1753 100),(R Z5413 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6660,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3446⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3760,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1041,(R (R Z5071 u20 20) u84 84),Z1041,Z1041⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5776,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u62 Z2774 62),Z7287,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4181 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1223 96),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2196,Z5950,Z2196,Z2196⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u28 Z560 28),Z4818,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1518 62),Z5332,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2345 u110 110),(R Z6296 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4941,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 (R u99 Z1847 99) 100),(R Z5562 u117 117),(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,⟨Z2560,Z6725,Z2560,Z2560⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3585,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),Z5005,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1876,Z5718,Z1876,Z1876⟩,⟨Z2610,Z6879,Z2610,Z2610⟩⟩,⟨⟨(R Z295 u69 69),Z3827,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1101,(R (R Z5113 u20 20) u84 84),Z1101,Z1101⟩,⟨Z2059,Z5804,Z2059,Z2059⟩,⟨(R u63 Z2830 63),Z7518,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z473,Z4742,Z473,Z473⟩,⟨(R u28 Z1302 28),Z5233,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2246,Z6040,Z2246,Z2246⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z615,Z4871,Z615,Z615⟩,⟨(R u1 Z1666 1),Z5377,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2413 63),Z6416,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,Z5029,Z895,Z895⟩,⟨Z1924,(R Z5739 u117 117),Z1924,Z1924⟩,⟨(R u99 Z2655 99),Z6898,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z331 71),Z3868,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5154 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),(R Z5828 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z7728,Z2878,Z2878⟩⟩,⟨⟨Z491,(R (R Z4763 u20 20) u84 84),Z491,Z491⟩,⟨(R (R u91 Z1390 91) u92 92),Z5275,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2275,Z6136,Z2275,Z2275⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R Z650 u69 69),(R Z4899 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1735 u36 36),Z5395,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2454,Z6520,Z2454,Z2454⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5052 u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1972 u110 110),Z5761,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u100 Z2698 100),Z7160,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z364 71),Z4021,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R (R Z5173 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2154,Z5854,Z2154,Z2154⟩,⟨Z2925,Z7844,Z2925,Z2925⟩⟩,⟨⟨Z546,Z4789,Z546,Z546⟩,⟨(R Z1470 u61 61),Z5296,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2313,Z6232,Z2313,Z2313⟩,(R u62 Z3193 62)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4923,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1757,Z5539,Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z6680,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3776,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R Z5079 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5781,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2783 62),(R Z7304 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4283,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5198,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2214 u35 35),Z5968,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u28 Z565 28),Z4849,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u63 Z1568 63),(R Z5336 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 Z2354 62),(R Z6316 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z745 71),Z4945,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 (R u99 Z1851 99) 100),Z5567,(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,⟨Z2572,Z6744,Z2572,Z2572⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5723,Z1893,Z1893⟩,⟨Z2614,Z6884,Z2614,Z2614⟩⟩,⟨⟨(R u7 Z304 7),Z3831,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,(R (R Z5141 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u100 Z2067 100),(R Z5811 u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u63 Z2839 63),Z7563,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z479,Z4746,Z479,Z479⟩,⟨(R (R Z1337 u92 92) u94 94),Z5261,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2254,Z6056,Z2254,Z2254⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z623,(R Z4879 u117 117),Z623,Z623⟩,⟨(R u65 Z1692 65),Z5382,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,Z6440,Z2429,Z2429⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z5034,Z908,Z908⟩,⟨Z1928,Z5744,Z1928,Z1928⟩,⟨Z2661,Z6911,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z335 7),Z3876,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5159 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R Z5833 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2885,Z7792,Z2885,Z2885⟩⟩,⟨⟨Z515,Z4768,Z515,Z515⟩,⟨(R u28 Z1410 28),(R Z5281 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2279 100),Z6172,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u28 Z3081 28)⟩,⟨⟨Z654,(R (R Z4907 u20 20) u84 84),Z654,Z654⟩,⟨(R u100 Z1741 100),Z5401,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2463,Z6584,Z2463,Z2463⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z958 91),(R (R Z5063 u20 20) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,Z5766,Z1977,Z1977⟩,⟨(R u100 Z2709 100),(R Z7188 u80 80),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4121 u20 20) u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5178 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2161,Z5860,Z2161,Z2161⟩,⟨Z2929,Z7851,Z2929,Z2929⟩⟩,⟨⟨Z551,Z4793,Z551,Z551⟩,⟨Z1487,Z5304,Z1487,Z1487⟩,⟨(R Z2320 u61 61),Z6248,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u126 Z3200 126)⟩,⟨⟨Z705,Z4929,Z705,Z705⟩,⟨(R u100 (R u99 Z1793 99) 100),(R Z5547 u117 117),(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨(R u57 Z2521 57),Z6697,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3475⟩⟩,⟨⟨⟨Z267,Z3783,Z267,Z267⟩,⟨Z1060,(R (R Z5083 u20 20) u84 84),Z1060,Z1060⟩,⟨(R u71 Z2023 71),Z5790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2790 62),Z7393,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z446,Z4301,Z446,Z446⟩,⟨(R u121 Z1270 121),Z5202,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z5984,Z2222,Z2222⟩,(R u121 Z2956 121)⟩,⟨⟨Z581,(R Z4855 u117 117),Z581,Z581⟩,⟨(R u96 Z1581 96),Z5364,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2362 62),(R Z6340 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u71 Z751 71),Z4949,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1855 100),(R Z5577 u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2585,Z6760,Z2585,Z2585⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R Z5728 u117 117),Z1899,Z1899⟩,⟨(R u99 Z2642 99),Z6888,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z314 7),Z3854,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R (R Z5145 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2072,Z5818,Z2072,Z2072⟩,⟨Z2857,Z7629,Z2857,Z2857⟩⟩,⟨⟨Z483,(R (R Z4752 u20 20) u84 84),Z483,Z483⟩,⟨(R u91 Z1379 91),Z5266,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2264 u36 36),Z6086,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u57 Z3021 57)⟩,⟨⟨Z631,(R Z4885 u117 117),Z631,Z631⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5386 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2438,Z6472,Z2438,Z2438⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z912 u84 84),Z5039,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1945,Z5750,Z1945,Z1945⟩,⟨Z2671,Z6957,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z339 7),Z3880,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R Z5163 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z5840,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2899 u64 64),Z7814,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u91 Z522 91),Z4775,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1448,Z5287,Z1448,Z1448⟩,⟨(R u100 Z2285 100),Z6188,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R Z3119 u92 92)⟩,⟨⟨Z660,(R (R Z4913 u20 20) u84 84),Z660,Z660⟩,⟨(R u100 Z1749 100),(R Z5408 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2480 u64 64),Z6608,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3430⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1025,(R (R Z5067 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z5771,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2741 u61 61),Z7213,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4171 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1210 96),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2186,(R Z5869 u117 117),Z2186,Z2186⟩,(R u57 Z2940 57)⟩,⟨⟨Z555,Z4797,Z555,Z555⟩,⟨(R Z1498 u94 94),Z5310,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2336,Z6276,Z2336,Z2336⟩,(R u63 Z3228 63)⟩,⟨⟨(R u7 Z714 7),(R Z4933 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 (R u99 Z1799 99) 100),Z5553,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R u121 Z2542 121),Z6708,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3500⟩⟩,⟨⟨⟨Z287,Z3799,Z287,Z287⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5104 u20 20) u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2044,Z5794,Z2044,Z2044⟩,⟨(R u126 Z2813 126),(R Z7475 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z456,Z4685,Z456,Z456⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5206,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u99 Z2230 99),Z6014,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u121 Z2960 121)⟩,⟨⟨(R Z596 u92 92),Z4861,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u91 Z1591 91),Z5368,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u62 Z2368 62),Z6360,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3320⟩,⟨⟨Z773,Z4972,Z773,Z773⟩,⟨(R u100 Z1859 100),Z5584,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2592,(R Z6789 u80 80),Z2592,Z2592⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4977,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1870 100),(R Z5713 u117 117),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2605,Z6858,Z2605,Z2605⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1082,(R (R Z5110 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z2055 u36 36),Z5800,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2825,(R Z7486 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z469,Z4737,Z469,Z469⟩,⟨(R u28 Z1291 28),Z5230,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z603,Z4868,Z603,Z603⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5374,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u63 Z2407 63),Z6400,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3331⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3639,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z882,Z5022,Z882,Z882⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5734 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u99 Z2649 99),Z6895,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u71 Z321 71),Z3862,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),(R (R Z5151 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z5824 u117 117),Z2083,Z2083⟩,⟨(R (R Z2875 u117 117) u127 127),Z7684,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z488,(R (R Z4760 u20 20) u84 84),Z488,Z488⟩,⟨(R u91 Z1387 91),Z5272,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2271,(R Z6112 u80 80),Z2271,Z2271⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z646 u69 69),Z4892,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1729,Z5392,Z1729,Z1729⟩,⟨(R Z2451 u127 127),Z6500,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5047 u117 117),Z917,Z917⟩,⟨Z1963,(R Z5757 u117 117),Z1963,Z1963⟩,⟨Z2693,(R Z7078 u80 80),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z344 7),Z3885,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5169 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,(R Z5847 u117 117),Z2131,Z2131⟩,⟨Z2914,Z7837,Z2914,Z2914⟩⟩,⟨⟨(R u91 Z535 91),Z4782,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1461,Z5293,Z1461,Z1461⟩,⟨Z2295,Z6220,Z2295,Z2295⟩,(R u62 Z3189 62)⟩,⟨⟨Z677,(R (R Z4918 u20 20) u84 84),Z677,Z677⟩,⟨(R u100 Z1754 100),Z5415,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6664,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3452⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3762,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1044,(R (R Z5074 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z5777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2777 62),Z7288,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4183 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R (R Z5190 u20 20) u84 84),Z1224,Z1224⟩,⟨(R Z2210 u35 35),Z5956,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u28 Z562 28),Z4819,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1519 62),Z5333,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2346 u110 110),(R Z6300 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4942,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 (R u99 Z1848 99) 100),Z5563,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨Z2561,Z6726,Z2561,Z2561⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z830 1),Z5006,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,Z5719,Z1879,Z1879⟩,⟨Z2611,Z6880,Z2611,Z2611⟩⟩,⟨⟨(R Z296 u69 69),Z3828,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1102,(R (R Z5138 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u100 Z2061 100),Z5805,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z2833 63),Z7536,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z476,Z4743,Z476,Z476⟩,⟨Z1305,Z5258,Z1305,Z1305⟩,⟨Z2248,(R Z6044 u80 80),Z2248,Z2248⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z618,Z4873,Z618,Z618⟩,⟨(R u1 Z1677 1),(R Z5378 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2415 63),Z6428,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5030,Z897,Z897⟩,⟨Z1925,Z5740,Z1925,Z1925⟩,⟨(R u99 Z2656 99),Z6899,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z332 71),Z3873,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5155 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),Z5829,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2879,Z7731,Z2879,Z2879⟩⟩,⟨⟨Z492,(R (R (R Z4764 u20 20) u84 84) u117 117),Z492,Z492⟩,⟨(R (R u91 Z1391 91) u92 92),Z5277,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R u100 Z2276 100),Z6148,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R Z651 u69 69),Z4901,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1738 u36 36),Z5397,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2456,Z6524,Z2456,Z2456⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5054,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1974 u110 110),Z5762,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u100 Z2700 100),Z7167,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z366 71),Z4023,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,Z5855,Z2157,Z2157⟩,⟨Z2926,Z7845,Z2926,Z2926⟩⟩,⟨⟨Z547,Z4790,Z547,Z547⟩,⟨(R Z1472 u61 61),(R Z5299 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2316 u61 61),(R Z6236 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4926,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1758,Z5540,Z1758,Z1758⟩,⟨(R u57 Z2515 57),Z6688,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3778,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1050,(R (R Z5080 u20 20) u84 84),Z1050,Z1050⟩,⟨(R u71 Z2019 71),(R Z5783 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2786 62),Z7318,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4287,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),Z5199,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u99 Z2217 99),(R Z5972 u80 80),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u28 Z566 28),Z4851,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u63 Z1569 63),Z5337,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2356 62),(R Z6328 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u71 Z746 71),Z4946,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 (R u99 Z1852 99) 100),Z5569,(R u100 (R u99 Z1852 99) 100),(R u100 (R u99 Z1852 99) 100)⟩,⟨Z2576,Z6747,Z2576,Z2576⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5012,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z5725,Z1894,Z1894⟩,⟨Z2620,Z6885,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z305 7),Z3833,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R (R Z5142 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u100 Z2068 100),(R Z5812 u117 117),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u63 Z2840 63),Z7564,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z480,Z4748,Z480,Z480⟩,⟨(R Z1339 u94 94),Z5262,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2255,Z6068,Z2255,Z2255⟩,Z3018⟩,⟨⟨Z625,Z4881,Z625,Z625⟩,⟨(R u65 Z1694 65),Z5383,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z6448,Z2431,Z2431⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z5036,Z909,Z909⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨Z2666,Z6912,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),Z3877,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z5160 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z5835,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,Z7793,Z2888,Z2888⟩⟩,⟨⟨(R Z517 u27 27),Z4770,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z5283,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨Z2281,(R Z6176 u80 80),Z2281,Z2281⟩,(R u28 Z3091 28)⟩,⟨⟨Z655,(R (R Z4910 u20 20) u84 84),Z655,Z655⟩,⟨Z1743,Z5403,Z1743,Z1743⟩,⟨Z2472,Z6588,Z2472,Z2472⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z961 91),(R (R Z5064 u20 20) u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1981 7),Z5768,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2714 u84 84),(R Z7198 u80 80),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z387,(R (R Z4123 u20 20) u84 84),Z387,Z387⟩,⟨(R Z1205 u20 20),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2162,(R Z5863 u117 117),Z2162,Z2162⟩,⟨Z2930,Z7852,Z2930,Z2930⟩⟩,⟨⟨(R u28 Z552 28),Z4794,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1495 u94 94),Z5305,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2321 u61 61),Z6252,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z707 7),Z4930,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 (R u99 Z1794 99) 100),Z5548,(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨(R u57 Z2522 57),Z6700,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3493⟩⟩,⟨⟨⟨Z268,Z3784,Z268,Z268⟩,⟨(R Z1070 u69 69),(R (R (R Z5084 u20 20) u84 84) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2030,Z5791,Z2030,Z2030⟩,⟨(R u62 Z2792 62),Z7395,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z450,Z4303,Z450,Z450⟩,⟨(R u121 Z1271 121),Z5203,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u99 Z2223 99),Z5988,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4857,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u96 Z1582 96),Z5365,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2364 62),(R Z6348 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3317⟩,⟨⟨(R Z754 u80 80),Z4950,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1856 100),Z5578,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2586,Z6761,Z2586,Z2586⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5016,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z5729,Z1902,Z1902⟩,⟨Z2643,Z6889,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R (R Z5146 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2073 100),(R Z5819 u117 117),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2858,Z7631,Z2858,Z2858⟩⟩,⟨⟨Z484,(R (R Z4754 u20 20) u84 84),Z484,Z484⟩,⟨(R u91 Z1381 91),Z5268,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2266 u36 36),Z6092,(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z632,Z4886,Z632,Z632⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5387,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2440,Z6476,Z2440,Z2440⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),Z5040,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1949,Z5753,Z1949,Z1949⟩,⟨Z2677,Z6978,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z340 7),Z3881,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R (R Z5165 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z5841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2900 u64 64),Z7815,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z523,Z4776,Z523,Z523⟩,⟨Z1449,(R Z5288 u117 117),Z1449,Z1449⟩,⟨(R u100 Z2286 100),Z6192,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R Z3120 u92 92)⟩,⟨⟨Z663,(R (R Z4914 u20 20) u84 84),Z663,Z663⟩,⟨(R u100 Z1750 100),Z5409,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2501 u110 110),Z6620,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3757,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1027,(R (R Z5068 u20 20) u84 84),Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z5772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2743 u61 61),Z7266,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4173 u20 20) u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R (R Z5184 u20 20) u84 84),Z1212,Z1212⟩,⟨(R Z2187 u110 110),Z5886,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z556 28),Z4815,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1507 62),Z5329,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2339,Z6280,Z2339,Z2339⟩,(R u63 Z3229 63)⟩,⟨⟨(R u7 Z716 7),Z4934,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5557,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2547 121),Z6712,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3501⟩⟩,⟨⟨⟨Z288,Z3801,Z288,Z288⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5105 u20 20) u84 84),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2045,Z5796,Z2045,Z2045⟩,⟨(R u126 Z2815 126),(R Z7476 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z459,Z4687,Z459,Z459⟩,⟨(R u121 Z1279 121),Z5224,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u99 Z2232 99),Z6016,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4863,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u96 Z1641 96),(R Z5369 u117 117),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2401,Z6368,Z2401,Z2401⟩,Z3321⟩,⟨⟨(R Z779 u32 32),Z4973,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1860 100),Z5709,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2593,(R Z6790 u80 80),Z2593,Z2593⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5002,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5714,Z1871,Z1871⟩,⟨Z2607,Z6869,Z2607,Z2607⟩⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨Z1088,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨(R Z2056 u36 36),Z5802,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2826,(R Z7487 u80 80),Z2826,Z2826⟩⟩,⟨⟨Z470,Z4740,Z470,Z470⟩,⟨(R u28 Z1299 28),(R Z5231 u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2243,Z6032,Z2243,Z2243⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z606,Z4869,Z606,Z606⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5375,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R u63 Z2409 63),Z6404,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3335⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨Z884,(R Z5025 u117 117),Z884,Z884⟩,⟨(R (R Z1922 u69 69) u117 117),Z5735,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u99 Z2651 99),Z6896,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z322 71),Z3863,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5152 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z5825,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2876 u127 127),Z7686,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z489,(R (R Z4761 u20 20) u84 84),Z489,Z489⟩,⟨(R (R u91 Z1388 91) u92 92),(R Z5273 u117 117),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2272,Z6120,Z2272,Z2272⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R Z647 u69 69),(R Z4894 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1732,(R Z5393 u117 117),Z1732,Z1732⟩,⟨(R Z2452 u127 127),Z6512,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5049,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1969,Z5758,Z1969,Z1969⟩,⟨Z2694,(R Z7081 u80 80),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z3977 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R Z5170 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R Z5848 u117 117),Z2136,Z2136⟩,⟨Z2917,Z7839,Z2917,Z2917⟩⟩,⟨⟨(R u91 Z538 91),Z4785,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1464,(R Z5294 u117 117),Z1464,Z1464⟩,⟨Z2304,Z6224,Z2304,Z2304⟩,(R u62 Z3191 62)⟩,⟨⟨Z678,(R (R Z4919 u20 20) u84 84),Z678,Z678⟩,⟨Z1755,Z5533,Z1755,Z1755⟩,⟨Z2507,Z6668,Z2507,Z2507⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3763,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1046,(R (R Z5077 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z5779 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2780 62),Z7291,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4189,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1228 96),Z5194,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2212,Z5960,Z2212,Z2212⟩,(R u121 Z2950 121)⟩,⟨⟨(R u28 Z563 28),Z4823,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1520 62),Z5334,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2347,(R Z6304 u80 80),Z2347,Z2347⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4943,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 (R u99 Z1849 99) 100),Z5564,(R u100 (R u99 Z1849 99) 100),(R u100 (R u99 Z1849 99) 100)⟩,⟨Z2563,Z6731,Z2563,Z2563⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5008 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R Z5721 u117 117),Z1885,Z1885⟩,⟨Z2612,Z6882,Z2612,Z2612⟩⟩,⟨⟨(R Z297 u69 69),Z3829,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1103,(R (R Z5139 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u100 Z2062 100),(R Z5807 u117 117),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z2834 63),Z7543,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z477,Z4744,Z477,Z477⟩,⟨Z1313,Z5259,Z1313,Z1313⟩,⟨Z2249,Z6048,Z2249,Z2249⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z620,Z4874,Z620,Z620⟩,⟨(R u1 Z1678 1),Z5379,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2423,Z6432,Z2423,Z2423⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z5032 u117 117),Z899,Z899⟩,⟨Z1926,Z5741,Z1926,Z1926⟩,⟨(R u99 Z2658 99),Z6900,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3874,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5157 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2881,Z7772,Z2881,Z2881⟩⟩,⟨⟨Z493,(R (R Z4765 u20 20) u84 84),Z493,Z493⟩,⟨(R (R u91 Z1392 91) u92 92),Z5278,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R u100 Z2277 100),Z6160,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3071⟩,⟨⟨Z652,(R (R Z4904 u20 20) u84 84),Z652,Z652⟩,⟨(R u100 Z1739 100),Z5398,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2459,Z6532,Z2459,Z2459⟩,Z3412⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨(R Z943 u27 27),(R (R Z5057 u20 20) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1975 u110 110),Z5763,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u100 Z2704 100),Z7169,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z367 71),Z4053,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R (R Z5175 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,(R Z5857 u117 117),Z2159,Z2159⟩,⟨Z2927,Z7849,Z2927,Z2927⟩⟩,⟨⟨Z548,Z4791,Z548,Z548⟩,⟨Z1484,Z5300,Z1484,Z1484⟩,⟨(R Z2318 u61 61),Z6240,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4927,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1763,Z5542,Z1763,Z1763⟩,⟨(R u57 Z2516 57),Z6694,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3780,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R (R Z5081 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5784 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u62 Z2787 62),Z7342,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z436,Z4291,Z436,Z436⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5200,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2219,Z5976,Z2219,Z2219⟩,(R u121 Z2954 121)⟩,⟨⟨Z574,Z4852,Z574,Z574⟩,⟨(R (R Z1574 u27 27) u32 32),Z5338,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u62 Z2358 62),(R Z6332 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z748 71),Z4947,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 (R u99 Z1853 99) 100),Z5570,(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,⟨Z2581,(R Z6749 u80 80),Z2581,Z2581⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5013,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z5726,Z1895,Z1895⟩,⟨(R Z2634 u35 35),(R Z6886 u80 80),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u7 Z306 7),Z3835,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5143 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u100 Z2069 100),Z5814,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 Z2842 63),Z7566,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z481,Z4749,Z481,Z481⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5264 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2258,Z6080,Z2258,Z2258⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z628,Z4883,Z628,Z628⟩,⟨(R u65 Z1695 65),Z5384,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2432,Z6452,Z2432,Z2432⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,Z5037,Z910,Z910⟩,⟨Z1936,(R Z5747 u117 117),Z1936,Z1936⟩,⟨Z2667,Z6955,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),Z3878,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2890,Z7812,Z2890,Z2890⟩⟩,⟨⟨(R Z518 u27 27),Z4773,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z5285,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨(R u100 Z2282 100),Z6180,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R Z3092 u64 64)⟩,⟨⟨Z656,(R (R Z4911 u20 20) u84 84),Z656,Z656⟩,⟨Z1744,Z5405,Z1744,Z1744⟩,⟨(R Z2475 u64 64),Z6592,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5065 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z5769,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,(R Z7199 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4165 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u32 32),(R (R Z5180 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2183 u110 110),(R Z5864 u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u57 Z2935 57)⟩,⟨⟨Z553,(R Z4795 u117 117),Z553,Z553⟩,⟨(R Z1496 u94 94),(R Z5307 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2332,Z6260,Z2332,Z2332⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 (R u99 Z1796 99) 100),Z5549,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨(R u121 Z2535 121),Z6704,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3495⟩⟩,⟨⟨⟨Z269,Z3789,Z269,Z269⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5085 u20 20) u84 84),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2032,(R Z5792 u117 117),Z2032,Z2032⟩,⟨(R u126 Z2809 126),Z7396,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z452,Z4681,Z452,Z452⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5204 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u99 Z2224 99),Z6008,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z594 u80 80),Z4859,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5366,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u62 Z2365 62),Z6352,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3318⟩,⟨⟨Z762,Z4968,Z762,Z762⟩,⟨(R u100 Z1857 100),(R Z5581 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2589,Z6762,Z2589,Z2589⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5017 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z5730,Z1908,Z1908⟩,⟨(R u99 Z2645 99),Z6890,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z316 7),Z3859,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R (R Z5148 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2074 100),Z5820,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7632,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z485,(R (R Z4757 u20 20) u84 84),Z485,Z485⟩,⟨(R u91 Z1384 91),Z5269,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2267 u36 36),Z6100,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z635,Z4887,Z635,Z635⟩,⟨(R u65 Z1703 65),Z5388,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u127 127),Z6480,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),(R Z5043 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1951,Z5754,Z1951,Z1951⟩,⟨(R (R Z2689 u20 20) u36 36),Z6988,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z341 7),Z3882,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R (R Z5166 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R Z5843 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2902 u64 64),Z7816,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u91 Z525 91),Z4777,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1450,Z5289,Z1450,Z1450⟩,⟨Z2287,Z6200,Z2287,Z2287⟩,(R Z3123 u92 92)⟩,⟨⟨Z664,(R (R Z4915 u20 20) u84 84),Z664,Z664⟩,⟨(R u100 Z1751 100),Z5410,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6628,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3758,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1032,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2744 u61 61),Z7267,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4177 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1217 96),(R (R Z5185 u20 20) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2188 u110 110),Z5918,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u57 Z2946 57)⟩,⟨⟨Z557,Z4816,Z557,Z557⟩,⟨(R u62 Z1509 62),Z5330,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2342 u110 110),Z6284,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z719 7),Z4935,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 (R u99 Z1845 99) 100),Z5559,(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3503⟩⟩,⟨⟨⟨Z289,Z3803,Z289,Z289⟩,⟨Z1076,(R (R Z5107 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2050,Z5797,Z2050,Z2050⟩,⟨(R u126 Z2816 126),(R Z7483 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z460,(R (R Z4733 u20 20) u84 84),Z460,Z460⟩,⟨(R u121 Z1280 121),Z5225,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u99 Z2233 99),Z6020,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4864 u117 117),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5370,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2402,Z6380,Z2402,Z2402⟩,Z3322⟩,⟨⟨Z780,Z4974,Z780,Z780⟩,⟨(R u100 Z1861 100),Z5710,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2596,(R Z6791 u80 80),Z2596,Z2596⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3583,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5004,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,Z5715,Z1873,Z1873⟩,⟨Z2608,Z6878,Z2608,Z2608⟩⟩,⟨⟨(R Z294 u69 69),Z3826,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1098,(R (R Z5112 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u100 Z2057 100),(R Z5803 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 Z2827 63),Z7508,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z472,Z4741,Z472,Z472⟩,⟨(R u28 Z1300 28),Z5232,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2245,Z6036,Z2245,Z2245⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z609,Z4870,Z609,Z609⟩,⟨Z1659,Z5376,Z1659,Z1659⟩,⟨(R u63 Z2411 63),Z6408,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z5027,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5736,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2652,Z6897,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),Z3866,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5826,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7687,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z490,(R (R Z4762 u20 20) u84 84),Z490,Z490⟩,⟨(R (R u91 Z1389 91) u92 92),Z5274,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R u100 Z2273 100),Z6124,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z649 u69 69),Z4896,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1733 u36 36),Z5394,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2453 u127 127),Z6516,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z5051 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1971 u110 110),Z5759,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u100 Z2695 100),Z7158,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3979 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R (R Z5172 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z5850,Z2151,Z2151⟩,⟨Z2923,Z7843,Z2923,Z2923⟩⟩,⟨⟨(R Z541 u67 67),Z4788,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1469 u61 61),Z5295,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2310,Z6228,Z2310,Z2310⟩,(R u62 Z3192 62)⟩,⟨⟨Z683,Z4921,Z683,Z683⟩,⟨Z1756,(R Z5538 u117 117),Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z6672,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3775,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R (R Z5078 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5780,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 Z2781 62),Z7292,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4191,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1231 u84 84),Z5197,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2213 u35 35),Z5964,(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R u121 Z2951 121)⟩,⟨⟨Z564,Z4824,Z564,Z564⟩,⟨Z1553,Z5335,Z1553,Z1553⟩,⟨(R u62 Z2351 62),(R Z6308 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z742 71),Z4944,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 (R u99 Z1850 99) 100),Z5566,(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,⟨Z2570,(R Z6733 u80 80),Z2570,Z2570⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5009,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z5722,Z1888,Z1888⟩,⟨Z2613,Z6883,Z2613,Z2613⟩⟩,⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1105,(R (R Z5140 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2064,Z5809,Z2064,Z2064⟩,⟨(R u63 Z2836 63),Z7562,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z478,Z4745,Z478,Z478⟩,⟨(R (R Z1336 u92 92) u94 94),Z5260,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2252,Z6052,Z2252,Z2252⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z621,Z4876,Z621,Z621⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5380,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2428,Z6436,Z2428,Z2428⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z5033,Z907,Z907⟩,⟨Z1927,(R Z5743 u117 117),Z1927,Z1927⟩,⟨(R u99 Z2659 99),Z6909,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R Z5158 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R Z5832 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2884,Z7783,Z2884,Z2884⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4766 u20 20) u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1393 91),Z5279,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2278,Z6168,Z2278,Z2278⟩,(R u28 Z3080 28)⟩,⟨⟨Z653,(R (R Z4905 u20 20) u84 84),Z653,Z653⟩,⟨(R u100 Z1740 100),Z5400,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2461,Z6580,Z2461,Z2461⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z954 91),(R (R Z5059 u20 20) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1976 u110 110),(R Z5764 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u100 Z2706 100),Z7171,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z370 71),Z4055,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R (R Z5176 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2160,(R Z5858 u117 117),Z2160,Z2160⟩,⟨Z2928,Z7850,Z2928,Z2928⟩⟩,⟨⟨(R u28 Z549 28),Z4792,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1485,Z5301,Z1485,Z1485⟩,⟨(R Z2319 u61 61),Z6244,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4928,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u100 (R u99 Z1792 99) 100),Z5544,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨(R u57 Z2518 57),Z6696,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3472⟩⟩,⟨⟨⟨Z247,Z3782,Z247,Z247⟩,⟨Z1054,(R (R Z5082 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5786,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 Z2789 62),Z7392,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z440,(R Z4299 u117 117),Z440,Z440⟩,⟨(R u121 Z1268 121),Z5201,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u99 Z2220 99),Z5980,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u121 Z2955 121)⟩,⟨⟨Z576,Z4853,Z576,Z576⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5363,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u62 Z2360 62),(R Z6336 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u71 Z749 71),(R Z4948 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 (R u99 Z1854 99) 100),Z5574,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,⟨Z2582,Z6750,Z2582,Z2582⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5014,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5727,Z1897,Z1897⟩,⟨Z2635,Z6887,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z309 7),Z3840,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1115,Z1115⟩,⟨Z2070,Z5817,Z2070,Z2070⟩,⟨Z2848,Z7628,Z2848,Z2848⟩⟩,⟨⟨Z482,(R (R Z4751 u20 20) u84 84),Z482,Z482⟩,⟨(R u91 Z1378 91),Z5265,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2261,Z6084,Z2261,Z2261⟩,(R u57 Z3020 57)⟩,⟨⟨Z629,Z4884,Z629,Z629⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5385,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2434,Z6460,Z2434,Z2434⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z911 u84 84),(R Z5038 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1937,(R Z5748 u117 117),Z1937,Z1937⟩,⟨Z2668,Z6956,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),Z3879,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z5162 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z5839 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2897,Z7813,Z2897,Z2897⟩⟩,⟨⟨(R Z519 u27 27),Z4774,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1447,Z5286,Z1447,Z1447⟩,⟨(R u100 Z2283 100),Z6184,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3118⟩,⟨⟨Z657,(R (R Z4912 u20 20) u84 84),Z657,Z657⟩,⟨Z1746,Z5406,Z1746,Z1746⟩,⟨(R Z2477 u64 64),Z6600,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3428⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3754,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,(R (R Z5066 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5770 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2740 u61 61),(R Z7200 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4167 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5181 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2185 u110 110),Z5866,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u28 Z554 28),Z4796,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1497 u94 94),(R Z5308 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2334,Z6272,Z2334,Z2334⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u7 Z713 7),Z4932,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 (R u99 Z1797 99) 100),Z5552,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨(R u121 Z2541 121),Z6705,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3498⟩⟩,⟨⟨⟨Z270,Z3795,Z270,Z270⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5086 u20 20) u84 84),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2038,Z5793,Z2038,Z2038⟩,⟨(R u126 Z2812 126),(R Z7408 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z453,Z4683,Z453,Z453⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5205,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u99 Z2226 99),Z6012,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u121 Z2959 121)⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4860,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5367,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u62 Z2367 62),Z6356,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3319⟩,⟨⟨Z771,Z4969,Z771,Z771⟩,⟨(R u100 Z1858 100),(R Z5582 u117 117),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2590,(R Z6779 u80 80),Z2590,Z2590⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5018,Z859,Z859⟩,⟨(R Z1919 u69 69),Z5732,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2646,Z6892,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),Z3860,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R (R Z5149 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2075 100),Z5821,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7639,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z486,(R (R Z4758 u20 20) u84 84),Z486,Z486⟩,⟨(R u91 Z1385 91),Z5270,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2269,Z6104,Z2269,Z2269⟩,(R u57 Z3032 57)⟩,⟨⟨Z641,Z4889,Z641,Z641⟩,⟨(R u65 Z1704 65),Z5390,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2449,Z6484,Z2449,Z2449⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,Z5044,Z915,Z915⟩,⟨Z1954,Z5755,Z1954,Z1954⟩,⟨(R (R Z2690 u20 20) u36 36),Z7032,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z342 7),Z3883,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R Z5167 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z5844,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2904 u64 64),Z7817,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4778,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1452,Z5290,Z1452,Z1452⟩,⟨(R u100 Z2288 100),Z6212,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z675,(R (R Z4916 u20 20) u84 84),Z675,Z675⟩,⟨(R u100 Z1752 100),(R Z5412 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6656,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3759,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1038,(R (R Z5070 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R Z5775 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2772,Z7278,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4179 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2189,Z5942,Z2189,Z2189⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z558 28),Z4817,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1510 62),Z5331,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2344 u110 110),Z6292,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z720 7),Z4938,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 (R u99 Z1846 99) 100),Z5561,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,⟨(R Z2556 u117 117),Z6723,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3505⟩⟩,⟨⟨⟨Z290,Z3805,Z290,Z290⟩,⟨Z1077,(R (R Z5108 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z2052 u36 36),(R Z5798 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2818 126),(R Z7484 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z462,Z4734,Z462,Z462⟩,⟨Z1288,Z5228,Z1288,Z1288⟩,⟨(R u99 Z2235 99),Z6024,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u121 Z2963 121)⟩,⟨⟨Z599,Z4865,Z599,Z599⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5371,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u63 Z2404 63),Z6392,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3325⟩,⟨⟨(R Z783 u32 32),(R Z4975 u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1863 100),Z5711,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2599,Z6802,Z2599,Z2599⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36255 ok36255)
