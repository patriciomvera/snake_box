import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s37546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557292929048) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 1144026463994478632) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1130493675819008012) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 855785093397463048) (lf 2023669) (lf 2023669))) (node (node (lf 40134926082057) (lf 981884783385329718) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015642841239) (lf 8634103141776224976940) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716375) (lf 1130493676758532122) (lf 16577716375) (lf 16577716375)) (node (lf 1148555360443547838) (lf 6125057704176870785044) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1220629) (lf 1035947767908483083) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 1053952271081799752) (lf 125907840344261) (lf 125907840344261)) (node (lf 105785658228184424664121374) (lf 1130514568553513002) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522861) (lf 828753601236353050) (lf 3522861) (lf 3522861))) (node (node (lf 3020202019) (lf 109957605818392) (lf 3020202019) (lf 3020202019)) (node (lf 58829979607107) (lf 9150612001129799385178) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040039) (lf 1103496271203270726) (lf 2040039) (lf 2040039)) (node (lf 3440993) (lf 8781623050071129653290) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335429) (lf 139647037456408) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 128649974775848) (lf 7449468971) (lf 7449468971)) (node (lf 14027432137) (lf 1103503963892465676) (lf 14027432137) (lf 14027432137)) (node (lf 2040053) (lf 8781532959386884407304) (lf 2040053) (lf 2040053))) (node (node (lf 1400971) (lf 918844284475113544) (lf 1400971) (lf 1400971)) (node (lf 21072527386) (lf 9371846809433940754486) (lf 21072527386) (lf 21072527386)) (node (lf 53332287234073) (lf 1103475378200330276) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 828759098391920660) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 136348502524000) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 56630151028807) (lf 8486457149184428113996) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778806339) (lf 1130514568956166192) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 828759099465662500) (lf 3391803) (lf 3391803))) (node (node (lf 30239724216359) (lf 1117009263874179096) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 1144050653250650208) (lf 1679437) (lf 1679437)) (node (lf 13355929156955920744490) (lf 1103503968992739416) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3260783) (lf 972885284000301124) (lf 3260783) (lf 3260783)))) (node (node (node (lf 2483101701) (lf 125353386082344) (lf 2483101701) (lf 2483101701)) (node (lf 26941189365801) (lf 9371765739143089799212) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 1103489670777962516) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023655) (lf 7010429357724455305228) (lf 2023655) (lf 2023655))) (node (node (lf 385035) (lf 1026932874555457612) (lf 385035) (lf 385035)) (node (lf 1597507) (lf 1116992771199860790) (lf 1597507) (lf 1597507)) (node (lf 12765570287955624935450) (lf 1103503965503078436) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326223) (lf 7969885233938512265236) (lf 3326223) (lf 3326223))) (node (node (lf 1269909) (lf 1144040757645852683) (lf 1269909) (lf 1269909)) (node (lf 48933703852103) (lf 8634103159368411021388) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603340847750594628) (lf 138002266783818) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3260743) (lf 7453250308979743342630) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 1144042956669141016) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849541) (lf 1130488177992351752) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 7969930296323065118788) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 954857688331354156) (lf 13221666949) (lf 13221666949)) (node (lf 20669825044) (lf 9371864818334892130348) (lf 20669825044) (lf 20669825044)) (node (lf 9002984002601856041108) (lf 1103478675795738646) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056413) (lf 7453250294686092181516) (lf 2056413) (lf 2056413))) (node (node (lf 5436219409) (lf 1035944471588290644) (lf 5436219409) (lf 5436219409)) (node (lf 15235375299) (lf 9371864833728054919240) (lf 15235375299) (lf 15235375299)) (node (lf 6241869901) (lf 1130514568285077542) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 909828289865531414) (lf 3293467) (lf 3293467))) (node (node (lf 2617548835) (lf 128649974317080) (lf 2617548835) (lf 2617548835)) (node (lf 13490512009) (lf 1144030862041153620) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012121219110) (lf 1130517868430622782) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391829) (lf 7674737338654227218470) (lf 3391829) (lf 3391829))) (node (node (lf 783720904639398026) (lf 1053942375476805672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1130512367248523272) (lf 6376005711) (lf 6376005711)) (node (lf 17114718415) (lf 828752500516749320) (lf 17114718415) (lf 17114718415)) (lf 3539327)))) (node (node (node (node (lf 548869) (lf 119856096296984) (lf 548869) (lf 548869)) (node (lf 96768634470564) (lf 1035944469373550632) (lf 96768634470564) (lf 96768634470564)) (node (lf 44535523156041) (lf 1103478675124649996) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007219) (lf 936849886690279432) (lf 2007219) (lf 2007219))) (node (node (lf 79791760605869320014209030) (lf 1026920779659116598) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7010591510958326464662) (lf 9371981911925203976236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621060246) (lf 138001058578458) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3219847) (lf 7453223277486374420500) (lf 3219847) (lf 3219847))) (node (node (lf 5704458261) (lf 1117012562409111563) (lf 5704458261) (lf 5704458261)) (node (lf 125908377247941) (lf 8634103157169387765832) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587355) (lf 1130525563669954602) (lf 17114587355) (lf 17114587355)) (node (lf 3309873) (lf 882806692369694746) (lf 3309873) (lf 3309873))) (node (node (lf 6778363941) (lf 1117002666804314136) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 9371981937213971415130) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876169) (lf 1130525565549002822) (lf 1876169) (lf 1876169)) (node (lf 3391845) (lf 7305766433879904206896) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335431) (lf 94567328481320) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 1117018059967332392) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 1130485979774369812) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 8191246156226359771144) (lf 8523817079) (lf 8523817079))) (node (node (lf 42334217674757) (lf 109960223260744) (lf 42334217674757) (lf 42334217674757)) (node (lf 8523341871) (lf 954863183003811894) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 134702523777060) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 891813891221798932) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346069) (lf 1035953267681312868) (lf 48929945346069) (lf 48929945346069)) (node (lf 12027736546106405347334) (lf 981896875395989580) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504023779) (lf 1130522265537675312) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 882806693040783396) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 1144034160575987736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 9371999957110039068772) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 1130534363252768862) (lf 129207851638955) (lf 129207851638955)) (node (lf 3482023) (lf 972886383511928902) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 128651921014824) (lf 4630618117) (lf 4630618117)) (node (lf 1369121227842879504) (lf 900814489917128748) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544182333624451366932) (lf 1103496267847827476) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 206716307161176) (lf 7674512144379207122956) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 1053954470104891403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5033746499) (lf 8634112154473037873206) (lf 5033746499) (lf 5033746499)) (node (lf 121510733373595) (lf 1130496976098770982) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 7453178242589612261398) (lf 3277077) (lf 3277077))) (node (node (lf 1220749) (lf 1144042957273284714) (lf 1220749) (lf 1220749)) (node (lf 44535120437257) (lf 9150639015030982262860) (lf 44535120437257) (lf 44535120437257)) (node (lf 1603340847750348836) (lf 138003206307928) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3195211) (lf 855785095410728998) (lf 3195211) (lf 3195211))) (node (node (lf 1333091880732508168) (lf 918828887084204072) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 114912724033677) (lf 1130494775062216712) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 8781316786604770230280) (lf 69826438324303) (lf 69826438324303)) (lf 3375485))) (node (node (node (lf 188423) (lf 1035922479140667403) (lf 188423) (lf 188423)) (node (lf 65425170161703) (lf 8634031084182186917932) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564352199) (lf 1130507970141470742) (lf 14564352199) (lf 14564352199)) (node (lf 69826975227999) (lf 882806691430170636) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1812127763) (lf 1053958868151468043) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 8486457146985404858440) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853205) (lf 1130522264866586662) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 7453340372176197894166) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 954857684640038936) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 9371972926716181774420) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 1130534361105285182) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 7969786166841337839658) (lf 3539285) (lf 3539285))) (node (node (lf 1053937981793255562) (lf 109957605818408) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 1130517864806744072) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 828753600028393480) (lf 140203773485263) (lf 140203773485263)) (lf 9060483083)))) (node (node (node (node (lf 548875) (lf 125353386082328) (lf 548875) (lf 548875)) (node (lf 96768634421388) (lf 119853210615848) (lf 96768634421388) (lf 96768634421388)) (node (lf 53331750363153) (lf 1103489670241091596) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023603) (lf 7231979435594699227144) (lf 2023603) (lf 2023603))) (node (node (lf 13422895238) (lf 1053942377423388726) (lf 13422895238) (lf 13422895238)) (node (lf 9076653869361651826838) (lf 7527172402059630149686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1103492969715548186) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391))) (node (node (lf 116558232961156) (lf 1144034161448697946) (lf 116558232961156) (lf 116558232961156)) (node (lf 7822338331541218279556) (lf 9150620998433449492552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690018385) (lf 138001058758704) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 7453340374375221149722) (lf 3473717) (lf 3473717))) (node (node (lf 94569074278532) (lf 112156629106712) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314784459) (lf 1035953265466703968) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 1130522267282505802) (lf 1925227) (lf 1925227)) (node (lf 3539301) (lf 7969885249331675054128) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 112159246352424) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 1144042956669141032) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1103473178103300116) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 8781623031379431981064) (lf 8523800631) (lf 8523800631))) (node (node (lf 9887797121270329483274) (lf 1035937872303685643) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 17114325167) (lf 9150539923744552026166) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 1103489671851704356) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7305766418486741418004) (lf 3244301) (lf 3244301))) (node (node (lf 1261056275853262868) (lf 1117018059967332363) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15503794375) (lf 9150566957436944203852) (lf 15503794375) (lf 15503794375)) (node (lf 15772475619) (lf 1130534360165761072) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 7453340379872779288612) (lf 3547567) (lf 3547567))) (node (node (lf 127005875298467) (lf 139646433230872) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 9372063010803357253738) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126029114627145898) (lf 7453115184498247565320) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3473779) (lf 972891881070067792) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9463472261) (lf 139646432772107) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 9150485875051465343020) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 1130525562193559572) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130777) (lf 7305586270103599759372) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695879) (lf 1117004867103031372) (lf 1695879) (lf 1695879)) (node (lf 6644392003) (lf 9371999931821271629878) (lf 6644392003) (lf 6644392003)) (node (lf 9224371956933029675210) (lf 138001058676774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 7305658333195195957270) (lf 3277079) (lf 3277079))) (node (node (lf 120956615032972) (lf 94560953106456) (lf 120956615032972) (lf 120956615032972)) (node (lf 119310502125765) (lf 8412697198885266473044) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 138004682702958) (lf 15369543845) (lf 15369543845)) (node (lf 3342667) (lf 936849888703545382) (lf 3342667) (lf 3342667))) (node (node (lf 58827026571307) (lf 1026915279751708712) (lf 58827026571307) (lf 58827026571307)) (node (lf 8117504253868195217548) (lf 1130500272620437512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538181550126) (lf 7231799291609604079624) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473789))) (node (node (node (lf 1237127) (lf 1116987273641295883) (lf 1237127) (lf 1237127)) (node (lf 1396180759362191382) (lf 8486484153190006341676) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16577667271) (lf 1130514567211335702) (lf 16577667271) (lf 16577667271)) (node (lf 1720444884563640382) (lf 7453340366678639755276) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 1117009265149542484) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 981894676372734024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810645) (lf 1130534359494672422) (lf 1810645) (lf 1810645)) (node (lf 3326247) (lf 7453376400973216923670) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 1053936877918584856) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013001) (lf 9371999948313946046548) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 1103496271069052996) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 7453340383171314171946) (lf 3440987) (lf 3440987))) (node (node (lf 59926672416811) (lf 1117002666804314152) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448523) (lf 1130525561388253192) (lf 14027448523) (lf 14027448523)) (node (lf 1958065) (lf 7969741112153366380552) (lf 1958065) (lf 1958065)) (lf 9328459800)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974185995) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 1117012562409111592) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1130514566540247052) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 7305793433487435923464) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 1116992772475125814) (lf 352267) (lf 352267)) (node (lf 4228210715) (lf 8412616117599299239990) (lf 4228210715) (lf 4228210715)) (node (lf 66526426865737) (lf 1130525562596212762) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 7674593213570546450452) (lf 3416479) (lf 3416479))) (node (node (lf 84022336846697872777953286) (lf 126450683084811) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670172896167501956) (lf 9372062992111659581512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585320401323098192) (lf 1130511270421233712) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408183) (lf 828755800930730020) (lf 3408183) (lf 3408183))) (node (node (lf 1026915284114751620) (lf 116554675683352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 1053968763756265568) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076801099) (lf 1103500669920936016) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 972881985465417790) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 119855827861544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 1130500273425743892) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 6124985642184786214924) (lf 16712130743) (lf 16712130743))) (node (node (lf 13758734477) (lf 954875280248963148) (lf 13758734477) (lf 13758734477)) (node (lf 1564857) (lf 9371927874227233570870) (lf 1564857) (lf 1564857)) (node (lf 52232909840411) (lf 1103492970386636836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 7453367392674450538516) (lf 3211535) (lf 3211535))) (node (node (lf 6107127827) (lf 1117019160485757030) (lf 6107127827) (lf 6107127827)) (node (lf 1646665) (lf 1053954470105055308) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 138001864130628) (lf 15772442787) (lf 15772442787)) (node (lf 3342661) (lf 7969903257133114802212) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981531652230) (lf 1144039658134208536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939107644646129676) (lf 1130484879457419272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 6493920521460625080328) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 7969903271426765963326) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 900814488306286603) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 918828888426643500) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 1130493676490096662) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 7453223273088327909388) (lf 2056427) (lf 2056427))) (node (node (lf 3288473613) (lf 981901276328181844) (lf 3288473613) (lf 3288473613)) (node (lf 13624729795) (lf 8412634141893413404744) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956382669815962) (lf 1130511269750145062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490073) (lf 7305703369191469744150) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 119852807553048) (lf 4228112407) (lf 4228112407)) (node (lf 14027399367) (lf 1026937269984690260) (lf 14027399367) (lf 14027399367)) (node (lf 65428391780423) (lf 1130512370872401982) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211601) (lf 7305766428382346068006) (lf 3211601) (lf 3211601))) (node (node (lf 7181033515) (lf 1144008871808172072) (lf 7181033515) (lf 7181033515)) (node (lf 990906280989720716) (lf 1130507969201946632) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040943791) (lf 828747002958528520) (lf 16040943791) (lf 16040943791)) (lf 3383707))) (node (node (node (lf 22541666164741) (lf 918834388870463542) (lf 22541666164741) (lf 22541666164741)) (node (lf 105015777091735) (lf 1026915279752134700) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005335) (lf 1103503964563554326) (lf 14967005335) (lf 14967005335)) (node (lf 140204310257855) (lf 7010438369321756573716) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161207443) (lf 119853210615819) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853827) (lf 9150566955237920948296) (lf 117111478853827) (lf 117111478853827)) (node (lf 69825498701855) (lf 1130507971483648042) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 8781623039076013375510) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 1116992771199516696) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1117012562409160794) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1130525565414785092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 7969903260431649685546) (lf 3277151) (lf 3277151))) (node (node (lf 59926672416805) (lf 112156629106728) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 1130484879725854732) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 828759097586614280) (lf 974947) (lf 974947)) (lf 109960223064088))))) (node (node (node (node (node (lf 90117) (lf 116557561364504) (lf 90117) (lf 90117)) (node (lf 97318390292621) (lf 981901273039798312) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1130494775330652172) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 882806691161735176) (lf 2056437) (lf 2056437))) (node (node (lf 79790579942186610048679940) (lf 981884783653765174) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015642742935) (lf 9150611975841031946284) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577519767) (lf 1130494776270176282) (lf 16577519767) (lf 16577519767)) (node (lf 3162371) (lf 6493992585651732906004) (lf 3162371) (lf 3162371))) (node (node (lf 46730922074131) (lf 1035947770391609434) (lf 46730922074131) (lf 46730922074131)) (node (lf 112713432342661) (lf 1117002666804510792) (lf 112713432342661) (lf 112713432342661)) (node (lf 12913288357932668928030) (lf 1130517867088445482) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178801) (lf 7453232287984164061210) (lf 3178801) (lf 3178801))) (node (node (lf 3020234789) (lf 1026930672914726936) (lf 3020234789) (lf 3020234789)) (node (lf 99739700883462732043010058) (lf 9371972930014716657754) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892553) (lf 1130517868967493702) (lf 1892553) (lf 1892553)) (node (lf 3490145) (lf 882806693846089776) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597573) (lf 94560953106439) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 136347495694376) (lf 4228243495) (lf 4228243495)) (node (lf 114912791199944) (lf 1130525561656688652) (lf 114912791199944) (lf 114912791199944)) (node (lf 2007269) (lf 7453376393276635529224) (lf 2007269) (lf 2007269))) (node (node (lf 1663115) (lf 954873081225707592) (lf 1663115) (lf 1663115)) (node (lf 1564735) (lf 7822338321638029361206) (lf 1564735) (lf 1564735)) (node (lf 66526963769369) (lf 1130496975964553252) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 7305703368091958116372) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 136347495694347) (lf 12282159251) (lf 12282159251)) (node (lf 12027628456416746422278) (lf 8634031101774372962380) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7181492323) (lf 1103496269726875696) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 7305703376888051138596) (lf 3440955) (lf 3440955))) (node (node (lf 56628540153895) (lf 1026940568519524376) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 9150621013826612281444) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 1130525566756962392) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3285391) (lf 999906881764573252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 125353654517800) (lf 4630585349) (lf 4630585349)) (node (lf 26941055115281) (lf 7527172396562072010796) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972254741) (lf 1103490770289606676) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 1035940073541779532) (lf 385055) (lf 385055)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 12765561280206010400794) (lf 1130525563267301412) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178773) (lf 7674755343157132083220) (lf 3178773) (lf 3178773))) (node (node (lf 1269901) (lf 1117021359509012586) (lf 1269901) (lf 1269901)) (node (lf 44535120453641) (lf 9150611993433217990732) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603340847750594596) (lf 134704134553680) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3293511) (lf 828759099599880230) (lf 3293511) (lf 3293511))) (node (node (lf 26940786647049) (lf 1144050653250650136) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1103472077786349576) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 7453151213295266594824) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 8781623064364780814404) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 981879286095626284) (lf 13221798021) (lf 13221798021)) (node (lf 20669825044) (lf 8043735273822407524396) (lf 20669825044) (lf 20669825044)) (node (lf 9003002017000365523092) (lf 1130500273559961622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 7969759128750899150860) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 1035944469373550603) (lf 1204243) (lf 1204243)) (node (lf 8338874188302428700867) (lf 8043735289215570313288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321749) (lf 1103496269055787046) (lf 6510321749) (lf 6510321749)) (node (lf 3326235) (lf 936849887629803542) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 136347495235608) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013061) (lf 8486529211176512684116) (lf 119311039013061) (lf 119311039013061)) (node (lf 13208400238163494748198) (lf 1103500668712976446) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424597) (lf 7969885243834116915238) (lf 3424597) (lf 3424597))) (node (node (lf 8633859947400709554314) (lf 918844280247222312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 1103492968507588616) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 7305649318299359805448) (lf 17114718383) (lf 17114718383)) (lf 9059893259)))) (node (node (node (node (lf 548871) (lf 9060483096) (lf 548871) (lf 548871)) (node (lf 792728653582860428) (lf 1053958868151468072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 1130500272888872972) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056439) (lf 972878683709308936) (lf 2056439) (lf 2056439))) (node (node (lf 9195012228) (lf 1026920777309929483) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651925158) (lf 9150638997438796218412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004269683425430) (lf 1130507970409906202) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3227907) (lf 7674584206371291693076) (lf 3227907) (lf 3227907))) (node (node (lf 10182981044251920580612) (lf 1117012563684425818) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111747289221) (lf 9150611991234194735176) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202699612367) (lf 1103512761998884906) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375413) (lf 891813891624452122) (lf 3375413) (lf 3375413))) (node (node (lf 6778298373) (lf 1144024264971190296) (lf 6778298373) (lf 6778298373)) (node (lf 120410416455883) (lf 9150639022727563657306) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711983305) (lf 1130534361642156102) (lf 16711983305) (lf 16711983305)) (node (lf 3424613) (lf 7453340386469849055280) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597575) (lf 100064618266664) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 1144039658134208552) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 1130488178797658132) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 7674755336560062316552) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887652990688889487364) (lf 109960491696200) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8523341855) (lf 8412670160794827784246) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 138001058660388) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 909828289731313684) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 1035953265466703883) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736546106338197510) (lf 8412697194487219961932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772459235) (lf 1103503966308384816) (lf 15772459235) (lf 15772459235)) (node (lf 3244351) (lf 891813892295540772) (lf 3244351) (lf 3244351))) (node (node (lf 88859811120685952419553286) (lf 125351037239320) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 9372063007504822370404) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030764498763978) (lf 5460866824533992112136) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3359091) (lf 999907981276201030) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483200005) (lf 128652189450280) (lf 2483200005) (lf 2483200005)) (node (lf 1369121227842846736) (lf 8412616112101741101100) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12544200348022960848916) (lf 1130517865612050452) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25233924214) (lf 7969660049559096819724) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433739) (lf 1053954472319729740) (lf 1433739) (lf 1433739)) (node (lf 5570617411) (lf 9150620988537844842550) (lf 5570617411) (lf 5570617411)) (node (lf 122610245066955) (lf 1103478676869480486) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 7305649325995941199894) (lf 3162391) (lf 3162391))) (node (node (lf 1810581) (lf 1144042957541720170) (lf 1810581) (lf 1810581)) (node (lf 48933166948361) (lf 9371999943915899535436) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789637) (lf 134705074077790) (lf 15369789637) (lf 15369789637)) (node (lf 3244363) (lf 882806693175001126) (lf 3244363) (lf 3244363))) (node (node (lf 1333091880732491784) (lf 954857684640038952) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510062301325) (lf 1103475376321282056) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291535) (lf 6124994647185017716744) (lf 69826438291535) (lf 69826438291535)) (lf 3391869))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 319495) (lf 319495)) (node (lf 65424633159703) (lf 9150539918246993887276) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564352151) (lf 1103489670912180246) (lf 14564352151) (lf 14564352151)) (node (lf 69826975227967) (lf 891813890684928012) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5570256915) (lf 1053958870366240852) (lf 5570256915) (lf 5570256915)) (node (lf 55531042054213) (lf 8634031099575349706824) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853197) (lf 1103503965637296166) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 7969849206241004863510) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 94564442800152) (lf 11476967587) (lf 11476967587)) (node (lf 119310502109321) (lf 9150621005030519259220) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 1103490773510832196) (lf 16040911015) (lf 16040911015)) (node (lf 3277145) (lf 882806693443436586) (lf 3277145) (lf 3277145))) (node (node (lf 1417261) (lf 1026930672914726952) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1103500665089097736) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 7231871349203642138632) (lf 140203773485231) (lf 140203773485231)) (lf 136348770959367)))) (node (node (node (node (lf 286739) (lf 126452897726488) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 1026940568519524392) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1103490769752735756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 7305766411889671651336) (lf 2056419) (lf 2056419))) (node (node (lf 1138699) (lf 1053942375476805643) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 7822320307239519846454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 1130514567479771162) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 7010510426915794632724) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 125353386082400) (lf 1237015) (lf 1237015)) (node (lf 8412634141899923931268) (lf 9371981927318366765128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 1103486374122078256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 828753601907441700) (lf 3506485) (lf 3506485))) (node (node (lf 125355869642914) (lf 1026932871938015256) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314800843) (lf 1053967664244621408) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030211084363) (lf 1130525565817438282) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457383) (lf 7969930285327948841008) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 112159514787880) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 1144050653250650152) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 5534689831825006821388) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887797121270128132100) (lf 1117002667811340360) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 140200551833775) (lf 8412697182392592056374) (lf 140200551833775) (lf 140200551833775)) (node (lf 52233044189211) (lf 1130511269615927332) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293453) (lf 7453340371076686266388) (lf 3293453) (lf 3293453))) (node (node (lf 1261056275853246472) (lf 1117018061242564708) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15503777987) (lf 9371927886321861476428) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 134702926594110) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 7674737337554715590692) (lf 3178821) (lf 3178821))) (node (node (lf 819750800901554310) (lf 1035953265466703896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947140) (lf 1103458883646619656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444022773874507946) (lf 5534689829625983565832) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3506547) (lf 999913478834339920) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000343173) (lf 819749699509993516) (lf 10000343173) (lf 10000343173)) (node (lf 1450159) (lf 9371846803936382615596) (lf 1450159) (lf 1450159)) (node (lf 117112149942421) (lf 1130534358286712852) (lf 117112149942421) (lf 117112149942421)) (node (lf 16711884985) (lf 7969669056758351577100) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695919) (lf 1144026464867303500) (lf 1695919) (lf 1695919)) (node (lf 13356277955) (lf 7822338331533634011208) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956933029675162) (lf 1103486373450989606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 7969741119849947774998) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 109955994943512) (lf 2080595991) (lf 2080595991)) (node (lf 13490512069) (lf 8634058127770183745620) (lf 13490512069) (lf 13490512069)) (node (lf 1099004218327990436) (lf 1103489673596534846) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440973) (lf 972878685722574886) (lf 3440973) (lf 3440973))) (node (node (lf 3020251171) (lf 1035922479140667432) (lf 3020251171) (lf 3020251171)) (node (lf 936861435992506508) (lf 134702523547656) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040943847) (lf 7305586267904576503816) (lf 16040943847) (lf 16040943847)) (lf 3506557))) (node (node (node (lf 1368199) (lf 1116987274916986924) (lf 1368199) (lf 1368199)) (node (lf 101717107957927) (lf 8634058105779951190060) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564253847) (lf 1103496267982045206) (lf 14564253847) (lf 14564253847)) (node (lf 1720444884563509310) (lf 6051207677487115059220) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 1144030862645379156) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115941660810297348) (lf 8412697192288196706376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810637) (lf 1103478677137915946) (lf 1810637) (lf 1810637)) (node (lf 3408169) (lf 7674737329858134196246) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 1116987273641295896) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 9372062998708729348180) (lf 14027399305) (lf 14027399305)) (node (lf 127008828350631) (lf 1103500669115629636) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 7453367404769078444074) (lf 3473755) (lf 3473755))) (node (node (lf 24741897609229) (lf 1144024264971190312) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1103512759717183496) (lf 14027448519) (lf 14027448519)) (node (lf 16040730801) (lf 6494019600652427411464) (lf 16040730801) (lf 16040730801)) (lf 94567328481304)))) (node (node (node (node (lf 1106053) (lf 128652189450264) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 1144034160575987752) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 1130517865075179532) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 7674728314962298044424) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 1144014369970962486) (lf 614411) (lf 614411)) (node (lf 21072691242) (lf 8486403093894271664182) (lf 21072691242) (lf 21072691242)) (node (lf 48933972287513) (lf 1130534358689366042) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 7969741118750436147220) (lf 3514795) (lf 3514795))) (node (node (lf 10256524826167014998022) (lf 126453166162016) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1630279) (lf 8043735291414593568844) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1103490772168654896) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 7231889378995314442276) (lf 3424567) (lf 3424567))) (node (node (lf 125355869642884) (lf 1026937269984591896) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478226456714) (lf 1117019159478976608) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076604459) (lf 1103503968455868496) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 891820490707484740) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 119856096297000) (lf 1089541) (lf 1089541)) (node (lf 16040583343) (lf 8412535047308448284716) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 134702523645972) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 6272559594774731063308) (lf 17114783975) (lf 17114783975))) (node (node (lf 918828891447050372) (lf 954875280517398604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564849) (lf 1026920777310273590) (lf 1564849) (lf 1564849)) (node (lf 50033349713947) (lf 1130514568150859812) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 7674728321559367811092) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033136959498) (lf 1117019159478976523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 44535120453701) (lf 1117004865827766348) (lf 44535120453701) (lf 44535120453701)) (node (lf 8634112179769926238370) (lf 134703463465030) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162439) (lf 7969930278730879074340) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707295297670) (lf 1053968763756265496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 1103464381204840456) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 828743704423596040) (lf 7315693645) (lf 7315693645)) (node (lf 3424633) (lf 8191264200311683235902) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 900814492802809900) (lf 11074117765) (lf 11074117765)) (node (lf 100067571941522) (lf 8412634126500250615852) (lf 100067571941522) (lf 100067571941522)) (node (lf 121510330671253) (lf 1103473178237517846) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056411) (lf 7969732107153134878732) (lf 2056411) (lf 2056411))) (node (node (lf 5435957261) (lf 116557293027412) (lf 5435957261) (lf 5435957261)) (node (lf 14161600707) (lf 8486421118188385828936) (lf 14161600707) (lf 14161600707)) (node (lf 1810525) (lf 1103490771497566246) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 7969786155846221561878) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 6442778648) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614601) (lf 1035944469373648980) (lf 114912455614601) (lf 114912455614601)) (node (lf 65428391780391) (lf 1103492972131467326) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244369) (lf 7453340380972290916390) (lf 3244369) (lf 3244369))) (node (node (lf 90068884478223274941366282) (lf 900819985864507432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1103489669972656136) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 7231817306008113594376) (lf 17114718439) (lf 17114718439)) (lf 3408255))) (node (node (node (lf 22541666230281) (lf 954863185621057590) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107859607) (lf 1053936877919010860) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161600663) (lf 1130525562327777302) (lf 14161600663) (lf 14161600663)) (node (lf 140203773386943) (lf 6051225691885624573972) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013756563) (lf 119856096346202) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289283) (lf 9371927884122838220872) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825364451407) (lf 1130511270018580522) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 828752501724708890) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 918844280247222296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50033081294923) (lf 1144034160576036954) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892581) (lf 1103512763743715396) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 8191264189316566958122) (lf 3318163) (lf 3318163))) (node (node (lf 59926672416781) (lf 1026932871938015272) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972619) (lf 1130485979237498892) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7305703361494888349704) (lf 974931) (lf 974931)) (lf 109960491499544))))) (node (node (node (node (node (lf 155653) (lf 119855827861528) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 116554675683368) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 1103475376589717516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 891813890416492552) (lf 2007267) (lf 2007267))) (node (node (lf 79791760533807327459983364) (lf 100064618610742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802505322663) (lf 9371972904725949218860) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621060294) (lf 1130496975293464602) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3187075) (lf 828752501322055700) (lf 3187075) (lf 3187075))) (node (node (lf 1677893637) (lf 1053962168901124186) (lf 1677893637) (lf 1677893637)) (node (lf 125908377215173) (lf 1144024264971386952) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913288357382577569822) (lf 1103500667370799146) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 7453250302382673575962) (lf 3211569) (lf 3211569))) (node (node (lf 55528357437477) (lf 1035937872303685656) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 8634112174264247173210) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711999689) (lf 1103500669249847366) (lf 16711999689) (lf 16711999689)) (node (lf 3514795) (lf 891813893100847152) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138823) (lf 94567060045864) (lf 1138823) (lf 1138823)) (node (lf 7449468967) (lf 139646433230888) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 7674737322161552801800) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 954873081494143048) (lf 1155085) (lf 1155085)) (node (lf 4228309039) (lf 918834385984782390) (lf 4228309039) (lf 4228309039)) (node (lf 66526426767385) (lf 1103478676735262756) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227913) (lf 855785094202769428) (lf 3227913) (lf 3227913))) (node (node (lf 100065692762246) (lf 136348770959456) (lf 100065692762246) (lf 100065692762246)) (node (lf 98531217785703672605851654) (lf 9150539935839179931724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024067) (lf 1130517867491098672) (lf 6913024067) (lf 6913024067)) (node (lf 3473723) (lf 7674638258362913259556) (lf 3473723) (lf 3473723))) (node (node (lf 56628540137507) (lf 1053962166686400536) (lf 56628540137507) (lf 56628540137507)) (node (lf 51132727140427) (lf 9371981942711529554020) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407411962059) (lf 1103512765085892696) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 1071964475802632260) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409392645) (lf 126452897726504) (lf 1409392645) (lf 1409392645)) (node (lf 11215841098488869093392) (lf 7822320301741961707564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200349672429731908) (lf 1130512368053829652) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023607) (lf 7305577262904345001996) (lf 2023607) (lf 2023607))) (node (node (lf 647199) (lf 1035940071326973963) (lf 647199) (lf 647199)) (node (lf 5033730115) (lf 8634103147273783115830) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287405265141786) (lf 1130534359360454692) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195157) (lf 7969930269934786052116) (lf 3195157) (lf 3195157))) (node (node (lf 1810587) (lf 1117021358502264843) (lf 1810587) (lf 1810587)) (node (lf 48933166964745) (lf 9371972922318135263308) (lf 48933166964745) (lf 48933166964745)) (node (lf 1603336999258325028) (lf 138002669437008) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 7305703377987562766374) (lf 3342663) (lf 3342663))) (node (node (lf 1333091880732508196) (lf 819749693805658152) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121509793849485) (lf 1130493675550572552) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076833871) (lf 7674512142180183867400) (lf 61030076833871) (lf 61030076833871)) (node (lf 3187075) (lf 7969930297422576746566) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 94567328907308) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 954857685445673004) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 134702523662358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16779215068) (lf 828759097855049740) (lf 16779215068) (lf 16779215068))) (node (node (lf 1543675923) (lf 1035944471856726100) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 954873078608461896) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 1130517866820010022) (lf 6510321741) (lf 6510321741)) (node (lf 3359011) (lf 972878684648833046) (lf 3359011) (lf 3359011))) (node (node (lf 2886000675) (lf 139646432772120) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 8634103163766457532500) (lf 14027399365) (lf 14027399365)) (node (lf 15504007367) (lf 1130522266477199422) (lf 15504007367) (lf 15504007367)) (node (lf 3473749) (lf 7969930279830390702118) (lf 3473749) (lf 3473749))) (node (node (lf 1053937981860438154) (lf 954873077803057192) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5302214727) (lf 1130514566271811592) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485287) (lf 7674584199774221926408) (lf 140203773485287) (lf 140203773485287)) (lf 9060024331)))) (node (node (node (node (lf 155659) (lf 6442647563) (lf 155659) (lf 155659)) (node (lf 96768634470540) (lf 1117009263874179112) (lf 96768634470540) (lf 96768634470540)) (node (lf 53331750395977) (lf 138001058463756) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 999900281473581064) (lf 2023651) (lf 2023651))) (node (node (lf 109960357789828) (lf 1026920779927552054) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 9371999926323713490988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568620961942) (lf 1130511268944838682) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3252619) (lf 7969732111551181389844) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 1144034160575987719) (lf 14295408787) (lf 14295408787)) (node (lf 125908377182341) (lf 9371972920119112007752) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114587343) (lf 1130534359763107882) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 909828290133966874) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565667) (lf 954875276826345496) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509478091) (lf 9371999951612480929882) (lf 129206509478091) (lf 129206509478091)) (node (lf 2040009) (lf 1130517869235929162) (lf 2040009) (lf 2040009)) (node (lf 3457381) (lf 7969876242132420296752) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204363) (lf 109960223064104) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 1117019159478976552) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 1103472078591655956) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 7969930263337716285448) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797105876965343236) (lf 1026930675532202056) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11732696719070564040734) (lf 8486457137089800208438) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 16711885001) (lf 1103486373316771876) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 936849887495585812) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 1035953267949748324) (lf 48929945329673) (lf 48929945329673)) (node (lf 13490512067) (lf 8486484170782192386124) (lf 13490512067) (lf 13490512067)) (node (lf 15369789635) (lf 1130525564072607792) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 909828290805055524) (lf 3309887) (lf 3309887))) (node (node (lf 88859811120685952352403462) (lf 126450683084824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140421) (lf 9150639029324633423974) (lf 51132727140421) (lf 51132727140421)) (node (lf 1126030764498763946) (lf 828739306377019400) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3391859) (lf 1071965575314260038) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630683653) (lf 136348502523944) (lf 4630683653) (lf 4630683653)) (node (lf 1369121227708629008) (lf 8486403088396713525292) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12544200349672429617172) (lf 1103500665894404116) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 206716307161176) (lf 8191020978444014092300) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695883) (lf 1117004866834595916) (lf 1695883) (lf 1695883)) (node (lf 6644359235) (lf 9371981917422762115126) (lf 6644359235) (lf 6644359235)) (node (lf 122610245066907) (lf 1130500274633703462) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 7969732112650693017622) (lf 3211543) (lf 3211543))) (node (node (lf 1810573) (lf 1144050653854679160) (lf 1810573) (lf 1810573)) (node (lf 48933703852041) (lf 9372062994310682837068) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789605) (lf 138003608961118) (lf 15369789605) (lf 15369789605)) (node (lf 3260747) (lf 891813892429758502) (lf 3260747) (lf 3260747))) (node (node (lf 1400875) (lf 981879282806915112) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1130496974085505032) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 828744803935240200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3416479))) (node (node (node (lf 581639) (lf 1053936877918584843) (lf 581639) (lf 581639)) (node (lf 1396180759832092710) (lf 981879283209945132) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 14967054535) (lf 1130512368188047382) (lf 14967054535) (lf 14967054535)) (node (lf 69826438225983) (lf 909828289194442764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 1117009264881107028) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 9150539933640156676168) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810651) (lf 1130525563401519142) (lf 1810651) (lf 1810651)) (node (lf 3260711) (lf 7674728322658879438870) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 1026915279751708696) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 9371981933915436531796) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1103492972534120516) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 909828291207708714) (lf 3359067) (lf 3359067))) (node (node (lf 26941055131685) (lf 1035937872303685672) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130522262853320712) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 7305658325498614562824) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 139647037456395)))) (node (node (node (node (lf 548883) (lf 126450682494987) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 1035947767908483112) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1130512367516958732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 7453340364479616499720) (lf 2056403) (lf 2056403))) (node (node (lf 106507) (lf 1053942377691824182) (lf 106507) (lf 106507)) (node (lf 16711622839) (lf 8043681236124437119030) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 1130517866014703642) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163))) (node (node (lf 30238247673875) (lf 125353654517856) (lf 30238247673875) (lf 30238247673875)) (node (lf 8412670170696942895236) (lf 9150639012831959007304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 1130507971886301232) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522869) (lf 7305658340891777351716) (lf 3522869) (lf 3522869))) (node (node (lf 1026915284114751620) (lf 1117004865827602456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 1117018059967332448) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084331) (lf 1103512764146368586) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 891817192172601406) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 116557292929064) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 7379517379178834346028) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 1130496974890811412) (lf 1794259) (lf 1794259)) (node (lf 17114800375) (lf 5682263784414951669772) (lf 17114800375) (lf 17114800375))) (node (node (lf 11610988677) (lf 1117002668079775816) (lf 11610988677) (lf 11610988677)) (node (lf 139650796011694) (lf 8486484158687564480566) (lf 139650796011694) (lf 139650796011694)) (node (lf 51133398212635) (lf 1103490771363348516) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 7969849205141493235732) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 1144039658134208523) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 1026932871938179148) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 138001461477438) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 7969885242734605287460) (lf 3195205) (lf 3195205))) (node (node (lf 1035923583015338118) (lf 1053967664244621336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344237589254090412032012) (lf 1130480481410842632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742821) (lf 6051198663690790535176) (lf 7315742821) (lf 7315742821)) (node (lf 3252619) (lf 7453376422963449479230) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 900814488306286599) (lf 11074084997) (lf 11074084997)) (node (lf 1450157) (lf 7822338316140471222316) (lf 1450157) (lf 1450157)) (node (lf 121510599237829) (lf 1130488178931875862) (lf 121510599237829) (lf 121510599237829)) (node (lf 1121531563521802424) (lf 7453178237092054122508) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 113261375733894) (lf 981901276059746388) (lf 113261375733894) (lf 113261375733894)) (node (lf 13624713411) (lf 8043699260418551283784) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956933029609626) (lf 1130507971215212582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326231) (lf 7305676347593705472022) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 112155286634520) (lf 4228112411) (lf 4228112411)) (node (lf 110514274869385) (lf 9150566961834990714964) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1130511271360757822) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 999900283486847014) (lf 3457357) (lf 3457357))) (node (node (lf 58826892337187) (lf 1053936877918584872) (lf 58826892337187) (lf 58826892337187)) (node (lf 990906280989769868) (lf 138001058430984) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718443) (lf 7674521149379438624776) (lf 17114718443) (lf 17114718443)) (lf 3539325))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 1630343) (lf 1630343)) (node (lf 101717107957911) (lf 9150566939844758159404) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667223) (lf 1130517865746268182) (lf 16577667223) (lf 16577667223)) (node (lf 140204310388959) (lf 6124994653782087483412) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10403111059) (lf 1144030862041055243) (lf 10403111059) (lf 10403111059)) (node (lf 97926681115943860034904068) (lf 8486484168583169130568) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1826911) (lf 1130500274902138922) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 7969885235038023893014) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 900819985864507416) (lf 15235080355) (lf 15235080355)) (node (lf 14564270217) (lf 1026940568519573594) (lf 14564270217) (lf 14564270217)) (node (lf 131407143297191) (lf 1130522266879852612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 7453376411968333201450) (lf 3490139) (lf 3490139))) (node (node (lf 59926403964965) (lf 954875276826345512) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966989007) (lf 1130534357481406472) (lf 14966989007) (lf 14966989007)) (node (lf 1712305) (lf 828755799051681800) (lf 1712305) (lf 1712305)) (lf 100064618266648)))) (node (node (node (node (lf 1138821) (lf 136348502523928) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 125351037239336) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 1103500665357533196) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 7969876220142187741192) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 918844280247222279) (lf 1155211) (lf 1155211)) (node (lf 21072691226) (lf 8633977046484216512566) (lf 21072691226) (lf 21072691226)) (node (lf 66526426865689) (lf 1103473179177041956) (lf 66526426865689) (lf 66526426865689)) (node (lf 3547567) (lf 7231889370199221420052) (lf 3547567) (lf 3547567))) (node (node (lf 10256632912558071889926) (lf 128651921014880) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 43435608825923) (lf 954875277631717452) (lf 43435608825923) (lf 43435608825923)) (node (lf 6913040483) (lf 1130512369932877872) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 7453250307880231714852) (lf 3522871) (lf 3522871))) (node (node (lf 30239321546787) (lf 1035944469373550616) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058123378647646346) (lf 1144040757645852768) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13355938164705535475786) (lf 1130525566220091472) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3162479) (lf 909834889216999492) (lf 3162479) (lf 3162479)))) (node (node (node (lf 872488965) (lf 9060483112) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 8633895976193365557292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 138001058529300) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 6493920523659648335884) (lf 2089207) (lf 2089207))) (node (node (lf 253969) (lf 981896878281670732) (lf 253969) (lf 253969)) (node (lf 1515697) (lf 1035927976699232310) (lf 1515697) (lf 1515697)) (node (lf 12765570287955625001034) (lf 1103496268921569316) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260687) (lf 8781532965983954173972) (lf 3260687) (lf 3260687))) (node (node (lf 14698111123) (lf 1117019160754192486) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964805) (lf 1144026463994642508) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 138001998348358) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 8781623046772594769956) (lf 3211591) (lf 3211591))) (node (node (lf 26940786663461) (lf 1117019159478976536) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301387) (lf 1130485978969063432) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 7010429355525432049672) (lf 7315693613) (lf 7315693613)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 918828891312324652) (lf 13221601413) (lf 13221601413)) (node (lf 2523172) (lf 8633995055385167888428) (lf 2523172) (lf 2523172)) (node (lf 9003002018649834406084) (lf 1130494776001740822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 893021) (lf 828753600296828940) (lf 893021) (lf 893021))) (node (node (lf 3288473609) (lf 116557561462868) (lf 3288473609) (lf 3288473609)) (node (lf 15235342531) (lf 8633995070778330677320) (lf 15235342531) (lf 15235342531)) (node (lf 6510321755) (lf 1130512369261789222) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 882806692101259286) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 125351036780568) (lf 6375858207) (lf 6375858207)) (node (lf 14564270279) (lf 1053958868151566420) (lf 14564270279) (lf 14564270279)) (node (lf 61029808136231) (lf 1130514569895690302) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 7969876236634862157862) (lf 3342673) (lf 3342673))) (node (node (lf 129204361732267) (lf 981884780365135912) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 1130511267736879112) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 7305604282303086018568) (lf 16040911055) (lf 16040911055)) (lf 3441023))) (node (node (node (lf 40133852274697) (lf 954863182198259723) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669479) (lf 1116987273641721900) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716423) (lf 1130534358420930582) (lf 16577716423) (lf 16577716423)) (node (lf 1148555360443678942) (lf 828747003763834900) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161240211) (lf 1026940571136852058) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182403) (lf 1026930672914923592) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825364451359) (lf 1130512369530224682) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309867) (lf 7453223280784909303834) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 954873077803057176) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 8486529214475047567450) (lf 50032947060803) (lf 50032947060803)) (node (lf 16711999717) (lf 1130534361507938372) (lf 16711999717) (lf 16711999717)) (node (lf 3342687) (lf 8781559999676346351658) (lf 3342687) (lf 3342687))) (node (node (lf 11068532859376786292772) (lf 1053954470104891432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 1130488178260787212) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7674638242969750470664) (lf 811091) (lf 811091)) (lf 112159246352408))))) (node (node (node (node (node (lf 286725) (lf 119852807421963) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 1026937269984591912) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1130496974353940492) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 909828288926007304) (lf 2007251) (lf 2007251))) (node (node (lf 79791760605864921497911300) (lf 100064887046198) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505322647) (lf 9150620983040286703660) (lf 135802505322647) (lf 135802505322647)) (node (lf 999917878626533526) (lf 1130500273828397082) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3195139) (lf 7010501419716539875348) (lf 3195139) (lf 3195139))) (node (node (lf 46730922074117) (lf 1117012563415990362) (lf 46730922074117) (lf 46730922074117)) (node (lf 117111478853765) (lf 8486529204579442917448) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070927) (lf 1130522265135022122) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 7453277323980437848090) (lf 3244337) (lf 3244337))) (node (node (lf 6778331173) (lf 1053952271081603096) (lf 6778331173) (lf 6778331173)) (node (lf 99740291233317385855918090) (lf 9150621008329054142554) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040037) (lf 1103503967784779846) (lf 2040037) (lf 2040037)) (node (lf 3375461) (lf 909828291610361904) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204359) (lf 94560953106443) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 1053967664244621352) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1103464382010146836) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7969885227341442498568) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 981894678989979720) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341879) (lf 8633995060882726027318) (lf 8523341879) (lf 8523341879)) (node (lf 12691900403601361141784) (lf 1130500274499485732) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260681) (lf 882806691967041556) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 139647037456480) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736542807803314182) (lf 9371900864724097204300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6913024035) (lf 1103500667773452336) (lf 6913024035) (lf 6913024035)) (node (lf 3506491) (lf 7969786163542802956324) (lf 3506491) (lf 3506491))) (node (node (lf 88858040197222780681601030) (lf 1117012562409111576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162635) (lf 9150639028225121796196) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407411765419) (lf 1130534362850115672) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342703) (lf 936857586492899398) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483134469) (lf 126450682626059) (lf 2483134469) (lf 2483134469)) (node (lf 11215841098488869093392) (lf 8043681230626878980140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200349672429731860) (lf 1130514567077117972) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 1035940073810214988) (lf 647215) (lf 647215)) (node (lf 6644342851) (lf 9371972910223507357750) (lf 6644342851) (lf 6644342851)) (node (lf 122610379350219) (lf 1103475378334548006) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 7305604289999667413014) (lf 3227925) (lf 3227925))) (node (node (lf 10403094669) (lf 1117021359777448042) (lf 10403094669) (lf 10403094669)) (node (lf 48933703852101) (lf 9150621000632472748108) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134568224772871192612) (lf 134704671424600) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162443) (lf 7969786164642314584102) (lf 3162443) (lf 3162443))) (node (node (lf 1333088032240467976) (lf 900814488306286632) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121510062301381) (lf 1103473177297993736) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076833839) (lf 7969660047360073564168) (lf 61030076833839) (lf 61030076833839)) (node (lf 3219847) (lf 8191327255104513048646) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 1026915282369413164) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 8412670155297269645356) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054547) (lf 138001058545686) (lf 14967054547) (lf 14967054547)) (node (lf 2089087) (lf 7969786150348663422988) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 1053958870097805396) (lf 1812111379) (lf 1812111379)) (node (lf 46734412161093) (lf 8412670170690432434248) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 1103500667102363686) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 7305766419586253045782) (lf 3162407) (lf 3162407))) (node (node (lf 10699552938607316860963) (lf 900814488306286616) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 114912455598217) (lf 9150611997831264501844) (lf 114912455598217) (lf 114912455598217)) (node (lf 15504007335) (lf 1130525565012131902) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 7453277332776530870314) (lf 3490133) (lf 3490133))) (node (node (lf 1053936882281627786) (lf 981894675969933352) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989323) (lf 1103496267042521096) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 7969732104954111623176) (lf 131407411994799) (lf 131407411994799)) (lf 112159246352395)))) (node (node (node (node (lf 286731) (lf 9328918552) (lf 286731) (lf 286731)) (node (lf 95119165653132) (lf 1144030862041055272) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750395921) (lf 1130507969470382092) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 1071957875511640072) (lf 2023635) (lf 2023635))) (node (node (lf 109960357789828) (lf 1035927978913873974) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076626847213796245654) (lf 9372062976718496792620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 1130512368456482842) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260675) (lf 6494001592850987663380) (lf 3260675) (lf 3260675))) (node (node (lf 14295408773) (lf 1144034161180262490) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172896167502018) (lf 8634112164368642523208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139652943790286) (lf 134702523875376) (lf 139652943790286) (lf 139652943790286)) (node (lf 3424565) (lf 972878684917268506) (lf 3424565) (lf 3424565))) (node (node (lf 125905692565637) (lf 981896874993221656) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 9372063002007264231514) (lf 129206375243971) (lf 129206375243971)) (node (lf 136354878750920) (lf 1103500669518282826) (lf 136354878750920) (lf 136354878750920)) (node (lf 3506533) (lf 7674737344151785357360) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 109960491499560) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 1117021358502264872) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1130493676355878932) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 8191327221019652587528) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000834017446539126980612) (lf 1035937874518523976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 17114325175) (lf 8634031089679745056822) (lf 17114325175) (lf 17114325175)) (node (lf 136354006204616) (lf 1130507971080994852) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195149) (lf 972878684514615316) (lf 3195149) (lf 3195149))) (node (node (lf 1261021641035644936) (lf 1117018060974129252) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13893181639) (lf 8634058123372137234508) (lf 13893181639) (lf 13893181639)) (node (lf 15369789603) (lf 1103512762401538096) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 936849888569327652) (lf 3350935) (lf 3350935))) (node (node (lf 127005338427555) (lf 136347495694360) (lf 127005338427555) (lf 127005338427555)) (node (lf 59928820162629) (lf 9372063008604333998182) (lf 59928820162629) (lf 59928820162629)) (node (lf 1126030764498567338) (lf 7305541231908302716936) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424627) (lf 936859785516154954) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630814725) (lf 136348770959400) (lf 4630814725) (lf 4630814725)) (node (lf 11879702701) (lf 8633977040986658373676) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 1103503964429336596) (lf 119311307530437) (lf 119311307530437)) (node (lf 25233924184) (lf 8781316788803793485836) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433735) (lf 1117004865827602443) (lf 1433735) (lf 1433735)) (node (lf 5570650179) (lf 9150639002936354357302) (lf 5570650179) (lf 5570650179)) (node (lf 122610245001371) (lf 134702523793446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 828753600967917590) (lf 3227927) (lf 3227927))) (node (node (lf 14832279693) (lf 1144050653250650123) (lf 14832279693) (lf 14832279693)) (node (lf 114912455614661) (lf 981901273442500692) (lf 114912455614661) (lf 114912455614661)) (node (lf 125909316706469) (lf 134706147819630) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 909828290939273254) (lf 3293515) (lf 3293515))) (node (node (lf 3154485291) (lf 94564442800168) (lf 3154485291) (lf 3154485291)) (node (lf 990906280989769924) (lf 1103478674856214536) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503584176538449985582) (lf 7010438362724686807048) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3441021))) (node (node (node (lf 1122439) (lf 1053936880133685292) (lf 1122439) (lf 1122439)) (node (lf 1396180759832092694) (lf 8412697176895033917484) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 14967054487) (lf 1103492969447112726) (lf 14967054487) (lf 14967054487)) (node (lf 1720444884563640414) (lf 936849886958714892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 1117009263874179083) (lf 10403094675) (lf 10403094675)) (node (lf 97926090784102505085681668) (lf 9371900862525073948744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 1103512761730449446) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 7969876227838769135638) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 1035922479140667416) (lf 15235063971) (lf 15235063971)) (node (lf 14564335817) (lf 9150639019429028773972) (lf 14564335817) (lf 14564335817)) (node (lf 16577781927) (lf 1130514570298343492) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 972878685991010346) (lf 3391835) (lf 3391835))) (node (node (lf 26941055131661) (lf 1053952271081603112) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1103503963624030216) (lf 7449862223) (lf 7449862223)) (node (lf 1958097) (lf 7674593206973476683784) (lf 1958097) (lf 1958097)) (lf 9060024344)))) (node (node (node (node (lf 548899) (lf 128651921014808) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 1053962166686400552) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1103492968776024076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056371) (lf 7969849198544423469064) (lf 2056371) (lf 2056371))) (node (node (lf 221195) (lf 1116992772206690358) (lf 221195) (lf 221195)) (node (lf 16644513974) (lf 900819987475267638) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332377) (lf 1130522264061280282) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 7305658332095684329492) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 126452897726560) (lf 30238650343447) (lf 30238650343447)) (node (lf 8412670172895966150788) (lf 9371999941716876279880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 1103489672657010736) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 7969741127546529169444) (lf 3359031) (lf 3359031))) (node (node (lf 125355399856260) (lf 981901273039798296) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 1144039658134208608) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 59930565173291) (lf 1130534361910591562) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391851) (lf 909831590682116158) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 116557561364520) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 7527091331768779194412) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 1103478675661520916) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 6051198665889813790732) (lf 2040055) (lf 2040055))) (node (node (lf 13758472325) (lf 1144024265575612488) (lf 13758472325) (lf 13758472325)) (node (lf 12819308721) (lf 8634058111277509328950) (lf 12819308721) (lf 12819308721)) (node (lf 52232909905947) (lf 1130512369127571492) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 7305793440084505690132) (lf 3162383) (lf 3162383))) (node (node (lf 6107160603) (lf 1053968763756265483) (lf 6107160603) (lf 6107160603)) (node (lf 8486430125394151096454) (lf 1035940071327137868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442819) (lf 134703329247300) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 7674755351953225105444) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981061849222) (lf 1117018059967332376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 1103463281693196296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 6124985639985762959368) (lf 7315742797) (lf 7315742797)) (node (lf 3375481) (lf 7969885257028256448574) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 900814492534374444) (lf 13221568645) (lf 13221568645)) (node (lf 12282388643) (lf 8043699245025388494892) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 1103472078725873686) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089211) (lf 828752500785184780) (lf 2089211) (lf 2089211))) (node (node (lf 1140957193) (lf 981901273039798283) (lf 1140957193) (lf 1140957193)) (node (lf 15235326147) (lf 918844281589432392) (lf 15235326147) (lf 15235326147)) (node (lf 9224362949183415074970) (lf 1103489671985922086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424537) (lf 7453250300183650320406) (lf 3424537) (lf 3424537))) (node (node (lf 6375596059) (lf 116553870016536) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013063) (lf 9371927890719907987540) (lf 119311039013063) (lf 119311039013063)) (node (lf 61029808365607) (lf 1103490773108179006) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178833) (lf 1071957877524906022) (lf 3178833) (lf 3178833))) (node (node (lf 7181017131) (lf 1116987273641295912) (lf 7181017131) (lf 7181017131)) (node (lf 990904631520952460) (lf 1103486371437723656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 7969669054559328321544) (lf 16040943823) (lf 16040943823)) (lf 3359103))) (node (node (node (lf 1122313) (lf 900819990360948790) (lf 1122313) (lf 1122313)) (node (lf 105015777091751) (lf 9371927868729675431980) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005383) (lf 1103500666028621846) (lf 14967005383) (lf 14967005383)) (node (lf 140204310388927) (lf 828744804740546580) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013723795) (lf 119855827910746) (lf 12013723795) (lf 12013723795)) (node (lf 112713432342723) (lf 8634058121173113978952) (lf 112713432342723) (lf 112713432342723)) (node (lf 69825498701915) (lf 138001058709546) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7969930271034297679894) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 1053942375476805656) (lf 12013887651) (lf 12013887651)) (node (lf 7969930299079227113608) (lf 1053962166686449754) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 135805189808295) (lf 1103503967650562116) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539291) (lf 7674755355251759988778) (lf 3539291) (lf 3539291))) (node (node (lf 26941055082509) (lf 981896874993221672) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1103463281961631756) (lf 16040730831) (lf 16040730831)) (node (lf 15973613744) (lf 7453250292487068925960) (lf 15973613744) (lf 15973613744)) (lf 100064886702104)))) (node (node (node (node (lf 1204357) (lf 136348770959384) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 126450683084840) (lf 4228243499) (lf 4228243499)) (node (lf 14027448521) (lf 1130522263121756172) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056518695862450) (lf 8191237149027105013768) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 918844284206678088) (lf 1269899) (lf 1269899)) (node (lf 172627486654490) (lf 9150485880549023481910) (lf 172627486654490) (lf 172627486654490)) (node (lf 66526963769417) (lf 1130494776941264932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 7453250299084138692628) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856673923078) (lf 128652189450336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 56629748359235) (lf 8412670172889455689804) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181475939) (lf 1103492971191943216) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7969759141945038684196) (lf 3359035) (lf 3359035))) (node (node (lf 56627600613411) (lf 1053958868151468056) (lf 56627600613411) (lf 56627600613411)) (node (lf 8634058124478159274122) (lf 1117021358502264928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164705535475754) (lf 1130534362313244752) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3244399) (lf 936856486981271620) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409359877) (lf 9328918568) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 9150404810258172526636) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 1130507970007253012) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783927) (lf 828743704692031500) (lf 17114783927) (lf 17114783927))) (node (node (lf 647185) (lf 112159514951756) (lf 647185) (lf 647185)) (node (lf 12752191664) (lf 1053942375477149750) (lf 12752191664) (lf 12752191664)) (node (lf 12765570287955625000986) (lf 1103500666968145956) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293455) (lf 7674737328758622568468) (lf 3293455) (lf 3293455))) (node (node (lf 119857170497674) (lf 1144040758250029158) (lf 119857170497674) (lf 119857170497674)) (node (lf 40136939708425) (lf 8486529206778466173004) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930162520101) (lf 134703731900490) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227975) (lf 828755801064947750) (lf 3227975) (lf 3227975))) (node (node (lf 22542605918217) (lf 1117021358502264856) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 1103466580228128776) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 7231790284410349322248) (lf 7315497005) (lf 7315497005)) (node (lf 3473785) (lf 7969885260326791331908) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 954857688062918700) (lf 11074183301) (lf 11074183301)) (node (lf 2523156) (lf 9150503889449974857772) (lf 2523156) (lf 2523156)) (node (lf 9003002018649834406036) (lf 1130496975025029142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25502253148) (lf 7305658327697637818380) (lf 25502253148) (lf 25502253148))) (node (node (lf 5435957257) (lf 1026937272601968724) (lf 5435957257) (lf 5435957257)) (node (lf 14161633475) (lf 9150503904843137646664) (lf 14161633475) (lf 14161633475)) (node (lf 6241869909) (lf 1103492970520854566) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 891813891356016662) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 126450682626072) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 1117009263874277460) (lf 119310502125705) (lf 119310502125705)) (node (lf 13208400242012121219142) (lf 1103496270666399806) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375445) (lf 7453376409769309945894) (lf 3375445) (lf 3375445))) (node (node (lf 129204227498147) (lf 1026920777309929512) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 1103490769484300296) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 7453178234893030866952) (lf 16040911023) (lf 16040911023)) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 954863185889493046) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802102669463) (lf 1144008871808598060) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966907031) (lf 1103472078994309146) (lf 14966907031) (lf 14966907031)) (node (lf 1148555360443678910) (lf 7453178241490100633620) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7748434236364146507923) (lf 1035947770123173978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111747322053) (lf 1035937872303882312) (lf 117111747322053) (lf 117111747322053)) (node (lf 12913153249393756454942) (lf 1103492970789290026) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 7969732114849716273178) (lf 3457325) (lf 3457325))) (node (node (lf 2751766563) (lf 981894675969933336) (lf 2751766563) (lf 2751766563)) (node (lf 58829979623499) (lf 8634103167064992415834) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504023753) (lf 1130514570432561222) (lf 15504023753) (lf 15504023753)) (node (lf 3408225) (lf 8191327239711350259754) (lf 3408225) (lf 3408225))) (node (node (lf 11068532857727317475340) (lf 1117004865827602472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 1103472078054785036) (lf 14966972615) (lf 14966972615)) (node (lf 203417570787410) (lf 7969786148149640167432) (lf 203417570787410) (lf 203417570787410)) (lf 112159514787864))))))
set_option maxRecDepth 524288 in
private def p37546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x436c04351118f6a1cfa887c6ef0ef61d0a886c06b00da3372885c15f03d1442615c8d4ca20f05940d451058aba440a848c09d0cb61964848510385920caa880c03303d143fe0358659034e420c0af8cf521fb08cc0f450fb8cb619641f483ed21f3348480a8d1ca103027c8404cb3a02a3622606ccb32166424c15c8c0d19ed43de3678118a1eb038c0749069190943366479015192530368668d5119660ae485982370cae0ad4132828321ea3032002c083000a04627fbc0551fed43d663381ef0442026403990f502a603a403480d903de088404c90f701aa0f6c87650f78cb2028c437859b1a8143d60398c8920d2007c019808b032232ac06c804720e643ce05582450d5e43c63e38704a19b0ae468850bf81460fc406a4cb3846e01cc6598169219a42fa864d0c9019143be3da86cea1d31b3c871c7b50d75432635e90c58ada046285fc237196605a402d809d218a01cc6a88657056a03541418143219207ac86c81b521c634440b480730ae242fc8748c66a1db032435d90eb8d1a1b3c09050e980d20f6c30a860b21d20fd424750e984364354873c0c90d7e439612487098d2a1c22871cc6702a63222870cfed0bed437e86e8c9902b6315286ec15302ae31ea86dc009064942fe85f808ea1b3025c04c8c84a1ab038406e8be8a19305a402d8190996708dc04e90c500e6354432b86170c2a082465982b504ee0a0c06a81432192052407f90d519ee319c6888c890442054c04b83db013a1854309806920fe038406e8d4517aa01441f883f30176402c1e482e2a1af32140a98c5ea1ab344465581ed19ed432e3e286caa193195c11b82b504ee432c02890c8a1a7160c04750d1819241ee83d86a0a19f08dc03990cd84ee06ca659c021219632ca36fc7a30dbd432e11b80730cae0ad413b808b219332ac839cd1103862f52659c237013a431410480731aa241cc13b81b1218e32cc0eb8cf69967431c01b8021013a196430986030bee02ec210841d0792023c19b89ef0aa632cc0c48a26996732cc5e2833f196d431e32c865713aa27642e189d2a0e708dc83950c58cb205c40f450c384ca42ea860c21700d641fa85fc57f032d42f634286cb023542ee1229011034d42e63e286e6a16f0aec85950b58f8e1b72859c6592163083410880a1046642b2857c211215b05ac0f450ab8cb6196432b901507860efc6c58d7d1b3e0b0c19d90a51b5242a61fd850ea14f1f1439d50a587be01b40ab90a381921aec346873f06451d363e386b88d2304ec36e86df0d121a4435c874d0192002c1c1508fa11e1afa83ac6170c1601c4039828f20e94286064909f8d761a34367811aa13b03b4092509b8da21e8c37650998232020c36587c50d41425e3e386c4a12b1f643d550938cb2421e0509086a1230efc1cd500581464012847c1a7211b1a54377508b80a2022a3cbc7cd0f2d422637780c90d2a1afa840c65b2101421e11981e483373fb46d44193832600840cd5085813e4202841c165034d420607a813ea0ff091483ec0c90e0641ee3e286b6a0f3196c32c83eb07ce41de6c590151b2d41d632b80cf056941ce32b82b49aa30ae46a8507188b20442837c073046e05a40da506d8c26180c02a80570aa541ae31786710d3f1f5c34f87c98f92197a834c65b20cf027c09f4fd38c523f4a832c6150c160cdc1ff8488a0c718a4325506181a6143a82fc4df206541762ed867e8e3b189417f84ef08b91a7634e871ca0b70a7438f869f0f6e192a81cd0390e3d416631284ab0ca9415e0b981750c3d415615880d48d37111c3b3864d0d361f02824c7d70d3e4122829c6250cc91a6632f86990f9541463158648a09f18a4339504d8f72412e3e6870ca0931edc32450478202097a822c6390c420a5432a46998d321dfc28a50438c521932820c16d007140fe31886728e2f1f6438b503d8a261d843e6877ea0771f5c81cc7d90e1540de2788664a00f097c387c65f200e1c3a81ac33305c540ce2138446a06313ac332502f834609b23d7c7af0bfd1d8e3de8762a05b195c31a867e8db31a6c36c476d8fb21db2815c7bd0e1d40a612980d4a04f00cc01a853aa04b184c3028fe4a04708cc0f05021884e10ac17780190e661f14341501f89d60e441e7501d8a26406e3dd87bd0f01406600f80350621405e23f847701fd3fc616c8ff0a02b028c1fc82d9073d404e12390118dce1f14381500f8cae1992000c009000a00041ef83410646046c806c7410adb1e8c3684565866e15942b6861ea01703340688038a013197c3c590078f7a1f3a0b6c16d02de187a243c641090e01d41fc8336a00b0fec1cf50038ca612ba800c06f06e202327ffc40301a93ff6037808a9ff701bc1b5808c9ff312c432b8fed1fdd3fde0378373011d3fd6037808e86db01bc1b6808e9fe71cec3e287569fe3028c1fc8396891b123430784869fdf2f9425c8bf09fd7028c16a8fea869f0fcc03a834f05a60cda7f6c3f50a1d3fae1dd83f1072d3fa631684a30c993f9e30a86071fcb13cc3324fe389c20dfc2db8fe1897a197c3b68fdf8fb21f227eec23503c93f6e32585431fb31ee43c4c7cd0f1107f60fe865f0dfe1ea43e844c589f613141f4866e9faf137425f4fd58c5215e42e08fd38c9619c47e8c7b71f9f1f643eb4fcd893e193a7e5c62d0c9910ce218843300713f260b882310375) (ReplayFast.packedGroup 6 0x1f7c4f08c2b20d200cc61e8abf057a13dc61c8c510382143c61980d30365278638d89771126195c32c8ad111221f7c093812d18ce0af44f08c55192e321c0e08125190600cc23781b70ad6468a4f0c6590cb62adc32b8ad1210241a463180330382317455f81b309ee034c2878c7a9127278438d86570cb22b4415582a90cb62adc4498bc1210241a40a18bbd01c62ed455f84f717aa2fc415e850f17a20f6c06c90ec93c3252438d87df1122198430186590c2a25dc045805500ae41b42318ac5155e061c0848c2e929305044f048918cae19644a482a71121427612f905b8e2a1cc43e190629acb450412f49e18e36212462a897713c22fee5e08b9980de2b3e029808a93c304ac6448c970ca60a5a4bbc6570cb225dc15389c0909301c484e469b884e127426f869a8e3f406c28a471b8e3e0ae438f871b0cae212415a80d3227d1c7e69a91a70cb21c6c32b8ad1053a1c7c3ec870b0f6e097c8318acf0ca625dc0948d6492870aec83481430066007c85981908fc31f343b7471b93c218c43ef865917f60a7438f87230e521f643de87310e161c6c3f0825d04da061c0df81a31732250c5d3829717aa3446836808a973340fc688857d0cb619645c284f71731344632d865916fe13dc5c94bfb8c62192c3dc87cd0e42431a4f0c6570cb227845d8862d20b5278632b87df053a1c7c3ec870b17f634d415a8237045a33444f08d1097f7198430186570cb218544e0825f020204245b8865308bd27860de825c9093196c32c8ab70cae2b4427b8abe8fbf27843ef8c8b057232223efc9e117f6196c32c8a170cae28c4424884b027e007c07789611442022c27b84dd0fbe1454095812917711f7e27b877f0f061f343c2876f0fbe3f5c2fd867293c32fec08986590cb6285c32b8a310c2e182c15182a713c20a3414a8961145e18a451084f709ba128c326c515203619323ddc7bd0f7546a635f80c8a34f322c8408c6897f7196432d8a170cae28c433086030c2a469c12f810117f642044b081091416117c51084f708de32625fdc659234e319c12e817d18aa050c5fd82bd18c608440fb89d4a34f319c32c865714621c2c3ec871f218e278438a87310f860a5451789610c5219342518a2098cf319c8d2d08119111d863e68760a25305948949082a33f195c32c919ea347326c3368c98a3430adc644519f951a0a9c51e519d9aba0fa46b45199813e19640f39195806641a28c9c1cd057a050c89e8c0b03e6329a8afc03d007e303c0a38c3ea18f0a9c14e504f8fb21f5c8274ff98d8a1f1c3514823847e0a8c32d86130c16195c32c82b923263544606821b232a27644e689d5104e208c863915f0b9215e44eb90150c5217dc2c1919920b604dc83f80dd1ff1466e642859b1925466683a8661011e007c029805120d205428cac23f2326303415c8cd1037a07046558bd5047e3fdc2fb51938572464c8ca8cd1037a07046558bd5232f01547fe4fef9fde2f028cad0930c16185c32b823b056a0ae48c9828f210243648c790750cb627644e68829104603541ed83fd07ee100c27e907f01c236746c684b9192913f609b84fd1931464e11d8657056a0ae483a90930cb20a0c2b585ed036a0f6c1fb8403006641a486c90df0cae0ad41418c6700d233dc6a2821501c2439a8c8c3f701a9463e10a821719914636201850ea1eb01a468490f502b604828c5c2c90031462632b82790569461e0e18c9ea30b03bc83451838ad617b28bcc07122f1460632b86590bda0f6c87350c18476085c03586570cb243041ed85ed0aaa404c883517f803e022a8bec3f10bed45ee88e8ffca2f309e409250c58af2405489145cba18a172a8bbc11901d2039461545cb80d61af437680c90b9606b28adc62d228544f68ad913d180d45d60378373012145ce32d86591a02405467e517180d6086c342c0c90d6e1a148b7c703049545b605082330cb207940f590c0a2d736347f68d92a28b196c32c839b228a0e8401e80aca2d3438c84151678f6a1baa8b2cc5f186a2f348b1c1270231458606e80d91769457e2c090c6a2bb06f40e08bc4a2b707dc0f78ca2a2b344748abc01f20d145563da86a4a2a7196c32c8be5202a2f8289cc06b038244e28a8c0690235453e2cd8ce0a29b196c32c83e907da338480a8cdca1db01a4876514b81c203228a4c7d90e3d451e06e80d921aa42445da51458cb619640519015073630541df8d82a28709748a0d04d0c9543c637c90f1048d44fe32d86570a1e353289ec1ed180144ee0298ff4a27300fc04151378cae185c30582b9051e0ad289acce10aba35fa899c7c70d5d44c61329082a25f196c32c8c831926157480a8c8e9fbf17fc32f8fdf0f5544b635b813701911a7e34f8672a12b150c346c5ff212a1e1a046c47f1a1212e40ab809b00d6420434480c901c203746818bcd06b60232344c09b00d61ae435d86890d1a1b7437581a9002604ea895c09900d60594883912983b61ba4893c7c70df1438e87186eaa24b01ac883512399c22f9488380dd2025448635b87c50d59447e02e80ba811b01c4046911d8cc2446e028805302a1446601e8695010e06a435080170d0a1cec192509187e2424286dc3e907da35fa34bc74501921a5c36046958dce1bbc34286950d421d0c86d51178d1a445635d80c8a227032435b86bb0d0a1a34350873f21b7)) (q (ReplayFast.packedGroup 6 0x1ae42f687c708021a1c8c58d88a11f423c0645233897204dc04b8659053248cc90b80a1098a08d40f4815f02d648e46bf923724770fcc06a52398142196411a81e9006e196c1fe839ea46f019c32b86591afe36346708cbb0802037c1f08223037e17b42aa9088a4670a6409b85ef07d612e404b865b0cb248c405183fd073e0b04919923501aa08d4681523180ce19646808d8d0142131411a80df246148d604b90a581be0d0c852523384260352918c1e9068633840b58223197648be06481bf008248b635d9155010d48ae8df8d1d0be6360a914c5f51a4147d66b38d61181e12e48fa52279a12301c68184b921223402912c2b719ed1b0636080c8a44731ec25c8c70a44331f41f48c70a43f1f7c67e91bf2435487690e821f044235648df8d68a43b1f7c67c8cfd237e46ea90dd17307d2343290ad1bb242941de32d865920ed486632d86591ab2359c80a84b91ab9485e8b984b91a11485667c82211ad1484e1cf91b705aa3552908c66d0a09483e1d0839aa41b049c08d520b82fe48268cd8c9aa40f166c1c451bb843e46ea902c4f524070c6c900c60b0c2a123a8dbc6bb0f6a1cfc160803700ce0cfc8db8324a3ff09940d951fd873e34026a6c2b71a9946fe32b8659237d444e0339112a3f71a5c194494985820b544a48322a3f340546c950f78f6a43da86dd0db1b160f946cb51f78d6e03228fad0911ab947ce8e0821919f147c686c8c8502ca4222866c65b0cb20f9c1f590cca3df15a468e51eda3da08941138cd4a3db33c41118d68996732cc6c951eb83d6091a8ebc6a123ad47a633684b90a09479e32d865719f2340433684b91711479604b8cd91806010c05651b98aba46e28f0c59b23c1478e19b835d0911422684481a8a3c30e248efc015027547768ec81aaa3b7166c67c51d9a022092a8ebc3370672021a3d6c7cd0f5a17fa8eac1a70dde1dec3698120a23b447437751d3853234228e8c067037e010404151cfa2aa1c1a8e6c1e5239707ac8e450bda17a1a828e4c03d0155471e2aa85eca38b34343eb8cc4a38702ac60151c1843e085468a51bf8aea17b28dec03d007e300c0a38c32a377089c68651b9867e0c928dbc555036946d605c820ea133019c002877b0dde069c00980072131001603386a90da6001283cc3ef20f1438e87181aaa36734541338c62a363195c11682b48e9b0064064874d0d0d1bf63bd86fc994f19646538cf5215b028485651a1a342326a3ebc16b0fad468614c8d0c8e6f1ed439b51938326065c8abc16b0419433e0769178a0f71cbc3a25073813a196410181e4995744840644c3d80b608140b58190985f1ae40644bfb99ea21b614c8d148fbf028426247d78cb2028410081e68edf0954106472182d2433a215c06701ae10aa2bfc127187910ae055808505534554358417f903215fc0bf9081013e185c3058143216e0a3414984c5057a08320bfc819210205fc1548c59028230bc0938cab103246646518659232625c2154c81922ae46540c8417f9032027c3ef86570cb205f40bf9069028600cc6158183151905fe3ef81831032027c0be814320d200cc615865b0fbe2fec83187b70fb21f5c3dc87cd0ede1c84314804100ce1964539886d02fe0a7415082ab0552076c215807b12e12fee3ef817d1032420404f857f00ee1964834814300662fec0c18c2b052a2a2a615c6590422083c11481e897f7185c305828d057641ca262c65920f510ae37d86f90f6a1f1c34586b901921314214842b003127063e68720903320646158bfb2342321c2bf87df0cb6182c32b861503823224641827b138246be24491ab891641b61ff850e93831f7c2bf91a1190e32248368c8b0382320c13d8c5502b2086440c8c2b0386320402f806704ca195c32c865323560ab44e0872b01021ed458b86cf095204840718110a357124432d8659213a26fc5c5808104be2c5438a84a90e622dbc3b4905e8e1b1ee43e6870d04bd46868d0857f0c2e182c8d582bd051946ae2bf86170c1646ac8d6c2bd051546ae2bf827b1911468e3ae919f8e5e1ad28bbc03d227f076c05586fd223b1dec359506d84ee0aec8364d118576321a5b8d11d0115206640c8bc100de32242bf87df1a222dc464082bd190e06f4641827b18aa04a464b837501212dc640c8b711781344640c8bc11a222dc46404d1180de1f7c32c81871a2226d283dc171046207a25b8cb711ff920662bf8c89052a04043ef86570cb241ec4e08819137e44fc3e691418f72418a89fc0670afe09943ef870d0e42097414e82a102fe060c0df82a90556076c64186fb04f61ed462a86cf22ed41ee0938c5504f60af4836cc830382321a5b8c1010cc225de02d815092930cfc64646938ef61a4a449c22b03652246325871b8cbe1ee43e687ca8deb1ea437a457f9126252438d88910afe30ac8409069028630a40198bf904ce30f461982bd036608c461c906d186915fe38d82a711221f7c5b8908120d2050c019801f011625dc2bf82bd17aa049c633457f8cae196483d8bbd18c607040e1808118ba316458b81b3046206dc2bf820d032941ee0938267176a2f445e481b304622f34836c20d03de467a5b8c71b054e252433086030cae196430a8c8920f62dc4836845ea0f71c6c0848976a0db12ac14b49e1819241ec04248939126196432d8ab70cae2b444a4871b1122) (q (ReplayFast.packedGroup 6 0x6948c48d1901ba035c06f91f50576451268cc0b1004a46246b482210cb2196c0d29015014641e40ab809700ce032435b86bb0f8a1ed435686eb222e489c8c591d721223fac1f8839b073e0e841608d190aba47928c5d079012e055c6b4822100ce032435d87b50e7e490c2ae918aa487335491ac2b919a1489e6b48cdd24be347288bc02520f2025c0ab80b1231235a4110806701921aec3da86eb0cb2196c0d29015215648d404b81570442019c0649227222d48d68eb8d82a44f489c8db5117a22e3352913c6bb0f6a1cfc2ae90a4a3af0884033865719ca35840b2855d056a09940d651b7857635628c4c299016142ae1f892428163196432d81a5202a182c32b8615016242ac3ef8cf9046e43d615a8283091d42ae01280b11ad20694051907902ae025c32d8659215643d40698213046608a41cf921919aa345416a855d01ba07049228d54a1eb42ac01280b11ad2069491490f523da086c1128ccd222f0adc66850f58cb6196405181e9006e0e741d0839f07e205ac0f281eb202a41e40ab809700ce032435b87c50d5a475a6b4cd511ad142ae05881a5004a41e40ab809700ce34346648cf9044a42ac91491171a8142ae0128d0d199208940588cf9242e0694051865b0cb2034c116839f05820b5491a92489a831b3c32b82b504ca43d462f918919ed02c60d280a3004a41e40ab809700ce196c32c8d4101a6084c1cd839f074200dc01182c105aa02c43ef822b242e33ec67a923500860cfc06e92270192029435b820d0f8a1ab439980af05e244f429e819481630694051865b0cb23504069839f006e084c855822903ce02c406e80df228b492c8488d24816307ac01286590cb6069480a80a3073e0b5483c8157012e019c06486b70f8a1a848db866d0bee101c848809700ce032435b87c50d5a1964051865b07360e840589145180649662ae86bea36f019c6788d8b1a6235f40e08043067e021a855c1a50146196c32c8d4101a60e7c1608213004a485c68692352156035c9134d41834a028c012907902ae025c033865b0cb248a46a080730fbe485c8dd80c924b23fac1f88cfb236e0e7a92cc7df1a060d0c83c809702ae019c8dd80c90d761ed439f86b70f8a1d5c852855500e6028c32d8659036a00dc1ce925587421052914c0a30cb2037406b80df244e07a401480d507e234948398c1a9a83009415191ed0cb2196c0d29015014641e40ab809700ce032435b87c50d5a350485581e503d207ac01b816b073e0e741f883a123af17dc83991d7244700f405751d79836300c60a8c01068615740df9112a157009483c809702ae0a8c8f6806701921aec3da873f0d6e1f1435686590cb606940519217199215748528d03244e0fc401e920f0159350605180970cb6196468681e503d207ac01b816b073a33141d090ab008202bc61241a58972009483c8157012e365c8eb81a51aba08dc116924124c1069625c9229004a41e404b815723ae084c03384b90452348406e80c90d721f1c34386b70f8a1a8406584c519c207046cb82331aba19b406980cf1a8204e435f8555226a0d3c6b7835900860cdc04382c1069600646c881a508e643b491146bf81921afc3bd87a50ba1490606e9240a4530a6468051d7804a12e46cb91d71a0208846a0907902ae025c0339255019203749145255804a12e46cb91d724b234028ebc0250972365c83c8157012e497492a91d6a4bb037406b8d2120e630626a0c0250972365c83c8157012e363406f8d4124ba340414c8d5d046e08b4930cce11a42497e0e09170a4bb08a42fb4d418972363406f80251b2e41e40ab809700ce35048eb8d010442032492cc6bb0f6a1bac92c82991aba496e15d8c0ca4b3088432b8ce10532357415a826524ad475e0338659014213140f48ce1005200dc0af816b044a32ec06481bf00821adc84487c50aaa475c89a4d418972363406f80251b2e41e40ab809700ce195c202831b24aa340411080c90d761ed4375829924320ad4132925719c209dc6a0525780ce420c0e09240a4ab034406680250972365c83c8157012e019c32b8659098a07a4670803302be05ac1128cbb019206fc35d87b50dd6069c1328125056a488c1338d5c9fe70f7c06f86570cb217b42aa84151fe64942929c1c123b1493e1ee80670592493a928c067249f0d0c19251d9a3b2420a88fc1eb223d48be0338659098a07a4676816b044648bc661524d80ce0fac88b8d18a497037406b8c0a9a33019c39f86eb064a0cfc66c8d1902ca07040d452498972055c04b8067244e33d48b98cc919f6035c01e83eb03820cfc916d22d0191491e3e287570829491619f9112a487196c32c923ea4830aec690523f814648fa919c659014207a401491fd814203528c5c3e1214b019c1a18328804b04dc09c90a5004a033c11d918b1acd00960129109a212359a012c6590532462c6848029004a07a2852c5ef23fa025c330865b0cb248cc05183fd07360e7c16082d507b202949208213047647d48529218a483196491980a30cb60ff491fc39f0056035291ec1ed104548ce8fe84b91aba0ae46a051fd8972196c32c8299246600a4012802b019e03440f491fca46f0aec696518b812e196414c8d090142131411a923903d233b46c9815f02d6088c66181bf0082462c8c88d9ca317019c32b865901be0f7484480c90aaa) (ReplayFast.packedGroup 6 0x4972939c5ef1ad1477603386570cb208ec15a85ed04ca15542b491ef19ba07048ee527180120c8a937c65b0cae3fb46b0526d85060ad28f2c65b0cae3fb48f2526b8cb61964934c0a3073d46de83a80d49803300490c8024980300941fa84030bee316401283ff236e009420183f50bee316401283f523ca009420183f5180217da933c34300ce496a600c02507f6316460082bb1ab930061ed809718b200942018d6918020884033813724cb032435d87b50e7e0d0c92dc2c906453006012840307ea30042fb5225843608946664c0198b230043ef9224980331641ed8097026e496c8308c0109fa48969128cf89803316401284031ad20f6c6038c011805496e62c8025080635a41fd83db1a023384600c2251801418601e82c9075202b435887b50e7e418262cc02518b2037406b80df24ba0a6492d526387ea0ffc6c1526180e608ac06a525d8cb6195c7f68d24a4b7196c32b8fed249b306c27e8d02a397195c32c83e3239641da924c65723e9316614c8c58a37f08e48df52458cb6195c7f68d82a487195c32c91caa46f019c2aa9089038247ba2adc155012e156a918c3ff0806362a8ebc3f50806367a830c06720c1316601291d718b148a632d865706f245cc1ef8fed1a05475e32d865721513166012865b0cae475c62c83e307d23fb46c64c59a3ae089c0aa8025012e019c06486bb0f6a1cfc3678c590fbe3404907922799fa11fc62f80e908da046c0958d06a41f1f7c03382c9241e486632d86570a1d483e1fa8d0320c30d0c1914c59a3ae089c0aa802520e63004830802502aa089c04b806701921aec3da86cf18b233a60338cdd08fe3174074846d023604ac6744c598142089c03380c90d761ed436786b70f8a1c0c1518659241e033c90c847f08da34a40e08c59222f47ac0f34c598d761ed437586b70f8a1a84033803702be05ac0d481a70aaa099c8328c590672445a694c067236634a4631812b023d486605086bb0f6a1bac35b87c50e06089c03386591a3a070490c81eb03ce00cc0af81a704ca099c0928c6ca433089c123520f814219640f281e903d600a48e486b70f8a1c0c1138d1d238707041235061844e025c0aa806701921aec3da86eb0e7e0c6c8308ce1226a34840e081a9002e0caa830c09700ce032432d86570592155c666906119b3028435c87c70d0e1adc3e286a1012e019c32c81e9004200cc0af816b193e01040e18019010e039c1a2833f186633a48388cd88aaf0b2403380c90d761ed439f85569803028404b80670192009432c82290fae13f40f281e903d600a40af8c01238647261ff80d4a3871adc3e286ad012e32dc60a80410155300604b806701921adc3e286ad180201048e1910580ce15740df908898031adc3e286ad012e47246005073844e025c0aa806701921aec3da873f1a0233248828cfd08fe41ca882c0672209475e0128d190cb6195c6cb91d707ba47d28ebcd0d0142131467882a323da055404b806701921aec3da873f23ae362c23f855b18f9475e32d86570592475c1a191f59fda367a8ebc0670645471635d87b50dd6343405084c519e20a8c8f680670cb2471411481bf02c207a40d3802900660994133812518f9472e11c9182a317099c84c5189a2e235fc1ee85ef1b0545c61f283df0bde3632884c21904463332839c55b18bd35e632b8659046a15a42f64d4d80ce196466e8cfd1a3a028411a81e90382057c0d44d198cb6195c8c64cc38bde48c22adc0e90163099c87640258162009414c9108834b36a42ad822107da025c03381651a9a15746bc9088804b00940588da90cb2196c0d290151b120fb405180971a12131467682250aba34640fc8d6702aa330a68cc0b11a12069406e9229045234b2661c0a3098a33b468c86590cb640546c48cc3222635e60e08d2c9a33196432d90151b120cfc1a18d791fd63672661c6590cb640546c480a3045248bc85583431b39069605881a501ba34b406f85f51b3913f61149072834b00940588da91b260fa40d28d6703f234242cd84fd0ab733b46a68c0c89fb00940588da9012e04d432b86591a9a34b40e08a3109fa45c20fcc0670cae196405084c50466424c67681e9056a07ac112815f02d6099466181bf034e1b9c3e28703048a48da0d2c0b1034a1f7c8e941a58162474c0588ced004a36a41f4809702aa019c11380c9096a12ec0d28d2d038207e22abc55d065507e605082270cb241fc0f581e702be05ac8448cc30ab6155c0fc8fde834b028435b87c50d5a02c404b8659045241cc0f291cb184502c601280b11a320a640d280d701be496c8fa41a5816200940d28d19053235a411080a320f2055c04b80670cb6196406486b70d761f143da86ad0eae1cfc8eb8c0d1a2a48648c58d61231247d28a2c1ef2289475e01290790162069468c829923ae35a28c5c0a300ce462a8ebc22b2156025c0ab822123ae47966b082b71a89475e32c865b202a46dc03391b981921adc3e287570d761ed439f80a32317196c32c8343082a0e8419182c1073946260f783f1228b483c91151178082021a68cc0b1034a346414c911701ba035c06f91f5045a451288bc025034a02c468c82991ad2028c32d865901a60e7c16a82c10426405483c8157012e019c06486bb0f6a1cfc88b822d244e49342ae9234a22f00946b48067243233548dc8d549a33)))) (q (q (ReplayFast.packedGroup 6 0x4682168c2bb05a132de2008d3c8cd30b2490341a5834a34221d2c403091d0b4669a82d102aa33dc1ff8d5885a334d428087df196e4854012809700ce196c32b865901921ae43e387491a8a33e46ac8d69202a0ffc6ae8d67059f166c8fd8b8d070e0b3c1688669074a0e9c7ef4d458a021f7c65b9215012e019c06486bd0f461de469a802524ee484414c8d0907fe33f269accb70a02009404b8067068635140aa815319ee35a463483fb1aba0b248fd874b0f6a1cfc69a4d458a021f7c65b9215004a025c03380c91a8a1ae43e3874921c6359c6b483fb1aba0b248fd50e38a021f7c65b9215012e019c0648d45053241de3ef8d0907f61aec3da873f0fbe483c6804d45868632dc280809700ce032435d87b50e7e41cc9028d359a8a34d2839c09700ce368e06482990d7a1e8c3bc8025242247126a2c22b00e609ec0dc8555065132de28087df0806100467b8cb71a0f44d46ac4cf782aa055c6b34cb7812e019c68380c9196e33dc10f8d3499ef14043ef8cb719ed341e65b83fd0686316469a4cb78802100c280822b00e6182c30a85dd037209ec2474c018d761ed439f924f24a230046ae4c158be63512280c2bb0a0107e60fc8d089667438c0644ab7843a420a3a2c65b0cb202848ed89048a0314043a285f51ac11d1628080250cb6185c30586570cb21d1459985f1182a491480a847f0526488465b914d04ce2ae42e48ab6996f196c9244c15826a0c6c1f690db1b3e42ac11491a096670f6c32d86590be241e46d483ed07d247e493d47458e8a140490c80250cb6184c3058659019a034c1fa83ff08060fec8eb926319ca36342bc855d170a166c839825503c91d16012865b0cae30542f8874519da33c4336890f16651d160aa809700ce30542f891ed01921af43d187791a0e1d1414c8075196e055401292109a0f009432d86130c16195c2bc927b24ee157447f8b89053219b465bd1fd1a1130560aa8501012e019c32c80cd01a617c48f680c90d6e1f143568c15196e0fcc14c8d03239a493260ac155012e019c06486bd0f461de401286130c160c6c2bc927902aa025c03380c90d761ed437580d3019a009432d86570cb21d142ae8b8905320a9c3368d09221606b23a2c155012e019c93b80c88a0330543a28cd50a02196c32b850f004a025c1ff840307f635646b48d5d0aba0b2492791fb19f71cf4661c7c70e911d163a28c1587be0f8c1ee85f120ed1d16280874524310e6e051839a8e8b0554280809700ce0ffc20183fb23da032435d87b50e7e1d1466e926719c11d1604b815500ce032435c87c70e921adc3e286ad07f60ffc06980cd004a19643a28343246235fc8cf83870706166c0048c148e8b025c0aa806701921ae43e387490d6e1f14350840307fe0fec01287451afe467c66183828e8b0a6404b815500ce032435d87b50e7e4714839855d0fae444c92781bf19751406012809700ce196c32c8745184614046b38d5902ae40546ae85f123da35a406486b90f8e1b743a491df23f5308e32d865907c20f7465945019b461d14012865b0cae17c48f6927b00ea14046768cf10cda2cce4888299199208a406a45018cb2196c80a809702aa019c064850118460a6435e87a30ef21ae43e3874902aa009404b8b332389308e19c8075012e055403380c90d761ed437580250cb6195c1608017066e15540d69089054e02044d44501a4ea0a6432c865b202a01d435e87a30ef21ae43e3874902aa009404b8657238a308c336850115f614448fe91731a0e0e0c1a883a319f549ee32d86571b12362c336890f053233f48fec22923f948be03380c90d6e1f143508087000e42226d1c745004a025c033865b0cae196406680d307b6368c6b38d5902ae40542008d5d23da35a406486b70d721f143e386ad0df21d248fd8009002e0b3c168922f19f2166c5c681db070e19a42df83a51fbd48be32c84fd03ca303c0f583a9015d47ee903838319f20ea427e8c0e9667101c330865b0cae308c3368501081a0e0c599917309fa0f52611cd931a120e0c27e83a91845368e3a28067004a47ec1ed809702aa47b40649277196e1af43d1877924f648bc1a6815507b6156c9088c7b08e6368a93dc15507b649e6676921119e148be93a86590cb6405435e87a30ef21ae43e38749245e49de14c91c4a45f05541ed80d3019a009404b9211245e364c9038d08a4eb1ae43e386dd02aa477e012809723bd32de012865b0cae362466e8d8b0cda0a6467e87d7196e06fc50d51fb82aa0f6c06980cd012e19641fe84011afe337411180c90d6e1ae43e287c70d5a1d248cf838300120a6460accfd09fa079460a81eb015d467e1d48c1509fa44d614c8cfc9987019c0048299010e33f40df87d7196d1d1604b806707be0d0c3a285f123da44d46b38157198544d63a285f123da0d0c1ef809700ce0554661c0c90d761ed439f831b06460ca416082c924d644d46cb474586860f7c04b80670e8a359c66a81570be235a48f6855d23f51d161ef809700ce05543a291ed01921aec3da873f0d721f1c36e815506860f7c012809700ce477c191474587fa055406980cd06860f7c04b80670cb23164064821f0446330c66482c909fa07941918c0303d61d141d4919f2445316603386bb0f6a1cfc1918c0182aa025c1648299198500960128c591802037406f926f0576) (q (ReplayFast.packedGroup 6 0x1adc3e287030e8a0b3a683c15524de33da342c6850bde316612682991ac11a162f782cf049a19646728d031ac2088c050823503ca05540f58c58859f09340d280250cb619646928685059e34c45388d1d193e0fcc6008cf50b36285c1ac8af701022692653d05b04b93006119923294e330346668d310cb6184c3058659063615742bc8b85142a06fc60081cd0b36075c6908a7121220832600ccf50466329a342c1a5012e019c68a8155059e34c411380c90d761af43da87a30d9e1de46008d1d0d0a1f7c65bc29919e91a1668a8d3102aa00946668685242234b2600c1a5059e09340128cb70fbe300467a4cb79a4a34f41fa9218859f069412685ef1a490936167824c993f196c32c90f8849b101c0d2824d0bed31a60e0923498b3025c03381c120fd1a1623f846d1a51093612686570d0a08ec15a8c59248609dc65b4c59834a2fec62c91dd231e085c6bc8cdc98b3195c11d82b504ca025c0338403080233746c481c1042e055c8b680c922d233f25fdcd1d080235e48df91dd193e33d2342c24d0d0a1f7c92184011a0d1a16126868502aa054c67b8d5908fe31a2342c24d17f61a140d28025012e019c32d86570cb231646ac8cd5202a35e40e082171aba33e406481650d7248dc3e385ed0e92032c83f81eb03de07b46078caf00b602ec1d081d7070d316614c81a5012e019c1268bfb0432032435d87b50dd61a1462c86570cb208d46bc85ed0aaa3532342c09700ce100c2008cf719ba3564111868497f7069468e84011af22fea126c407034a09342fb4d3d8636182c30985790cb6195c68a8ccd1a6234b4280c66d0aba2e22126c24d0686009432d86570cb2170428082a3047617b42c1858115f63f4c57c4501849a490c32d86570a02143c67b45018686069404b80670a02470406486b70d761f143da86a10e7e300414c8cd5038249c40434c01834a21b2280c1a50a023004884821719a93006280824d012e019c32b86590192316491c8235238e300262cc09700ce032435b87c50e0633243a2c1c1049514060d28d1519ea48e4280424d880e06942fb824d01a6195c201874519ee49b486e474588060934069831b0c16195c30a90f507fa069404b80670e8a470406486bb0f6a1cfc1a1806718b2496c6ae474587fa09343ef83430e89093620381a5049a17da69ad1ed244a3542126c0d3034a019c32b8403049a030c0ab8cf719da34b415a81c104ca308c8ec8d089847034c066865903d207940af81eb217509360d2824d039a308c8c78c9f843a3332611c24d0cae034c61182b504ca0ff404b806701921aec3da86eb193e495c6704c9f812e019c932424d81a6308c1fe80cd0686069404b80670cb234d40f481e502d607ac69e8d45042e327c02081c3010e1a943da87070499351606981a500ce33346908ca7059201040df80870e771a843e2873b064534f632c80d3019a34d40f281eb07fa019c06486bb0f6a1cfc3758d3d230241fc2aa81c1249e338269ec65701a60ad413280cd199a329c0df90fe9a6b019c67a8cc9042e1a160e0868498470ff406980cd0686069404b80670cb234d461181e902d6140466a8d15195e085c0e08041245914061a181a5012e019c88485009a6b0ff40668343034a025c03391c101921adc3e28757082a31641d08cd51aba34541d483a3038241fc607911f1aa9308e1fe8745834a025c0338cf519f20864280cc5901910696012865b0cae196411f850100e608ac0d283db059e1d1490f922b053235a406a89110b9224123a2c2cf07b608ac18d83eb0e8a42ac2f990da8e8b196c32b850f1b390b3e1ed865b0cae0f7c2878c22834b0b3c0d281550576479467b41a585760694167850104561f7c039823f004a025c0338d3d2456487406486bb0f6a1b3c3a28d35053235123a2cd611ad242ac3a280d49a8b196c32b8d0d19f219b448880d49a7b0e9414c8c159ac20fcc6ac42d185a2367c1f98d8a874b340c1f98cfc85a30fdc2008d82834b0b3c280822b0fbe195c16882b5056e0a0c1d28c15240a48640d243a585a2140432b822b056a0a0c16787df004a025c03383a51aa248140d283f507f6340c6c68221019219a466186b8874b0c6c305861507490b46167850104561f7c012809700ce0b442f8921501921ae43e387491a7a351404b80670a021f7c2f892151b450b4616785010fbe025c03382d120c2485406490731ac20fd46b350738d721f1c3a482cf0a021f7c012809720ee474c1fa83fb23ae19a46c6506188060fdc6ce42d1859e140411587df004a025c03382d1242a032435c87c70e9241cc69eccf91ac235a485586691ab90b461fb8d610532340a167c501045601cc04b82d1059e05540a982bb19ee31a406a847f013a028c6ac8c0f20c23572167c2bb05a214041158073004a025c033865b0cb234f490e80c90d761ed436782cf248634d46b48d671ab240548e487458e8a357269ac7df23a60a640339226859f025c03382d10a0208ac69e921d01921ae43e387490fbe009432d86570cb217c469a8cf91ad2356480a82cf1ab934f6168865b0cae34f46a2850f1acd351628087df0cb6195c28791d29a7b0b44280822b0fbe01cc012809700ce196c32c85f1242a032435c87c70e9234d467c8d690cd2357405192129a6b0b44280822b0fbe01cc01281350cb6195c06a89110cda) (ReplayFast.packedGroup 6 0x19c32d86591a52420409f803301c603bc0f48d3506f240548b98cdd18da311404c8267024e432269ac3db004a05fc0338d350132032435d87b50d9e34f42cd8ce118e2341c6234d3d80ce31f46298d0719e134d61ed80d3019a019c03b82cf1992317c04d8267019243a48b24d2981be0f6c06980cd004a05fc033865b0cb2323c64d90152336324c3eb84fd03ca026c6408bfd03d6032402083a9224202ba625c0d301a203342f8802502fe196c32c8c4b210204fc01980ef03d246ec2e581b50aaa34a41fd8d1d0686037c1ed80d3019a019c03f82cf18e2311c04c803f024e2782694c5f119d2312a2e5c0d30cb2033432d813f006607a407780e3210200940bf86170c160a4c67483fb0b9634760ac8c7d18e230562cd8c5e8b9746ec06f83db004a05fc03385cb19b2026406486bb0f6a1b3c60a80670aba31f46298d0784ce458a2e5c31b0c16184c2bc80df07b6034c06680670cae01fc6cb8ce1059e31c462381650132172a674d081240533960a18c248b97099c09385cb15993366686855d199131a632b8d0d1992317c33682671599312e06f83db004a05fc0338c9b044e312c3ef90d923360fec0d291b89897009464d82270686037c1ed817f19061574625919b07f6306a625c02500ce1f5c27e8c8117fa06fc88c4c1b804a326c641855d0636182c3098579044e037c1ed80670cae069464c866d1282032435d87b50e7e4292600cc9514e34204247486d813e04fc3a2c02701a91cee01280d701be306c0a18c948d1348346254381804a32148408c5f0cb6027c09f80ef186a049c01f817f00ce0ff420082cf098a0e041a1873b010917ce85386a083f3009432d8659191633e404f81f8898b009432d8659191e07e467e42cf804a196c32c8c931a0207e6880813e834b05640ae8c7b21023262046c0c9248e1ada03fc06701361a5c92740258cb61964012808d01ba037c0d281f92496349404e9091248209346a88a711a3a0fcc6008cf50b3601fc50b424d84760fdc15c91b683f30aec0d2c08d01ba0694126886c80ff01fc1ac8af6834b009404680dd01ae037c0fc81a50cb6195c126924b24ba34546988cf5013a34b4262866d1a7a347450d808d004a196c32b807f06b22bea126c08d01ba035c06f85f5034907e604680dd03f20fdc2f9886d059d07e604680df01ae03740d2cd251ac20a64926408d804a069404683db018e1a241268d51181a1d141f6914d1802486c0e081f8849b17bc1264c599a420f9c696424d834a0934046868918b219641ed80c5004a025c32d8d25248633940e090c103ae285a62cc5c105460f6c16792730db91a263448299011a316483c824d0cb619648ce8d691ace40541f6924498b317bc62c8689811a196c32b868920f231a40cd83ed07d23fb4659c65b0cb232ca0cdc65b0cae066a634c08d20f2093432d86591b3e36741f683e9248a40546c64745a1f634c2344c08d0d0a1a248b983e71a323422344c3eb22e248a4684468587b648e46bc9188859f33d411a9232811b069401282cf0d0a1d146a88c0d1a6a023463481f980ce01dc32d86130c16195c32c8a1b142e170c0eb859b218a2852046c1a50d0a1d146068d351aa20b3c0128097026a019c32d86130c16195c32c81f9180233240e08a1b142e170c50a8579063645cc04690d70d1203220fcc24d059e1a1436e81a50e8a303469a8d51012e019c1fa8cd90192055c0fc4cd98cae1a1406982b504ca093416786dd07e60fd40d28745181a34d435d87b51a82308c66c8cdc9847019c0e08c228dbb340c11986dc8e8b1a14167824d0cae08ec15a8745042a33a42f78265012e33941418c7501d2054c8764ce9859e1d1410a86570d0a1d2611d82b504ca019c92947458d0a08ec167824d0bde1b7632b82b504ca019c32c8d030142131484981e919ca07ac0af81c1042e42ea342c2cf049a0694012809700ce196c32c8d070d0a1f7c8f980c90d721f1c36e87490e8a33a469482991ad2356480a91e11ab934a66748745049a341c04b8067059e069434287df23e6032435c87c70e921adc3e286ad004a196c32c8d291ac235a43348d5d014642441f89145181d34a614c8ce98d0a1f7c1268d0319f21d146868d07012e019c16781a523e6032435e87a30ef2009432d86571fda48448e94745849a1a1432b8659047233a414c87451ac133a611c87df0cae1964681874587ee460a342c24d1a0e0b3c012809700ce196c32c868523da032435c86bb0f8e1ed43a486eb1a8a1d1414c8d611ab233546b490150382357488392070aaa0b141a78d54982b453c67847459a8a0934683809700ce1a148f680c90d721f1c3a486b70f8a1a8416780250cb619643a28d611ab2305466a8cf9202a07046ae8ce9069e355402182c5010e0e0c19c83a1084533a605086590aaa36223a2cd45049a341c04b80670d0a47b406486bd0f461de435d87b50d9e00943a28cf119d234a26a2c24d1a0e025c033868523da032435d87b50dd60b3c6a2829919aa35a40e0855d220d351634291ed049a341c167809700ce19646a28cd519f235a40e080a10aba36268448d4d82be079c0f5907e9a8b00940d2824d0d0a17dc683809700ce47b406486bd0f461de4167874519e2332466c92191a5348446764cd981a60fc466c82c919c11d1612686851a0e025c03391ed0192))) (q (ReplayFast.packedGroup 6 0x323c641809b07d229040ac81a508fe3152520c1c101ba028401280670cb2032435b86bb0d7a1f143da87a30d421c0c3758779148231541338d4d034d29060e080dd0142009432c847f193219b45208033222d290603a80a1004a019c52091d10106320401d804302d600e41698c8c9483009423f8c9900ea019c092826508e6069c2818c97000e12840434405800a0b44012817f080a1f7c1d2908118d234748dd83a50cb6027c09f80ef01c6420418d90db004a05fc0338a410136032435d87b50d9e29c4614859b189748346294c2980ce30569068c3494e3305463e4a4180ce34046388c470132049c85045cb9a4233d42cd8d30880b0014168802523da101452081a519ca172c6254a4185a200148f684050cb6027c09f80ef01c600cc8408c690cae1b44287800505a247b467484048da3196406981e91a69101618d90db004a196c32b8c9b1926320c2028557a1c20692202c09b004a321c06e8556800b1b4492186d119ca1b4432d86570a1e0b4436884051482027c840865b027e009c01a800519ba15a4628400585a21b442028a41013e4204634865b027e009c0778c29046a038c01a910918b207045388c4518a200146388d3d188d31166368d3d18893146305861523c500160b2809900ce155491b910707ce1bbc63d8c510ef6099c093800498b30b4469091b318c6316404d90ec9853442432b86590bda15a48f78cdd19ca31b46a08c4494e330d469e8c5e948344240128c871926323c64180dd0382290423f846d18aa325c0ac826702564262520c025191e35e4642817f0136321c0e080dd00ce069464c90cd14e1101636892430da229048408ce505a231a432d809f027e03bc8848405046a30a46908d4599c231c46238d41838234f6133812721313396012865b0cae143c0d24c698286492a614c2c907ca026c884865b013e04fc07780e32102019c06486b70d721aec3e287c70f6a1a8434386cf0dd61cec6148c5d241a30ca614c65b013e04fc07780e32102019c0b28019007e30e461481c104ce420a39dc65b013e04fc077908119ea30d462f873b1991290636880251926490c1688025190e196c32b850f004a320c0e08a41046a32141f2809b043203740bf8067034a29c606486b70f8a1c0c0eb824694830b24012817f0cb6195c32c85ed0b0617bc64a83431fe60dfc4f349e1a38247cc67a473b824e44e2368c2d108061b44840860b0c2a100424746d1804a100c0d283f70e7610041ed8067190e324c64a8c8f0432026c93244c58592428a168c02502fe019c32d86590be20b4464591a71ad2027c09f915f006a03bc61f8127098a0264110859b1aba40541cf8d5907b60fc41fd873b1ac2359c1a1815b13c1131616881f9045233e2168c5f105a213143ef822b080a0e940519260898b0b44012865b0cb2131436880a3202a0e7c6478035027d1b4626285f123da0b44012817f00ce196c30b860b14e2027c840813f080a0a4c013803501c603bc1148a41196633942cd8ce11afe31c4623816508da099c01f81271b22047436586d10f8a1e8c36186ed021606b4221855518d235ba672d0811a02317c0ac8c009967019c63e8c531a1a33c46c5815904ce00fc093816508da34f46d386cb0da21f143d186c30dda042c0d684430aaa35f4634c353066d29061149081004a05fc32b81a510da30048b98cb319c231c4336826703ae09445204c018cb6027c09f80ef01c64204012817f00ce026c1f4859b199230d462f812704ce046436887a30d7a032406b8143180d21b601281a50cb6027c09f80ef01c642040338d0d1b5234f404c90790da21e8c35e886d019129c60128c8f074a01d48fe44c585a2196c32b850f0c1617c4309831b0af247b4168802500ce196c32b8659034a13141bc80a3073e00d416082d520d2323464d8c99225e0cfc1f6866d064a250439f87b50d76032406b873b21222ff2262c60b0be20c6c168861514e21312436c0d719c913163058613063615e401286571936320c64c83a50cda15740508229127e0352202c65b10d90e96012920a85a317c4012817f0cb6196406984c51896069460087df2376101416883a50b3635046bf83f31b19101606980d10be21f7c63490810cb6033409f803301c6312c1ed831b1126099420290ab0e7631d46818d29813243b2202c5f5080931a6012817f192a326c855919a980300942628c4b034a034c06685f102fe196c32c91ed18020b446349081027e00cc07180ef03d20e942cd8d291a8340548558d829a5334d439d83f31afd31a664a83f3191d312e06980cd004a05fc32d865907ea475c1fd8c951b1a04fc2cd803303d2340a600c60b0636131406980250c2a312c8558c00989700940d285f123da034c066817f0cb6185c30586591896420409f82930066038c07781e91a6a035c6348ce50b36050c60c4c698c16184c18d85791a1233646344c4b87b6034c066802502fe196464d8c831926466c04d87d709fa07a46408bfd02be035c88244c587b6034c06880cd0be20094033865b0cb2037c62584c5034a35043ef91bb1a52420409f803301c603bc0da8d4506f240548b98c6d188a026409380c911261aec13290f69a8b101c2b884049a83009462584c5034a17c48f68d40898b034c06880cd004a05fc91891c907f613142cd8d7e9a83037c1ed80d3019a) (q (ReplayFast.packedGroup 6 0x1c45b840259a0234341f48cc900d61aec35e87b50f461cfc3bc802500ee3422012cd011a1a0fa40128c8481833434309860b19fa15e466c91e680ef11fc67e82c919b20caa012d1e919f1001600282bb00ee00940cd800480ef001401287df018217140a190b300ee208c4a1913c80ef009400285c5181a030404f823700e6195c15a80d508060a0c03b8c6302b634b2060c005004a195c11b82b505061f7c03b90df0d960e92012c0050cb6196406080a3004a420409f8035073e034c89b40258182028c08d8077017a030c00280250cb6195c32c8c83190e05fc6428233056a07a4132803718460e7a0bfc11b004a321c64181c10cb2196c0609015191e0de403b80c5017a030c002817f00ce184c30581d11aa215e489781d713a6441c859869521220d0c64a41d180ee02f406180050cae1d22060c0050cb61964060809f027e00cc87e865b0182027c09f801f0066046c002802502fe155c2e581432166208c0c8913c818f1e8c36440c1823601dc05e80c3000a009403386570cb2320c64381c101820284849823303d207ac15a815f218503060128077017a030c0028657074a1d246424077800a01dc06080c70b8a066e4368c0c8183030400240c780ee028c32d8659018e04fc01a839f01a60b42063c0770236196432d9015000a009403386130c16320c6478c870382085c0cd8d510af20fb42ae91f1108e45b203bc00500ee03060fc82bb18d101de00280770cae08dc15a82830fbe01cc32d82cf018e076404f91850b8a30340a190b301aa093420280c1042a208c61a86dd07020904093895881830304002802502fe30e467a8c0b17f6349401f812703a20d0c215440598c6085462f41d9804a05fc0ec8c84859f001403b823700e6019c32d8405013e04fc8c280e301aa0f6c2bf80c90132026c167457f800a195c11b82b504ee099403386bb0f6a1b3c344857f02311a260028657046e0ad413b802518cd171615d8004880b001403b8657046e0ad413b8025191101de00286170c1601dc0fc908118d246c415b828e83f3037400280251a2101de0028077042607e4840913683f300140128c83042e344203bc0050cb619640fc809f027e00cc87e840502360014012817f00ce01dc3448d510b960fb41f4914d0b8a45cc0e081d722451a260fc8557800a420411d9136880b07e400282d10466101404c809b1a011016012817f023600140fc82d1046608ec2e58d5100ce032435b87c50d421cec2cd925f19c10b468409137000907e608d8005054600946438c93190607e41f483dd24e632520fcc1c1004a324c04d800500ce195c064916d0d760e9464287b504761bac89882b48237001401286170c16195c11682b5056e46941474005804a019c32d865905a2001464591a7013e420409f8c69006600d407180ef0236357480a839f073a356406983db07fa0fc41fd83a103f207a490a8d670132056c34480c88237009400291a71916196c04f813f01de30fc09380e3004e00cc1688c6902fe026c08d8cd50fbe33e44f0859b1ad208e42ab840502b6359c365c4032485101603384050191155e1ed83e5237e3562202c0670d761ed436791ff0231046e04d8025000a469c645865b013e04fc0778c3f024e0b44634915f1a2a44e435187c70d5e046c0ad8d6724de050c60783a90159046e16880051a2a00948d38c8b0cb6027c09f80ef187e049c63491390d421f1436580e300ce046a002c2d1004a196c32b8005080a1f7c4f0886d0aae42a40d245578cb2196c80a80a3004a182c30a85570da2323a2abc6590cb64054051860b0c2a29042ab89488d13019c35b86bb0f8a1ed43ab86cf14e21a2463a4a71868610524a4c02500ce2522520c02500ce42044a4cc8721b2326c06e83ed01921aec3da873f22fa2524935486d87fa490a202c005004a10140d283fb19c9101616891090cb2196c002901501460de40128405193e323c66e80dd210204fc0e080ef1889101616880050cb2196c80a80a30c16185420286d1a102155e09f8035073e0fec2474405a212066c1bc802500ce326c6438c83225e0fb406e81c1080a49ac16a8c8d067e48bc34a800f0351101601283f107f6306c64a419b8cb2196c80a802500ce0ff491c926b006a0b548348c8d190e323c64190d900860cfc06e81c1010e1a843e286b701920f7c2f78c94800b00940bf800503361f7c1d290811a3a00140cd87df074a196c04f813f01de038c1688c69210246ec20280670cae155c6388c471a02049c04c86d101920f6c8e5907922d51b46033909e8aaf00140cd87df074a196c04f813f01de038c1688c69210246ec03386570136155c06483e707d20f748fa8da88aaf00940bf87df14e2019c35d87b50d9e155c2cd8c148aaf1aec3da86cf00ce312a0cdc00505a2009432d86570aae0b44002840523da290432d809f027e03bc63490810336351464f419b800a47b416884051482027c8408c690cb604fc01980e301de1b444368c0107ce0fa41ee819b1b3d30068cc81eb0136196c04f813f01de038c634908100ce032435b86bb0f8a1ed435686a10d9e300461491bd18ba30cc05581271806020c10291869853026c03380c90d6e1f1438181eb238530060338c631872341c666486d8cb6027c09f80ef01c600d40139081180232cc4364a41804a326c1d28c871926) (ReplayFast.packedGroup 6 0x44e2377c29919221bae0a686648dbb01c409246d189f6046e038811a8b8b07bc0f68e5889f713ec2e28f5b1f163c447b886cf859e39c436791971e611b3e10b809702ca07bc0ed86f90f8e1c1406c8689837a091a2e2c5c50b971a2478345c584320b3c2e585c51e0a3b5c0aa80e904ce1af635e86cba32e3c7235ec06b02c206f48ea45c58b8a0a6476445c584ce059404c806b04320a6472a81ef03b61bec3da86eb210606f47fe80551df913ee27d85c51eb63e2c7888e151dd21af409386ca8d7b1af4365c1491d651af6074815301ba01ac85e91388b8b172c27d85c504461af46ef8f071d9203740e081592132049c0a48e7e8d7b0a640aa82231ece3b5c6fb81c101ba1aee84c81270d0b052474f44fb8d9e1a1427d45cb9e820a6478145c584ce172c76444fb8d9e1aec36785c50cd61a2414c822302aa3b5c6fb81c101ba42640938e9f01d2088c0358155012e13ec35e8f7a89f703a4111806b02aa1b2c11184fb0ab51b3e7ad8f8b1e223dc470a8e71042e025c0b281c101ba07bc364d0f103b5171634285c50d773c0c6ef8f071caa3c140358223038202540f791288b8b1a1433585c50d130a647b345c5844601ac0aa80970d12070406e82990b8a03a484c81271d3e1aec35ec6bd0d92199c365c2ad21d61caa364c14b0d251af603583db07fe100c5998f750aba3df235dce9f13ba052c26a46938a1e10d426b4689853237da342c6851e06099c76446858b9619ae14c8f408b97099c2e2c2991dad16663bd872c8aff3e1c0e08e06873f3d3c1338ee0849b1cbc3a8419b8576009209fc7c50db5030e04a80d903ee011c055408b80321a4c37740258186009404f80050cb604fc013801f01162f945ec809b0282050c84080050cb6195c5e88bbd22c22ed45dc821900d20564022819b01561abc3e386b9073e03245f483e71fda2fc20cdc00503d607bc8cc8bcc8187009432d809f027e007c01382bd011601de0028bd4804b00943ef824d1926066c03b8c8f00da0f942bf8c87191632240028bc10fbe321410f90d900e6465c0458c81003e00ec028805703da14045fe8c8d18aa03641d58159018515fe12680250fbe17c40cd424d849a00940028bd900e62dc2280c07304f60492126c299049912d60b48239074b01cc2b581b4849b00943ef8073000a2dc45e640c18662122a03bc401237d009601280771a32066c00280c1178101de0128c93013601dc6458c832212322c0d28c8700d632648668005178201bc8cb8c81037a0e948458bfc83f302847ee402580ee196c32b80251aba093487081f8849b196c32b918d03f333546b384b91a2a00145ec9197195e06f40608d15195e196c67c820903da27320ecc2350bd9023e0378055011d009628080770cb6195c870802483a312ec25a8fde818301bc0508659232e074404540258a0201dc8848155012e00140128be519c234846c9806f232e01ac83c8cbb037a0e948458c18804b01dc28080050cb6195c01281d901822f24676806f097219b4486908b03f103060ec80c100d607e416780051fde2fc4336865b0cae286c61e915c83f30fa406080a12212055404b86590afe033c1269197042207e40f343a583ee036483f424d800a3fbc5f8916101921af43d1877924210766060910902aa025c0028bf51b5201bc8cb907903b2422c61241d9998a03640fb859881830284002865917a2465c06081d18042014461581e6818300147fe8bd0804b0e9428091a107d2185c305802501820a4c16781d081830fa4012809d0a0201dc11e807101aa0a640028bcd01820fcc126402580d601dc65b85012212055404b81d90532301c06c8025019116666788cc500d606f483f457f8142196485781e48aaf0fd42fb450180ee196428080a1046a07a401480212212055404b868501aa0fdc200910d0aae022c11a8659014207a40b581e503d600145e490d522ba41fa2abc00501162f420ecc0770532083430b860b0526001432d8bcd19ea33246848c5f0972099c0ec8a388a030a64002917b179913f623f8292880b1af406443a5853233221cfc3dd2295093612682cf80a23ff2126c66107aa0a64106865b19ea301c6848d0309720ea452b81d9a32e44f20e8c0050cb6195c5e48bbd17ea3fbc5f8826703a103060608d0880ef07640028077178107660ec800517b201de03b8659014208a412081e883b3025c2f880770cb2028411481e9005207940f584fd0fae0554126923b059e07621c0c361011d076600281d917c90b3e03b80a10cb208a40f48029049a008406a832f011d07660028bf507d22f2403581d8849b025c0aa85f121b6443403b8659014208a40f4802903ca07ac27e87d7059e0b44120824c85a30fd406a42cf8be201dc32c80a1045207a4120860b0c2615e4002865b0cae2f245fa8be11fde14045f8424d800a07645f24241805207e6010808a83b300145e48be9178a2ed411180470752036c061ccab015d01de002807722f62f6203bc5f100ee0a640cd40778be2066c30b860b00ee0a4c67c8d011992317c686826701860c6c0ec865b0cae41b20ecc65b0cae342490b81d18cda2ae2061cd0d0cb6184c30586570cb233f42bc8cd9156a2b3456484bb096a19ac2cc85931fbd01de06185f1033601dc0bf419ba41220620bfc00505322f6208dd17f0249030e0028bcd00ef))))) (q (q (q (ReplayFast.packedGroup 6 0x59435d8e5503de076c37d9167034e06f40e08efd232e377a35dc165042e1aec37d9167034e070414c86cf1c291aee0ed829903de39c20f8c1f1063b3d9c7c582991e0d07c6167866b004a03240f88f05063a37da342c1eb0f4d0c7610b81c101ba1aec0388f7102aa025c035826502923a7c073803f063a058478e805b0d0a04b43968f78848b037419080870d521c24395824486430c844e94685807e039c06e8f7102aa025c10b809d00d61be435086a3027e1e1484b813b07b6042c06a842709be08f4342870b04b91a163b684bd07c217bc7bb431d82923a7c01f80dd0382085c03581a70dd2423435491a90d0a04b404386871ef20c744e9c4731ee91a1637c86848d773dc40aa82650d763b5a0f8c66b059e00940f880c88c23191414541f182ca026410b806b04ca184470a8f11038203744a186e9211a459c35481491d66039c01f86f90d0e021c093812d1dd23ee40f8911502ae11bc7dd41f1863a07c2308c2650c22085c4a190b90e060a646ef80dd049518460e082991bbd0a46877812085130a243088290934b443c192466b9e0619ac7ad4949807a02aa3ecc0e902411a4604d86908d93085436447d5812a43ca3e9c06b211110a621490208acb01d42b2407f87ca01fa34ac06d0d29121e24384888fa3026c9034669813619a23e7c3ef2421156e111855a8f9b0f9c881442b812a10aa3e3c07520c91f1603790d2870301d41c047bd80ea48ea3dac3df24a11ece04a92228f5f087489547a9800a3fba3d3c05f0321021e03380868107019c041408580ce0212044c0670111069e03581a6815f025405740b3812a02ca0edc09903b504ee04b813a864f01b4193432580da0c92055c09501550e1604d8384864701b4191432b80da0caa194c06d065106b603581ac835301ac0d441ab80d606aa090c06902410476034811c823f01a408f411980d204621c1c09b07050e1e04d8386815b0254056438981360e223d2c071159d1e8e3de87ae8daf1ef436b478b8f7a1e2a3cec7cd0f651a2e3da868a8d8f1ed436347858f8a47da341c7c50d051d1e3e2879c8e631f143a347298e621ca238ac7310e291c0639887008f071e143c147758f0a1dd23b3c7850ecd1e6e3d4879a8f271ea43c947558f521d523c6c7a90f191a3e3ec868e82cf1f640b347958fb21e52397c72f0f4d1df6397877c8ebb1cbc3ae47398e5e1ce23bdc77b0f491de63d187788ed71e8c3b546878f8e1a1a39ac7c70e69197e3ea865e8f971f4c32f47b38f96197a3d8c7d10cbd1eae3e7865e8bff1ecc2ff46e58f6217fa347c7ab0bfd059e372816680331a3c00c468b8d160062343c68700311a0e3418018928701ac55b489380e6224a486c63720b121b632b905c90330284811439781460e5a05dc09d017506ce03981b28733028c1cc439d81460e722d6c6590b5906ee03981ba836f01cc0db41b580e606d20dcc073037107a605081e883c302840f041e38142078a0f2c0a103c9079e05081e68cff195c33f467d8cae19f2340c6570d01117e312845e89a7196c26945b18cb216c226ac65b09a9135e32d84d689a3196c268433780ea0cda048c06f0121154e311855288cb189423244618c4a118222ec62508b9118e31284628b5f19642d745b38cb216ca2d5c6590b551956310865489b3196c26c419b86f2066a0d2c15503491f5e00291528eaf015c7fd475180e63f223a4c00517e91cfe0028bf08e0f00145f646f7800a2fa2377c00517c91b9e0028be08db700145ee46d1800a2f42362c00517991ae60028bc88d6f00145e246af800a2ef22e5c005177114960028bb489f700145e0431f800a2f62092c23b2321032627d80c9024a3d6a0f8c4731f6904967b881651e22025c7c5821710923acc0928e7101b207bc022913e824b21247598f110a9a38547c580dd1ee2059404b821700d6356c03881250066007c07c80f7029a135c0f880c502ae3eec23784811f72187c09691390d421f1437b912d03b626940f581ed0a56066479841f1807e070406e80e702ca025c10b806b03e204b47dc847308de3ed418f8fba83e300fc0e080dd01ce059404b821700d644e435086a30f8a1f1c34186db0dce1bdc36280190276441c84181db02161494214863303e2137c7ef454d80e2422a064c4fb0da21bbc2e587071e0a39847a08df7038203740358155012e33fc4248e9f043201c40928033003e03e407b86b902c23c74357812d1ef211cc23a846f1eea187c7bd83eb0192153435b81950f8a07ac38182448d5f3d046fb80dd012e00fc89c86a30f8e1abc055872b83d6064235cc1c101ba01ac0aa8097007e039c10c872b025a3de4239846f1eea3dec18fc3eb0192422435b86b90f8a1f1c3508687010e0c7c00c472b838203740358155012e00fc073821922721a8435187c50f8e1a0c36d86e70d5e1b1400c813b015a02ac085842909be16fc39547079092086404c82991cfe3c0c6ef8e55007e059406e81ef227d1bbe2e586d109f61bbc78287071bed1cee29b80388e0f3d04038812501da3a7c01f801f038201ac0aa809704321cb47bc812d0e0d1cb606e809d08e611bc7ba8f7b07d6032483f86b703d61f1405d86a1010e0d0c19f8f7707923dca383c1c101ba086489c86a58d4a1ed4383824a8dff1ea437f472b80d600640d381a90a4a09a47ef46f981ba) (ReplayFast.packedGroup 6 0x150a40ac51d21290a7e40a829f19c2163449d48698b76336240ac8691202338449d8919118a124426e8c8702122052471c4df0212321a462c4ab11c522c6217845c90d313b432d8ce11276211e31086648ec70b6419b429f995e0a7a1dac78b0f310c6605c8210861f0c3c0118318853f1d8c458829f11c6246424983b519c224ec3108095108e1ddc495484791620a7c471891909260ed4423476391620a7c47183b51232124c3b1886905ce2314670893b0c42025405c892a90d322c414f88e31232124c1da8ce1127618846ba86648ec722c414f88e312321d8c434492b983e1992423cce11276188404d8d910cc91dde02e83c305aa0c423b1cce112761d8c4958099012a138c3d886ff108d1d8e670893b0b7a24aa394c7670f950ede3bb872918c50ed648c84db126e136c04d80950ee61d541db890109d6231420682e707690ede3b887630926136c670893b084e1114175892a853f338449d829f1282025c04d809519ca240465d84db09de231448c840d19121dcc3aa83b70b7624ae2c3892a99db13dc674c4dd0a293396274842f08bd338665b87b9053e418c4a04c458b6a311266ec7610f1215042fe844499b30bb41dc4cd58c8a123a666c645051933262168460998b1ec43cd85a0997710b422f4cb79382318a659c3090aa532be0808c9f98c63266391902b04bd325e3b887bb0c95325627a84d2992314ac2d54c8d89d60e442684c8b89e21172644c4f70981321e04b809b186a109c640c77118fb1d8c2234c7b8f72192263ac77f0f021d84638c7bb088e17ec3244c6d821e118a634c52f0a5a00e2633c43509a5318e04b80990541317e12880d4986b137c61a4c5d8bc6035214fc29f1231314e3dd8fca8e4f1e6c3d8429f98a6197462e829f0e4e1dd449bc097013613c42768c5e853f3174629863d012e026427988c50b6e24dc2ea867f05460a7a62fc901186a238a62ecc530cba18f432b80970136025404c8c59125616ec2da85bd118a24dc43485d5017219f433f8665182e13d41518391053e240439387750981316632b8c558c461992629c65718a6136c271905311c5314e04b80990f9245241504c518a121a02625c5d50cfd311e0b581e2988b026c04c8c38908f07fc0c28846987f1c6c3244c398a3e168261ac427098530ce11982b4985701ac3a19111211a445400781a89853026c1f48784984b027406a469189721a42372c5610f261b92611c05f032d306e899873c98330c942f980868f9b01a43e6900d0241305686586ac981f188c0cb4c0d8a6216aa605c0d9075601240574c07867e0d147c64c0381ea1b72283c507086a13421b6c05706d904660ac8267023130061b880908e7714e439d4bfd845e035216dc2dd05b6187a5fdd07b06450e7e1cf8f9697eb0fcc19b4bf1885a11725f6c7a30ee212f25f4c5e10cf92f261af8ff481932f2406482bd1ed92f2606482bb17912f561a9833697932f545e480c897cb00f41a483b1010a2f8615480ac97bb0d340428bd98d561d7420c4bd581920a6415e8f9697a317a433e4bcd8baa16ba5e4c2bd1e192f1626e87aa978301c406a4bbd874202b25dcc0d308452ed6277866496e308b4168471d895210b438e428785860c8a13fc5d701a90326064827f1f0d0496038812484ff032413f8f6c85030a1c140861e966708ec7ff4acf8a5616c2564c25d20720a6a55bc3b1015900668a8856d00312ad61f9842294e3053c3324a418b0e064a4f0c2d306211e9e01b83128aff1e1436086a120f615fa2e2c34d011115fe04380090645032615c80c8863b110c085427f84fe032418e89e1038206f40b285c517320ae42bf45c5842a17140ed86fd0d661e9c07080d9148236c47fb8e588f4f1e9c7fe9197007602ac72c45c583de17148cb8db0948338ac8cb8f3693c30ae4167857e863b09fc0b2831d019229c452089e094e3037410a809903de45da520c31d01920ae40028d3f0dd528e68aa80868dd31004364c2d3066d0c7613f80c90dd228e40b28099063a36c40f786c8947303644f0c2b91cd9277631e867c8fab054c07491508f4f36c43d38dc2863b465c0b285c506391e9e02280aa8dd3032416782b91c0d1b2e169835306290c7610a831c8d7b40242a346bb82a64542342c551062919ae3b684bc86430b4c18a431da1e2076a13fc0c905723d3a064c0c9063909160a5866483f71f2c3c1851283e3036402381f70fa9032633586bb019206f40e08f1d232e37da064c025019219ac35d8f0503e2398435e8f7104ca1b2c6fb8f6d007a03640aa8097042e01ac0fd86e9211a44cc35491a9010e0f6c19c80ad074210242118f7683f709d413f803d01b2055404b8cff042e01ac13281a70356057c00981611e3a07ec74f80ed00be04440a5842d0c3e091461791330d0a02aa122c42d007a1e9c0f581990a9e091422e41fb807a036404b821700d60c846179133216a07ea190c03d01b20c8435086a3027e44cc0fdc13b015602b40fd89d389c21cae3d5902b04b90c860438083064204b47bc46cb8d96036410b804702c207dc0d386e90df744cc05546bd9ee205541328ed701d21af46fb81c104ca036410b815501d21af46fb9099024e3a7c37d81611e3a017c0af872b0f4f00f4396c0d90fa91bee0d386cf8dda15b409046bd842e1af235dc66b042e07c401280c904ca)) (q (ReplayFast.packedGroup 6 0xc5c0ca82ed030a3ca21cfc8d111e224940668031003a1fcc45a40c9825e033404e8031003a0324486865510a621fc24883d108460c441cf88dd115623ec45f84df084e0b9c2228e690ebe1db425e83a91f3d0e7e097887f01922434018801d0caa0f4418880cd084612444298621106e206c372872910ba1ffc1cf46e590b61b941cf481b90c2229446c88bb0dca103426e81fa8dcb3f9472c439f89c61a62064c8531106221c27984f109b604bc31b84f510ee17fc6be80cd014600c400e80a1005e027c2c385810b1a065419b839f0cfa17040a5848f084a1b9443788eb1036241406488c10972042473d46e58062007418b886310661b94472483381460284372886b118e377c49646e58c66148c37287a303461e644198829108616dc6e1486391fa240c41d851f0c66068c372439f9afa032c05182b5073e223444c8863122236346aa890291330dfc45f84f711a5223648f890509ee252a441c12f0196028c05085af1b1217c444148878c4220dc3324883856a0afa43fc4ad0ca921e6051809f09da13521e8c4f307a121de065802f03650f46051809d10ee0dbc1b483d090ef028c04e8031003a161c18a83d68bff0df409788990bfe220c429c4ed1b051fde0ca82eb030a3c6a2ffc90d10a621fc44380cd0062007432a87f7095a21dc2ff84f310f21fce21183110e5310341738f9e8bff1374446809d013e054408087291cc10df609788370fe60df440188dd110e18b405180a1101e127443284db09e613b445f88fb084e17fc48f8e7383ae0dfc7b645ff8146028456785b1122a146c17685ff11bf1d9c2224865813a00b400e809f022205421bec7f3106e0df4401c4f120a50df61be880309b6138c26e8d8311b1200e401849510c9200e05180a1100616e42de88eb159e237a432c0a3013a21943c18519080e3f2c3dc879d0b7e1ffc738c4f307a939662df87fe90cb1f043e58fcb11191fce09788530fe6218431688651ce2109c72c84ed10c539c624a84e30146027404f86490f721f043b08783088e1114080851902a213cc42e8e6d87620e8c73647f390a613c43f9809d013e054443281010e1a3fa272cc0a3013e109421384d710c5219e05180a110cd38ae12f87150f861922433c5bb0b6e219c567886e9c2b027400e80a1005e065c1074d198f1a1c42404c10102a1030632080c086fb223444387f71c56097c404871510fe197c6d184dd11050dee1bd837d0e9904be097829698e334643dc48c183060624421483f8a3e150a41bc0cb0146195c15a80249013138c24a87cb0f561d9c6384803900621fc46e871b1fd11ffe05180a10b7216f4460412f9afa032c01781b30572396405182b9004a0af43109037025d1b660eb859e825f0274016801d014200bc04f811102a2136c27984ed041a0644097883b11b220244318109030639cc74082671d0d04be00e8ffd106e1c4c3ff86d90ece203c41f88dd10ca04242138183025e111c0958e72906f097c12e883702121fc40c187f2906f20dc0c188608fff1c5470a87ff021222ec73888608fff1c543ff87f31ce316fc32f4e158e261d9c00e8ffd0146027470a87f110061ffc3f984270306112c74483ab1c6d385638987670db204bc730883710c202040c188a51ce612b470a4e61892e40ca72cc09d005a007404f87f7110e38ac12f87130ece3964088887f02a2125c27184ed088e109c4414e598146009472ac621206d38ae04e809f020204240a884f110fd368e051809f09d2368a70ace150256099c74d412f825e36f41338db69c2b36f40958eb49bef0dfc78e4ddf85da075c1bf8f729b87147c0eb837f0b4136c62238da984be369e38a87689b4710bc26b4d9f813a02841074d9d803a00bc0c84d97807a020a6c9c09d003a0284017900f1b23303c1074d8d92220a9c44148cb803a00bc0cb47278e4e167a3b7c09d01421dba460c8cb159e23026c5c0a3013e10d428484d89b13028c0508bcc912b18b413786490d3b1a743e1488d814602842dc85bd111a225225fc4f7097d360e051809f1aff10d426b4d7d805a1b72446cacf111935e67878f6f05323e6232ac6370ca935d63d187dc98fb31f43d54d6f8e5211126b3c5d50bed35861188171036935761158d449ab7017405d4d59940e27d417489e49aab16e42e1906a9aa316e40eb87c922920a6a0bbc17702f2187a6a6c099042a46a26a2c169036933ee1f282c9065633ec1c44d4180d605843414bd585a62f5269fc3e9059215741954d3d8aba0ca269ac09b07ce1e12698c22302ba4452696c0dd01be3c9208fc12b023d140e28885029a4b16440f146718c5e19c2690c229040205ac0f04d1d857a0ae47c44d19a096097268ad04f0f6d34467ec864a9a0701c46814d0d8a3e151a684c71b1f95341e725812b1c65340e03a848c9a0300f41d480ac99ff017c0884cfd8d5a02aa005c3e90b36088406d83a9015a1ab43988385070e002c09b8c2899f344cc0564cf58f061f2a5dec0d7007a2ef42114cf181be0f7449d431d809a0c72670c0a119b308cc06a4caf8b5a4052643c23703651b1e363810a92830d2c22189410109307e07280e91c6925067fc810a8df71bec351493b80d2428249bc0630aa2065a495c5330c86187a0edc21502c607b40ed476387f21d8a48cc4e318ea144a480c2a71f963f4433948c58a3a) (q (ReplayFast.packedGroup 6 0xce478d83150aa215ec311831106860d0420584111e3a119c068806f1b96379c32890310a1d194603780731be222246ff867b1c62238449c864f0f821e0c3284dff80e601bc6f8816100e2375c0328e170cfe056413382230be237fc0de87e5211d3c6e1a08f1d1e36372c7968f24911301cc0378df100e2375c31f86750c7619e471888891c2d3cb631e8dde9e4b189478e80d10a1e3c8627486649e3b034403786570cb6143c39f4f1b88aa414a78cc18704b93c46386864e9e1f06242de85489e1b115433247e780de025404d87e71b5a0f0c7034f078fc624ea770c225042e383c2f88df890eb3ba4702465189c614522c2c017000e3062233c4670ca61612233c585095621d4328858508ce12b403a802b00361fe41a183490b0e0c547cd48758b0a12b432887f90ca201bc015801b1002161c18a8f0f102119462c2862101a201d403980710ca6194443a891f05120a3c83a861d091e36342874ec980de380a6dfc0751b7e0d0c1a48eb69b7f01d40378dc1067636fa743c4dd0d3d21d62c284ab1d0e3c1c2c28f0d0056006c2338587062a194c43a882d00de20d4787884090eb161c2c0802b00360c5403a806f1dc23b2443a81a31c06381419d88ae90eb01bc43a8f0f85d6380a786c4ad0b093b8677088349e0f119c74385870b0a194c015801b095a0c5478688751e0e20b2786c0751dd30d0c1a48f9a9d0f16143298e8700e601c4013801b1d9e049c0888e909daf1a8485383229d0f01cc0378de89837306c056488984ce223a2c2c5871d0e22242c28073003600a432a81971dae3c5c15e81c31e8d3b5e0df81c1057a3c9a743ce871dd1322e084844c91133a1c2c286550c6e01bc013801b11121fbc6ef8111106a04246e34889a08a01cc0378df100e2375c00d80291916065c6f381bd1bfe0adc70b8267030e2222743c06f0b0a119c03a83390caa18dc743904500ea01cc03883431dea3d8c15c8ed71f6e0204133882a9d0f00ac00d8e27067638742c38e869b9701d40378e2f06863f1a2c2c637208a372c73a85849e0f068c2c088ae9e0b01d4039806f1bda3c0e78a81c31e893bf603a807300de0d041a68dec9df701d4038848a9dd316344164c8b8afa162c6454ec99112068c4944ec5837a06fc6ff4eb39a320972718c07500de38c42ae8e269d37473c1234e879bbe0c52739c0d100ea01c4739850e9ceb18dc6ef44678c6e119c039807100de009c00d8e871b9637c476985871cea049c74d8ddf022139d63f78073003600a40cb8811030e3c5a6e5c0270036377c0888dcb10162004249858d0ff1372e039807100de3acc6e5812d1ce93ace039806f025604a46db4e8788ce18dc74382951d6616146efc07500e210b424545859bbe1614762880b1002124c3fc4ec59d8a126c24b88a89d8b236c25088a29bbf377c7628ec9092e3b8647081a310f53b2644281a3122d3b1641e849710693ace7438eb308ce01bc7628e2d00e2034403a8637091610d428782b90bde40b2762ce87052a119c03a8071004e006c7648ef70c6e122c21681111d8a049c76b4ec988ce3b2276bc5811bbd3b26068807500e2163421186371fce122a759c4671a053a7e39a82ee9bbf1fbc6ef87f49d0f119c32a4e73886a122a233c4671d0e39ca367c6cf03593a26013801b02213a1e068850f1cff196c3108d8c9cf7049c7714e7380de1cfc25686210ca63ecc734c0d11caf3f9421144678ca6119a6efc1a31025370e33284f109e60c426c6c4ed0cc9119e256890d00ea01cc037802b003600a42c38315032e119c7d38f511c123e7c797833f037e20b2233c6350c4217bc816867d08ce0abc6c64db180e601bc6f48f4303863c4a6c6c0d1084600a432b802704b6409430f4d7d838206fc7904c8b90ea068c4574a39802e0caa4a5c1c10fdd251e03a806f1c0a07047c2492d803600a40cb491f80e601c4157828892230dd4048490b8d4e1d041a1832300120212475c2170fa51a5634a81a891cb0b0c19e832291bb058446cc2250351234e6458110918328e43ad48bb80a23fd244cd00b066d22362008336910f0f0c441c2d5072d21fe073813a90ef18fc33f486d8436036488a44cd899a419a3a7c3850b9a1dec3a747d982a61f62431c4cf1fe1218610e81ac90b70564090485389d60e2c283484f8de21cbc2e647738f361dca421c135053920de03981b5005e0352419c7b90f12150240dc5db0c7619f23ffc42d0fef191430f437d8b760df23f9c2eb0ed211242fe85471a32097a3b4c7690fd71c54130475f8a3e15022ffc5fb1b610e7e31f82af0d010df6174854083a7191424241cf89ba13dc25e41998172083209ccfa51c1e0cfc7d640c99bd23d2c19f8f4c81533cfc7a7859b1ead029e3b7809386fa04bc41b80a301420324439839f1b46242c1e888d1012639cc4a3409386fa032441b812f073e0f444688da3121621cc3f580a3013a024c00e80a1005e027c56789330332062477d8e571e5a3c6409b81390152029c0e781d306f50f462779052873f0df4064839f0bfe04bc051809d1ce210841e847298c7621b2372c2a30cfd0f4643980cb0146028401785ef0b5e251c0eb81b30142213c1e8857b127a068c79f43d1909e22d4478887300620074050802f12660c543fb439f86fa0324097839f0b12213c46888f110e600c400e802f1266) (ReplayFast.packedGroup 6 0x3dbc22486530622113c09984f500ea01c42478645052d376e7b78027003641c46ed4f7991c23f926edc4491ede3de41848dda9ef33dbc19c802b00360c5422a806f0b9623843324f779e1a400a7bac161034d3dce03a80710c321834247444988923dc603780770672238473444499ede3dc42248eac9ee33dc40378f6f068611246dd4f719ede01d42248ea89edf04cc7b6c4f51a053d9e068802b24d63c9615c80249b6701d46d98f25068a0d0c7d84f259f520d347d34f1d9b0a0d2c6b54f159b020d246b54efd82ca1f4a744c5bd0312098c72fcd190a9138c64708d729c5f08748924dc99b8e037403a80731e2a397c02081f70f660aa40414dc7847e07047824dc19a2a418a6d9c07500de381470583411c1123de0de88ea91c300ac00d86250c460c523f4d23d0d891bbe013801b0c4a04420cdc19b0ddd112622c8e88826704cc23387e91e3a0ce46d984ae82673724470813308ce2484039806f11b612646e08df10892387419d82eb1c5a38c4489444980e604cc233892111b612640378dc11be201c46eb8e2f00ea0b9432787b90f6e1d847e7844d0892137c21285fb11ee142424589270c8a371c3394e318bde15ec71889169b8304cc233892111b612644708339068637043428e989233246479d4e9980e63db26e0c33f068601cc7e08f5d0bea3a2c60348e18266119c490807500e601bc4708dc111b6126474c8e271ec63efc1a48fc50bea3a2c7c84e9988ce0ce42574dc18fd23c946e44db388ae414a470c1330fd23bf474c840708ce248403a806f0052236c24c88e11b663702470c33911c13bf6099846712421fa419c8efd11b61264257807500de389c03980291ece3db6798883c9dfb1fa474cc4591b9304cc23389211e5a42744934db39c4e3d9c48c8db29b8301d40398f631dfa3d826d9cf35069a3cca3f4c7e900ea01bc6e081331b911fa63f4833f02660ce46d98e9d00de172c74a4e8b838220f26d9c33f068636cc75d4dc99016020441e4dc784ce22126d9cdb31c223a2a6d9c0731d3224660df883c8fd3119c09987e91016129449047e980de371c0398db700e236cc6dd85cb067201943f48921123237146df83df1ee23dcc7b78dc91eda15542f88db900de01cc6db883d0b1e06f42a88db49edb1fa47b64f7380de038415e8db89ee301c40378db302b20ae46de4f6d80de3dc40398db700e236cc0328f6c9ee301bc0398db7044a085c6e485f11b713dbe2ae82251edb4454888832b002a0b3416590ed04d63d063248f378d1e1eda48ec2e50a36152c2988913123a16d42a04dff8e8244442b69115001a454248cc33901a2108c0378bb7176a12ba3c0c4570cc9071e38886f5038d145e28f85b50a8504ce48c840b08ce37fc28b87810f761b5c0998fcd103924b6267906692332464496833908ce12bc792c4570c4a3c74332492d881624b41a28ebd125a0d1419f89190816119c03980291e8224e47928f5b1e6e3d9e2a88c229eb73f042f78fc29e8301cc014857b18463cde4268f319e6206fc0e18f650bea3d1a798cf171e7607042fa8f269e4b0d1419f83391e3a0344039855d19ce3d947ae8eb99e16108a496c4671bfe102c233807500e63f147b185f5125a3e4274bd04b04c52466205833908ce034403a89191d7e108c74b8491093e124c4768ea389de32ea74bc07300ea3a5c75f85f51d4624b60e08f249233102c19c8f1d067e0d1474e8e951d76246475c8f31125a3a2a798c0731d3206fc2338f25909a3af632787c10f06145a75cc0731d32119c18485511d1606fc42688310c9e139480e4919868a3c7419c833f1d3a3a5475d80731d32119c3428e8b037e246274ec02b00361894311831518813a5606884230bde3c2c0398e951d7a157411283ed0742033c0148f1b1d720b243a785910b3607a474e4f1b877a1992785c3c70cc93bd67d38ec1867e3e7a6d8cf4b03823e0a342c02b00361a124a3cd7d1b612466426891910691aee03a80731e9a17d44a3440b8672119c03a806f0ca2102c702834d1dd23ea435d88e11d511aee20580750ca201bc7028ee900e23b7c2068411024e039476086a10d46432c8998ef51cd6050c35d8f0a9deb01bc03a8e05007e02b2760c06f00ea38140388edf024e01cc7a691d11e5638462a8892c9023154410381948817102c1a4834d0ca20ce44088f1d08ce052c62a90531c212046408840b069a194419c846700ea01c476081271e363bd2760c65108160d3419c846700ea3b0478dc4af0c4a3c7481b4e1180ea00ac00d84af062a3efa408c40b1c222042444c4eb111120461a4834d081a119c40e87fd0c9e1ee43e087890f06204428a4e218c5219ba408c65d09b6138c26e8801100a10b423183091022150428d851f0a3a205c40985d31c3f0e442d54e1188160d3423381011e2220726ffc49f09422072205c0750ca201bc0398ded00e2374c20584110572384c0ac82670446156c6ee8143028236bc6e0809501ca43b26f5c0b907b11a5e34b832a91c31164257465186760d0c205841101a201bc01386511c06387c6ff8f1b0a1e2384333806f00e237440398deb00ca025c0a9855b1c2219ec710822524b13c6e0378bdb1e3a3c826ffc06f06760d0c1a08e1d1bb70ce48014dcb85920e0a470d0671bb5194619c84671e3612bc3284889804e419a328c02b0036)))) (q (q (ReplayFast.packedGroup 6 0x113c6fc83cd008a012c6d688111bc10f3630d855b00de04e419c813300e2373407283cb1c1201f41ef833b1c0609ac0ad83cd0d9a425c0398de900ca19443428de102c21a1c1648e07078636b406d8ee11275194603780711baa373230dc06f02720ce409980711b9a03941e58e0900fa0cec70183cd0d9a425c015801b06220c4c21e85511bc2012c085455b879a1b3484b813900de01f41e58e090676380c09980711b9a039419c80030fce0e843f1444f80de01c46e680731bd2085c0708f0684d704e4037807d0796382419d8e031b6612440398de900ea01c4706865108ce2484135888505120a8c6e089270cf619e4707828f0aba186c2bc891684d7119c490806f1c1a01c46e680731bd201d4133826b1c02370432489270f7219ec33c87891c1e157448b891d0af10f3609c806f00fa0f2c704833b1c0636cc248813300e2373407280731bd201d408c8e01055a3834328846712423704493867b0cf2383c2ae89170af2186c48e828f0f1a22143df826b0c910f2e19c80d1084601bc09c8bd300ee0f2c6d68f1b00fa01bc09c8e0707ca026c1d08133079a380c02682c300e2373407280731bd22f4c03b8065089e3b842fa88891bf2376406c8153185d0f36037813917a601dc78583cc889f0254039806f1bd2033c0328029198644cc343855b070a05846fa85911bc2078c0f58201015e03646fc43cd8672113a09cc13901ba035c03e833f00de01dc19c83cd1f0607c473243cd8bea04e406b807d068601bc03b833900ea36cc77a8d431cde1994015801b079a36ba09cc07d068601d403981390d763bd47a891d11c223cba35dc133027201f419f80730d763d2c37c85f51f051aee099803f0272020c2fa8e11128d04e635181390d76221c099807d068601c477180e50672425c899803f0056006c37083a1078602b47374887826601f41a180711dc603940398f510d46425c350803f06723ebc04d82c91a82371c79746bb9ee204e2205c0e522a10ab60ad9150827301f419f80731e960d0c7cf86a90e121a843a390b9019e01d403780290bde17d409c8f8307da157410d81c1048e44942e681eb1a4a3daa03ec33901a201d403786e7055a01f469d840b1dd2395c7d3440b80fa0ab4099807100ea3b7c09380e508163eac0ad9151055a01f403a8339026600fc0388edf024e1aec7d380df01ca01cc7a686cd0ada425c353810b23a210f43428f2a881701f403a8339055a04cc01f80711dbe049c35d8fa700e63d3427a840b110e236c15182670512221246dc0751f0a0aec7ca4887855a04cc038807500fa3b7c0938339007e1aec7d384f5081601cc7458f4c8d7701d403786e701a207c473586bb01ae020c351913317791f8e015801b0dc3374c188440999ca0c420f8c8e10dd501f66ee8133055a0af403a80711c22236c204812700fa3b6476582b91dce07c472886e10286039c76341f180e201d403981271da2085c0f846e180e201d40398ed1042e0ce403786e711c239a477980650036050c3f18ec70dc21b7c04b81550e1210141ee82471de207ac1e180ba8fc701c403a80731da2085c06880cf00ca00a40a18ec7012e055414c813b1daa12c444381e11de207ac1ee907e88130ab409982bd00ea377470888db007e01c46f980df01061a84865840912963b6407281191a39102603a8e11057a00fc0398f4500e201d40398ed101be1f8c03288db01061a8415c8f59043205643c2840907ba1ff46e483c31ebd37ce156833900ea01bc3738ddd11c239a415e80731ec2252c7c74ddd855a04cc080833900ea37cc6ee8e05a0061df6278877c9be701d46f983390c4a400c78e4df380ea01bc37383391cd137766ee834d06963ef26eecfbf06923f126eac0e51ba710f40854dc7821610f43424daf88aa0c42444c8890cc90f2e1e5866491b7371c03a8f050b3306fc79142ad80ea01bc09982ad1c09156e04c81650d0d0ab603a806f00e2374c0728bdf0dce0ce406882ad1cae3892156c06f00ea01c46e982b91c2605640398ded057a37ec10b826702421b4c2cc82ad0cce038446d90ed0ab602546ee81431b5d236e037807517be1b9c06883e107ba38a4711850f098e1992377c4f11975115e46d849f11d91146022810a88931864231413382663dbc224845108ae0ce475d86ee9b7f3adc257477d885a118a22bc4510efa1124099807500e601c4037806500ee2f4c6dd8e051bd2373470183eb02b60b0c2f785f5027237e42ae832b20f637545388dac88a31df4224807500de11447028e0306763822228c4490efa36fc7b78df30ca60ce422b813309ea01d403884af08a2123c30586649bab025410b80d90d811e0610b87809b8b01c40378dd1067637526dfc06f1b7e371275dc4f500ea01c49004df380de009c00d862502222eda3c0c21d1be51df63c0800508923dbc19c877d0ddf034421190030dde3ade7f38ddb89e6118a3bec77d000a0ce403a8d3b1cd11e066ed83490efa00142248f6f00ea3afc78a878088af115c2574781804e006c3c081109d3b19042474e9583ee02ba6edc07508921df47cd8f6f1d6e001419c86ee8efb0d0c19f800508923dbc19c877d0dde3a523bec005067201d477a8d371cd11bbe3778dda89ff13fc3be86d49d2b001474e8e951d75376e3298781095d113e06884228893006c19c802b1bb6) (q (ReplayFast.packedGroup 6 0x3f2a7adc6350cf93d66315864a9e8b101c2e085f69e6f062412e47eb8fd6197a798c5810b1a2c1a796c5b51e59115e01b802308ad2d063d5878b0d0929765a085bd0b7629725a0ca810b7e2d02796c5b90b6e296a22bc2e105aa115a795c5531e4716241884f1d9a32098278ac4950bff17fc7154f0d8b6e16d459a4f078b6e16d45a14e6b87e239aa782c3f107313c0e16c83f907313be628f85b51def40242a14ef58a52190430f4ef389de0eec1f8845d086210bc9344dad9b5a1232770c6571dc13bc6051843308ba117c16a810d00713bbe826864e9ddb3bb457e84a513553bb624f84a313053b9e934841d07b13b8631e861e9dbf13bc1858c6c9dbb1e643c5875e916701f44594edb806600d40f480d324d13b6609a82a09dab00d401181109da733fc768d06702a13b36084825e8d37042434d4c398b6a30e2765c6410af13946291862f1ca13b263b3878e9ca70ff411a81e9006e49a23eece530fb93b1e24a849916013afe638864e9d7b1b742474ebb884e073a64bc427039e18a464b4eb98872048c66a40ff887203fa74cc4f71b813a5603181969d1703840464e7b8046065a73ac6010cc939be20e8e6b87fa17da4a5c331129539a680d864e9ccb0a8481c825c9ca339447324d159a2a1922732c5230b86168a730c06307b1394e3dd90629ca31e8c3cc4e3184aa17da714c79d2281388e24984951615384e2498495162938461758c849c1f42b410847698ed21132451c07d114538160b8823103d137d631a86809be705ac0cb4deb8c5230fa6eec71b0c9d370e68180d48e9f0fa43a749018c622402485c0df121521b604a886c9a7b03841254d3180d634c2281c3e10a051f360ad87cc80ff037c03f49478b6a251a228c0e708a1011e0238e949a1b137c73047ff8c4a1ffa64dc3ed1a792ade06d8ab6992708b406a4c8989ba32225f2c0db17c91f461f487d08cd30f9433447cf82ba1f3a215c03d085531960b98c6487070f741c14c8f89e637aa642c5b51a191ece06b87b29907025c32c865b0136324c80a8c8f013232143ef8c832472326c309860b1b85375e32c80cf00e200ac32d80d124d201cc89b80249bab12ac73a48678b7e219a6e9c0d303c937462ae85849b9312a45f84dc7806e0e626e2c403046a03526e1c55d0af20a7a6d9c18903fd36be0b481b29b5b074c4244d41855e21da692c1850b7a231268ec22b037133e6019801f032d33d631e867e98cb09cc0db4c0782d206da34ac0dd0b090a3e30e828e864f0b0c19345858b0a1a525dec4030cf6143a430c16510c1252e31e84350a1212124a3c2ed1a19249e17682eb13c524765b582ed168d1bee01e86fa899b03f4266491982c2088c0d348f7885e134a470c53500711be631486f887070b141d1838291b715a444646fb81ae1bec04145999e0607042cc48d987f6133c287488981ea45e2443c537071e16aa442c02305aa234a419c0ed04ea1b72408c22b0369202e1a383b10092036c1ef82c311ca1cf488887350eb60bbc24b84128d77025c07481530e991a162dd8540889f18ac28e88330c9507c62dd8fda8273147479b864a8267202c03a8071092a207424684f508cd04662ae88d880fb0344039807100de0ce4099807d02321abc09c844f068a00fc19f83431da63bbc77b81f10bea394c76d80d70382108c2f783a11df215747088ecd1d2a447446e444f80e201bc0808dd7067a113c6e8413980e201bc08c86af027201f419c86bb177639a47bb86848d7701c403786af06720344015801b067e204444284230d761a12442c339067e13cc408807100de1abc332481180e22384635468580e2371419f83431dd904663428119026604e408083391c091f9e27884628fc7137c21384448df3412433746e182c223da342c339023204e4470802b00363d9c34286bb9e1a0c42342cf671ef1194667a8518878f039467c83c68c37181c300848e88af06442a943cb89e60f5a1e3c6cd22a104667b6807d02320f2c1a283430272119c1e380731eca0af47c981c110990f1e19c8345067e38c40028e68823301f41e583450686046432787b9209609740be8e988233115c09983cb024e01f41a1833f068a039403985f5078e301c7ae8f5b0df2085c1f6855d0d42432c3a382ad023237042e843c780fa0f2c1a2864f0f821e0c19c80d108ae108c099834302020f1c65d80730d0a3cc441a84e30a31115e09983cb00fa0d0c19f834502020ce403a80711f82123427a855b1d7a115a2adc07100ea1234068855a88af01cc7b2868512310f2e03e8133020201bc1e58341067a115c70d844f8672034403a80710056006c246844f0622156e6728f2d0a1d115e09983cb02020ce40688423089f01d4038848d1d4613d423384570926126449043cd828a19921e5c06f17d61c1c03e83390796387419d8e691c590f2e0378beb0e0e0ce4015801b1b8509ae30e8292827304cc037813904d60f2c09381291c150f2e135807d00e201bc6e683451dc909ae099813900de01dc03e833900e20f2c6e68c65067e0d0c76e826b1cf50f2e0998139024e0f2c0378bd300ee01f419c8ec9067639a470443cb867200ac00d83cd062211541e543cd89e60f2e09c813300de049c5e980770cc909ae0688eb8827301f4099807100de006c01481391b9a03941e58e0906760f7c701826b02b6) (ReplayFast.packedGroup 6 0xa6425f503d94be29d4535912d2079453e506914f145d45b653e8183144545ae52c8deaa2d322ec31186650c2601dc2a987771e491fa632c90870fd105fe45d814d02fd369e5af8b3b16062de41738da704b906462118e3082ff30f402d86230cca196432d80770d8a05fc0c880b91f323c920bfd19509f60ae40bf5165a4d600928b1c2df072d40f681e8a50896f27043d684b70539457e7398d02a24308ec2f64f8187fe0cda7bfcf810cda3dfa805c52b192216c40b5914a8877440c4cf439989da10ec09e83992112135a1ccc4ed2242134c1cc813d2015454e735839aa29f28644f883b313fd45365498a97092a2a7a70bce171d69436e32191390c3d413601f80849c2713948264df9854e0a6a6becdf91bc235f4789442f885e44826aac4931c2635545884f7da1b63df28a5c5b10bb207828a2cacd187d44e612b9138a28309d430f513f94a229f42498a6aa27b10d4890496792ce41ca896ca7d09ee29d26fcd12d1bf144e612c8038a26f0fd4211482d80fa20b289ac239036944c6898897d09462b92898c49d092a2602857c5b70e5541ce8399065215e2d7a897c4e309ca2c9a1d9c5b7076544b60e181bd1bd144ae322843904b2187a894c4f1086600e4086845e9dd713d43ee4aefa2523bac5774e71817239c2894cb1916e6124c5d04eeb893212545824e179dd6049c70b4df99e8635f46fc512580c20442891c0f101e6187a890c4ed09a10b8e21b82e2a23b13dc5aa8af9223a2cc27cfc6531f3d4476206911c9d7f125475f511f8876134a88ec2e709263f023eec7dd1c413b1e00d802b00de01d418b837692cf3b1c24c849d12cd3b1e52284a512d1267e7638aeb094a267a72fce5f04b9446636e848aa22f073488b46fb83ee1bea88bc3790b41444e78f8f390b363cf22cec51f0b39442e1fe923ea2131824332510785da441a6d3cda70fc5441e1758adea20b13c422f51038b7238a287ed0fd1a11440615182bea1ff062478e471f89ee1c7a81ac2fb2069416684f9058a1fb124422f8101200d150e759854291c3190430f85338a66238287dc5bd218134563148d149407138c50150f98312329a87bceb3190943d62548cbaa1e716f42da8a8aa1e313dc4d350eba346104a398c0e108291ab639886aca1d3143433e4edd9dba167a871c0e1043641fa870c62d1e81437e2de85b514d1112e6d3844a8cd719ac3c34f7d9efa2d8286ec9f909c228427b8c1891ee127360c389cca1b7138c26e8b56a1b312ac65d50d78212401a869c4e302121faa41fc4e314c5167e28f859e8e03061c41f41ff83fe1c043c850cd89c613745a850c989c6137457150c5831220fe759883ea187068c2b0441b883603523b9c7730b3943060c4872a9e5b060c4f54a5d9e5a2972764c2ed0fc63b242a4405980b2044285ec1090ed142ee0848f76a15f128457650ad8b8213d47ad50a5846a33d2850c4371dc1427e1fd839aa13310dc30f503d85ce1034249903d0fc542560848da91a194136206904ca11f13d42ce85c11eb5422e2798846a1130fec1cc50838f7e1e4c2b05081880e13d42895079821234325a7ca7b1bd52ca624e85fe8d071a0c39982f08ecb2964714444596522d3a1d9c42706fe124c173840d088a0ecc3aa8764946f28dc2df85b7147928de55385b9146d2c8e80e864894ab29542df85b714d1295659185b914a93f5e2138fd6a047008401b8310969f2d3c27284dd16352d3e58e84e1169d29ee81185b70b72295a25fc427097d296653d85b70b72296253dcb390b7e29ea839d07320c941de24a8499093a260283ad015090941ce24b849b16052bbe5b0849f15dd41c6316826ca0db138c26f8b78a0d72de42138b5ea0cb26bc4c48493134141861c583ce8ff301f43fc505d89ba2d52566c6290c5a18ac566505b813e02740a84cf1813633c282cd0151d7902ee01080ba9dcf3b9c1eb50538452078a827c2d507312a3654685b70b722982546ca8d0b7e2d2a826c4a10ca14126251849f130d40ce81985b70b72297a819ca8b0b7e2d22811ca730b7e2cba801c425200540862788fc9885a3f2280dc5bf1c51400e82384629ff705f48a14ff9826a130a404c0a510113fce0c1825c9fdf138c26e8b529fd30b541ce4ad18c5218b45684fdf8c5216ec4484fdd8922040465d4fd99a3223127d9c1891f653f4627284dd16553f360c48187139d3f26255845c9f8f3f1c27084dd16753f1e5bc84e516613eee32185350c3d3ee65c084dd17293ede0c4818713ad2ace55d84dd15653ed659a84e116e927360c489cc97e312445f84fb38f563eb6815878b04c23eb42a34fb185aa01841894faf8306287278ecf1d19093eb6172810108c53eae5cb84e516893ea6274842f1f4b018c02f84629f372d645328d2514093e661cd839d07e20ff4718845694c7298c26e8a649f1f16d47c74d118b6a34443af48df8b7a1e723c7c8df0f1d3e5e26f84e716553e56804875e9f2706cc2bc44478212111a5bbc4df09c62dda7c8c49305d611127c7c51f030e150a7c6c063062919be2e1862f0cdd3e2e2138d6e9f130bb466e4f8782fa3f6a7c2c5b71bd53e0e2108c8e9653137c27384e316513df626f84e316f517fe08485fe9ef7125455d4f798306281a7bbcda908993dc60c389d89edf00844494f6d83123dae28e862b1fb53d9e0c48f5f98e2))) (q (ReplayFast.packedGroup 6 0x3a4e1f588e4976b0f7c4724941814208c406a492f87ca0b24191417983ca07840bc85aa925300fc4a0492182b6048247bc2c3067a110c17748c38a5616b2459c5d50b5922be27488f6913f037404348238f06208a447c6a70109215e81d825e8e3f13943ce470d87da05844d2467186f216aa2adc6710e1a18dc41e863d01a222cc254871d1a06156c466850f020213944428305125e16ec803470d8ce218f432086450c1e20f4068807d0e1a223c45784a90e3a340c461850f09ca22142748305125216ec87e470d8c1e19c4313871f0e1a3adc277810108ba1244715470d8ce218f403e870d116e20f43008dd701a2108c44f84e52036215c71886650b8213a43ee84f7114d1c7e31e870d0c6e180438f802b0036052c189471f9bae2ed2386c4a90ab604043868f588c9b138c24a864c8ce3034431e86711a06248428746718c7a190432286370e3e24e44768027003620740888109112e2534067807500e60ad412f82a70e163a4c7588fcf0aba19c238fc627092220f4324863d12423abc3dc87610e3e23cc83c88208e3f137438f4eaf8c4e124432487b9209623547668804924318046eb8d8c922f18f403a8071086a245a48cc4a91bbd245e284848e9153412c347879d09b6400a41ec8a91079244e2568d029153244c490807d0b1a22a2489c07d115216244898919122e18ac32587b920963c62729c5b50f121e5c462859f02fa0734104491980fa160c454408b82c2022c48c490b87be242a69ec21b1a790f2e05c83ca8b3b16d42ce459f8b6a167a458c5a71ca51d7e2da875e808f0364023413d89da04f2442c4e911610b7e16f888486f7026c1bd4dff80d237fa746c55d1a7e443c0d549a58aba269408c4e678692010c0424e639a8e19922f0c5e118b913461c584d09c173abc70581271dc9396e27b903e9ca3015c7fa4dd3813a028c1eb4dc3813e028c26b4da78246122c7c084889aab13b46aa4d7989be3e2a407c80f093e128c3fd480f901e12944554d558a0e0352690c39d0049320e85b8024985f18a47fd452f8a5e3caa5bccc7120852d563229098969f083c108825103d11b6629186d8831f17640c785f6969b060c65346f98da21be42924ab78ba616b2546c1cd053529ee53d8b5f09ca2c9253dc4e309ce2cea4b3d12f16c2139c59e443b814610ea26ac65b09a91fde3fb8f691cce07cc793482389ea14523fbc7f703da07dc73147f79cb607bc78f47e98da200943f486b68ecb05f412e4651826a073415044d5a272115a09ec13d223d115e21a87f683fb1a4c26a418f845208bc2d6418d845207820bfc1d70535052e0bf8623029613c433286590cb607f40f58255176242cc106818f031a00943ef81e924723b6c7fa8379202a39ac88682130e92419c368831f0fae143c1f68c8322c2069487341fd8c4613c4332865b0cb2024429281fd0ca21b4437c80251cd6115c93446f9a126208c0f786c48ca3025432d865904a6348415d8025063e0de4885923f215646ec3eb83db07f61bdc03681a501b6154461786db226614b60248ab683fb196c30986590d6e32cc2968025057606463f486d0829705fc311814b0322199432c865b03fa0954859820d004a12fe76d8ed283fb196425781fd232e1c1c368852512ce07bc362824382d6079a0fec65b0c16196430a82530576009480a923f07f612120c8c14b02fe13b427984af03fa09540c6820d0322090c0f4419181a608d40c8424384aa1dbc0ee8a7b0a1e370a0fec14b09e613b426d81fd0aa205f45a684bf095e2a3412190331b4e1a6432884072239090e82187c10f06090c2e086f90ec92d368058a7b22d107f60a5814509e6136c15e82bb169a259c839907703f92d3669084af1af129ee2eb8e6b192107f60be823f14f6267c52a81d703f929ee690852b0be216b20a5c17f0c462ec40a586650cb212bc04887070a4a1adc4b381f703e61b44362869184a6079221dc2d50071090e2fb84070a3245aa0a5c145029613cc27684db02fe2ec47cc906b08762ec47cc906b151a2ec47cc906b048615ec34885f122022d32348cf9920d612bc2bd8b4d05460afc12981e50d2229ec819903d229e060c79e866d0d3129ee82187c10f062d3c28a469194b237ac88942438af60af47cc906b048612fe577907322fe1d92121c4af151a12fc2e085ef22da2de437c9033207a453c0c18f271e72396c79d8eff1d1a1a64121821907ce0ea407381550d211be637c84f714f638a225fc5f7080e3fb42118dd316f245b47bf84bf20661942296c39d0a5a0b542a94b4da2e62bbc7288b4d227e45c46aa8b54a2e72a345bcd17314b237ac5cf8b7914f945ce8be9173207941ae8bb8c909ca32964714913f173e2de68358b3b17362de40eb8e50a2ff41cc5a6c49514aa38a2546ca8d1bba2dcc5a68ba0a2fb37045a7c4f7169d45ee11d82b4a2ef14ac8a58f2b804200dc795516da2d645b46d35173a2e235445c54f999f32115c29591731e560e5c01080d303c145ce29585ad0b62175c8b4c457072d2ec612a8210969b2ec458c8b4d07662e3a728c37f1ca105fe311916909e2199432d86590c2605fc6598f99004a22ec15c8076a2e340cc81e84f70d3e18bc6a88baca2272e7c8b69112a2d305fc0a69168a25b08cc0f4443b95de259c21d9072897f45ac83187b90fc218a461f8a5514f6) (q (ReplayFast.packedGroup 6 0x76c71d48dd837a41dc2ae8743211a23728f7ce3d23db0af471f51e981be021a8f3c0e1083147961a18341067636ac72587571c851a260f68688a3c7476471c816901c21e7c888877b07da01b419485551ac2351471d82371a9a39040ac8e33036e1c1613d8e3e86530d0c1f683288493166c10a81db03da449c38282489edf3dbc7fa51e184ee38fa8efc2c9058a391472191dd86aa394277ec0991df9476e0de81c11c6e36ac7fbd1d91fee39228ecc225232e36aa8ebc55d07da44448b38325002e0462112c0e1044a07041a18dd0a07b0eec81e47af837a07b43d751d58776390a8e9c4cf202947462c885cca39b05740aa8e4d099e38d28e5ce3308fe3932444c8891c7d462e7198d072315472671f91c78dba03d471a815522630ae472047a1844e0f8c19b847f08e615547268e4b0cda05742e885030ef21e8283bc55d05860fb41954c9999320a727e0c35311b5155e06a85e10aae2fa2716ce2d1c3a0d0c7e04e2d86760cfc7165073a0e644c483b8999894a2662530c5bd0b7629828e2c49d09462d62234c47108d2187a23ec47708fa415a8e1c5751ed147067e58ac69eff0f845ee496992d23dfa8dfc4f3079d3b0e8df8ec3075639228dfc3b10746391a460c0df1182186261dcc3b1a8d46f60318316a33b0174311862523391d663ac8cc30709467616a919c8c330e8c30c51bb830e27c25eec0df17b930ee0828c3aa373339c0828c309887041462151b797d604145db51b3a34610528c2c05d230937fe49d8dff236300541914c81884e320425e48fb8a1e07f406a486f88860cf44be44c78b76290a1e0c3c1098e4262435c0a10b6a16f44378ab710d522fe0cb8d9e917b23ec45f84dd117923ee27084e511f546961828dc88ee70dfc2db8773097907f632d80cd0146027c0fe4ea5824e3a928a1c0a3014216c20e3c1c704c1096e01b803504b541962788c58889313bc184844919651c062da8700a0b719748b64fcd8142028c5674faf85da1d7a77dc2a90f653b4e1c685aa9b2300bc050801d013a36440494eb381be0374691499d81ca04720f8ccbd0bea329209ccfcd1f5e29e2082c139020a127425181f1133a2efe311862516b2061c502499d81223acc83241f1892204e4082849d1df61294251812d0252416c31186210c4a2f4c5dd8297133a2b945ac8a05030e2f0c0c981f106ee3b4c5df8f2b8bc635025dfd17116c107c609186250c462d64502818706620cb41978b5b1e5618ac28e81f11639267609c812d17a60af4082849d0946188c3128b59140a061c8a14105825a188c3108625021241cc5068b67030e04145df899d057a41945ed9143978643960c98063032e00dc0b58199062d41967fe919700ae32c25dfc6250c42188c5b38a0d030e3acc5e98bc305720af45eb9065028630f45df8299179541965e782190c4618943108b67141a061c5e1819303d62ecc06c86b3815643943594eb3859e465c5ff837306c232f44058cb4933b34dc1b68bd2827304e431086251342110c8328623136e258c0c38583137a14747598544827346c409c862512ae061c8d2899d0c56450a8d2c6250b0625f44ccc49f133104e624c8139234910fe8b88952827346c421f81390b0626b28d8c6230c4a469e4cd84951355469631291308be717cc49745438b7a150a09cc62b02711a363468540a343085c0d4519fa14e1cca8cec3c3062d466e06d892f0752306a8ccc159081546561a98d36a323037c7334f958b6a3e528c7c50d17d13b4e77d86010c0e3b4c06a513f8c421894311913f03122d9c7118b94a30f12648c3518995fa388c5735187893e2d628c2c6230c4a0c828c1cb5b094626728c0c189136d26b624a849d1359416e080866320b53bee30086071df545fe08489bca2fb0c3c5ed48f7809a23da69ec0e11a7945de0eb82a0a2e714c42d65171830e329a861c63321853bbe080825f09223bba372c5c10dc9150e0c485429f3f3e7c7e04cdd99ba31ea799c5c11a8137966f283451e651e9e01087a6a23b447465d516d830e150a8b5c5e51a8145a6277830908b92ff62018bfc8d3b0a9c316902f0d3a418a8b0c40307f630328a7c2090fd144be0b48c229e43189432d8f209c4313dc7104f3989e23ce288fd16505aa0092335c4df084e147c176868506fe19aa88ec06108b92ade2988ab6a02707dc06c9012a227174c6064dd187da3742887c0d7010d443611a81e8a217415434049a5867a0b0c0b283ed134944060c38183147524ce499818910e5438e020808484fb06e40da827d20ad03a6074813aa15712c484cc3fb110541f60b883a4a0eb05dc40c506b8ace187a827c03d010940f61f8904ea077007c81d4d3d843641f469e503b806a0c4a819c3e303ee438a80dc1610351402e39c86b4a00705c411881b29ff7004400b87d29f330b548444f8b80d201ac1384f69847206e22a1d1430bf2150a6bac0dd1d36021a30cc3dd0829134e30c84d309ae0b8484446739aea19ca4b5c3fb072d25a67b4896b092a25a27bfca6b14fa125c4b94f69894612745324f3d8cb2211a79cc43308b9175e73585d70b553cae2108c5f0332323c05c8303042205ac01c4f1fa00a41d277fc06308753b96284913c8d2b085c34a4b49974e16ec5a44ed385a20fcc2424ecd80ce48b275bc0a1013a082c4144eb18ae22f52757c15b0815) (ReplayFast.packedGroup 6 0x11fc7228dd1024b0d148f640178a06005c72085771c7201ac07a8e35012e0e9401683db0e8a0e1c1668e4509b2393c092840307fa131472444d9a3b61362166c3870aee38e43a282cd1c760f6c00b8e4100d603d471a8097074a0ffc1fc84011c9a391c727815709721b0412687d123be36ac0e084d99c7e0adc71e43878aee38e43a282cd1c7603d471a80f90eb239141ff83f90802393426c8e471c9e055c25c859b070e285a3acc77b1c9215dc71c8745059a38ec1ed806b01ea38d404b83a50eb2393c20183fd098b3934723815723ca13123acc16507b603d471a83a5003e04642ae86f11dfa41ec0ab87591c9a0b241fd8e468ef71d141668e3b07b6005c72085771c7203d471a83a5005a0fcc09283f51c8a393c726855d02ae3bf23a2d1731c92046c6a68daa859b005c72082cd1c7e09e48e342cd87b615dc71c806b01ea38d404b83a523521b043bd824d059a393c3a283f91c8a15748e8803303d11d661ed83250f6a0ce480d474581ea38d404b83a507b615dc71c806b0d820934166803303d20e1e7238e4f07b6025c1d2806b0d8209348d4877b0b2232441c384b91c9a0ffc722855d0b990e1e1ed8035003e0e241c382c9058a0e847228e4306a60c4a166c3db0066100420183fd1c8a393472384b9059223aa00bc5771c7201ac07a8e35012e0e940198155002e09a428183db0802100c1fe86c11c8a3934723824d09720b2414c82cd0711140e016874484d3009c016917301aa0fdc724401781ea38d42bb8e39004e00b4727801722e6035472483f307ea0fc47228e4d1c8e12e413442cd8b2207a471d42699a7e1f643e740179c9e03d471a81550aee38e40358097074a1d6438291a9080a445484687792222140c722855d20ee326c1958e430672005c16682cb0fa606b41348e511c7e1a3c6d587b7068a02043248e4b0ca626f2281c0f51c6a055401a8027005a11fc2398e4d1c9619b43e78503096212e47248e4717ea106c7f847598c8203d471a80f901ee00cc5fc8bf70c3e14c40f487a08e0b03dc07a83ef07da393480b8e448aef1c143ac45738ae615dc30f48eba3ee0e22444cbf717f219048354759806606ca1d2c759042600cc0d98759074a393c11388ea874b1d64109803307491d6671c82171c7a088c241c2bb1c8111f619c851107c21d748f3446982b6055c0ae8e331c6a2224720432f8a223dfa0b9cbf917ee11f4726817302ea11a472585111c9e05c471d822101320f8c8b9803700420cbc19b8eb106720d847218dab00ce1d64657843520ae120c7198d0702b64344733475987c6101c7238ec32416166c1628758865f393c71d83f9065e391c2d9859b203614441a68b008f7b0f8c1f683e91c92391472380a30f79483e1f18227222948360e0889ea41745cc2038e471d860f742095209a41238e42fa91db1c79482602182c307da0cf42aa832520f61aac888806d092217d471e80dd0386021471b8d070e4209ec7209003238e47cc71d52079ac238e2902d08d10c1480e7338e42a3eb088c009517381be267a871cbd51c8541f619d8286a02317bc7274d4d81ba47d2672c0dd133f046c6d548eba3c2390246ec57103691f663bc87408f5f0fb41f78e4508da39323d0c2991c751bb60088e3b065615546b046cf84ca06ca35dc3dd058a0e1208dc7a11c8a237472786cf11ba393c4888e4b02360f7c120c5ef1c91046e1b68e43048238e446e8e4f20fa239435d87431c66423408d8265232e1bb471b47a186c20242376c161034e06f4367c5f11c79172672783e301c2155410980d306621bb4719806902b2004c71c82310ae638ec6a6877b0b9a17442cd866d1c8e3934657846d0b91004e0ac806904ce003488a90ed22ce004c0d6400d801a003c367468981c2084c11b82331c7238ec8ec91db1c6e38bc80886888ddb0ccc3d045e78132059437088eb1c6e07040478daa8b933394725858120e5124e109822b045a38e4720816504ce06b484d87d8823f393c1f683ef07d239147268e4708da392c55b846d06623c0c80a8ea30a12160457785c9133e2c545cf849316dd032e719815b1c9a054c71a855502ca392c08f8e41045a38f411d8e4f0c82034c06780cb17f22fdc24583330bce474c723859b0f5e38dc0b6803901f6159208fc21302b2099c0d686ed0ada047c80dcff51b55179e0e685e722e506a62aa8e4b0426015c0318dab1c6e341c06f834d21c61a8485c81a91c7608c471c81bf203506a671b8555039a06a471c822b1c7a480610581ed0386271a8ffce3305063902123c21503da091a0d4c163043a06fc0d451fb8dba38ca64cc15b02ae32628fcc3591c9147de2c881e8a3eb17d471e51f38132087c88a51f182b238fc13d8e32a3db11bc725507d8426085410b821b1c7638e483e8e4ea24f06f40b0821701c2100c1fe8e4d1c8e026c1ef806d23ca24bc3a19111211a44540d3815b02ae099464cce33180638d25dace3d0386038410d8d61048e07b471d46bb848238e410b806d12220db47258e430586465c7fe80911c6e00ec1b98161037a39241ef80e1176a1aec3a1908d034e099c64c424191ba393c11c856b048206d246ed1ed1c7a3ff41b68e4307da01bc01180551c6e237471c89110122392c19c837311ca392439e911101c2449c3ad841508320e8476185111c9a0fec84489410b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e407f8e4f047639040ac80b081ff03e40038e35002239342678e47096203d471c80031c8a005c71983a50aba004c67d8e410b3608cc71d40f981a6004472680171c66038c05e917319ca392471e81ad045e08a40908e4f1c761b3466180f881eb03d40038e3501fa03ec44440f9800e38d40018e450962133c3348e4681eb03d41158e3d19ca005c71982371c8205641188e3b013203fa07ac0071c6a03f401a801f004e00b40198bf917ee06cc0da856721b501a6013802d22e603541fa8e48802300cc07c8e3900d208dc36780f91c7201a411b80171c66056c0018e45000e38d407e80fb074a038c0198bf917ee248436a907b01ea43b404c809b002238ec723832b0aaa38140dd85a9050a187a07ac03301e901a607c8e39006604640348ce51c7a08ac07ac0f50aaa06d2034ce4104fa000c72280e3002e38cc08c89210daa41ec87780f91c72056c0038e3501f601a41d2803321da47cc0088e3b065608c42aa8ccd037509f60018e4501c6005c719811912421b5483d90ef01f238e40ad8069074a09f487691f30dd909f60038e3501fa2fe45fb8ce51c7a08ac13e855501e9046607c8e3904ca005c00184f5000e38d407e80331d3a06da07cc0f91c7a000c72281191c9e157416680171c660a4426c80f4859b005c71980e3045208b471d8e4104ce0e0449042918006391408c8e4f0aba03e471e80171c660e94134c0130905046607c8e3d002e38cc0ad83a501c608bc134811909b243b208cc0330132026c71d81191c8d03e607c899e824b15748ed80be81f3339400b8e3302b6000c72283a50066070405f855d1c9e03e404c809b1c76391c08ec2350233169c0f440f9802e38cc1d2815b1c7e038c14890ec817f30ac7fd832a800f001c07c8e4f004e00b4117826901aa03e472780171c66054c04b80031c8a01a41d283db07fa0fdc3608e471c9241ec16491e50645001e00b8e33000e38e405f8119004e00b40928e3d19ca0472092c3db01a9046609280f9800e38e400b8e3302a6025c0018e45074a15741f68119092638f4672838701f236ac13382cd1c81124e08c80031c8a001c71c855d002e38cc11484931c7504660018e45000e38e42ae80171c66046467280f509b238f208cc0031c8a0fb40038e390aba005c7198153012e01a41d291a90d82423483d85731c7a476c08c4573802e38cc0038e3901f2136671f8267056e390207cc00309b2391207ac0031c8a005c71980e3004e00b48b980d51c920fd41f88e4d0f9a391a003c033000e03d467288111c7903d609a800701ea00cc07c811c81eb000c722801700660fb4727823901ea06ea003c033000e08dc8f081b2800f1d14720856b000e000c7228e4f09b30fb408ec0171c66025c0a980e3074a43b2003c26520061e82001c007002e38cc001811c859b08b41198e3d1c7633940e08efc800715c4001429184ce44c20d6c0171c66009c0168290800700d40d68337000647e2148cb711c8249841338e38800700d40d683370672005c719840722e60a44726846d059a36ac6838003018a054c71a83531c86399c355875d082a0e844318ec2898b010c8b988c1082a391c1d08862800700d41488e4d08da005c1668dab1a0e45cc71980e322a2000c2b683e30d4e393c7338fc11c850b3601a81ad09890a468b980171c66056c1f0899f000700d40d683370672005c71983a501c60a448a8893b0ada000c4474291806a06b419b80170aed06b60038265002e38cc01980d30376047671c80bf84ce003672082b91c7d001e00b8e33074a038c00383db07fe0fe41f98e4d1c8e39240ad809b22e643b2003c0071c9202fc5fc8bf71cad001e01a80bf066e155400b83a522e60034726846d1c96046c6d582cd023a341c1a68e3d0da615b4148908d0d4e38e4042800703590b360068e4d08da392c00b83a5023a1b4c2b68d07211a0d3435382cd0aea38e2006d173006a02fc19b85550872005c71983a501c62fe45fb815b07c243b404b800d1c6a38e407d8572817f005c26c856d0d4e046c6d580bf1c720a4471e83591c920b342bbc35d1a0d0b366728e671d62390a148c033052208ac16640bf823636ac26c856d0d4e1b4c8468339074a15d42bb8e3d017e0a422bbc01706ba0d641a98d0724063922281c503010d15d60e0920d0a07001c0d344d9802e38cc26c815b1c9a046c6d5811d802e38cc071846d1a0e047226cc0171c66038c0904291802e38cc03483a501c600d4281822b045a08a471c8e411c76056404c8291222a45cc7248359066e155442d8381a1362182166c7bd1c9e15d40da40ff874a038c01990ed01f309940db40f584b203fa00bc0f51c6a005c07c81259c9e08ec11a87a11c8103e607a8e35002e03e471e822d1c8208a43d040f9824a38e471f80f701f200cc13d8889036d049600f81250382476c6d583811c89049667281251c9a0fbc166899e898b0d8419b438799ca15743708ff71c6d0b36166806b01ea38d404b83a5222a44448d4908d070e39142ae8119947204621c3c2cd01ea38d404b83a5002e034c07c80f7006a2fe45fb8387067215921c3d22f1d9a155402190e2824b1c14672899f059a01ac07a8e35012e0e9488a847f1c8a04948eb42cd802e034c07a8e35074a009c01680bd02ae05547268e411666046c64982371c9e36ac71e8e390382) (ReplayFast.packedGroup 6 0x177c3b140fb801211b472240698012391423f8e4d001b0f841f790111c91002608c80fb001201a4006412584ca000c08b91fa80130024724811b1b5647bc67280171c72085c0e081250bde393c2c2833f1c8606ac378872f1d1a391c8e8903c824b1574808411987ca0fac7238e4d001239241fa811b1b56046419c833f23aa108a08cc0091c9247bc00b8e39042e046c6d581c119ca374480840fba3de005c71c821719ca03ec72783ed024903ee1208009863647bc00b8e39042e046c6d581c119ca089407d834307be393c0048e3b014208d406a80711c6605943f2807e8013005c71c811b1b5647bc0e0821707be33941a185850aaa0894727831b01f60024720823b023205947198bc1013e028c71a8e4702ae0b24726867b08de448407e85910e9604dc1c4416597f22fdc0a983cd1c69046600b8e3901320f7c08d8dab068647bc10b81c119ca01fe033857e8013005c71c816501320f7c08d8dab068647bc10b81c119ca019c2bf83df023636ac1a191ef002e38e410b81c100d2069c37890b90d4248340048bfa80d305641164017a3de01fc11c8017047e17da00bc07f046238ec11c8e4f23de339408d8dab002e0ce408c8e3702e238fc1ac836f06ca39147258e43241201a20b8c2130472393c1188e3b046e39040b88ce503b645bc04c8ce5023636ac03387470f0a0aac2e741db8472393c1f681af86b239120b8c11b1b56339419c809900ce000c2c8859b1c8e40f47218043010e1a8471f85011c6605643c283ed1c8a108478141198082070c04386a90e12091a00bc07f046238ec11c8e4f23de2fe45fb80171c8a15c45fa876305ba391c2d9859b0232301c5aa8c651c7d046671d823f023636ac71b820b0386046200bc07f046238ec04c82371c8208e4727821323de339408d8dab00ce0fb400b81711c8e40f416a83bb1fd616444618313239a018c8d48e370dfa076a0b8c07f046238ec11c8e4f002e47bc6728171049238da0b8c169126d005e08d8dab1c860cfc00b807f046238ec8f7823f02e2301c9008e3682e3046c6d58e43067e010c00b807f0472393c1f682311c76026411b8e410426034c8f78171038638dc71f80690ca636fc211417199ca046c6d591f11d99005e03f82391c9e0fb41188e3b013208dc720821323de339408d8dab0aaa159c0d781711c8e09a4721804305860cfc00b8c1884d32adc81e41719c9e38ec04c823f023636ac1bc859b059216cc00b89ef067e390c49b8e37041604660f689d4802f15541f68ce5023636ac033800317f22fdc0e18e371c7e24dc721833f24120c947259111002e44540ac8e3280ff01cc8f78ce5023636ac033807f1c9242fc723809b02e2391408c83e50592070c2f78e371c7e393c6a287211b5e09ec10d85551c8238cc0ac869682e301fc724807307e60354018857106b22fd208cc07f1c9201cc1bc81191c9a0fd44a080d51c7617bc727859b0bde16bc425411980fe39248f780030bde393c08c821b19ca046c6d5806718521c0c090c21b04950466090815b23f501fe8f7811b1b562fe45fb81191c8a0f7c0b885550ad615bc2b38e4f043609a413e81c31c6e38fc8f187211b5e09ec2e885cd1c8209cc71985910cda187c0ac8e4d00fe391c1fd84cb247d09f6672811b1b5606ec01d8009008601043da8e431c6e1d0c2a881690e1247ac0ca4269823636ac35090a7065105c608c8e4523de08fc08d8dab1a8a38dc02081c303761aa43848bb5036a05c441b41198ae20462133ce4104ce47ea117c04306922302116c265239238ca0ddc34323d106b61a6851117b247a20b9c5f3010d03ee7228e3901f638dc8938e4f044a267a07dc21700da45cc1ed91d91c9e0ff42018e471c9a026c16491e52146000c0ad8e33023636ac497874320f6423435580fb0a0505c672783fd1c8e100c72691e50592026c036917307b605c471d821521463264090c15b02ba47fa08cc837080205cc46e40ff8922000c68391791c7d03f60e0821719ca000c8aa9167011215d468380fb84ca1b7207ccce5083103167218043069a07044608e470d561d7435090cb069a12440e0800307f21d8c5ea8e4308fa393423f8e331a0e03148a8892d183d03160628153098a38d207ace3302b2462a034c3ed1c96086c672834500d238ec04c80f51c72476c6e840f59c960d143908c071c8209ec7198d0702b237fa034c21b19ca01a46b091db1c7102c6295855280d30d146e89206802f1b742358475228100461698fc0800f000c017801d0062028c72383e51c8a15a41ac889880072fe45fb8035000639140038e3501f603f400883db07da0fac1f283df1c9e39347238e49099e49a42d2861f0cea3fb2008c027005a004472680b1002e3ffc72740178162004472680f91c7a005c71980f51c7201a41d280031c8a157413440f98006391407a8e39002239340588027005a046c1688dab044a3922058c0f51c72000c72280171c660e9405880ff01f2393c2ae80131c8208b41198e3d1c76476c3448e2f1c921bc483d8d3f20ee391c7f58e4281ff034c07a8e39002239340018e45002e38cc07180bd22e633947248e3d035a08bc11481211c9e38ec369855d240903e607a8e39002e38cc1d280e3047608d47208e3b02b2099c69440b181ea38e40088e4d000e38d400b8e33074a038c2678e470136)) (q (ReplayFast.packedGroup 6 0x2ad2369c3df20f91b3e85986f88d83035c82746bf84aa082234bc03d221d1a260948eae86e30dc489d46838c7a463a33ac5bd1f650e6600f83988cd316e486246398b763b222f9c5bd1b65179e15890a48bb313c47784133892204ca22bc65b08ad17462da8edc8767137c1d945cf84ae3eea27fc4ff0815172602f90408b8b07bc4a445b380ba0b541e183128b5308d42d38c46851f183c14745a582ba19b435f40f981f238b41a28341067a386a07cc0f90b4a0d2c1a38e248b4b3ef41a68e1881f303e47df458590ea3e9a299c10f021a14ca2bfc4e505da125466e45778a2612f42b9c40706f246fa2b7c4ab05ae24322b2c51d0a4e1a0a2b1c633205d140e1ae88da89b3176c6a044c582d64432249c50b17d1120e12a9193176111f62788dc88393068c0e44475836205ea234c4e71f1110561988641085a12121bec51d0b7640241be44018a3a0df207cc0f91f890f3622782e51eb21ee445487b6874b06f480943899aaa0e4c06a43878b12052a1a7c4ef08b909ce22c827285b7096c16d4271891603b488c41c78cb636320e2c9c7069e28d4080885510b2411c388870b0dea1e4c38b85870b02292c52681870a3a068c31981c7038a430c2b1827104da086406e83ed02b2439a1a7c34f208a12ac0808a45070e29221a7c5870b02292c52685b5149e19641a789c6851b18e48228295073e3504157858108de0a34144825722690e1e271900687030f8c745434f8202061c13187110f1a23142dd908b14850ca6255904484d309a434042d7885a32ec22e8061062600d416b82d505a6122c8bc86dd106600943ff43258c5a224216ec1870e550b3667a85ad05462a32155c43519190a461ef8414850b0124177900b015909fe251904284fb1cec2d842758ad63da2134c2bf17fa19fa09bc3fb026d099e133826913f509ce0308ed5062909a66ac826705ce27aa133c9271ab109262ea8d4084830d6455a423781ce24a2118c1bb07be3b5a116c05f12ed08962dd85b71751082e2ea8cf483b700dc0f081e7046a221a0d7c495187d06ae2dd85b5165d06a632c8664834f176413f41718616376a0b2c187143504de16a9268824b0fc41df839a824326b48c1411f8146046e1fd80d482333b8c75681271c1103fe70580ff1cee04b46e640ff825604a46dd40fd931a264424a899481f7095415f40f99c5a0d2471340f5885a45a2065d0c7054e04d464a8d14818b117c1b187e681130b940be8c8480d30bec3f34017a0da41745af40138ab6457a007c3e102ba1e12006c23b01a900260298bc8800f017421d400380123914001800707fe11a47264007801a39240048e4500ea046c6d591ef002e38e40e08ce5001e39046708e3b000e155471790b90d42004c2398e4b01fe1712009c11b1b5647bc00b8e390382003472480091c8a01d40078e4119c238ec00385551c5e42e435080131c860cc40018e3302a6056c71a8e4d013e11dc23680d50352032a003c003001a39240048e45023636ac8f780171c72070467280071c66056c726846d1c96341c1a6808917aa0312003c00d1c92001c0048e45002e38e48f7811b1b5611cc23f8e4b1c9a0d3428880fd0eb603e2007c003001201a47224003801a392400380091c8a01d48f780171c72085c08d8dab0382339400180fb1c7603d472180430692004c76686a10136003c85c8e47034e0fe41328ce104cd03d607d8e3b0142003472480070012391403a91ef002e38e410b811b1b56339403382d301ea445404d8e4707f2338406a8e41046a17240048e450136391c1fc8bd481eb03ec71d80a1001a39240048e4500ea47bc07a8119066e338406a8e41046a172208cc11b1b56019c8f78ce5002e38e410b80091c8a0fe472381c107fe393469a916e81f700347248007001239148f780171c72085c08d8dab0382339403380991dfa44542aa91550026390c16980f5111a34f472740f5823636ac8f780171c7207040068e4922aa004c72180091c8a0ce41a880fc8027010c1a491e8801b17bc0048e4507e601d408d8dab23de005c71c81c119ca03ec07a8ce11c7604642aa834f1c86010c006874b22aa459c04181251285003600980091c8a0fcc08c8555066e0b040068e471c9e01d407d80f519c238ec2cd8007070a0e8455a4119801a391c72780091c8a0fcc03a80fb01ea338471d859b002e38e400391ef042e046c6d581c1109e38ba07dd1ef002e38e410b8ce5001a391c08d8dab00ce393c61487030382048207ace4100d305640ae91ca802700240d7400d8012391403480091c8a1554198800d1c820024722800723de339400b8e39042e004c719847b05b20fcc5fc8bf70aca000c36e82751c7d00360048e4507e6001c03a811b1b5647bc00b8e39038233946708e3b06b21d8c2aa82691c5e179c72190b900861a84906834b1c9611cc2368e3302b63932003c0091c8a003472480070232393c1f48e4700d30d643b1400d801a39348f780171c72085c672811b1b56070403480fb01ea39040048e4500ea0f8c1ee8e4f1c8e028c59941198012391403a800707b647bc00b8e39042e339408d8dab038201a407d80f51c82338408f4007801a39348f780171c72085c672811b1b56070403480fb01ea39040048e4500ea001c59940fb8012391403a87af1c9e03ec72683e107ce39247238357217e) (q (ReplayFast.packedGroup 6 0x21343f780130e06245c068883510721a6c316882a805301ec2c48073005601ec08a87e500ea019400d80291082065c4228e310d7e18ac7ac851d0b8207343dc87bf0f6e412c4e087930abe1584150825d05361a3c075818b0596022a03ac8250a8616244204073822a01ec01580730b1218b432587b92096006c0148841032e3cdc41283190e063b1a039c02b00f60454316864b0f72124425480732096006c01488351082065c79b8825063211a4418407380f612a401581150c5a192c3dc87612096099419c807500e601c4037802700361f9441a81330fde044414b810902323aa473b8ea71d4236ec748826107be045c02780e1042e3b32099c49105ca0c0441884e7089a04243f7411580562132067c17d16f101ee416802b80f600ac08a80cf00e201bc013801b095e0a5c08880fe819f00ac06781158c4a375c81b4107821238aa068c64500ea01cc038848b0c3a0a9414740cf8c8a01d40398071095e340c2458e730c3a267a03dc02b0ff101e627a85c10cf900ae03d802b0ab6033c26d883d052e207448c80791002201409984f30ffa034441084f70c52325c6f583a71645034621382af073e13d47f1820b102d01ee2ad802b052e01e448c80cf09b620f4068807b11da13cc45c81150a1e041a08ac4a31bba16dc12488e680f7125c0848f150e42241a03cc4ed019d00ae2ad80cf0cc6136c41e8dd701a201cc038806f00ca00ac013801b0392246408881450dd613cc276839704d60a2444b88ed119a241c0848dbb1d2239dc755807b00f206840ce8115022e0dea144c0d100560e5c038806f0036009c48c811101fe124403a82891f961ee43e0904b0ec21e0c7f9851509ea123c212844710be1624241428980e201bc07f849110f622040848c751d5639f425c85148393156c067866309b6034401589191002207427984ed0ffa0e5c0e4426b81a209aa0e4c805107a375c06886eb03921fd4135c107123e143a0e4c4951f961ee43e087610f061f8c7368518819f250c0674103837a2f1a067c83d0efe119c06788011042040c27a84f703921fd440284351025040e314864c819f119c3bf883d00e601c4251810311e609fc3dc87c120961e0c0678d1512021454151887b09ca0a2445c82bd114e0c647f9885e819f040c3bf88f30392033c43d4103907a119c3bf807500e2040c13586290c9a13d427b81c90d3a2202083c07500e601c408342a585720a4a135c83d09c6128c44d81c90a2a042463a41c980ea01cc03884f5020f25043228cd5057209aa081c83d09c6119c251877f0c5a3f2c32687b90f7e1edc3e087610dea1c5c3c1851907c2033c152810702060722083c11702ba2252081c7ed067201942138d0d0fc61a3c0818107116e0b1c2938565081e1d320e4c7ed07c213d403a807100ca243c28284350ef2123c202864100f603840e4893e819f0a9c067469d886a156c24740cf907a119c25184f71f961edc38b84f5019e1dfc13282b50c5a01bc137882310b605047b98c670d39208e132829688cf208c15e88ed103a009c00d8111114e042423348238efe01cc038806f1046225c14482bb114e35f2411c94d019e01cc13282a7056a3d240d1858312711dfe41e882311da235440e84e3092e18f448b890711460aec3bf86809147375c039806f003600a44518d7c91ab208c41e88ed09c6207424b82b90c7a245c34089070eff13d428a877f0ec241e2411c8ff0572235441e849509c618f441149139cd2145246acdd700e601c446a887b0c7e442414948d5907a20042518fcb0f821e0c31e89170d02235427a8ce891ff20f46eb807500e2247c47f880110f6128c7e587c10f0618f448b88d509ba145427a848f0c0e199247fc83d092a138c039806f0ab6229c6be82bb1047193c34088230f811a7603a80730d3a0a9c47f86411fa90a960d082a504d9204e03a8071091e190434e881288cf01cc0378467122636dc0de8db8922706fc0e18e8e914f375c00d80291147303c332446780e601bc7408db503823a0a03ec07d00ea01c441e84670ab613d4489848f11461fe421a9095114d267e157829292ef42e4350920c908b21142c1882c916f22dc2c1893e817b02f4042457f8b7615fa4a4c5bb0a3a2d024a1c4a90e05250603a807300e20a3c66a493788b24492496cf590a3a420a494c1c31be1249e82a82688ed319743b449218bc2415467a48eb8ebe0ed61da859c91bb075c5c948c5813e0352460cb8109ee2e5244cc67d0569132e26583fb22c502be1ee83a90826468c057488f86fe1be2219c43308c50bce221804d05e522263ef820c910f0f8c20c487580b6065a430c53903be16b242dcea51c0121660508dc490ab2b6c59082eb167d151628e81870a89213e80f90811919212e63886489067015c18b48118cfe2ff434047d9a01a1f523e9c099042a44523e7c0b91dcd1f363e68b430b7e2a0a3e6c5bd0b76297a3ded0f3150616e45d347b5830e3f6478c47af87fa220a3d0c39118191dee08487208eb344e401c85390ffd1d1e1fe83968e8b36f40958e788e87085c070919103823a6a398c5b522d91b2e03185510d951cbe06b8d968e4336a482f470596b216d45ae422382123ad210fc223043e3cfa381c55b1bbd11a62dd84688dfb138c7c846f989be3202378c3e30e610e6601983988ddb0f946e546e186ae) (ReplayFast.packedGroup 6 0x2b7c2dd91bb0e55112e26f84270896097a243c065090e176c326866b0c6a128c4c184f10c4a06a482485b5054e128c31486391e4225fa31ac63515f919ae54b84a312e919363428b048bb7193482187b71f9e176c153866b0c6a396c14e82a720861ee44e08b791ece0a6c0be868d148d176e54c8f21152e410c3db8fcf0f7218a454a85db09ee388446f8b230b821a7451a464d89e218940d48065161a2a845828b170c5a16d428f86490f721eb421290fd09ba3c8457d4487890e193437a91890c6a45c424a89e48deb121c32690430f6e3f3c153866b0c6a396c37a84ed20861edc7e782a70c6a396c37a80cb8f72270421a80ca8deb45c44f3466b920213d415390430f6e3f3c3dc89c115fa396c3358af28d3b101c718464d80ca2c345778f5f030e27ca243c0651542453482187c10f0618a454b8a930c9a33b427a8a9509da319c21a848722791a360e686be8d0b128c4c5466b89da210c6334635a2e227a2243c4af1806123424383330ec5041e24e8106853b0a9c7e79149207e13d431a829c8c7313dc7434635826a22ba319cced15f901f6279807c8c4f412c7f945478a3e16f439187250f161bfc3cd85470be60eac2d040658bf20192307c4e515bd0f3628e862b079917e632b88028bc318f4628459f83ae167a2edca9709ba2a522ecd0fb14a117263c387950b3d13a621684e88aff0aec28a456585ca33222b0c189138d157e52484dd148d156e0b68e9489ab07dc4e344338d061352009c0130865155e00988588a7f004c462453380261d62293c0130b91145600988108a0b004c299438980260e22134c01304d109f6009827c823f004c08f44e9802623820d3c013034d1356009892089a7004c85f40078026001a263c0131dfd0036009800c897b004c2ab44838026436a234c01318d1119e00988fa889b004c79c443b8026415220dc0130bc1103e0098bfc880b004c6aa43bd802610ea1d3c01309a90e3600991288717004c89c437b80263172168c01308350b3600985d88597004c8fe42c780263382159c01319250a960098c5e851f004c612428980260b42135c01316650726009902881ab004c06a4039802600e20d7c5372141062e176897a80cb004c032863d0a12362c341910a830b004c2768d89035218042499055189504ce2de84c6823716ec2da8adc823335bc2fd8c3e822f14241cf411589ce0bb42bf85f90bf61e3c342407588d231ea032c06500ea195c8454075822a045c5738a4500ea2b9208bc013022e1a0c08c8495116a248208cc0130d0622ac4904117822a045c5788af3148e16f40c490d312fd045e0328115022e2c2c52881890b7a137c3954117884e045c08c85bd00f6092451a90e10a7e3d7a08cc4df084e1f2c3d58d790eea1e0c3dd82e520a2342408c857709ea206c1cf8a9a82332bfc26c8a96822f004c32b84f30cca180481288ad1496045c2dc8b090baa22cc33e85ab0bce046a08bc4df084e31f40848982822b004c3b7811681ff004c3b782550baa03fc2fb900f083a0ef482a81150b5501d62de807481ff004c6c486010c0a095462588b30bae3362068c1e9221a08cc33f407d81720f2c0a883791ff101ee2de85b5149d01e62798f3c80eb0624864872a80cb004c03a863500ca01e456e8ad511422b4c56c807b15220a54157826880f7137c213807b0b022b6a03dc5b50a3e01ec31980ff0b8240b4151811880f301d4032807915ce2bac38089e480f301d4032818b00fa0bb42dd80d113de01e454e8295208a0abc24880fb0c7206145274079884e01e4099418b89ce2bcc58484270b6e0dfc0c584f51e62148c03d87731e662a620c5c81b073e2c1c54c807b8a46062a032c0130c6a18842ea8d8918963d6c158806500f60b44718407b8466195c0bc807b20e9062e31987a317da1e64847407d80fa2bda099c581161d01e628e86330d1901965e68065116501d603c807515a5046628f87a30e4603fc2cd829a81ff1e8c34787990f0e167c28b81cd03ae05f435f8a4280eb004c56a84df15b2228456f858f0e5203fc56e85b500ea18b454882b30d06035207fc01310361ca455b916119c101e607f858f0c76176c40d87291a820ac408c807915c62be454a862d0afe2bc203cc01300f2229408bc683124101e608b85db1a8218ec03c8a9d0c5a15fc58041198a62444c8b08ff102320e5a08bcb150a3e109c176875f00f21e1c313868e81ff2bcc5738b0b09c2109c08b8b0906fe04cc58385db1036350407f84f5153212f462987708267109c58585230c5603fc7a0411795e6175412481170c7614c440d91130e5225ac7f882b1023300dc7c941178baa2c1c5858249153218b457380ff084e41443dc89c10f5a146c16641158c1a312a07fce2315f903ae009892681a30bb41bf866b215a23aa045c4951bb901e61bf82ed00f101f617684e71f2901e6335807911d501ee307916309962f4203ac1af15ad01ce5769107161501be037861e80e313a46d184d300df004c39d40658a6e25aa015c2fb069d00a600980b9063209442798151118a1074738838d07162d3c01990668027004c6ea807c804f0b0c177401b85861c32009c02b105a004c013801b12860442009c02b105a1fbc0098029095220d441e84e300561fbc42681091e2900a6038806f057a03fa009c02900260dbc03d40138056)))) (q (q (ReplayFast.packedGroup 6 0x14ba23ac25708e914be323888f0c8e14bc1088623012212bc38386ea8a5f239c2208647095e14bc0a581e71e5618fc0da84bd012214ea2f3c2af0c7e09a2220c647111e110228dd0071fba3772220c8e70c8e14bc22086bf0bce0e1a220c8e7088215ec4008a37102111062208623133e403c0a68bb088831104323888e888315ec3ba844511ce18b432588111aca1ee452a877f0ec228d417284410a35267e3238386872713b41c98389054a077410445e78bce07a2473c6470cb2200c0588623070e16240e385d5152638c4473472f9df61cba473c0b10a56408c80c88830bd6267c0f088e694af191430f848b04f2009251aca3514aa1f8c52b85b714e52a8e6b088d4953f0eec2f78c90952f35846be4a938bde3fac6484a918b7616f44e448df8c52418c44887b91186237c2dd89c8918727442df89fa89ff056c27f4883918632440f080d3110501be32c806e951b273c27189ca94db125c506453b813a235429d47f7892a299a29dc7f71d6d00be01780310a75298e210837686ff269c1bf899494c316646f681bd1bf517262e485168bd317ac2f480d4827b18f4772850902791c9e0eb8d510dca1c9a51cca3921b920464088ddc94bf3c1c5a44a598842163a527c65702ee0342408c811112129365628aaf157e0454553494985da252251ec20b0baa28ee158868d8d1a38c251cc4dd09ca27da51aca550b7e16e43f18b2e8f9f13cc3e74073911a01ca09ecf030279287e5b38497172926b60fc90870cfd267e01180210bd617a40f083970b6126362f485aa837701040dd497f8c5626ca4a6c1a70b591ba653086e8902318ac31688108cdf19bc2e18e530fb51ba65a285bf1509154e3b186e90b5514de27781a882f31d8c0bc80370a6d062e4be818b13050c9619285528a6f14dc4a6413382662b642df8a4a911b22344bf8b6690cf0c94563485d9cb2219c42e497f85ce0bac5a1488d85d20bac5924121824226f20bcc337111a1d8c0698178929b452c2d549438c7a17a48744941909221d4287848e927f26f45b5849717350e4e1c98506905b20c441a8c39105924e6244835d091d24a65ac82e71669249e17482eb163924867c0891f9092122248cc97f131613dc4c04917a02a446401a8f1e921f416401a839c912f257444b8962920f00d418a48ff91fe258c24f895a91ff12942508a2291f713c4279830e91e7457435c4275a00609d446148e191c237a2476d06f1aba0afa475cf5302563b3a473c0b1077a2b3a470cf4d06863d4246ac8d51d8a379c0e08f2691ab3d1c4948f16919b379c79d83431e69231603083148497085c12548b99e2639740f98f3e916f0ac425e48ad915a37bc1a08dec915b0d141a68f60915737c47b183431ec9092e06e81c10107092c8e78082876b0ed428b4003807e00f400146e78dee1b6c19d86e68b0b16144558ec11c1122ae774833b1c0521d606982b48a831ec43c682eb0a8217f46b747758cb613b462a446988d21dd20d6c3e103591eb643a875e8aa73dec555451b8f5a146c2a9407da0be1f8c080807c914f147c68888750a2d221e2798886914b139444848a39b3e0352418c831219a137c5ba489b9b4622f244cc0df0109189e31387b8912f255c03a8954912b34747b485f6911f13c4443c5890fd920960e0882491030ccc2c7487b8b7e139c173811890eb05f41728844822b125408a485f8cb640c242dc0e1110d171606b85c48f2b114c3ca4399806a0e6242cc065161901a621880688aef13742bb43a5842e0e9216fc03505bd15be31b856e835b037c0d6438184360e02118c343046108de09682368aeb085c2ba484da12641d234ac1c10d2921168da91170795210e7e88fb490830bac174898c907f2da42718b96826f009480a8137091d20f655584e3157520e653c84e314cd20b65bb882c906b1efc41a81d716ed20d60eb882c906343345ac482d9fde2d72415ccf50a1a10ea03ec2e500f90fde1fa83f71131209610b8d74904718b43158ac290433c345c9481d89120d44247481b883633d22eccf97163e13845a845af8bb216bc59a481796d212744dc481396da12545ce4811957a12545564805a38a469a400c801154a139c554480189ca138c551413d886a04f475e47fd806a10dc88c45a587de16923fcc7f9147616d451e47f98b7216f456247f5a1be299c2dc8b648fdf2bfc2728ada8fdb31640a544e98c4a13a23f2c109111d1f2e31681068f7f20fc53184df14d91e8e27891a48eb31d6459b84e716b51dee3bd89e68f2b03cc8924793943e138c504478f8dea00923bfca59092a29523bcc6451b4d1dd61c587fe8ee7191c0a54771883a03523acc4e309ca2c823a6c2f907191c7e2dd871e8e7700dc01181948e5335846a282088cd719ac5ac4721885a123a2d7c4e716b105e60bc85ae8e1b138c27389f8882b12a420a47038c4a187c330845e8deb066c367405380a6118a346c41f01a9046e346811b16111a76104887504191a3608d85b715b11a1631484dd09ee2c8a335c107135518d61cf84031a81183e278861d07160c1c63645338cb214ca2ecc4e509c62c7a243c0b506250a762438b0b153e019458c82a70c622c0c2ec862509e206a458a85b50c722be432d829d07a2183c3e445d996162bb427185d904aa019458c82a70c6a066418c81cd02fa2b2231acb0b0bb7) (q (ReplayFast.packedGroup 6 0x15da1f7c3ef0a6506460c886b68a9305a42a4477f830e28b23b8cb6f09c62e7a20fce31083e163a26fc771140a137c508477189ba280a0cfc1871df1059e0cf81668e9b061c3a6475f8312061c546474d83122752374c95505da255a346c189030e2542232c10d00dd1136254844d021e0c1c3f3438d9742138c5b9430b973613945a3402b80560e34185810f08c917362de85cc8d130a3c10645cd83123bda29bc53d10aa0bb429b440583ae10148bb457fa33e009a2b2c6590ac9152689a8d5d0bed14860d3868c8063007401883151ba5142e3b88d66889b1d3422644d1817212f68c9831887df0bec1c791be816f13cc05b8e6085ff07740cc426989e609842bf826885a300ac1c6426984d240943bf82be84d313cc81282610fee03aa049c50b09a101d6049862500ea13cc13483d11e4206a41308fe71dbe0b4417f8ff500ee0ae415e80251cd6447a168c4f31bb6052442483d907ae3fb480a872084d3024c312807504a713cc80741158332045418c4093812601d4279864710ca0a5c130857f116e09a2049c0750126094c15d8c330331094e049864703430a5c07d4107833a149a049c1a1020e0b44049807509e6191c129887505720aec00685f708420fba168c6470cd225a2129c07509e6191c14b877904a60b442c183ef895e352473142d180ea06840498771020e16d427986470a7a2b3432487b90f121e5c3af82e50b1e0f3c1688379105a4512083cad10a8625c40838a6885a30354168906084c3182c73a42018c8e07262a18968834301d481291430efe01d481291430c8e1de40d38ed3039103160628d84833b00dc73d40078f4e40ec00340758c8e14f403a808b1002232c12a84bc822b05ac06840758c8e14f403a84f101162004465825510061de430a8875001a38c4211836506de117203ac647102e0954100808b0ef205f415181150a7a18a48318fd31b821ee43db83ef0f12412c38b85170dd22934408907104c23dac7ed85491f1609bc0d0819d009a039429085cd0f3e43bc345868911d201d446442018a7a205c12a864701161de415182010b1e21042e08fd30229210612a8e3110c2107c163869c902f14f4400c19301151fde2f48ed28eff21d400682c70b5905d60db8d6102e919ae42f86050a5f069c70f41cf9c4214bc0e7463b9c3e32342e08eea84032adc88985d3032608042ffce6b1c62160c21145a59c52219a2ccc06515c1159629884828a8f15542c7453785d22ba229ac99313360b9c4c1418b9082062a23ac53508e910c63128536805710c4015451b844e1692202c1890a8d07e62168dac818b0cfc6b9408b8116101431a8f2b11460c3404584050c6a350412484d903f2146c1cd80c506f6297445e916d218220a2062c30d14ba03147e88ddd1122128c4bf451b89da360c1bd4405861a022c323840504aa1dbc25ec7790562106c25e8a3b0c76163a053c0a7086510160458325812610ca07ec3251bb9031609c8a79166a2dd45c988dd1bed022e18680c501fa022c202851b14021cc45a5451b844a45b45128a3109ca401c6ee8f95020212442b2440589e22d147d582250a35022e0628115018a259c07e830d168a2e5c5b48225011503f606280fd022a0e4e31288e6822b259c202811505ba280208ac393141e045451244058b76280459e8b27030e3afa1c9c5bb22d903f6062830d1f56196440185fe818b1664186864704aa1afc5d880b501fa189427888031e4206a430a860b0c261f7c8a98025054644b47e980330b8217dc1208fd50b1e03141b7836511a503f62028629061a191c1c9866b0fee03f48b888168cd7418c3dc866b0c5216ec452466b8f1219ac338917113f119c6273880087271664202825520c61edc7e78671072611147ef87f7092a1a148b889f68ce310143148671088a3f7c3fb8107132119c62cc83938ede0e4a335cb5d1f1e2812202c599061a101431284f10efe3c840d48a1d147225744fd8a2709463e12202c59917620b3c3b786bf04aa418c3db8fcf061a191c402866b0d0a225c47983931c0a235425786710b0608d40ec8e6b080923ce31489a3020e2d4246fcbeb1a4e070c65f48978c52191c5038817820e225a335c6290cd520462da85bb1e3227f2400c5bb0f391fde8b889f48eff13c431282550d7e2ec40d488031c0a0b3c47986d08dd328844fe811514151a167108f450d0919c62fb858306de2a8a2ccc30d0b3219c4374854322da2762338c5990ce243e4400830d21f21dfc3fb89ce8eff0c3431284f10efe418c3dc8789030e3a5c2a4810105ca1df2400d171139119c683187b90b320c3487c91710ce220422ccc30d0b321ba45158a8503063eac39545ff96d226e440b85fe8b330c3483187b9209616647f988008b33296c2cc862514f2139446f459994b6299c27385990bfe25b2473c4f10351237e278877f1c5103f6323849d01f9230e68c8f0e902327244e584e70f39203e2a18a2a900328744fd87f789ca237a3bfc1a914b91de614b82be82eb05d42d64773924e24a2338ca91118516663fb8a78815f036c057452f8b8219c2220c59914c2378a186c5890882191c29784910ee6195c839880f09e22fc465d810d061911a624f8468894b10b417e8779061911a625289b0861b0c3417e84688a5f11043b9852f0be2350229dc4f1003e043c768452f8af6) (ReplayFast.packedGroup 6 0x111e2ce8621088d167628284db108e02e485b802504aa03ec2c68e6f052a06cc935450589b6111432d884714f616743dc904b0a0a09722cec44514f6192c831864f0c56259c3ac8491129641ca2cbc65102a1144e32e85128ae707043964513a2da137a285cb6709c62e52262ca6b09c629f2232c319098a0662223c1c70f7d0ee6093872e86170e2c30843078b0e221a180c0b917610ade28f830084d309a415b8baf0bf21dd45b58b9b170e42544de42b784d20adc4478b6a856f09a431182b7038e2e1a15bc30715960a9c3188269084e2e6c15b8e5b09ee1f6c33989c10fc237e475d81cd0b2e0de45678bac84d32e6c1dc8b8704d20c2c32c880316d6109c12a8ba3060e2b2c49e8a2d0ef23c64151870b0e263f3c3b38e5b0dfa2ebc51e8b1087df061c2dd8e5e87731cec1858ba3127a19ac5a385bb09ce1bd2185cba3175a111c18583790efe09a487b82e507962472185c44717462eb42da826904aa0fbc3a98799187216740e685c1041a38c4052858f08422d1c48e830b07710fbe81583ee888f2eb45d18b9b1e422e1c2da830715960adc2fc8bae87df3c6451642b78c620a9c31c4269950e09a45a385bf06161c3c7f98a2c84d32e6c1f784470cb213cc5438307159624f462a8ba30b7a09a45d78631054e18e434f8b8709ea0aaa134c4f304c240941348c4b116608cc15b850a888f0fbc5438bad060e2b2c2dc87ab1aa240ac1538baf0aca3cdc5d143ef97361374271873b170d0c1e34c825f0e261e0c3b3830716d626f45cd893f09c641e42238c8b170e401c21282e5038e188c5d1891d0b6a213c5d643078d320c1c5cd900709ba3c845c34307973613c431289bd127a0fbc24884a11622372417c83070e3a4694322842d1976183c2328a5e87df1a643d8810f021a097c38987830bf22ebc32e84f10c4a24f47908b8709ee1df43b48513168e101c64783ef0ae62a1a3d8c4f1085a1da42314699927a1a645d787498836350234cc10122fe2dac2788cbb092210b42318b9b0e922e1c26e84f70d321da627886250efa2d1c1848ba30b6a1da23bec5b70ed306a45d64749a2fe1cee7908b6a8deb1dfc39540d19e5618d406889ad02d6228a367c1090ed21fca356c551061d177e2c380648bbb133c4b5456f8d5a02b22b5c62b1259149645688aa8393072440243bd9f6e0ef225dd0f113850ef65148183150506ce01180370cb23fd425d81b3077a00940cd912d229e15ac0ce43bd8d7201ac32d86570cb2008c01a803706f240541de87d70dce049429285f50bde025436886cf0e92451c18f855d0a363fb439f41b38cb6195c3ef81b7190e224c0d986c50aaa0c7c01286d11cd608e404c8379228e1d243eb806d0a1e146c39f44bb80463fd432d86570cb200d401b856b053a16040db86b90ade2a644ed8a9d15422a6c2da85c30c5e1d242f886d120d206f427d8815076a12ec54a456f80463fd401b81b70d7219642b78b0713da1c04587456f8cae19640d189ef13e6170c1538d6922f60c7a2b5c6610b0e1fb22b2c62304a5158e278856e8ac310b425586372042441417e892104e114160be808a89070a9c2b140038686000a23ac8cd1bca0d341a08de2874f161c1c34003800602121d2c2a7147d0e3e1d386dc85a3212c4b1429180da026c1f2911484b3085c0de8f748363468c148416182c20e940de91a0832b3de4533401380ea190c009406980c601745a74013802614f4034808b00c606742c1831280d31df403a853d002606542ef85dd00d10656087808b1196064c0cb85051c62160c0d88ab50af101a604588cb01a9004e7909025002614f42aa842d00d206541689035071e028446591b504b10e3e76f8625090601d2168c42d002601a481e8ef31dde1f9a0cac4211dbe3fd420e83a10bde17d43a486d1032a0de481e909124d2451c3eb86db0a4a0b041f6804918360caa0cac0250dea02e40c987e880d310b476f80130a7a01d423a80690ac2160c7388ff5032a066c3f4406989e202742168edf0a7a004c03a847505a212443128483071e01a22b0cedf0ac2160c2b585f71fea0af403b4561a02a14f42bc8583116217742f8926903320bec034873b22761adc37381870ac111d631280370b9e06c423a9269202a131e2ee857888eb00947389093032611d204ec09d01460f5212cc86b0a8645b4414401380ea14c48a1911309e2096401b802305aa0b347778012871f04047884259871e190c2989143222619642788625085a173c30f856504b2043c23184c701150e3e298914322260e3c21686251dbe1592379ce071c1a12e46ec46958aba1a52268c1930b12082e0b58819048629040c9820b02950d3e55884e315810c062da8f951df21ec4172817d0f36211211fc3010295072e0eb897281eb10b41a780f509de4474751871d1606288c4d78081172a0b9408081871d123a5c53e86f3039608fc268464194da288a198c3310c8209c224ec85509461274502485592ae12544ad41cf8f721edc3f08fcf039d0a4619d82909083432c85383eb23620ab23a2c1dd041d04a670b8745025a04a46e7482d803e241a40bc3411bf920468c089728fef3d341f58f548bdb169c2f640539fea0db402942e3886e0b8c854848e84c740e413147a791760f4a3cfcf9906ed15ce2dc8bac83f7109c6bc81fb1fc20b942b9457785ca))) (q (ReplayFast.packedGroup 6 0x2c6f485f51e8635f40b5c1f70e5d04b666883d0824f1b040a48e5c81570d14050c2c907ca3b5c360400b99a2333c0558de900163d4c09682451d21002e05080471cba02ac6f4803d01ae002c7a885ef0bea3d5c7a1821b0d6607ac0f781f71e7e082c78940c383d607bc0fb8f3f09a23c4a055c00b22ea3d42050c00b06de3d42005c00b008f333c66886ea803f333c66886648017002c0238f4b003e23ac016c36d1bd1007e0058ecf199e011c7a587571bd2049c7488cd10489002e0238f4b00161b74424801f1d2200b42398f53025a37a41aa8ff4805b397400588491d22011406186dd005a06ec00f80db080e3d3403680a11e9e466c19c8ff511c102864248e91008a300c78086dd00660aec7a4815505323cfc11480aa801739740238f4b0186002c748804501b60254203836d1bd2019c0968f5308e611ac2378f4d11c23d543fb919b1e9e028c16a80a105763d24185815d043e018c3c288b919f9028672e8e91008a19146678cd1045205dc15d8f4902ba02aa005c0c3008e3d2c72e836d02d6041c04f80a101463c0479f8f4f1bd200f406d84071a02002c3588f57222200447a688e1125d05ae6f4803d080e0b541698f4f1e9a23848cd410780c20aec18540c3808e3d2c72e836d1bd200f40618f53069a04b47488107023f0b7c1698f4f23363d32083c0471e960db46f480c31ea604b474888eb1092191403080ed069a397401e80db020e0d4c7a6919b1e9e028c1c5879500df028c7a68061199e3344242852700de047c1d08f98820f018472e8de9007a333c668816b118a0c4c22983a1015a1ac48aa86971afa232c08340c3808e3d2c1b6840703923b3c061847311c1030e72e80471e960db46f4803d1e86075c7898d7d01860aa48f441d7808e3d2c0eb8f4f05aa018c1b4855103260c4c6f9819883af39740238f4b06da37a401e83a907ba02ba0e4c0471e960db46f481271d220504780815308b239746f4803d080e0da40e48f4d11c20f7c0b5830f074202ba0e4cde900ce3d0c04a80110d963d5c7898d7d206505ae7a18e5d0aa23c4c6be821109a902de0768936815f036c8d980ac808f011c19c8349012237a2023ce5d008e02dc15d80ae816f06ec1d880db236614b2057cf49013e028478082991e7d011e0e48de91cba3d0c0238737039237a47a18e5d008e44441d8804905ca101c05b80a101463cfc7a783d303de0b1445086d3015e0bbc7a6849706ba3d4a023c3b10d621d2c3ad87b3008e1bc40f581ef1e263d5c79f816b0b5208d40f18f4f0b221aea05bcf431bd20ec402482e5012a44448aa86971afa075c748805f03b61b4c7a680b708f611cc46940b780ce333c6688ecf11d602dc1c08f570a060b0421b847105e214f408340b782b602da0edce9100ce00d407680ef1d9e23ac780815307023d5c28186d31e99075e09681271ea63b3c36984731e99072672e809106ea0d847a9880b1e9906ee1f183e11eae103c7aa418587620a1208ec2cf1cb902ae04a81e1023a07ac7ab80ab044e32aa0a8c3b121d614b208fcf431e26047c1548046823f37a46be81bb1e25032e2398f52816f11b47aa40938cb2422c1c340178a0a032c3238017012607ac05b8151038e064c08f8583039212bc65f411f812607ac3af813909c6065205bc017016e06142b281e9086a032c00b809309b619740ed80751046047c32581d70f7227043cb82a1026a135c1bc85a10a462e442718b6283b7032c6a087930b82076a0f4c391055640942d585570b61061600b84db03fa409429780170196136c32d8c55016e024c3c9818503b6170c40741db81261974315864b0f721e5c36c8185812619747b6811e816f054400b80cb09b609847f38dc303b6061405b905b107d02de15780b6830b136c00b8dc30196024c03a8823107e192c0c280b70f72047c15189c102fd076e06590630f72412c7f9809282a3005c32d84db18a9032e26d80170cb63154065850b0b5e005c32d908a823f2e4c2718b648197136c00b865b108e024c53d90251fce370c334852f0ee102de249837b0cfd005e26f8445012607ac0c180b7032615947be80cb194e005a065c09303d602dc0c9844509b601e4423858b048620d404786c4816f024c0c1844503d6136c05b801700f2211c41a8ca303b6421c0f280d322c902de0498183088a144c4188565194e3df2049c4470126005c28283070a2620c2049c093098a141426d80cb016e35042ce82bd08c902de06580930a0a131405c8307088e136c0fe81c70c12180408f82bd03320c6485884651c0a05ac0cb9197052607a401d80b7042629643028ecb0b0611cc8398ce717d630742b98d26823f02e408a88530549045685882be8197141426284db0229024e28284c509b6032c0498115822a07f43354115a01e364c30285e91c3d032e2828307088e005c03a88308127141426284db0196403c6c986070c02024c1528114819714141838447019620fc03a838c8197111c06580750ee2197428284c502a2111c03a834f218e04d408f41518a3e1c8c392878b0f361eb428b411f888e0d3c26d81fd0a0a131405c8151020216fc08f824f03320c640e6817d04c637e208fc11f051239c2065c505060e111c26d850b107a18a440280cb0c9116fe26d8c66898b1efc32d8447098a136c546905b18aa20e22cec8650bcd) (q (ReplayFast.packedGroup 6 0x3a44022800b0d82007c1d08ff10bba12c40308f008007032c7a98f5101b600247488045014a002c7a6834107be02bc1d083a91e9e028c16a802d0782177426590991e02117c25880e71bd2018400140e785aa015c7918832805b3d447a683df1ea6002c7aa851117ba00b2065cf5100123a4402280cb01e63d3407387571e95039e1ef80e681e7036c0048e91008a002c1af846d08e63d5476780b701ca1b3489990970a5a02b40858f4b074210f402b89e081cf0ec419d80ae81973d440048e91008a002c6f48be51e96032c00f83a9001a3d3a065cf51001637a45f28f4b01b62384024846d1e9e3d5468080c78d6243bc05bc0091d22002c23980f2801f37a4789800b1e8635f437d4007800e0024377800901ce01741e182d50b120c5a003c3c306d21ddc00384ab08aa1fb2006c36900123a44005800d009211b42398f551d9e056c205856d0d4e1b043ab8de8801b00347a883f10776108a006c0cb01b602dc7a683df00123a4402282d50016242c04280c70dbe1a8435186ab214e44cc3ae8323002a047c767846f1eaa0034780815708a221fc056842b087a12c41d081eb1fd2408c18787af1105003616a8f4d016e036c00580091d22011404286ab0eba0f7c35090a70646005408f8ecf08de3d54235806d012a028c601812707fa03540068213001e3d22093cf4d07be002c0048e91008a036c04286a100da02547ab81271e92089c007412780160024748804501b60214355875d22aa333c66882bb05023d0c2a5885b10da019427c898a823f002c485856d07be1f541568f011eaa49542ee40e78dde1dda05bc4071e9a0d0447087571ea5012619c804901ce032a024c3391eaa012472880b680930ce416a83f9024e3fc425884c90092108c7a8404980123a44005840707c2012476784ff0822047c0a18e5c80930ce40048473009232ec02b8310824f0ce41fc83bb07863d4472e80db07c2047c7678e510091047e04a80091d22002c072815b1276084c29f40b79bd2039c19c80091d2200fc0058f01023e0e841dd83c31ea2012472e80db1d9e02dc056411f8ec63fc4457857b061d039e19c846d1ea60d347a883bb226d01860048e9101ce1a84351813f226604ec0ab81551eaa3d241fd82c705660182083c4b11fd503ce7578ece81e30e841d4831100ba3972071c35f0121032e7288de8818747746f440619e7e17147a140499ea237a41a680cb11c1009e7ab821b1e85007e36080d717c1002600f80090672002c0138e5d06e617d46f48f43018610aa013cccf19a229c200fc0271e963d44004801f00c23b3c02483df06a63d32030c06101da0442024c0e31e9a01240a9814e81c7009c7a58353001101260248f531ea2002419c800b000201c43508b99113237a2038d0a721960c8c00a9150804f053c7a880271d9e002400587d500e215b47a686a723220d846f440278f4a009c6f440b7982a1f52038c7d90da501267a88009067201247a5836b06a23d446f480df1e9a002c0a481411cba3c0401e86c10d421a8c09f9133015a34041d08f4f126e02dc0718ecf02a6210409d90ab1ea901260138b991bd1009e005814901e1002600580271e96012489d8de900123d448c886a1214e432c3698f4d08e6072476740098012009c7a5913b1bd201c40058ccf19a203cc7a681070d42429c143892f07b63d3c78d8422820f002c09340f3a276254c2c085870bea35f40ce8bf48013007c024913b00e2009c7a5800901923d442c08ed517e903c65f28e5c81df0e841d58bb909a63d3a038c049003e12ba024cf53003e19548394027804e01247a6801f001603b407790191d9e3c043ea856d00e23d4c0ed86a700160d1448586c11ea20f2472e4071803e20b42578ccf19a218dc2a591228093012401340538152261a024c01f00c20c842a580f301e2018419082d30622333c66891231dc218dc11f4027a24a007e00f8f51020e37a40138f5300e2012476780530016050478087d50ada1a9c093410780e244ea029c347069a3d2c6f480611fe9012603880271ea6007c7a88049068e0d347a58de908a6116c0294049804e3d4c00f8f5100923d34038800b08fe01be7aa85111301012603880271ea6007c7a8843d00160c6c1a0842d03ae03b409685111eaa44ec0a48849090237a472e87fb009200f4055810f1e96047c7a7838b020e01ba0ebc01f1ea201c476781d703b744ec6f441d78016242c2b681c98faa053e0a08f00825b009c7a9801f1ea20d04038800b130101c60138f53003e3d440058ccf0e3a053c7a6810f021a11f41b682f91bd2242c2b681490282397478080ab0faa3d3c76780a3025a01c41c740498da601241d8857e829f0d4c23e412d873a25ac29988490919009e254801f1ea204b400f8f5108b23d2c004843d0016260489d8de90086464435086a321961cd401382ef05ea3d3400a853d00ca11b44c584731eaa13e48a88ece80130cec1a48f4d001237a2096c4591e9604041d683af200d008e8c883a3058a3a7c351401f801604b400f8023029e2ad421191371eaa10bc0fc837101921a0c48c414f803e008c7a783391e960b1421e800b1b92053c72e804907560bbc3998739214e1aac49786c11e9a0d6c6f44023825a0fc4211802309523d4a011c12d07e2007c2488885072e00dc01182cc803f116c00f41bb9e26) (ReplayFast.packedGroup 6 0x3d541f3800306960d247a98f5108e63b3c072815b001a17d449d80dd1e85000e00c8f55001e37a4000800b199e334400f80b70ada1a9c3608002803f00547a580091d22002c7a98cc9088625f200cc0151e96003c6f4800100123a44005846d08ee3d4c2308443069625f200ac0091d22003c6f480670002001c7a7809b001600447ab80151ea2037c00c80151ea2003c6f4800b1ea60d3403780151ea2003c6f48f53069a007c00082d3000e3d3c004800b08ee25ec88280f0803f003c6f480151ea2037c0038f4f000200447ab83e905a60024748803f00160e8400f8f53069a0214355875d0de2104c7a185111eaa0ffc7c082cb181a014a00fc00f1bd23d4406f80071e9e002474880670002026c005801988da11cc7aa8ecf016e03940ad90ef19e2483c10d8f4905763d0a00ac001156a000400c8e5d07e600241d0801f1d9e11cc00a86cb001e06ea00fc00100323974013801f1ea9009e0078de901ae0024748803f0016056c1e3401987922ad2007c00123ba00041b080091d223d2c0038f4f001e3d441d180191ea6110c1a380270f4e2b4a013c0190012332200cc0e3000100567518422801f030c000cf4d0002003c600837300ad003e0008ccf19a237a400a80c91e16334466780011bd2005406486eb1cba0ce42fa88030d5a003a00ac0071e9e3d340058ccf19a20284001c6eb1cb9000600080031cba05340a1833911c2446c7fa4001800639747a880010032037c00a4019800e3d3c7a6892f20f61aac0018e5d00020024748800b209a00562a68de8800300040048e911d9e03940038f4f1e9a0b241f2806d013600643668cc322661bb41c28591002a3d5425c8f010286397402280ad01b202cc3438f4303d6057c0ea90531e7d00567a680071e9e000400c86cd19861bb42589133004e0052016c4030cf64482013c5571e7e009c7808299177a3d22013c0091d22027c0a1840f1cba3d0c02280d9015900567a680071e9e0b241f28ecf0002009c19580190d9a330c1c285230dda24bc19c80151eae15642c9808f1e2600b40e88f00805b01b40038f4f0136002474880e50592012c34380091d22012c89981431cba06040594019800e3d3c7a68ecf0002009c497833905920f9400a80091d220394036809b0016333c668899d055a1f548cc82651eaa3c047a4808f1e26012c00c83850e961a2c0af81631e7e206415d86eb0421006604f826b000e333c2c88018804f002474880e5000e3d3c16483e50016333c39e8741198615b41c2899d055a1f548cc859104ca3d547808f49013e09ac00cc0a9099a30cc33c8a4e802b3b3c7a680071e9e0024748800b1bd200fc00a8027125d005600a80091d2237a401f80011d9e03940038f4f1e9a0b241f2806d0136002c19c88e10bde3d5c00f8f5502b60ab400c86cd0daa057c661907b070a0cac2c880a90b8e24ec06e80d71e8639741019052803f333c6688f0b226d00560048e911bd23b3c0038f4f1e9a0f94005802d1e9500060048e911d9e001c7a78f4d07ca002c0008f51002a3d2c1d58e5d003e37a4016c0c9009a0a1c013c74120f615b435580bd0815007e0048e9101ca001c7a783e5001601440a190011e023d4c0a9833d063a01c436140159d9e00047a883a11e9a011c72e80151bd21d5c1b39137091900560038f4f001600540558f52802b035c0048e9101ca001c7a783e50136002c1b191371eaa056c006893a80030e840048e9101ca001c7a78f4d059201b404d800b07520e8c72e8f4b1ab6050c7808153002a037c0708de91e861d5c10182071ea63cfc789800102c6006200ac15300123a440728f4d000e3d3c00a86cd21de42d4148813b042612e47aa828f08063d5c10d82211e86080c79f401582a60024748800b081500362fa85ef004d001e016800d1cba001c1f883bf06de108a003cf51000e3d2c00580150d42464400f8de8802b001c7a5802d214e432c36980151e99007e08e800d805a00346008002801b37a406b80091d22001c7a5804d005a002c001800d0192007c1b780ee801b000c0048e91000e3d2c026802d0dc211b41d08f55018e02b2003c02d000e003472e402d805a011c72e402d9ea6028c0048e91001602bc6f480d7005a3d341a286c100923c0411b80610006041c7a54049815e37a40058f53005a3d341a286c10d4e1dac35187350d42429c1bc80a51eaa002474884cf00063fac7a584430586239419384a705e60fb42b5402d86f202bc0528f551bd23d4c0168f0123a6028c46c85e9105500b616c80d700123a4411b802d00923d2a057c0af0006030e1ad8090815f3d3405780579ea60024748800b1fea015c7a58cc910dd02be1b98002814b37a406b8f531e9e00247488de9007e002c052832f1ea102967a980091d2237a401f800b07e202942118339010a1a8485383651ea63d2c74982411e9902960048e91007e002c1d083bf077639747a5834b003d005623680b71ea9000e7a880db00123a44022800b01963d4c0018f4b068e110c29681850d620054363400381963d4c7a880db00123a44022800305a602947a783a907ba02b405786b506720d343ae8de9082e015c3e285111f023d52052c00305a6032c7a98f5100123a44022800b009202947aa851107c202bc5ee83a11bd23fc402b835508110296001804905a6030c016c0a30012))))) (q (q (q (ReplayFast.packedGroup 6 0x7442464181802e047c0618ae90376061c29b90bc82f3163482280910b0e158c2c081af03660cdc0bc819301a606e40e488d5030206ee08e8aff092e2ba20c0c9b3137605c6334896e81ef163407b4133859e465c10840f78aaa41140c28637035e04cc07b8f8111b60cdc33e80d3056a05c207bc1330aaa18dc07b848b0c2a211a07bc6210352161c31b90450dba10e407b8399204e060430f417181b6211a099c5870ac60c3c26d8171037607540eb82550bea03e4061813305b9075e8228655025e13b431b86dd0872074424241d58376411432a812f09da12340e481d1857244dc40d918d0bed072615e8654837715540d7865511b62fd415e85f68367236c5fa8e30835f18dc822862103660b6c3fe41858c42422c03c81c71fce060632a90450c16245c792417f857219520b8c58d0121058e31b816280ab084402a919282c74084216910506a6053a0afc6b922b23fd20abccf919fd055689d81711fe9054e4108f0d0b762ce20a7c42d04e104fe3298d7c825b0bac36741298a3a1732014c25f02021d940144127852a01da08fc12d024e047c4c38129018604ee124814a825b046409381290186047c4c38975052e15ec13a80271309049e09381298a7a01944c58129087e2622094c11f130e196442384db0232061c39585bb211625ea093c5870185047e08f80c30e02046208fc5871312047c09380650186262c2da8e28824f26242bd89850c5622442db830712f5047e26d87ed1312030c82d8118823b128424d800c8233005408e895b09ba3c844ac406f92c6005432e806f12ba04644af851d0c563d6422787b90f6e0b9408e80150cba22a208ec0170029046608c895712c601bc009895c8233005421e8016802b046408e8015093a258a00ac01500de257408e895712aa16044a4895e823b01bc4ae801512aa16ec08e89631c5217e44b2411d8b1a01bc4ae801512aa00241748393023904660378015023216342b1801512aa01bc4ae81190b1a00242dd854112ad04767ca89608233258c00a806f12ba25542dd8deb12ca195c40189570dd2046200ac06f12ba047403c8963002a150c4a8401580de257403c896300ea1fc408f896520c6329c84e87b902fa040400a411f9a8218d42f580d4823b01bc4ae89610b6a0474003872a823b01bc4ae82b712c101be2c3811d00de23fc3d1800880df258c08e864f0f72412c037896305a238ac0be810108920c32037c62b12be14a43b2806e823b258c443830d02fa12742bd895f0c56212a085cd89086500ae278802a820f1dbc33540f3a2862532074c15301d103c644d801681df0c1425240e7893221ea071d1c5143d037e06983f680130024065862112a60ca44f480e313c9002606589db00120a8c41780df13e6106c81640df854e00264a980cb0012039c19489e480130024065863701ce279427884ab085a247c22f400993b6037c4f28009021203bc284877a81df13d44f98857207d037e06f80cb0c6e13c47e484ab085a117c13882d31f0215ec0328f210a1d037e06f80d30a1a0ad206fc0cb01be12ac4f280e793d2032c31080e3a12a071c4f340df8122037c0658621063e091409440df819618dc23c847f04e244144f280090445036e32c865b03663482065c0cb13e2022c0be80db04ba1c543e18ca722b6192c4f989db0c5645ac4f640db93e2032c045817d13c627bc2db872b09ca27a2065c0cb13e6159403240cb8cce032c0a580c2819727c483187b71f9e1ee43cb87890c52150c4e3825513d2032c4f780d18b6a229a065c82f086219ac4f289e7092a1a12064c04112ee0962063c3a70187031c31080c315324114064849104ba1c4c3c18859038e18cc57940c390b20a9c068870b04ba05f4065871913820a6c0e686bf0185032e065885881a3099438b80d08197032c06340d1818e216454c80cb93d6120c2c08b06819305f414a89eb0b02060c525825517621afc45d8a96818f21645858ca702fa02f4061cf2d149502f612a8319011502de3b78433074d02ce03b8fe480471d843f08022815f16dc3ce40ad885a1132055c25b035d02a62cf86e502fd029617483ee81430ef4395407d830e2862038c9b7030e258a037ccb3061901861bf89be80af240c4e988c680a7188c77a4051a20227140c489de809b3dc451581831509012e1de8ca8800f1a340034049845a464a023c17d0b91011621381ce804f068c0004023884e01f200ac9c1001f13cc05c859723690036006801516b10036007800d140a2b942c08b5b030e188400b8ef906fa2d740058b1c803f1d4468e8208802b161c006400f8b1a00360078b5916be003403a400f96be0c1c186817d001a456c554400d96be0034532801700322d848318e290f72003c00a401984aa18d431f8f2b04920344344401596ba1c142db83071639003e32c904b04ba05f45df8fe5011500360f5800d140a3fcc388878d0b02161c7cd8b5a801b2d7c2a18b590af62d6c315864b0f72412c7f98a04801719647f2400993d2125c4f2400792da060c4ae400390562772000c0071e9600041a98002800f00347a9800306720024748800f1bd200fc00080071e9e002c221802306b23d42006c0030672003c6f48001000e3d3c005835706a23d447a580df23221aac3ae86188007003c6f48001000e3d3c04d80091d22002c00a8f4b0032) (ReplayFast.packedGroup 6 0x1dd418389a7132a0ecc2c48988818302ec060817d0d7d030600b80c1004e26fc18390af1329030601389bf136e16d405840bb92e603ac01389bf12e616e4058c0170e55024e0f281e701a6371a038c0bb03cd009e01389b700e226bc049899509ca16ec39540278b1204bc0a585550baa0924013897880e305f403880b10af61624037836d030625cc12a86bf1ac235f409d82968127024c038809302fa14ac2c480b10af632cc08f806f0aa62a7c1b684af0306063c4b982550e520302049c0ff12e601bc32c825d0e221c543c6809309d60e4488982691a4a31544db409392e6269c08589af09ba197c2de8093136d03fe4d78659103e095433580ff07a2269c25d89a104ba1c2c3b68fd7026a0c1c0cc831909e608b46f9402780de0a5c0ba8026825f15ec134410790221caa077c101001d03ae0c1896281570e9c4db409b92e616ec0e581ff128d026627982551c6206a4232409785ca0bb47c18994812b025404b80991cc90256075809501de041c04a809b20c603ac49a84d90155041e0c38189012a026c83188510032209a075c09b01d60252077c0750136222c316864b012903ae2bd80ab9eb20a7a04dccb70f71025604d8097012a03ac055890901de041c47740ef812a03ac05580ef012a03ac0558909012e026c1db8c8881df17e44a740ab81de04bc06d84ad09ba026c04b83b70982130c2fd85fd084a322427a80db0c42026c04c84ab0c6e23d44ee839f1bea170443e82a318c612dc39287190f3609bc2d1811311d2123c4a185e501560cda097c09b012e041e1db8c3481df036c40384ab11ae042464f40eb812a248c47c80db092212ac00688e31019025673f865b09da02544a28c630e4a1e6c6228c55126102563ba89310136025404c8c630e4a1bfc3aa85f310e2041c79088cf11de005c43440e98c4a12bc8398d4681cb014c0cb403580d2001414b8035085a44143f3875700ee200a01ac803006a17e40178005085a039422c80e50cb6184c3058659227603a44a08025121e1f3c42482e281d31b6c27d865b0cb20c6c239846d202a1f5c35787a9079603a455a86e30dee09341c140e58cb6182c32c8917004a212443a850f091101a625580da806b00d408680e4806b01a401a80e59e42419a034c02f085a1f9c27890d901ca01a43f6831280d310b43f38021025e01a2072c255085a3b7c05c83070979030623a8525037a06fc46a8817088102d614b80ea805f00bc40140ada2ae0842029c0370a72014a031c19702de014e0ef8162805f12a400286570cb21c7432d86611b923fa401288750c1610b430b86130e060cc45ea814e800b10b41c9802f000a12a423e80530cb6195c322806323562072031c0630c8a048c7fe818480a700bc31280ef000a11f4322842d0ab50016077805309e200143128645005e10b40b680ef1f4a065a002c02f01de0e4c322842d0c26198400280ad098e03048978462815b00bc216866101de023c03b80ad225e09dc88f8462815b00bc2168661000a0e4c07780ad006a023c01b865b0c26195c32285790be24434611820d08c616cc8c681810e4102b621680b5015a030632d86130c8a023c03b84c704ee09ec09b40b58cc2184c322842d08c602b489784c6815b196c32b864524d6143c75c8721011e0602002c6610cb600bc1c9842d06660cd480a800508c6023c0a4878e800b10b401786611f4a03bc18991650726196c80a831b000a195c132850f015a09cc239808f0d5e1f5c2e580770e7e039404d827702b60f9c3c786b9033608141e487810da2435487640ad885a184c0bf83930c8a1c0c244812302f100be3128393035e191405a817f085a030407787ff005e02b40bb86be835f02d4254817f0726191421686570c26196c330870308ba04348d781798f4a0612060c0b509521c740bf83930c8a10b40608415024605e4309865b0e06427c3d2818082f302d421686250b9e02b40778e14816b05e4077842d016a19842318255042222ec2d98f2500ed02d60d7817f085a1894495817901de02d410783d1090e1f9a05acd9f035e05fc3ff8567085a18942e78393037613a405a912d0c8a46b205ac0b5042106ee3228123225a0a4a0d7c0ef00a7014c2c741858cb6060416a8f1e830301dc8bc802482f309540bc40ef8f4613c43f6805382fe0e4c2168625095640840c0830905fa0c1402986130cb624342be8fe9004a295c13c87c680a7060481084ab02fe10b43ff80530a9e367c077418189e212ac216902102fe0e4c3228e550c26196c486818105f602e478f8c8283031914216862505ae3fa41a98a5682ff185c4014179829208420b1c5ad0e8e16c2097c01d016a14ec7d487450711015e02b874881e328642258a0c80af15946c5858901e2161c2bd8057124a234445a8e13103d03c63b7885c80af03c4186817d112218ac02b40f980ea201207bc8c31e6d036e06d8119208a03dc0c280f9025e04242c3858d0012099c386811d1eed04be822800d01f3058c2b1857d0ac103de2c680db01ee06142c38119001212848228563061e099c4fa840d1f3e17bc5dc8581035e3f0c0dc8a0917ea3d742ae8fbe81ef036c0c284e30232042421e80090942161c1338f7680bb0c5402e821081b7160407b8655208a161c2c681850ac60c3c097817f0122036c0bc818101f2211c2fa84ed03ae)) (q (ReplayFast.packedGroup 6 0x15403d80b10186196401586210f6a16ec7f28ae080ab019401585870186147402a817d1dee00ac32c8587018618842dd806300f23f9456a40799cfe00aa031c4b10056161c06185bb00aa06740658255001205f428e862f00f22274029806304ba1a7401d87110e1607343c6868f0a8a059c09a407980f200aa02ac00901961554015858701b6095435f80551ac204fa065c02b01b60024255802b0b0e00ac06d80650186064c0c38129148a07143298e850212047a058c587005501ee2ef802a80cb00ac2c380c3001219743da404580d200ae022802b018600740a54045808a00ac03a81210f76019405887ab00f600a601480748163005c015854301623c842af40b1802e00ac002807480cb00ac022807502421ee429e811b0f3a005c00983cd0fdd0116058829d005602c407f8065019613cc1c98031008900a609087b9209600a209ec42709ee15dc3f14045805604848128fe7008a04f412a85d701a901165298a45149218ec0228a46827b094417f40cb805602c407f81210f72030c065800514861c7c52440cb805602c409087bb0186005c3d585bb0b3200ac8b880ca81ff150c06140b182da052a015c13d14a200ac05b829c805700ac09e80b714a100ae0588af901862c0c26e85db027a29440588b0315f222d405c8255015a047c07f909500562bb209ec0b115f204f414e8b0309ba052c2bd816d04d22c5431e80ba827b04f402b814a827b02c457c80c30b7a062439584dd160502c60588a51027a030c0c485bd0e563c8400b413d816229440a5857b02da41941348b150c7a005c05d40b181622b7c27687ed02f2030c2dd813d0e5505e656f84e5160502c60bf829d02f22c5406185b5116a214c00280b9054a08440be80b082ff052c05b806482f322d4335413d830e032a07ec075002e03f2066c499133102d63a6825c804725b42dc89b4803b008c05b801c804700742b2801d061a3674219401d803a060c192401d819a008c0bf82b1003a183433b84d30b550076011817f019a060c06f801d09e605e200ec183004603340bf80df027a191c029801d0169008e066818300ea04f401181970c7a061406f82b11c2a03520c2c4070d0213d401a8017030a063e80e864e80470334203818300ea195c4018017027a065c32787b90f821e0c28c801716ea008c00640cd830601d409e80cd02fe065c67a863d0d0213d42ab8035002e244c48a81850a2a06620c2cb75166a26ac5c987e5001905fe0c18647052e0afc127817f0116367c279818f01a9033615d82b1019a0b1c34440cd819a06120cbc03501f1063e0d485e90c02181433e83fb1319061620d8e30803b007445f4183803217e46a0880109e6219420d4181827209720bfc8cb086501767c6805c82f3364c13085e902ef10ec33f413d8a1218f4340867d09da04f443c843a827b0ff42834117822e04f20bac0170fd505c611a8e6b0bd905be63881208177148c05d416d9f9a10ca0b2c71b0241058e38e88008243193c325862b02c618d41248f2b09b2015c0b284a30c9618ac3278647024226ec4d9800502e1059648d80d482c7193c831816308d219320b1c1630c9618ac83183390b061624589416382c60014327864b0c56418c0b2849f02da160c5448543174905b6061854314a505965cb854314fd058e327864b0c56418c3238aef0b06204a0adc8f10865025604a851a80ff025403f414f812a3b3209dc0951a61023604a808c826f025488a4135812a10a2085c09521cd041e04a907e81ff001425740eb9176053403b86eb108e03a200fcc07003d015645d80548183126c85d40ab8136042c04d80ab018201942c6858317162e041348a190b6a1ed2060c5890bbe2be205dc5b90e4d02ae32380ab017615ec57a862b0182032c7ac87b70e2e006454a81a304da0a8c0d040c1815615ec57a862b0c8e291c3258627019502ee2c480ab886620ec47e8d890e62241204dc09b171e02ac2c68afa813702ec04d854314ed026e04d80bb970602ac2c48afa8137059404d915b16ae001455c40ab8156286c05d8b8f0c9e1ee482580c11e322e0a060c0bb0672052a05dc5810b0e2e0c50d81870b0e2e0c50d8b8904ba1c443c685450a2e0bac5c68b570cb23952055c9a909422dea04dca1b01362e3c82d8b291351026e2c68afb05d6286c78c87110f1a16042a28b88812f025c0f981f719e5025e65081ef1949022616c82e10af101be13d91c280c331345db812b184d009e0448995135e009c4df8097136e147c04d89c300de269c03084bb09ca16dc3e48cc51fc61db42fd8c89053218e2037cf2100dd026e40f8432812f223c0374089811202ac03789af09de009c4df85b50a3e3c847f389a709ba1eac33a8fad12e605f4180408980de195c1e8406f80de268401389bf011225cc04b899500c2196c2768c55136e20441768405013643fc09a8808812f13cc0138089137e25cc2dc806f06f2005c6a882a3004a3154083408980de009c04483070eea0182044c9b704aa02243c88715012e07343b28208812f26dc0448787229201bc1bc8027012e01842768ed91afd025e12a84f301720c641eb80ad1d29022612a806f06f2268401389bf1f5e265427980b9063202241eb406f8182073405d89a1004e26fc03780eb136e30e40c387990f1632147088097131103ae4d78027137e) (q (ReplayFast.packedGroup 6 0xac311862500b20ffc01880491a4e35cc187918505a61b2423f83a1183a23147c68c77189a03240328cbe809311b4008403180b20044015803108da349a018c05900120d24041801107fe00ac33186230c4a01fc018846d00ba02543b183bf11b215542b88c1d19ce05840248cbe812b004402c80090692020c03f846d08fe31dc2f78da504360e8406e86230c42363c162858f07d200441ff85550ae21d3c673859b23ea34141638d6280bb17bc02e4083802211b46cc407fa26e004202cc009002213d431186210c4a016403f8349111a005c0c7877280ff00243118625061e004489b811080b301fc00480cd00b101fe310862500fe12bc6c2407f8c4a188c331803100120d0c03f8621095d01fe1d080110056366469383bb079203746c78c1d007a01fc7f684b10ade1bb203fc5ef00220fd402ec60102ed0046300860701d200442424059818a0d2c1a28d6a802301740088059017e03a42f7807f01060fcc04a86230c42220204ac6010c42189430383370912155483980dd00ce18846d280951ac6030e13c829680bb03a405f800900b20044203802b0c4618946938345018e346c16986cb03e2017406140e9817e0332064c57101d5020e05f86210c4a020c2578da0810700ac69580bf0012016400886230c4a0d2c1a28d771b0e0c3c1e483f30d963ac41d08c21198203ac04140bf80220dbc3008607090a0d64008407f80fe0042041c11d02d501fe03f84210c02181c1b78241090901fe31080e880df0374041406583ee0ee202cc6010c0e016424480590022186c1ab80cc80b30044310862500b22fac1b784ae80b300ac5e786210c4a04145db80ed00b233fc5d98211178607dc4b4401180222f4c00880ff177601945f5847317be01b45f38bef07c20324310806f17b61b4c888829704f209ec08f8bd680df01940088beb0c4218941b484ae802303fc032802b0bee180431086250c0e3acc08a80bf00de0ce41a4811b002212bc242406f80561884004807f06ba0d4c6938da11a8e35cc1f0829700de010c13c8ce7026a358a03fc00900561804303848506d201fc69d8d371a1e0b0c02182310386070465484b5000101fe0158621052e09e413d81291ad6345c6bb8d5319ae0f7c10c815d038201fa094c02b008604a46c38d1b1aae336c1f0813582ba08640e0814e8253010c033802b07be1b4c1619111046204a408f8d2b038233aa094c02b19a60704689411f8056057409d81370432332a05fc02b1d6618846cc8d9b1a8611cc6c083eb017e00241b482971ae209e413d82871abe338c888813a817f366c1f58d430056348c75986230c42189419c833f1ae220b4280917919c6357c0e0821702ba151c05f411b9ae611cc08841158c02181c63989390c360024008834918d504466b58d7106862f6a081c02b1a462f3c1178d1e81ff044c01585f70c46180431086071272186c2b4858e81c300ac46f40658c02181c248806502261222064c02b01c1019601580c900ca038675980e1179d032663980c9020a3122064c0ed0c4a449401586630c4618843128cff00b232f41ec821101160ef2032c6210c4a01945f78bbb07c214440828bb701da4494839805917b60ce40a88bb280cb0324081875b22aa459c1a68009092200ac30086250c0e1224242810500ca343c61d919501da33fc02180d719510196015834d0bee188414b806f04ca03fc0328c370aea30c207fc0eb01fe06b2064c02b069a12442fb86010c4218943038d2b18f2352c2428297020a01bc1328123189e33ac67f80c91981040e28883e10c46189420c841706720d341a383a122f903fe01f803d008230b40a48bfe81d703ac07f8bc30382327207fc1c3020503ae0158bcf194a06fc66540798056188c0b48078812f00ac04b8c0917fe07b460240d78386227a066c6210c4a12ba065c02b194a0374310920d010a32740958ca9052e09ec62b40c780562f3c1a58d168187002431280cd227d02c60828c3680f701ec697401b97b62f7c5e1801b178d01ee0158d171a36329400d8cca80ab00ac06e80d71811013e02a8bdb009e2f0a03cc69d03250196311862502ad01560218041196100ae03286090056180402a402b80ca182403c806504f618840748583005501e615e82bb1999012e31186210326012a032c2bd0056160c00485f50be2364431182550326181430086210c4a32a46a78d43077a01d40ca84991a8e01942bc8d3b1ede0d0c5e940658c4609540c98ca9086601342368d4b0cda0aec69940638c4618941008804805700ac31186010c42181c2c7837506c2122c3d282bd187501461de8c2c805709540158051005618043048055857a0aec14540518c42188c0c98625052e2f4c6548001077a014400381bf00ea1f2c5034045978e2f7c2ae8bf2805700ac6ae822b03720114248825500aa007409087b9209617c4032835d00c50196311827b050611bc6548d4f1a66352c336804c80c7186c27a8625002e188c489818080ab09543118621077a0af465440458c4618842c7402b845606d40108033057a18940888c3a803f194c03b400980561604022800915d200ac57f8621038e2bd484a811e8013015406580090056095414a80eb0229002606580550aaa002400f80630346057c01585872116030c08d87b480c7015403d8065153a067c06340558012) (ReplayFast.packedGroup 6 0x4423780310036012433186230c0a180c31280332286175c349850f072a00dc01d91bd06ee0a240ee80f2807700ac108820903ba0a3a01bc0210c461884312819310020ef407580270c8232fa019c01108de00c400d8021067200ac33186230c06189401b85f707ea0d94019869317823c14109823d033a3b5404980eb009e07ac01f8d75236d00de00d8049006200443318603080617bc3cf8692805b0de4008802b0bee100c2e080210c46188400e8d6724d2067445880eb041228a451783bd0769006e008801b099e18040248607005a4214245402d8c4a00c400d8379002213d4267833911b2199c0558621003a009c248815b02121be200dc01100420124018833909ea00ac00d803d007603ac02780370bee3acc2e080870d561d7403281eb005a01140b98061196900b601b802d005600442fb823508060a3a01bc031005a00f401d804f004203ac00d8011013e012419c802b0c0a108414485ef042616ac01b807103d635d403d4037804203ac0248031067200ac02a804502e6346c65a8037182500ee018802d0036008419c802b0c4630f40c9919303d600ec02f804106de00fc41291b88083004401585570bed00f6018802d06ca198c3118625008600ac01883650bee170400d802101d6012419c801109ea00f468d8cdb196a085c0208d7503d6018201ec02b00620d9400d8eb3028600840758031067201140b9803d00822ffa022c02101d600c419c802b1a3e337c65c8c17042e010401bc1f71ae9006e016809f0c0a006c0d385aa803700840e680310b06004401586630c46189400d82e506ca17dc2e0840303b2007401b80eb0087067461e83d5237900de3118621145e1744514401b8062188402480210b062f8c19c80110cc62f6c01b80eb00362fcc20185ef03b20f3c5f3801d074627fa01bc03100922f7c0158bcf0c4630f40c98bb3232607ac06c8c0b0756017c35881b1176e1cdc5f388f706de2faa016c02b0c4600dc2e0802d0086064c0a1820c8087004427a802b17860824030403f805602c4693402d808600c43028583002216c401b802d0b8213d40158045041200fc0308ca4807f00fc0378066807f00fc01e804117fe051c616406f80620ce44128143012d019e01080eb00620ce46698cc70432327402081ed1ae9011601586230c4a4392021c0670062012430280210b0600442d88037005a0ce40158043008a3acc1bb806f00f2336c66b8ce319a6337c1ef8219074602340ac846f18b501e601883390382085c352920c80df00c402483770c0a00842c180110b6200dc01683390056348c68d8d171a2633cc68f8ccb07be08741d1808d02b211bc63040458bde00da021c03f008600f46208147182100de008809f004200ac2fb8289047a0ac4018802b0bee00441fa836f0042012419c86010c0e143c24584b1006e012c0228cf31a16331c031c3ed0d290116018802b0bee0dbc1b28021008a35b468f8d951b1e337c0e089a4809701246c28c43219e34ea022c02b0bee00c41b2802106720b24497873d20f6330c35587d11a5e35ec6778043241900de010804917be2f8c5e58bf3008a166c67d40338cc6180c04f80a30d25008601b80310092180430380210b0606dc0199118804300c41b78020806f00ac01885831ac201e4104802106de01243008607091609ec6a380630095008602480310672004427a802b0c4618942fb8583096a170489a88951ac20824010803700c22f0c65e8ca5196a34b46508ca900ce0f7c10a827b04ee315c65681590fa6023488883a1062e1b4c65840618c46188403740498062004427a802b0c461884024858306b217dc2e08061096a35845e1820900df0ef400e808280c3018402482b917a5018600886010c1213f402ec02b0c421de2024c03106b2012202cc67b0476119a024c0310672004401585f71d66160c1ae8353065a01246b98d271b32010c02c8cbf01c2035c11786a91b1e1c2404a8247005a401468285e102e101660158d270062160c19c8623032615240f5882519cd0126018802b06a617dc3118059009200ec0279193010a064a024c059020a00c4015835306ba160c75985f70092188c02e86a1219601fc0c9854903d601bc030808500be464a042c0a30172069c78140618056018461b8c490e8630c203fc05900620cb401585f70b82160c00884f50c46188403f8095005a40142f081710109025601585f70b82004427a86230c4217542d3808584120ef4041c7dd009901fe02c810500620d4c02480110cc630b462b812b0faa31fc431814707b1017601883390056188c312808502560184630815701ae032a02cc03106a60d74024805d020a00ac0188eb30672188c31280590eb6455403f8085010e01840ab80ea80ff01fc027405d806200ac2c185f700220ffc11c883680b300ac0188eb30672188c02c819303d601fc037805d00620ce40158d230c32347a037c031067200ac037407f820a00ac311803b0086464c0a48c4080cb00c419c802b00ca01be68b882519ad01960158eb300620ce4081805d904a337c30c8ce280b3013c0758059020601746378cdf0256092a02cc02b009e03ac68b8cd700b231aa02ec031067200ac75980eb010e1aac3ae81030c32338c6398059842e04ac037404988fe0042018c0310c4a18848394031806203345f540318022)))) (q (q (ReplayFast.packedGroup 6 0xec008800f02a5005602e8017003a2004018800b002a04840b287b90f821fd482587610fc21e0c12e8181009a125409e40158026007407e87f9002a456c1538e990271017602e8163001901762788013003a00ac09087b90f6e1eec8258fcf0302200438e8f21005a00247f3800b093e2f147f9825f150a2a0408086851c421f9c3488e510b2a1b12015c05d0026017c030801d140e28ac24a90430f721f043b087e10f0600ac279813d0016196c016402b80be004c030801d145601740158a0680c3017c0098061003a28aa030c4f10026017c02e8061000a274403184dd00cb3c8400540638026017c881803f144d018602f80610f72412c12f810109e243d4006406180ba004c13f895c80bf00744cf405d803a004c1d38a1c802701d40098029811605f40b740138052004c03a81210f72412c05a853d00b3200402ac4f3007d004e018800b00ea04843dc85b520961eec29e801280a322bc005404f801211b489b85848093012412a8211059e012412a82090fbe084418c81eb0da201dc35c806b042e457432d86590572050c01284fb0736427c8a38cf707b6041a024d19700ee196c32c80b705720c7c0129015057a0124004804f024a16cc373404f857a0094330865b0cb202b41068edb18463b42024c3790fae01b432d865903d61b4410c914700920e6c84f83db034a042a024c6610cb6196438e80b9097e0662022c049004e2e54022803109e23ee4050804b807e1ef2024c0270062002c5ca9095006a2d9a022c04509e6038c5b384e3000200fc0188bab0f7a002c46081fa808b2d9c27187cd21ad010e7d18f9d09723c22020c25d04be05f407740018002403a01fc001035100f6000884c807700047f2403980021baa01bc001225500ce0008456805b000433240238002187a009cbc5030100360048013005a01d400e800d158e26e43e58b68801b01d48c38629001a266c4b680e7132613cc0118017187d008e00081a9004500363148075230e007400c87c10f0600c4005869b19da0032018c001038d00b60008075003a3c840098eed005a2b1c5598deb09e206a43fc402d800201d40098f2100163bb400e80190f821e0c3dc87bb005a2f146768a850b7213c40d48ba8805b412c12e89c1172e29e46fc90c7120207d4259879c8033410c8e04015958e01348ad401380ea007400a8ac70026002400e8b97093e18b4045817d1095005603a864700260a5c776803520861edc7e7864700120c3c2578fa1001e1dca009c0010c8e0a5c04880b2801f000412a8685038e002e00c800f0012002c06d84ab002e00542c3801316a20b9c0604013801e002c06d84ab00320e842c3830f00120ba40098193139a194c7944013801e002400c82e90016036c25583a10b0e0c3c016840d0c6e124400986531f3e03ec06f8422805b002c06d84ab002e005400c8491001e0024006810905ce3dda00ac0150016036c2558996802b006427380150016161c00c800f001202944d1401f8b0a002200cc02d0032003c00580db2116024400f40199636002c2c38b2b001e036c2488009131e00644fb402d80d2002a009c00b0b0e002c007802d211600240098b2b00622d442ec82e70182268a018c3290015004e005800f005a422c004801313ee16ec1748e5f02fa27345d8814d108d004e005800f005a004c8458009030e0974388878d0802151417588031635004e005802d2116002c009800f001216045be8a15014a2cb2016c0db1222049a010c43d021205d200dc4a10011004e2c3800a801f1634005c0010036003c0098555004214f4005802d14b20262016c00f0026147400d801d013618a404581ab1f0d002e000800a8043000401040138002004c005c00b0036007404d8c2f0115004e00d800f00ea04843dc8789005a022c0be8517170a2cbc009867116a500b6016801b001e01d409087b90f2e1e2400e809b0c5203448b88a16805b000400d800f004301d429e801d0136200400581210f721e2429e89cd0a2e0082007c01b003a0e1c509801b003a026c0078b4d14dd003e5ba801b003a026c00780010cb2006c00e809b0352200c2798b510057022c24a80ce801f006c5bf9063213a329c3dc810102fa27040078b2b108602ba00dc01b170201f40158b3100362e042dd872b00563f1a00dc0b7025e0e1c53a802b1f8e05b431e801a805700ac333802d070e2e02016c0010a7a13cc0d4866504c200b453a80b9013209548598421083a1194444802522ca02242c7402d800213cc0d48669171500ae00082530135008653990f916fd006e05d8b8a8033061c0964011844a2d1428b8b4a800300048cb801100020dd400d81050032000401586230c4232fc1de82cf0421006e00c80010056188c31082cf173208440284019800200ac3318623002204cc167836d10020dcc1ec40118122000600c8049006200ac30086210c0e00442fb836f0916030c0158bd31a1e18040248607006200ac2fb836f0916006401083390096353c03180008023004400c86630806016200cc6090042004401586630c02006c341850919ea178c2f7802d057e0a3c1ea80330526006423780368067188414b401b8062006c02486050c0200842c180110056198c31186090c060174149846f024600cc5318421013a0c0c17b85f70072100c349919d02e2464c0bd40338056) (q (ReplayFast.packedGroup 5 0x64c35b802c801700cc0868005001a043c022842d05ca008c0a080510036008417c853321120004005851f0025008600d8033000a00340a08101085a3ec40058021200d006e0198459004e10b438e80370082006c383802c80a3050400282e500461164013810f021a01140808645085a12240e9805102260b4c29980010a3e014c38e803700362f1436b813080a70b9402280138042004a011c0450046397a019d0d9000a10b423182e5008a00fc000803321ed00ae0158534802b014c00a402189ba138401040098692002202bc0810011002e26b800a809713b400540478cb6002a020c71d02a900ee00783868063211c001402b8a7a062a00ec00f074d00660a5800f8032000c053863f1e56015c31a8249001e035200cc28d014d004e01e86bc801f0004022801303120974388870b0f3645240544003806a000c83984af01221c1c0168027001202dc018803b11f600ac70e8081001e042402c40038006000400c81dd0ede148200cc003000200fc3b78255016e0834104805b003200c4072401980b60f1467c827c8007160c020801d000600c4005805d0031000e3b78002803b007415c82550b8202dc022813300ee00e41068bb1039a011a00ec0fb04aa164400e80d31cd63c9401c8e0f041900763b782550092035401c82350419006600e80b7008a0954025801880bb02dc3808044809713dc337400d801a012a022c00d0089009e006802680b300340784053801a0e92020c00d04d100f600683bc806f003407a4033801a3eda015c00d00e500a600687cc804700344994021801a2cea00ec00d144500660068a32802b00345474013801a21ca008c00d13ad003e0068a0c800300340188001016e0124401803b173e2dbc7f78a5f21ae009a000c00d15160004022818904ba40ac01387bd173e00845e2806516dd00061d3800d000217e45b74001801a2e7c0008027212a045c005400189e60002006c05f0022003c00686470ede095402a803100a61a740ee80d5034e107a008c01d0c8e0e1c02c800e801b00442bd85830019004609087b92096270400c80410032003c2e987a10016005412b8ab70c3a04843db8fcf0f72412c321857b0056060401e818d0b0621dc004849f0d0a004c00840198af6200400791130ba609542ff4015801e00a400a85310066196401b81210f72412c27980b9208e3b4200ac00f0a6215ec32c80330c86008c212801502421ee48258180802b003c298800b003a04843dc904b0af6073c026825c801f00741d3800e80233fcc542400f801e02f400a400f803a00540be816f006a03e401a801702fa004c00c87b90f6e1e247e785a50092) (ReplayFast.packedGroup 3 0x1da000c005002e000c000400b808e0022000c0010e56007401e40018002000c00e8028800300ec02285b500aa0002004c04b0059001601a800d032601a4002829700d2000c006802700260114005803d0122378402b800901ee0042009c019002601a4006800b000a10b401a8edf1fea200c00786b70bea00540c8831e8033004c00580051772003c27882b509a60094016401380d2001414b8012802b01140c4801480273cbc01a8069007a003600580690031002e2c48069005e00f40348045095210b4278847d220a00fc17281011e3a0002002c0050b0e001400c8589000b13c4034800b08fa00cc002913b007a))) (q (ReplayFast.packedGroup 2 0x3e1878f2900263782004c0010b0e003c003817d00220134002800d061e036c048804f027201dc00a84f7001100561878fa31c1a004e02b82668023012400940078002161c002800d061e00ac08c8d3900223ca4003801380722ec2008c0010b02161c047819311da380c12a8db0801b163400040038122) (q (ReplayFast.packedGroup 1 0xc8454005800200342c08587000a036c1878007001202440278077001e064c0ce803904aa03ec01881b3028a0834005801f0466134c37980130085) (ReplayFast.packedGroup 0 0x101b6194c000800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37546 : (runProg 6 (evenMask 217) (s37546,get4 s37546 0) p37546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h96 h107 h116 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u78 Z787 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u94 := (R u126 (R u96 (R u78 Z1542 78) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s37546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4010 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1103,(R Z5147 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6048,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z6839 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z161,Z4338,Z161,Z161⟩,⟨Z1379,Z5299,Z1379,Z1379⟩,⟨(R u107 Z2234 107),Z6240,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3260 u128 128),Z7082,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z440,Z4631,Z440,Z440⟩,⟨Z1750,(R Z5689 u112 112),Z1750,Z1750⟩,⟨Z2425,Z6472,Z2425,Z2425⟩,⟨Z3534,(R Z7322 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z4842 u76 76) u112 112),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1888,Z5826,Z1888,Z1888⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6634,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3760,Z7684,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4046 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),(R (R Z5174 u84 84) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2068 120),Z6090,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6862,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4472,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5453,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2260,Z6354,Z2260,Z2260⟩,⟨Z3351,(R Z7118 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z519 u43 43),(R Z4666 u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1771,Z5712,Z1771,Z1771⟩,⟨(R u57 Z2515 57),Z6512,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,(R Z7512 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z922,(R Z4866 u76 76),Z922,Z922⟩,⟨Z1924,(R Z5852 u112 112),Z1924,Z1924⟩,⟨(R Z2744 u61 61),Z6690,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3822,(R Z7744 u28 28),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4166 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1183,Z5221,Z1183,Z1183⟩,⟨Z2145,Z6138,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6892,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4532,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1659,(R Z5492 u112 112),Z1659,Z1659⟩,⟨(R Z2319 u61 61),Z6390,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3390,Z7154,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4707,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1823,Z5739,Z1823,Z1823⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6548 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3647,Z7572,Z3647,Z3647⟩⟩,⟨⟨Z976,(R Z4900 u76 76),Z976,Z976⟩,⟨Z1955,Z5968,Z1955,Z1955⟩,⟨Z2825,Z6741,Z2825,Z2825⟩,⟨Z3863,Z7808,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5267,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2186,Z6190,Z2186,Z2186⟩,⟨(R u126 Z3198 126),Z6976,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4570,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1704 65),Z5662,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2356 62),Z6428,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3447,(R Z7251 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4764 u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1854 116),(R Z5773 u112 112),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2635 u52 52),Z6584,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3708,Z7613,Z3708,Z3708⟩⟩,⟨⟨(R Z1070 u93 93),(R Z5098 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z6004,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2859 120),(R Z6796 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4020 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5152 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2031,Z6058,Z2031,Z2031⟩,⟨(R u121 Z2953 121),(R Z6843 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z166,Z4346,Z166,Z166⟩,⟨Z1388,Z5306,Z1388,Z1388⟩,⟨(R u107 Z2238 107),(R Z6256 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩,⟨⟨(R u26 Z456 26),Z4643,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1755,Z5694,Z1755,Z1755⟩,⟨(R u107 Z2439 107),Z6484,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3550,(R Z7354 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u26 Z882 26),(R Z4847 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1897,Z5831,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6644,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3776,Z7698,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4124 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R Z5181 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z6104,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3019 57),Z6866,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z266,(R Z4486 u112 112),Z266,Z266⟩,⟨(R u29 Z1568 29),(R Z5466 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u107 Z2270 107),(R Z6362 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3357,(R Z7130 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z550,Z4674,Z550,Z550⟩,⟨(R Z1790 u43 43),(R Z5725 u112 112),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2535 121),Z6520,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z7523 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z940,(R Z4882 u76 76),Z940,Z940⟩,⟨Z1928,Z5859,Z1928,Z1928⟩,⟨Z2764,Z6708,Z2764,Z2764⟩,⟨Z3830,(R Z7750 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4174 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5251 u112 112),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2160 u58 58),Z6150,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6896,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4539,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1672 1),Z5499,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2330,Z6404,Z2330,Z2330⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4718,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1831,Z5748,Z1831,Z1831⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6556 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3663,(R Z7588 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5062 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1963,Z5980,Z1963,Z1963⟩,⟨Z2839,Z6747,Z2839,Z2839⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4235,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1359,Z5273,Z1359,Z1359⟩,⟨(R u107 Z2217 107),Z6200,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3228,(R Z6993 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u1 Z398 1),Z4575,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,Z5667,Z1724,Z1724⟩,⟨(R u126 Z2380 126),Z6436,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,Z7259,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R Z4774 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1858 116),Z5778,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2645 116),Z6600,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3715,Z7639,Z3715,Z3715⟩⟩,⟨⟨(R Z1075 u93 93),(R (R Z5131 u84 84) u112 112),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1993 7),Z6012,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,(R Z6808 u28 28),Z2865,Z2865⟩,(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5165 u84 84) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2048,Z6070,Z2048,Z2048⟩,⟨(R u121 Z2957 121),Z6848,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4354,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1392,Z5443,Z1392,Z1392⟩,⟨Z2242,Z6270,Z2242,Z2242⟩,⟨Z3324,(R Z7097 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4648,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1760,Z5700,Z1760,Z1760⟩,⟨Z2459,(R Z6496 u28 28),Z2459,Z2459⟩,⟨Z3568,Z7364,Z3568,Z3568⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4852 u76 76) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1905,(R Z5838 u112 112),Z1905,Z1905⟩,⟨Z2719,Z6660,Z2719,Z2719⟩,⟨Z3783,Z7714,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4146 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),(R Z5189 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6118,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z6880,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z271 u14 14),Z4495,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u96 Z1588 96),Z5471,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3375,Z7138,Z3375,Z3375⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4687,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u107 Z1799 107),Z5730,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2544 121),Z6532,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,Z7533,Z3620,Z3620⟩⟩,⟨⟨Z958,(R (R Z4888 u76 76) u112 112),Z958,Z958⟩,⟨Z1937,Z5871,Z1937,Z1937⟩,⟨(R Z2770 u118 118),Z6725,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3839,(R Z7759 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4187 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1212 120),Z5256,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2166,Z6160,Z2166,Z2166⟩,⟨(R u116 Z3105 116),Z6910,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4548,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1678 1),Z5505,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2342,(R Z6412 u28 28),Z2342,Z2342⟩,⟨Z3427,Z7220,Z3427,Z3427⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4751 u76 76) u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1846,Z5762,Z1846,Z1846⟩,⟨(R u116 Z2602 116),(R Z6568 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3670,(R Z7592 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z1027,(R Z5067 u84 84),Z1027,Z1027⟩,⟨Z1972,Z5988,Z1972,Z1972⟩,⟨(R Z2850 u56 56),Z6756,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4247,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5287,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u107 Z2223 107),Z6212,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7003,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4584,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1735,(R Z5680 u112 112),Z1735,Z1735⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6448,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3506,Z7272,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R Z4780 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1862,Z5785,Z1862,Z1862⟩,⟨(R u116 Z2649 116),Z6610,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3737,Z7654,Z3737,Z3737⟩⟩,⟨⟨Z1080,(R Z5136 u84 84),Z1080,Z1080⟩,⟨(R u71 Z2007 71),Z6020,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6814,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4035 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R Z5170 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),Z6080,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),Z6856,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u29 Z1461 29),Z5448,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2256,Z6284,Z2256,Z2256⟩,⟨Z3331,Z7102,Z3331,Z3331⟩⟩,⟨⟨Z514,(R Z4655 u112 112),Z514,Z514⟩,⟨Z1764,Z5707,Z1764,Z1764⟩,⟨(R (R Z2480 u16 16) u64 64),Z6504,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3574,(R Z7502 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4861 u76 76) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1920,(R Z5843 u112 112),Z1920,Z1920⟩,⟨Z2731,Z6674,Z2731,Z2731⟩,⟨Z3805,(R Z7737 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4158 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6128,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),Z6888,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4514,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5487,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2310,Z6378,Z2310,Z2310⟩,⟨Z3384,Z7146,Z3384,Z3384⟩⟩,⟨⟨(R u29 Z618 29),Z4702,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1818,(R Z5734 u112 112),Z1818,Z1818⟩,⟨(R u121 Z2551 121),(R Z6540 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3641,Z7553,Z3641,Z3641⟩⟩,⟨⟨(R Z968 u84 84),(R Z4893 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1949,Z5960,Z1949,Z1949⟩,⟨(R u62 Z2781 62),Z6737,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,Z7783,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4207,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R Z5261 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6180,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6953,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4560,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1698 65),Z5657,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,⟨Z3437,Z7241,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4760 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1850 116),(R Z5768 u112 112),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2630,Z6576,Z2630,Z2630⟩,⟨Z3690,Z7598,Z3690,Z3690⟩⟩,⟨⟨(R u29 Z1038 29),(R Z5072 u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1976 u118 118),Z5996,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2855 120),(R Z6769 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3881⟩⟩,⟨⟨⟨Z155,Z4328,Z155,Z155⟩,⟨Z1373,(R Z5292 u112 112),Z1373,Z1373⟩,⟨(R u107 Z2228 107),Z6222,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3256,Z7044,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z428 65),(R Z4623 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1740,Z5685,Z1740,Z1740⟩,⟨Z2411,Z6460,Z2411,Z2411⟩,⟨Z3519,Z7289,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R Z4811 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5821 u112 112),Z1871,Z1871⟩,⟨Z2665,Z6620,Z2665,Z2665⟩,⟨Z3754,Z7674,Z3754,Z3754⟩⟩,⟨⟨Z1089,(R (R Z5141 u84 84) u112 112),Z1089,Z1089⟩,⟨(R u71 Z2016 71),Z6032,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z6829 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4012 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R Z5149 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6052,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),(R Z6840 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z162,Z4340,Z162,Z162⟩,⟨Z1384,Z5301,Z1384,Z1384⟩,⟨(R u107 Z2235 107),Z6244,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3317,Z7084,Z3317,Z3317⟩⟩,⟨⟨Z444,Z4632,Z444,Z444⟩,⟨Z1751,(R Z5691 u112 112),Z1751,Z1751⟩,⟨(R Z2426 u43 43),Z6476,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3545,Z7326,Z3545,Z3545⟩⟩,⟨⟨(R u26 Z875 26),(R Z4843 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1893,Z5827,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6636,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3762,(R Z7689 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4121 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R (R Z5176 u84 84) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2078 u72 72) u112 112),Z6092,(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6863,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4474,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨Z2261,Z6356,Z2261,Z2261⟩,⟨Z3352,Z7121,Z3352,Z3352⟩⟩,⟨⟨(R u107 Z535 107),(R Z4667 u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1787 u43 43),Z5713,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2518 57),Z6514,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z7515,Z3593,Z3593⟩⟩,⟨⟨Z926,(R Z4877 u76 76),Z926,Z926⟩,⟨Z1925,Z5855,Z1925,Z1925⟩,⟨(R Z2745 u61 61),Z6692,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3823,(R Z7745 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4168 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1194,Z5247,Z1194,Z1194⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z6893,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4534,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2320 u61 61),Z6392,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3412,Z7158,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4714,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1825,Z5741,Z1825,Z1825⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6550 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3649,(R Z7578 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z982,(R Z4903 u76 76),Z982,Z982⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨Z2836,Z6742,Z2836,Z2836⟩,⟨Z3864,Z7814,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4224,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5269,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,Z6192,Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z6978,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,Z4571,Z387,Z387⟩,⟨Z1706,Z5664,Z1706,Z1706⟩,⟨(R u62 Z2360 62),Z6430,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3449,(R Z7252 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4766 u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1855,Z5774,Z1855,Z1855⟩,⟨(R Z2637 u52 52),Z6586,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3710,Z7614,Z3710,Z3710⟩⟩,⟨⟨Z1072,(R Z5127 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z6006,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2860 120),Z6799,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4022 u76 76) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1125 u118 118),(R Z5153 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2035,Z6060,Z2035,Z2035⟩,⟨(R u121 Z2954 121),(R Z6844 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4347,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1389,Z5308,Z1389,Z1389⟩,⟨(R u107 Z2239 107),Z6260,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3321,Z7090,Z3321,Z3321⟩⟩,⟨⟨(R Z462 u14 14),Z4644,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1756,Z5696,Z1756,Z1756⟩,⟨Z2441,Z6490,Z2441,Z2441⟩,⟨Z3563,(R Z7355 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u26 Z884 26),(R Z4848 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1899,Z5833,Z1899,Z1899⟩,⟨(R u116 Z2706 116),Z6652,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3778,Z7699,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4130 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R Z5182 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),Z6108,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3020 57),Z6869,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4488 u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u29 Z1569 29),Z5467,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u107 Z2271 107),(R Z6364 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3359,(R Z7131 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z555,Z4675,Z555,Z555⟩,⟨(R Z1791 u43 43),Z5726,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2538 121),Z6522,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3609,(R Z7524 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z942,(R (R Z4883 u76 76) u112 112),Z942,Z942⟩,⟨Z1931,Z5862,Z1931,Z1931⟩,⟨(R Z2766 u118 118),Z6713,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3833,(R Z7751 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4176 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5252,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2161 u58 58),Z6152,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6897,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4540,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1674 1),Z5501,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2332,Z6406,Z2332,Z2332⟩,⟨Z3422,Z7208,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4720,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1833,Z5749,Z1833,Z1833⟩,⟨(R u116 Z2589 116),(R Z6558 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3665,(R Z7589 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5063 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1965,Z5982,Z1965,Z1965⟩,⟨Z2842,Z6751,Z2842,Z2842⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1361,Z5275,Z1361,Z1361⟩,⟨(R u107 Z2219 107),Z6202,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3229,(R Z6994 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u1 Z405 1),Z4576,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1726,Z5668,Z1726,Z1726⟩,⟨(R u126 Z2382 126),Z6438,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3501,Z7261,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4777 u76 76) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1859,Z5781,Z1859,Z1859⟩,⟨(R u116 Z2646 116),Z6602,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3729,(R Z7644 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z1076,(R Z5132 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6014,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2866,Z6810,Z2866,Z2866⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4030 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R Z5166 u84 84),Z1129,Z1129⟩,⟨Z2052,Z6074,Z2052,Z2052⟩,⟨(R u121 Z2958 121),Z6849,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z194,Z4355,Z194,Z194⟩,⟨Z1393,Z5444,Z1393,Z1393⟩,⟨Z2253,Z6272,Z2253,Z2253⟩,⟨Z3325,Z7098,Z3325,Z3325⟩⟩,⟨⟨Z493,(R Z4650 u112 112),Z493,Z493⟩,⟨Z1761,Z5701,Z1761,Z1761⟩,⟨(R Z2475 u64 64),Z6498,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,(R Z7491 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4853 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1911,(R Z5839 u112 112),Z1911,Z1911⟩,⟨Z2722,Z6664,Z2722,Z2722⟩,⟨Z3789,Z7723,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4148 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R Z5192 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6120,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6884,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z272 u14 14),Z4506,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1597,Z5482,Z1597,Z1597⟩,⟨Z2299,Z6372,Z2299,Z2299⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4688,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u107 Z1805 107),Z5731,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),(R Z6534 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z7547,Z3632,Z3632⟩⟩,⟨⟨(R Z964 u84 84),(R Z4889 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1945,Z5954,Z1945,Z1945⟩,⟨Z2771,Z6731,Z2771,Z2771⟩,⟨Z3840,(R Z7760 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5257,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2171,Z6168,Z2171,Z2171⟩,⟨(R u116 Z3117 116),Z6913,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4552,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1689 65),Z5653,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2344,Z6414,Z2344,Z2344⟩,⟨Z3428,Z7223,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4756 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1847 116),Z5764,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2611 u118 118),Z6570,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3674,(R Z7593 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u29 Z1028 29),(R Z5068 u84 84),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R Z1973 u118 118),(R Z5990 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2852 120),Z6757,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4248,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1369,Z5288,Z1369,Z1369⟩,⟨(R u107 Z2224 107),Z6214,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7039,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4586,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1736,Z5681,Z1736,Z1736⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6450,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3509,Z7273,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),(R Z4782 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1863 116),Z5788,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2655,Z6614,Z2655,Z2655⟩,⟨Z3738,Z7661,Z3738,Z3738⟩⟩,⟨⟨Z1082,(R Z5137 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6026,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2914 120),Z6818,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4036 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),(R Z5171 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,Z6084,Z2057,Z2057⟩,⟨(R u121 Z2962 121),Z6858,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4366,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5449,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2257,Z6292,Z2257,Z2257⟩,⟨Z3337,Z7103,Z3337,Z3337⟩⟩,⟨⟨(R Z515 u43 43),(R Z4656 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1765,Z5709,Z1765,Z1765⟩,⟨Z2507,Z6506,Z2507,Z2507⟩,⟨Z3575,Z7504,Z3575,Z3575⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4862 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1921,(R Z5845 u112 112),Z1921,Z1921⟩,⟨Z2735,Z6678,Z2735,Z2735⟩,⟨Z3806,(R Z7741 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R Z4160 u84 84),Z35,Z35⟩,⟨(R u71 Z1175 71),Z5216,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z6130 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),Z6889,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z296 u72 72),Z4516,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5488 u112 112),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2313,Z6380,Z2313,Z2313⟩,⟨Z3385,Z7147,Z3385,Z3385⟩⟩,⟨⟨(R Z621 u14 14),Z4703,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1819,(R Z5736 u112 112),Z1819,Z1819⟩,⟨Z2556,(R Z6542 u28 28),Z2556,Z2556⟩,⟨Z3642,Z7557,Z3642,Z3642⟩⟩,⟨⟨Z969,(R Z4894 u76 76),Z969,Z969⟩,⟨Z1951,Z5962,Z1951,Z1951⟩,⟨(R u62 Z2789 62),(R Z6738 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3860,Z7784,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5262,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2180,Z6182,Z2180,Z2180⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6955,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4562 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1700 65),Z5658,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2348,Z6422,Z2348,Z2348⟩,⟨Z3441,Z7244,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4761 u76 76) u84 84) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1851,(R Z5769 u112 112),Z1851,Z1851⟩,⟨Z2631,Z6578,Z2631,Z2631⟩,⟨Z3691,Z7599,Z3691,Z3691⟩⟩,⟨⟨Z1046,(R Z5090 u84 84),Z1046,Z1046⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨(R u120 Z2856 120),Z6771,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3882⟩⟩,⟨⟨⟨Z158,Z4330,Z158,Z158⟩,⟨Z1375,(R Z5294 u112 112),Z1375,Z1375⟩,⟨(R u107 Z2230 107),Z6224,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3257,Z7054,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z430 65),(R Z4624 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1743,Z5686,Z1743,Z1743⟩,⟨Z2415,Z6464,Z2415,Z2415⟩,⟨Z3521,(R Z7310 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z859,(R Z4838 u76 76),Z859,Z859⟩,⟨Z1873,(R Z5822 u112 112),Z1873,Z1873⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6626,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3756,Z7675,Z3756,Z3756⟩⟩,⟨⟨Z1092,(R Z5142 u84 84),Z1092,Z1092⟩,⟨(R u71 Z2018 71),Z6036,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6832,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4018 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R (R Z5150 u84 84) u112 112),Z1108,Z1108⟩,⟨Z2024,Z6054,Z2024,Z2024⟩,⟨(R u121 Z2951 121),(R Z6841 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z163,(R Z4342 u112 112),Z163,Z163⟩,⟨Z1385,Z5302,Z1385,Z1385⟩,⟨(R u107 Z2236 107),Z6248,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3318,(R Z7085 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z454 26),Z4636,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1752,(R Z5692 u112 112),Z1752,Z1752⟩,⟨(R Z2427 u43 43),Z6478,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3546,Z7337,Z3546,Z3546⟩⟩,⟨⟨Z877,(R Z4844 u76 76),Z877,Z877⟩,⟨Z1894,Z5828,Z1894,Z1894⟩,⟨(R u116 Z2700 116),Z6638,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3763,(R Z7690 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4122 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1148 7),(R (R Z5177 u84 84) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6864,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z247,Z4476,Z247,Z247⟩,⟨(R u29 Z1564 29),(R Z5457 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2262,Z6358,Z2262,Z2262⟩,⟨Z3353,(R Z7128 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4668 u112 112),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,⟨(R u57 Z2521 57),Z6516,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3594,Z7517,Z3594,Z3594⟩⟩,⟨⟨Z932,(R Z4879 u76 76),Z932,Z932⟩,⟨Z1926,Z5856,Z1926,Z1926⟩,⟨Z2757,Z6698,Z2757,Z2757⟩,⟨Z3824,(R Z7747 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1203 u32 32),Z5248,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2157 u58 58),Z6144,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6894,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4535,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1666 1),Z5495,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2321 u61 61),Z6400,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3413,Z7163,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4715,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1827,Z5742,Z1827,Z1827⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6552 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3651,Z7581,Z3651,Z3651⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5058 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1959,Z5976,Z1959,Z1959⟩,⟨Z2837,Z6743,Z2837,Z2837⟩,⟨Z3866,Z7823,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R Z4228 u112 112),Z88,Z88⟩,⟨Z1341,(R Z5270 u112 112),Z1341,Z1341⟩,⟨Z2188,(R Z6194 u28 28),Z2188,Z2188⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6982 u28 28),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4572,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,(R Z5665 u112 112),Z1712,Z1712⟩,⟨(R u62 Z2362 62),Z6432,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3477,(R Z7253 u28 28),Z3477,Z3477⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4767 u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1856 116),Z5775,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2642 116),Z6588,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3712,Z7623,Z3712,Z3712⟩⟩,⟨⟨(R Z1073 u93 93),(R Z5128 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1990 7),Z6008,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2862,Z6801,Z2862,Z2862⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4023 u76 76) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5155 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2041,(R Z6064 u28 28),Z2041,Z2041⟩,⟨(R u121 Z2955 121),(R Z6845 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4348,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1390,Z5309,Z1390,Z1390⟩,⟨(R u107 Z2240 107),Z6264,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3322,Z7091,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z473 78),Z4645,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1758,Z5697,Z1758,Z1758⟩,⟨(R u107 Z2444 107),Z6492,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3564,(R Z7356 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z897,(R Z4849 u76 76),Z897,Z897⟩,⟨Z1900,Z5834,Z1900,Z1900⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6656,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3780,Z7708,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4142 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),(R Z5185 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6114,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),Z6874,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4492,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1578 u32 32),Z5468,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u107 Z2276 107),Z6366,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3372,(R Z7132 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z561,Z4676,Z561,Z561⟩,⟨(R u107 Z1793 107),Z5727,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2541 121),Z6524,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7525 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z943,(R (R Z4884 u76 76) u112 112),Z943,Z943⟩,⟨Z1935,Z5864,Z1935,Z1935⟩,⟨(R Z2767 u118 118),(R Z6721 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3835,(R Z7753 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4182 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5253,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2162 u58 58),Z6154,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6898,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4546,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u1 Z1675 1),Z5502,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2334,Z6408,Z2334,Z2334⟩,⟨Z3424,Z7211,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4730,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1836,Z5752,Z1836,Z1836⟩,⟨(R u116 Z2590 116),(R Z6560 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3666,(R Z7590 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z1023,(R Z5065 u84 84),Z1023,Z1023⟩,⟨Z1968,Z5984,Z1968,Z1968⟩,⟨(R Z2848 u56 56),(R Z6754 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4239,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5285 u112 112),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u107 Z2220 107),Z6208,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3231,(R Z6995 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),Z4582,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,Z5670,Z1729,Z1729⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6440,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3503,Z7267,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R Z4778 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1860 116),Z5782,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2647 116),Z6606,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3733,(R Z7646 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z1077,(R Z5133 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6016,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2877,Z6811,Z2877,Z2877⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4031 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),(R Z5167 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z6076,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2959 121),Z6850,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4356,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1427 96),Z5446,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2254,Z6276,Z2254,Z2254⟩,⟨Z3326,Z7099,Z3326,Z3326⟩⟩,⟨⟨Z496,(R Z4652 u112 112),Z496,Z496⟩,⟨Z1762,Z5703,Z1762,Z1762⟩,⟨(R (R Z2477 u16 16) u64 64),Z6500,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3570,Z7494,Z3570,Z3570⟩⟩,⟨⟨(R Z913 u84 84),(R Z4857 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1914,(R Z5841 u112 112),Z1914,Z1914⟩,⟨Z2723,Z6670,Z2723,Z2723⟩,⟨Z3801,(R Z7734 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z5210,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6124,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3045 121),Z6885,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4508,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5483,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2304,Z6374,Z2304,Z2304⟩,⟨Z3380,Z7141,Z3380,Z3380⟩⟩,⟨⟨Z599,Z4691,Z599,Z599⟩,⟨(R u107 Z1808 107),(R Z5732 u112 112),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2548 121),(R Z6536 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z7548,Z3633,Z3633⟩⟩,⟨⟨(R Z966 u84 84),(R Z4890 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1946,Z5956,Z1946,Z1946⟩,⟨(R u62 Z2777 62),Z6734,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3854,Z7776,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4205,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5258,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2173,Z6172,Z2173,Z2173⟩,⟨(R Z3120 u128 128),Z6926,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4558,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u65 Z1692 65),Z5655,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨Z3430,Z7231,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4757 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1848,Z5766,Z1848,Z1848⟩,⟨Z2613,Z6572,Z2613,Z2613⟩,⟨Z3675,(R Z7594 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z1030,(R Z5069 u84 84),Z1030,Z1030⟩,⟨(R Z1974 u118 118),(R Z5992 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2853 120),Z6759,(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1370,Z5290,Z1370,Z1370⟩,⟨(R u107 Z2225 107),Z6216,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3254,Z7040,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z424 65),Z4587,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1738,Z5682,Z1738,Z1738⟩,⟨Z2401,Z6452,Z2401,Z2401⟩,⟨Z3512,Z7274,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R Z4801 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1864 116),(R Z5817 u112 112),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2658,Z6616,Z2658,Z2658⟩,⟨Z3739,Z7667,Z3739,Z3739⟩⟩,⟨⟨Z1083,(R Z5138 u84 84),Z1083,Z1083⟩,⟨(R u71 Z2012 71),Z6028,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6819 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),(R (R Z5172 u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2059 120),Z6086,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2963 121),Z6859,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4469,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5450,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2258,Z6350,Z2258,Z2258⟩,⟨Z3339,Z7110,Z3339,Z3339⟩⟩,⟨⟨(R Z517 u43 43),(R Z4658 u112 112),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1766,(R Z5710 u112 112),Z1766,Z1766⟩,⟨(R u57 Z2509 57),Z6508,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z7506,Z3579,Z3579⟩⟩,⟨⟨Z919,(R Z4863 u76 76),Z919,Z919⟩,⟨Z1922,(R Z5846 u112 112),Z1922,Z1922⟩,⟨(R Z2740 u61 61),Z6680,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3818,(R Z7742 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4162 u84 84) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1177,Z5218,Z1177,Z1177⟩,⟨Z2136,(R Z6132 u28 28),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6890,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4524,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5489 u112 112),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R Z2316 u61 61),Z6382,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3386,Z7151,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z632 78),Z4704,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1820,(R Z5737 u112 112),Z1820,Z1820⟩,⟨Z2560,(R Z6544 u28 28),Z2560,Z2560⟩,⟨Z3644,Z7563,Z3644,Z3644⟩⟩,⟨⟨Z971,(R Z4896 u76 76),Z971,Z971⟩,⟨Z1952,Z5964,Z1952,Z1952⟩,⟨(R u62 Z2790 62),Z6739,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3861,Z7798,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4212,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5264,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2183,Z6184,Z2183,Z2183⟩,⟨(R u62 Z3191 62),(R Z6961 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4564 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1701 65),Z5659,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2351 62),Z6424,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,(R Z7249 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4762 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1852 116),(R Z5770 u112 112),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2632,Z6580,Z2632,Z2632⟩,⟨Z3696,Z7608,Z3696,Z3696⟩⟩,⟨⟨Z1053,(R Z5094 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1981 7),Z6000,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2857 120),Z6772,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3883⟩⟩,⟨⟨⟨Z159,Z4331,Z159,Z159⟩,⟨Z1376,(R Z5296 u112 112),Z1376,Z1376⟩,⟨(R u107 Z2232 107),Z6232,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3258 u128 128),(R Z7058 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1746,(R Z5687 u112 112),Z1746,Z1746⟩,⟨Z2417,Z6468,Z2417,Z2417⟩,⟨Z3524,Z7314,Z3524,Z3524⟩⟩,⟨⟨Z864,(R Z4839 u76 76),Z864,Z864⟩,⟨Z1876,Z5823,Z1876,Z1876⟩,⟨(R u116 Z2694 116),Z6628,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3757,Z7677,Z3757,Z3757⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5144 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),Z6040,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6834,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4019 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R Z5151 u84 84),Z1114,Z1114⟩,⟨Z2030,Z6056,Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R Z6842 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z164,(R Z4344 u112 112),Z164,Z164⟩,⟨Z1386,Z5305,Z1386,Z1386⟩,⟨(R u107 Z2237 107),Z6252,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3319,Z7086,Z3319,Z3319⟩⟩,⟨⟨Z455,Z4642,Z455,Z455⟩,⟨Z1753,Z5693,Z1753,Z1753⟩,⟨(R u107 Z2438 107),Z6480,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3547,Z7347,Z3547,Z3547⟩⟩,⟨⟨(R u26 Z879 26),(R Z4845 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1895,Z5830,Z1895,Z1895⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6642,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3775,(R Z7691 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4123 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),(R Z5179 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6865,Z3018,Z3018⟩⟩,⟨⟨Z263,Z4482,Z263,Z263⟩,⟨(R u29 Z1566 29),Z5460,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2266 u43 43),Z6360,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3355,(R Z7129 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z548,(R Z4670 u112 112),Z548,Z548⟩,⟨(R Z1789 u43 43),Z5716,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2522 57),Z6518,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3595,Z7518,Z3595,Z3595⟩⟩,⟨⟨Z938,(R Z4881 u76 76),Z938,Z938⟩,⟨Z1927,Z5858,Z1927,Z1927⟩,⟨Z2761,Z6700,Z2761,Z2761⟩,⟨Z3825,(R Z7749 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4171 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1205 u56 56),Z5250,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2159 u58 58),Z6148,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4536,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u1 Z1669 1),Z5498,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2323,Z6402,Z2323,Z2323⟩,⟨Z3415,Z7181,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z683 78),Z4716,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1829,Z5745,Z1829,Z1829⟩,⟨(R Z2585 u58 58),(R Z6554 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3661,Z7584,Z3661,Z3661⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5061 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1961,Z5978,Z1961,Z1961⟩,⟨Z2838,Z6744,Z2838,Z2838⟩,⟨Z3868,Z7827,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4232,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨(R u107 Z2216 107),(R Z6196 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3211,Z6988,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),Z4574,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1723,Z5666,Z1723,Z1723⟩,⟨(R u62 Z2365 62),Z6434,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3498,Z7258,Z3498,Z3498⟩⟩,⟨⟨(R Z833 u25 25),(R Z4772 u76 76),(R Z833 u25 25),(R Z833 u25 25)⟩,⟨Z1857,Z5777,Z1857,Z1857⟩,⟨(R u116 Z2643 116),Z6592,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3713,Z7637,Z3713,Z3713⟩⟩,⟨⟨(R Z1074 u93 93),(R Z5130 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1992 7),Z6010,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,Z6802,Z2864,Z2864⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4024 u76 76) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5156 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2045,Z6068,Z2045,Z2045⟩,⟨(R u121 Z2956 121),(R Z6847 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4350,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1391,Z5312,Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z6268,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3323,Z7096,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z484 78),Z4646,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1759,Z5698,Z1759,Z1759⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6494 u28 28),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3566,(R Z7358 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z909,(R Z4851 u76 76),Z909,Z909⟩,⟨Z1903,Z5837,Z1903,Z1903⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6658,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3782,Z7713,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4144 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),(R Z5188 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z6116,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z6878,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z270,Z4494,Z270,Z270⟩,⟨(R u96 Z1586 96),Z5469,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6368,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3373,(R Z7133 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z4686,(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u107 Z1796 107),Z5728,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2542 121),Z6530,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7526 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z956,(R (R Z4887 u76 76) u112 112),Z956,Z956⟩,⟨Z1936,Z5868,Z1936,Z1936⟩,⟨(R Z2769 u118 118),Z6724,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3837,(R Z7754 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4184 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1210 96),Z5254,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2164,Z6158,Z2164,Z2164⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6900,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4547,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1677 1),Z5504,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2336,(R Z6410 u28 28),Z2336,Z2336⟩,⟨Z3425,(R Z7217 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z696 78),Z4731,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1845,(R Z5761 u112 112),Z1845,Z1845⟩,⟨Z2596,(R Z6566 u28 28),Z2596,Z2596⟩,⟨Z3668,(R Z7591 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u29 Z1025 29),(R (R Z5066 u84 84) u112 112),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R Z1971 u118 118),Z5986,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2849 u56 56),Z6755,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4240,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5286,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u107 Z2222 107),Z6210,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4583,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1734,Z5671,Z1734,Z1734⟩,⟨(R u126 Z2391 126),Z6446,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z7268,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),(R Z4779 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1861 116),Z5784,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2648 116),Z6608,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3735,(R Z7648 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z1079,(R Z5134 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6018,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6813,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4034 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R Z5168 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),Z6078,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2960 121),Z6852,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4362,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5447 u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2255,Z6280,Z2255,Z2255⟩,⟨Z3328,Z7100,Z3328,Z3328⟩⟩,⟨⟨Z499,(R Z4654 u112 112),Z499,Z499⟩,⟨Z1763,Z5704,Z1763,Z1763⟩,⟨(R (R Z2479 u16 16) u64 64),Z6502,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3572,Z7497,Z3572,Z3572⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4860 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,(R Z5842 u112 112),Z1919,Z1919⟩,⟨Z2726,Z6672,Z2726,Z2726⟩,⟨Z3803,(R Z7735 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4152 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),Z5211,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6126,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6887,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4510,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u96 Z1637 96),Z5484,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2308,Z6376,Z2308,Z2308⟩,⟨Z3382,Z7145,Z3382,Z3382⟩⟩,⟨⟨(R u29 Z615 29),Z4695,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1814,(R Z5733 u112 112),Z1814,Z1814⟩,⟨(R u121 Z2550 121),(R Z6538 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,Z7552,Z3635,Z3635⟩⟩,⟨⟨(R Z967 u84 84),(R Z4892 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1948,Z5958,Z1948,Z1948⟩,⟨(R u62 Z2780 62),Z6735,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3858,Z7778,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),Z5260,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,Z6178,Z2175,Z2175⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4559,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1695 65),(R Z5656 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2346,Z6418,Z2346,Z2346⟩,⟨Z3434,Z7232,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4758 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1849,Z5767,Z1849,Z1849⟩,⟨Z2626,Z6574,Z2626,Z2626⟩,⟨Z3689,(R Z7596 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u29 Z1032 29),(R Z5071 u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1975 u118 118),Z5994,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2854 120),Z6760,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3880⟩⟩,⟨⟨⟨Z141,Z4324,Z141,Z141⟩,⟨Z1372,Z5291,Z1372,Z1372⟩,⟨(R u107 Z2226 107),Z6218,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3255,(R Z7043 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z427 65),(R Z4622 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1739,Z5683,Z1739,Z1739⟩,⟨Z2404,(R Z6456 u28 28),Z2404,Z2404⟩,⟨Z3517,Z7283,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z4809 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1866,(R Z5819 u112 112),Z1866,Z1866⟩,⟨Z2659,Z6618,Z2659,Z2659⟩,⟨Z3741,Z7673,Z3741,Z3741⟩⟩,⟨⟨Z1088,(R Z5140 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z6030,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6823,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),(R (R Z5173 u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2062 120),Z6088,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2964 121),Z6860,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4470,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5452,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2259,Z6352,Z2259,Z2259⟩,⟨Z3341,Z7112,Z3341,Z3341⟩⟩,⟨⟨(R Z518 u43 43),(R Z4660 u112 112),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1768,Z5711,Z1768,Z1768⟩,⟨(R u57 Z2512 57),Z6510,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z7508,Z3589,Z3589⟩⟩,⟨⟨Z921,(R Z4864 u76 76),Z921,Z921⟩,⟨Z1923,(R Z5848 u112 112),Z1923,Z1923⟩,⟨(R Z2741 u61 61),Z6688,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3821,(R Z7743 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4164 u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨Z2140,Z6136,Z2140,Z2140⟩,⟨(R u121 Z3057 121),(R Z6891 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4528 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5490 u112 112),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2318 u61 61),Z6386,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3388,Z7153,Z3388,Z3388⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4706,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨Z2567,(R Z6546 u28 28),Z2567,Z2567⟩,⟨Z3645,(R Z7568 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z973,(R Z4899 u76 76),Z973,Z973⟩,⟨Z1954,Z5966,Z1954,Z1954⟩,⟨(R u62 Z2792 62),Z6740,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3862,Z7799,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4214,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5266,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2185,Z6188,Z2185,Z2185⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6964,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4568,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1703 65),Z5661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2354 62),Z6426,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,(R Z7250 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z811,(R (R Z4763 u76 76) u84 84),Z811,Z811⟩,⟨Z1853,(R Z5772 u112 112),Z1853,Z1853⟩,⟨(R Z2634 u52 52),Z6582,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3707,Z7612,Z3707,Z3707⟩⟩,⟨⟨Z1056,(R Z5096 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z6002,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2858 120),Z6773,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3885⟩⟩,⟨⟨⟨Z160,Z4332,Z160,Z160⟩,⟨Z1377,(R Z5297 u112 112),Z1377,Z1377⟩,⟨(R u107 Z2233 107),Z6238,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3259 u128 128),Z7062,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z436,Z4630,Z436,Z436⟩,⟨Z1749,(R Z5688 u112 112),Z1749,Z1749⟩,⟨(R Z2423 u43 43),Z6470,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3531,Z7316,Z3531,Z3531⟩⟩,⟨⟨(R u26 Z866 26),(R Z4841 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1879,Z5824,Z1879,Z1879⟩,⟨(R u116 Z2695 116),Z6632,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3759,Z7682,Z3759,Z3759⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5146 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),Z6046,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6835,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R Z4008 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37546 ok37546)
