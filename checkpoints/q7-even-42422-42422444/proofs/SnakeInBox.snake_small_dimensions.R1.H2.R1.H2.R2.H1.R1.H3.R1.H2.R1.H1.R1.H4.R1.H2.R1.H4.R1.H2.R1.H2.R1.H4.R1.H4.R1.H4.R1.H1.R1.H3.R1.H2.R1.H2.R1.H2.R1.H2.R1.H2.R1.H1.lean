import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s30382 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 119852807667752) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295801989) (lf 1026937269984690260) (lf 14295801989) (lf 14295801989)) (node (lf 1062978719843958954) (lf 7969732107153134878732) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 352267) (lf 116557561364532) (lf 352267) (lf 352267)) (node (lf 10920724719606218145828) (lf 963864884029079596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 121510062301325) (lf 1103512759717183496) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130777) (lf 8781478922788425629716) (lf 16712130777) (lf 16712130777))) (node (node (lf 14027202705) (lf 116557561593940) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 117654187327540) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002017000365523092) (lf 1103496271471706186) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178785) (lf 6789149501329412243482) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 85769423585308) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 8486421110491804434490) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 7969741112153366380552) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 7453313359374526644262) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 963856091493089308) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 981890277923356712) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 1035945568885276758) (lf 15503843527) (lf 15503843527)) (node (lf 16040943847) (lf 6124994653782087483412) (lf 16040943847) (lf 16040943847))) (node (node (lf 112711552835717) (lf 105562176487478) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 8412679162496524402732) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 1103473178237517846) (lf 7449731143) (lf 7449731143)) (node (lf 925793) (lf 7969714098252183502870) (lf 925793) (lf 925793))) (node (node (lf 1220629) (lf 1117012562409111563) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 126451354222644) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 5903624711100845686792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195179) (lf 7231871362397781671968) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539944263818) (lf 8486421093999130017820) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405487) (lf 8412670166292385923136) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 7969849198544423469064) (lf 1876069) (lf 1876069)) (node (lf 3539287) (lf 7453313364872084783152) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630618117) (lf 116553870016519) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642914) (lf 116555749425192) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712265) (lf 9150612001129799385178) (lf 1712265) (lf 1712265)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 918836583665713163) (lf 1433745) (lf 1433745)) (node (lf 130303739125901) (lf 105557411676212) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448525) (lf 1103478676869480486) (lf 14027448525) (lf 14027448525)) (node (lf 3293449) (lf 6789194535126662774806) (lf 3293449) (lf 3293449))) (node (node (lf 5838659603) (lf 126451354222603) (lf 5838659603) (lf 5838659603)) (node (lf 34638307581975) (lf 1116998268757737526) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006221012) (lf 7674521149379438624776) (lf 136354006221012) (lf 136354006221012)) (node (lf 3473717) (lf 7010510435711887654948) (lf 3473717) (lf 3473717))) (node (node (lf 121506572230797) (lf 85769423945756) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272048) (lf 1116998268757999680) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007367) (lf 7231790286609372577804) (lf 15504007367) (lf 15504007367)) (lf 3359079))) (node (node (node (lf 73735) (lf 94567328546860) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 1053968763756265512) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634058124478226456714) (lf 1117018059967430756) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023543) (lf 6789149498030877360148) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 105562176880704) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 1035933474257109044) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1103496269726875696) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 7969903249436533407766) (lf 3227927) (lf 3227927))) (node (node (lf 5972959255) (lf 85768349745180) (lf 5972959255) (lf 5972959255)) (node (lf 8120639543) (lf 119853210615862) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 7969714090555602108424) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7969849213937586257956) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 94565516541992) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1035940071327137868) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 6125012663782550487052) (lf 1925227) (lf 1925227)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 85771235426332) (lf 155659) (lf 155659)) (node (lf 105563922088080) (lf 128649974431784) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377182341) (lf 1117009263874277460) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726061) (lf 7453250294686092181516) (lf 15906726061) (lf 15906726061))) (node (node (lf 1400971) (lf 119856096297012) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 1116987273641377836) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1103478675124649996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007277) (lf 7969876226739257507860) (lf 2007277) (lf 2007277))) (node (node (lf 3422724115) (lf 117654187327499) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446953) (lf 1117010363385823284) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106587159) (lf 5682227753418909384712) (lf 48934106587159) (lf 48934106587159)) (node (lf 3309861) (lf 7453277323980437848090) (lf 3309861) (lf 3309861))) (node (node (lf 85231410240267290920763402) (lf 954848888547098652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 963872581281824826) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024067) (lf 7969759126551875895304) (lf 6913024067) (lf 6913024067)) (node (lf 3293521) (lf 7453340380972290916390) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597579) (lf 1116978477548142603) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 954875276826345512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630405) (lf 8486529212276024311894) (lf 1630405) (lf 1630405)) (node (lf 16040911023) (lf 7305586274501646270484) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 116557561364534) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 981879284283686956) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1103478676466827296) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 6789140491931134230550) (lf 3187075) (lf 3187075))) (node (node (lf 3556941829) (lf 126450683084811) (lf 3556941829) (lf 3556941829)) (node (lf 12550824099) (lf 963872580610506806) (lf 12550824099) (lf 12550824099)) (node (lf 5973401685) (lf 6493920521460625080328) (lf 5973401685) (lf 5973401685)) (node (lf 3375405) (lf 7674638256163890004000) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575583) (lf 8412679173491640680512) (lf 12953575583) (lf 12953575583)) (node (lf 195719848296484) (lf 7674755336560062316552) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473755) (lf 7969930285327948841008) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 117656804573224) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 1117010363385823272) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 1035953265466703968) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 7674566191972782178324) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 102263910301754) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 6442893364) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1103492970520854566) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 7453313350578433622038) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 128652189499498) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855638) (lf 112157702848566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 190221619183642) (lf 6125012661583527231496) (lf 190221619183642) (lf 190221619183642)) (node (lf 3408183) (lf 7010528450110397169700) (lf 3408183) (lf 3408183))) (node (node (lf 720662262378037388) (lf 9150611967044938924060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 1116998268758130752) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040911015) (lf 7969660049559096819724) (lf 16040911015) (lf 16040911015)) (lf 3359083))) (node (node (node (lf 1122439) (lf 94564442800139) (lf 1122439) (lf 1122439)) (node (lf 126455515504774) (lf 136347495825448) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388921925) (lf 1103458883646619656) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 7674593213570546450452) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1053954470104891403) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 963882476215304244) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369477) (lf 1103489673193881656) (lf 48933972369477) (lf 48933972369477)) (node (lf 3490073) (lf 6125039693076896153626) (lf 3490073) (lf 3490073))) (node (node (lf 2214764553) (lf 1116978477548240924) (lf 2214764553) (lf 2214764553)) (node (lf 8120639541) (lf 126450683084854) (lf 8120639541) (lf 8120639541)) (node (lf 995415378645057692) (lf 6789140484234552836104) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3342661) (lf 8781623046772594769956) (lf 3342661) (lf 3342661))) (node (node (lf 10671579287) (lf 105557411659816) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 8634103159368411021388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 7453178237092054122508) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 85765531074571) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 954865381221548072) (lf 2885984291) (lf 2885984291)) (node (lf 12027664488512300269574) (lf 1053958868554301524) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1067481769849749676) (lf 7453313345080875483148) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 80999653353768227677749252) (lf 125353386082356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 864785692898099244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 1103512759985618956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023663) (lf 7453178242589612261398) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 1035945571368353878) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491159056) (lf 125351037239348) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441748119) (lf 6272523563778688778248) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260711) (lf 6789140497428692369440) (lf 3260711) (lf 3260711))) (node (node (lf 87421711769747) (lf 1035913683047727132) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155389082) (lf 981886980865081402) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789635) (lf 7674638242969750470664) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 7969903258232626429990) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 9328558120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 1053954470104891432) (lf 55528894308389) (lf 55528894308389)) (node (lf 1777863) (lf 8634112172065223917654) (lf 1777863) (lf 1777863)) (node (lf 62129856716849) (lf 6493947549655459119124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 6442893323) (lf 253969) (lf 253969)) (node (lf 1351106279510458404) (lf 94565516967980) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 1103478676735262756) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 6789149499130388987926) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 9329049696) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869908) (lf 102262098051126) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526963769429) (lf 7969660047360073564168) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 7674674284960909033504) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305635340) (lf 8043744272225569259548) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581121) (lf 8412697187890150195264) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 5682263784414951669772) (lf 15369543845) (lf 15369543845)) (node (lf 3490145) (lf 7674728341350577111096) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 9328918568) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 125351037239336) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 1053968763756265568) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 6493992585651732906004) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 918839882200645639) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 136347495350324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 1103478677137915946) (lf 6107586579) (lf 6107586579)) (node (lf 3162383) (lf 7453340372176197894166) (lf 3162383) (lf 3162383))) (node (node (lf 117657878806662) (lf 136347495825419) (lf 117657878806662) (lf 117657878806662)) (node (lf 1515577) (lf 1035944469373550646) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 6125039683181291503624) (lf 14832853147) (lf 14832853147)) (node (lf 3391803) (lf 7010555471708161441828) (lf 3391803) (lf 3391803))) (node (node (lf 990879889489035404) (lf 837764092583575592) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 8412679180088710447180) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 6272568601973985820684) (lf 135805726941383) (lf 135805726941383)) (lf 3506539))) (node (node (node (lf 1122313) (lf 94567329038380) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 954857684640104492) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104460) (lf 1103473177297993736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130791) (lf 7969759133148945661972) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 963886874261880843) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 112157702848564) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 1103500668310323256) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244315) (lf 7674566195271317061658) (lf 3244315) (lf 3244315))) (node (node (lf 5972860937) (lf 9150359765465805717532) (lf 5972860937) (lf 5972860937)) (node (lf 8120639529) (lf 125351842578486) (lf 8120639529) (lf 8120639529)) (node (lf 1761487) (lf 7674584199774221926408) (lf 1761487) (lf 1761487)) (node (lf 3293511) (lf 6789194543922755797030) (lf 3293511) (lf 3293511))) (node (node (lf 1302679) (lf 119852807651368) (lf 1302679) (lf 1302679)) (node (lf 11953940561512599404548) (lf 963886874932985940) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307900137643) (lf 6125039685380314759180) (lf 130307900137643) (lf 130307900137643)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 954848891969896476) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 102262098051112) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 8486484176279750525014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 8781559983183671934988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112710479126669) (lf 7516618763) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 954857685445673004) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 1103483073708097556) (lf 5436465223) (lf 5436465223)) (node (lf 16510730430) (lf 6789122477532624715798) (lf 16510730430) (lf 16510730430))) (node (node (lf 14161207443) (lf 119853210615819) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 136347495694388) (lf 105564995961004) (lf 105564995961004)) (node (lf 118211661586583) (lf 7674476113383164837896) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408169) (lf 7674584212968361459744) (lf 3408169) (lf 3408169))) (node (node (lf 120409073885339) (lf 837755300114546716) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244511) (lf 1116994970223116346) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 7453313342881852227592) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 7674638261661448142890) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 105562176487464) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 981901273039798312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1777861) (lf 1026940568519573594) (lf 1777861) (lf 1777861)) (node (lf 974931) (lf 7969687075554907602964) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 9329049654) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1026915280557473836) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 1103496268921569316) (lf 62128917192781) (lf 62128917192781)) (node (lf 3383707) (lf 7674593214670058078230) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 125351842578443) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638441930791) (lf 981890277923356726) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384981) (lf 6493929528659879837704) (lf 14564384981) (lf 14564384981)) (node (lf 3309873) (lf 8781623044573571514400) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397517) (lf 8634040082585348653084) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 1026926274868412480) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 6272559594774731063308) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424613) (lf 7969885253729721565240) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 128652189450280) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 136347495694376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 1117021358502264928) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108019663920054450) (lf 7305649324896429572116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187857) (lf 981890277923356683) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 954868679756480564) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1103483075587145776) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 7674728322658879438870) (lf 3293455) (lf 3293455))) (node (node (lf 3825393685) (lf 85765531172892) (lf 3825393685) (lf 3825393685)) (node (lf 66524279136309) (lf 1026938369496236086) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 7231844327605877866504) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 7969786163542802956324) (lf 3244351) (lf 3244351))) (node (node (lf 4228128799) (lf 94564442800168) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 8486484170782192386124) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 7453160222693544607756) (lf 1892581) (lf 1892581)) (lf 3285391))) (node (node (node (lf 79174032212100) (lf 105557411659787) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339370061861) (lf 1116987273641361452) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871749) (lf 1103490769484300296) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781975) (lf 7231952420594004721684) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456905) (lf 116554675683339) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 1026937269984591924) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 1103512763743715396) (lf 121510330671253) (lf 121510330671253)) (node (lf 3375389) (lf 6493992588950267789338) (lf 3375389) (lf 3375389))) (node (node (lf 5973155873) (lf 963856087936040988) (lf 5973155873) (lf 5973155873)) (node (lf 16644571321) (lf 136347495825462) (lf 16644571321) (lf 16644571321)) (node (lf 53332287299617) (lf 6789149491433807593480) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244363) (lf 8781442903887011250214) (lf 3244363) (lf 3244363))) (node (node (lf 6509830173) (lf 7516618792) (lf 6509830173) (lf 6509830173)) (node (lf 14295867589) (lf 9150548947436481200212) (lf 14295867589) (lf 14295867589)) (node (lf 129207851638955) (lf 7453205258689818394636) (lf 129207851638955) (lf 129207851638955)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 9060024331) (lf 155653) (lf 155653)) (node (lf 88521290514576) (lf 6442893352) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377247941) (lf 1035944469373648980) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071985919098699946) (lf 6789149493632830849036) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 614411) (lf 117656804573236) (lf 614411) (lf 614411)) (node (lf 10920724715757726105608) (lf 94564442882092) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130306155323533) (lf 1103463281961631756) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130745) (lf 7969849205141493235732) (lf 16712130745) (lf 16712130745))) (node (node (lf 7674638256168252833928) (lf 1117009263874179083) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605737) (lf 1026938369496236084) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 1103512764549021776) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277089) (lf 7453232287984164061210) (lf 3277089) (lf 3277089))) (node (node (lf 50029859676187) (lf 1116978477548339228) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414164371814629402) (lf 9150503897146556252218) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 8781397851398063046664) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 7674674288259443916838) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 981870486713761803) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 105559559241768) (lf 15235080355) (lf 15235080355)) (node (lf 15503909063) (lf 1053959967663194198) (lf 15503909063) (lf 15503909063)) (node (lf 16040943823) (lf 6272568606372032331796) (lf 16040943823) (lf 16040943823))) (node (node (lf 112711552966797) (lf 105557411676171) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 8486466138791496826924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 1103478675795738646) (lf 14027448523) (lf 14027448523)) (node (lf 925761) (lf 6125057705276382412822) (lf 925761) (lf 925761))) (node (node (lf 3556941843) (lf 125353386082400) (lf 3556941843) (lf 3556941843)) (node (lf 3691421747) (lf 128650377510964) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 6051198663690790535176) (lf 1777753) (lf 1777753)) (node (lf 3244331) (lf 7453232291282698944544) (lf 3244331) (lf 3244331))) (node (node (lf 8043618172539877081226) (lf 9150503880653881835548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 8486457142587358347328) (lf 106115691405471) (lf 106115691405471)) (node (lf 195719848542276) (lf 7453367386077380771848) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359067) (lf 7674674293757002055728) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 116557292929064) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284114751620) (lf 1117009263874179112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777801) (lf 9150621008329054142554) (lf 1777801) (lf 1777801)) (node (lf 1666396739890462770) (lf 7010483405318030360596) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 918836587893719098) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 112155286749236) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 1103483074916057126) (lf 14027432081) (lf 14027432081)) (node (lf 3326217) (lf 7674638250666331865110) (lf 3326217) (lf 3326217))) (node (node (lf 3691241495) (lf 126453166243942) (lf 3691241495) (lf 3691241495)) (node (lf 65425170161703) (lf 112156629106742) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794139) (lf 7969669054559328321544) (lf 1794139) (lf 1794139)) (node (lf 3506485) (lf 7305658340891777351716) (lf 3506485) (lf 3506485))) (node (node (lf 88521223348365) (lf 1116978477548699676) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272032) (lf 1026926275673751616) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007335) (lf 7305577262904345001996) (lf 15504007335) (lf 15504007335)) (lf 3408231))) (node (node (node (lf 188423) (lf 918828887084204043) (lf 188423) (lf 188423)) (node (lf 95668720124038) (lf 126451354222632) (lf 95668720124038) (lf 95668720124038)) (node (lf 8634058123378647646346) (lf 1053968764158951526) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147495) (lf 7010510426915794632724) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 105560632983563) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 105560632983604) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1103500667773452336) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 7969930271034297679894) (lf 3277079) (lf 3277079))) (node (node (lf 3825393673) (lf 1026906483658653724) (lf 3825393673) (lf 3825393673)) (node (lf 4362543157) (lf 1026940568519524406) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 7969876235535350530084) (lf 3178821) (lf 3178821))) (node (node (lf 10805829783) (lf 1116987273641295912) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 1053954470105055308) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 85770967089180) (lf 286731) (lf 286731)) (node (lf 105563922071696) (lf 7516635176) (lf 105563922071696) (lf 105563922071696)) (node (lf 8412670172895966150788) (lf 1026937270790029396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 7969759128750899150860) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 9060483124) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 8412553061706957799468) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 1103483073171226636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007261) (lf 7969885233938512265236) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 117657073090646) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 119853210615860) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 5903588682303826657288) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 7674674281662374150170) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 963856087936057372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 8486466146488078221370) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913024035) (lf 6789194527430081380360) (lf 6913024035) (lf 6913024035)) (node (lf 3342673) (lf 7674701309857208188966) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 94567060045864) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 981896874993221672) (lf 1351717) (lf 1351717)) (node (lf 13356277897) (lf 8634103164865969160278) (lf 13356277897) (lf 13356277897)) (node (lf 1076488969238724782) (lf 7969669061156398088212) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7527046286980976582794) (lf 117656804573238) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 9150566939844758159404) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 1103483074513403936) (lf 1695947) (lf 1695947)) (node (lf 3195139) (lf 7305649325995941199894) (lf 3195139) (lf 3195139))) (node (node (lf 5704687637) (lf 128649974775819) (lf 5704687637) (lf 5704687637)) (node (lf 12550824083) (lf 981886979388424246) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 6789068426640514777096) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440941) (lf 7969786161343779700768) (lf 3440941) (lf 3440941))) (node (node (lf 15944730714125) (lf 8486457122796149047324) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 963875880890449984) (lf 12819325103) (lf 12819325103)) (node (lf 15369789605) (lf 7969903241739952013320) (lf 15369789605) (lf 15369789605)) (node (lf 3490139) (lf 7453340390867895566392) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 119856096297000) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 119853210615848) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1053967664244621408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 7969714097152671875092) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 102262098051083) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 125351036895284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 1103496269055787046) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 7674674279463350894614) (lf 3260685) (lf 3260685))) (node (node (lf 118208171532435) (lf 1117021358502264843) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104703966975552176150) (lf 1117004865827602486) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 190221619118106) (lf 6493947543058389352456) (lf 190221619118106) (lf 190221619118106)) (node (lf 3473719) (lf 7453250307880231714852) (lf 3473719) (lf 3473719))) (node (node (lf 990879889489084564) (lf 1116978477548830748) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 8412670172889455689804) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 8781316788803793485836) (lf 16577781959) (lf 16577781959)) (lf 3391851))) (node (node (node (lf 1237127) (lf 94567328907308) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 94561624293420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1103463281693196296) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 7969741118750436147220) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 112157702848523) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 112156629106740) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 1103490772705525816) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522841) (lf 7231844337501482516506) (lf 3522841) (lf 3522841))) (node (node (lf 3825475605) (lf 774704901304713244) (lf 3825475605) (lf 3825475605)) (node (lf 4362543145) (lf 128649974775862) (lf 4362543145) (lf 4362543145)) (node (lf 1794263) (lf 7010501413119470108680) (lf 1794263) (lf 1794263)) (node (lf 3162439) (lf 6494019617145101828134) (lf 3162439) (lf 3162439))) (node (node (lf 12819095707) (lf 112155286732840) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1026932872743518284) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 7674539165976971395084) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235541020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 981886979388424232) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1117009263874408532) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 7674674273965792755724) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 125351036878859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 9150449846254446313516) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898083468) (lf 1103472078591655956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577847487) (lf 7969687076654419230742) (lf 16577847487) (lf 16577847487))) (node (node (lf 14161191059) (lf 1053959969877868630) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 126450683084852) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564384967) (lf 6493884492663606050824) (lf 14564384967) (lf 14564384967)) (node (lf 3309863) (lf 7010501426313609642016) (lf 3309863) (lf 3309863))) (node (node (lf 102815008792731) (lf 85769423601692) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816283967642) (lf 1026922976333529146) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 7969786148149640167432) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 7969930279830390702118) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 9060139048) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 112157702848552) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564253833) (lf 1035945569556414550) (lf 14564253833) (lf 14564253833)) (node (lf 7583965233) (lf 7231817312605183361044) (lf 7583965233) (lf 7583965233))) (node (node (lf 385035) (lf 9328918582) (lf 385035) (lf 385035)) (node (lf 1351106279510458380) (lf 1116987273641721900) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1958095) (lf 1103483074781839396) (lf 1958095) (lf 1958095)) (node (lf 3350935) (lf 7231871356900223533078) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 136348502524000) (lf 85771907383428) (lf 85771907383428)) (node (lf 11363446580124630417428) (lf 1116994970222805046) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6510288981) (lf 5903633718300100444168) (lf 6510288981) (lf 6510288981)) (node (lf 3178801) (lf 7969822190140798730272) (lf 3178801) (lf 3178801))) (node (node (lf 1279038238836817932) (lf 963856088607408156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 8486484164185122619456) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 5903624713299868942348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 7969876246530466807864) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 125353386082344) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 126450683084840) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 126451354222688) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859795) (lf 6789140490831622602772) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 918839882200645643) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 954865381221548084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 1103489672254357546) (lf 14430150867) (lf 14430150867)) (node (lf 3211535) (lf 7674701301061115166742) (lf 3211535) (lf 3211535))) (node (node (lf 117658348609670) (lf 136348770959472) (lf 117658348609670) (lf 117658348609670)) (node (lf 35737953558581) (lf 116555749425206) (lf 35737953558581) (lf 35737953558581)) (node (lf 14698569931) (lf 6493974564656153624584) (lf 14698569931) (lf 14698569931)) (node (lf 3473723) (lf 7305703376888051138596) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 918828887084204072) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 8486466156383682871372) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941351) (lf 6493929530858903093260) (lf 135805726941351) (lf 135805726941351)) (lf 3539307))) (node (node (node (lf 2751537157) (lf 1116987273641295883) (lf 2751537157) (lf 2751537157)) (node (lf 31339370061863) (lf 963864884029063212) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495237412451287052) (lf 1103478674856214536) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130775) (lf 6789194534027151147028) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879456909) (lf 963886877818667092) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1117004865827602484) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522401300) (lf 1103490773108179006) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277083) (lf 7969714100451206758426) (lf 3277083) (lf 3277083))) (node (node (lf 5973155861) (lf 85765531271196) (lf 5973155861) (lf 5973155861)) (node (lf 1573049) (lf 1117018059967332406) (lf 1573049) (lf 1573049)) (node (lf 1761439) (lf 7969732104954111623176) (lf 1761439) (lf 1761439)) (node (lf 3342663) (lf 7305703377987562766374) (lf 3342663) (lf 3342663))) (node (node (lf 1564831) (lf 6442876968) (lf 1564831) (lf 1564831)) (node (lf 14295802051) (lf 8412679184486756958292) (lf 14295802051) (lf 14295802051)) (node (lf 131407411962059) (lf 6789122472035066576908) (lf 131407411962059) (lf 131407411962059)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 954848888546885643) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1116994970222805032) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 981902374027870294) (lf 13893165251) (lf 13893165251)) (node (lf 13503521126143666798638) (lf 5682272796012252938260) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 112711552868493) (lf 9329049652) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167022243) (lf 8412670155297269645356) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 1103490770289606676) (lf 7449747535) (lf 7449747535)) (node (lf 991345) (lf 7010483406417541988374) (lf 991345) (lf 991345))) (node (node (lf 12013756563) (lf 119856096346202) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 1035953265466703924) (lf 97318457409680) (lf 97318457409680)) (node (lf 16577650887) (lf 7969624018563054534664) (lf 16577650887) (lf 16577650887)) (node (lf 3457321) (lf 7969732118148251156512) (lf 3457321) (lf 3457321))) (node (node (lf 120409073868947) (lf 7896071240443822080028) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 1026922977138868282) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 7674674271766769500168) (lf 15772442819) (lf 15772442819)) (node (lf 3408215) (lf 7969786166841337839658) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630585349) (lf 105557411561483) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 116554675683368) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564237449) (lf 119854284406874) (lf 14564237449) (lf 14564237449)) (node (lf 974899) (lf 6051252713483388846100) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 136347495350283) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 1103500666968145956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3178761) (lf 7969741119849947774998) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 125353654616164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638441930775) (lf 105559559241782) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043093) (lf 6789077433839769534472) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375413) (lf 6272640672762163413028) (lf 3375413) (lf 3375413))) (node (node (lf 121506840682651) (lf 963856089681149980) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389089) (lf 1035933474257371200) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012121219110) (lf 6493920523659648335884) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457381) (lf 7674755362948341383224) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 9060614184) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1035953265466703912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314768067) (lf 136347495825504) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040053) (lf 7674584206371291693076) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 105559559241739) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 963875879145439284) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1103486374122078256) (lf 14698602707) (lf 14698602707)) (node (lf 3326223) (lf 7969876227838769135638) (lf 3326223) (lf 3326223))) (node (node (lf 5972877333) (lf 837755296490520604) (lf 5972877333) (lf 5972877333)) (node (lf 35737953558569) (lf 1035945568885194806) (lf 35737953558569) (lf 35737953558569)) (node (lf 990912328639266970) (lf 7305631303900850290696) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277119) (lf 7453313358275015016484) (lf 3277119) (lf 3277119))) (node (node (lf 2080595991) (lf 1026915279751708712) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 981896876469731404) (lf 14161584323) (lf 14161584323)) (node (lf 2040039) (lf 7674521151578461880332) (lf 2040039) (lf 2040039)) (lf 3309935))) (node (node (node (lf 1138699) (lf 112155286732811) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 837764092583657516) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1103492968507588616) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 7453313349478921994260) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 116557561462868) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 1035944469373550644) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 1103496271203270726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440925) (lf 7453223280784909303834) (lf 3440925) (lf 3440925))) (node (node (lf 5973155849) (lf 85768349843484) (lf 5973155849) (lf 5973155849)) (node (lf 16644571321) (lf 864793389479493690) (lf 16644571321) (lf 16644571321)) (node (lf 6510288929) (lf 7305658325498614562824) (lf 6510288929) (lf 6510288929)) (node (lf 3293515) (lf 7010591501604692099110) (lf 3293515) (lf 3293515))) (node (node (lf 6510092321) (lf 136347495333928) (lf 6510092321) (lf 6510092321)) (node (lf 15369609413) (lf 981901273442500692) (lf 15369609413) (lf 15369609413)) (node (lf 1071986469458690250) (lf 7674566187574735667212) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 85764591550471) (lf 286725) (lf 286725)) (node (lf 105563922088092) (lf 125351036895272) (lf 105563922088092) (lf 105563922088092)) (node (lf 117111747289221) (lf 1053958868151566420) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726117) (lf 7453232280287582666764) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155211) (lf 117657073008692) (lf 1155211) (lf 1155211)) (node (lf 10920724719606218145800) (lf 1026915279751790636) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 121509793800333) (lf 1103472078054785036) (lf 121509793800333) (lf 121509793800333)) (node (lf 16711884985) (lf 7453367392674450538516) (lf 16711884985) (lf 16711884985))) (node (node (lf 1204243) (lf 981902372551442443) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 1035945568885194804) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 1103512765085892696) (lf 1761367) (lf 1761367)) (node (lf 3195173) (lf 7969741122048971030554) (lf 3195173) (lf 3195173))) (node (node (lf 50029725442067) (lf 864776894657511452) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 954865383100809274) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 6494019600652427411464) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 7969822193439333613606) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 981870490002604060) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 105560632983592) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 117655261151318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 6493929535256949604372) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 116557292929078) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 9150548925446248644652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712335) (lf 1103483073842315286) (lf 1712335) (lf 1712335)) (node (lf 794689) (lf 6272631657866327261206) (lf 794689) (lf 794689))) (node (node (lf 3557007381) (lf 125351037239307) (lf 3557007381) (lf 3557007381)) (node (lf 3959857203) (lf 136347495825460) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 6124985639985762959368) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260715) (lf 7674593220167616217120) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 7896161312436369653788) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 954868681635692608) (lf 12953575611) (lf 12953575611)) (node (lf 195719848542244) (lf 7674728314962298044424) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391835) (lf 7969822198936891752496) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 116553870016523) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 117654187327528) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882010476680) (lf 9150639022727563657306) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2023669) (lf 7231844334202947633172) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 954865384912748602) (lf 1302667) (lf 1302667)) (node (lf 130304007577765) (lf 116553870131252) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912791199888) (lf 1103489671985922086) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178765) (lf 7969786155846221561878) (lf 3178765) (lf 3178765))) (node (node (lf 5838725143) (lf 1117019160754192486) (lf 5838725143) (lf 5838725143)) (node (lf 93694038668630720082395158) (lf 1026932871938015286) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 50033349713947) (lf 5903651732698609958920) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522869) (lf 7453232293481722200100) (lf 3522869) (lf 3522869))) (node (node (lf 121506840682637) (lf 8486529180390187106332) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115624206496) (lf 9150611986836148224064) (lf 106115624206496) (lf 106115624206496)) (node (lf 16577847527) (lf 7453151215494289850380) (lf 16577847527) (lf 16577847527)) (lf 3457383))) (node (node (node (lf 319495) (lf 954857688331354156) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 128650377510952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 1117019159479058534) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 7231871355800711905300) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 105562445316160) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 1116998268757737524) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 1103512762401538096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293463) (lf 8781623039076013375510) (lf 3293463) (lf 3293463))) (node (node (lf 5972877321) (lf 1035913683047612444) (lf 5972877321) (lf 5972877321)) (node (lf 3825639465) (lf 1117012562409111606) (lf 3825639465) (lf 3825639465)) (node (lf 14832803997) (lf 6272631650169745866760) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 7969903257133114802212) (lf 3195205) (lf 3195205))) (node (node (lf 12819112095) (lf 3624304680) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 112157703012428) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 7231817308207136849932) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 85765396856843) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 136347495350312) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 7969786150348663422988) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 6442876939) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8633913990591875072044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 1103490769752735756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941725) (lf 7674755343157132083220) (lf 1941725) (lf 1941725))) (node (node (lf 10134659219) (lf 1026938371845161046) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 119854284357684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 47834326425623) (lf 6051162634893771505672) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211559) (lf 6125057710773940551712) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957988797898440714) (lf 85768349859868) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 104466155454634) (lf 9150548933142830039098) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504023779) (lf 7305703361494888349704) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 7969876236634862157862) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 94560953106443) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 112156629106728) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564335815) (lf 1026938370301657174) (lf 14564335815) (lf 14564335815)) (node (lf 7584211025) (lf 6051225691885624573972) (lf 7584211025) (lf 7584211025))) (node (node (lf 7527046286980775231620) (lf 119852807667723) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 1026915279752134700) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1103473179177041956) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7969732112650693017622) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 9060614240) (lf 46732801187861) (lf 46732801187861)) (node (lf 102266595197074) (lf 102261024309302) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510288983) (lf 7010429355525432049672) (lf 6510288983) (lf 6510288983)) (node (lf 3457325) (lf 7231952427191074488352) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 954848890426392604) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 9150548936441364922432) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 7969930263337716285448) (lf 15906676933) (lf 15906676933)) (node (lf 3539291) (lf 7674701319752812838968) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 9060483112) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546787) (lf 1026940568519524392) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291179273090748661770) (lf 125351842578528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 6125057704176870785044) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 102263910432826) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907620) (lf 126450682740788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 1103500667102363686) (lf 6107619411) (lf 6107619411)) (node (lf 3293453) (lf 7969822184643240591382) (lf 3293453) (lf 3293453))) (node (node (lf 86871553228934) (lf 1117021359777448042) (lf 86871553228934) (lf 86871553228934)) (node (lf 93696104730989123407757334) (lf 116554675683382) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558295504352788506) (lf 7674539163777948139528) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 7969759141945038684196) (lf 3522871) (lf 3522871))) (node (node (lf 990879889489084556) (lf 94561490010152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 8486457149184428113996) (lf 4765294659) (lf 4765294659)) (node (lf 15503777959) (lf 6051207673089068548108) (lf 15503777959) (lf 15503777959)) (lf 3441003))) (node (node (node (lf 1368199) (lf 1053936877918584843) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 837764092583641132) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 1103469878763061256) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 8781397857995132813332) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 112159515082828) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 1026932871938015284) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 1103492971728814136) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162395) (lf 7305631313796454940698) (lf 3162395) (lf 3162395))) (node (node (lf 5972959253) (lf 7822194192156302082076) (lf 5972959253) (lf 5972959253)) (node (lf 66524816023593) (lf 7516979254) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794255) (lf 7305649318299359805448) (lf 1794255) (lf 1794255)) (node (lf 3211591) (lf 6789167522324991524902) (lf 3211591) (lf 3211591))) (node (node (lf 1302683) (lf 116553870114856) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 1035940071998275660) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407546245323) (lf 7969687071156861091852) (lf 131407546245323) (lf 131407546245323)) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 837755301926486044) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 102261024309288) (lf 6644097059) (lf 6644097059)) (node (lf 12027736550504384708614) (lf 981902372954128470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856929895) (lf 7453376395475658784780) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 125353654517812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 8412634126500250615852) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 1103473178103300116) (lf 1695823) (lf 1695823)) (node (lf 2023615) (lf 6051252714582900473878) (lf 2023615) (lf 2023615))) (node (node (lf 10403111059) (lf 117657073221718) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 128649974775860) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564384919) (lf 7231754255613330292744) (lf 14564384919) (lf 14564384919)) (node (lf 3326247) (lf 7231862355198526914592) (lf 3326247) (lf 3326247))) (node (node (lf 102814874558611) (lf 1116978477548355612) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 1035930175722487866) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772475619) (lf 8781442887394336833544) (lf 15772475619) (lf 15772475619)) (node (lf 3490133) (lf 6789194546121779052586) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 3624206347) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 1117004865827602472) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630345) (lf 1053959968065929302) (lf 1630345) (lf 1630345)) (node (lf 1657386792661942320) (lf 7305604288900155785236) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647199) (lf 125353386082358) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 8486529189186280128556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 1103489671851704356) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 136347495694347) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387137825643986964) (lf 954868679756480566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901717) (lf 6051207670890045292552) (lf 8120901717) (lf 8120901717)) (node (lf 3211569) (lf 7969849211738563002400) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305586188) (lf 8412679153700431380508) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362592289) (lf 981890279399964736) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 7453376419664914595896) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 126452897726504) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 128649974775848) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 1117019159478976608) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 7010501419716539875348) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 954868679756480523) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 102261024309300) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1103490771766001706) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 7969849206241004863510) (lf 3244303) (lf 3244303))) (node (node (lf 2214780949) (lf 774704900767809564) (lf 2214780949) (lf 2214780949)) (node (lf 31339772813353) (lf 1117009263874179126) (lf 31339772813353) (lf 31339772813353)) (node (lf 14698569883) (lf 6789122469836043321352) (lf 14698569883) (lf 14698569883)) (node (lf 3506491) (lf 7453277329477995986980) (lf 3506491) (lf 3506491))) (node (node (lf 2214846491) (lf 954857684640038952) (lf 2214846491) (lf 2214846491)) (node (lf 6644392003) (lf 9150548943038434689100) (lf 6644392003) (lf 6644392003)) (node (lf 9076870067985174806694) (lf 6789077436038792790028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162479))) (node (node (node (lf 2751602697) (lf 9060139060) (lf 2751602697) (lf 2751602697)) (node (lf 26940786663433) (lf 94564442865708) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 1103483072902791176) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023655) (lf 7674638249566820237332) (lf 2023655) (lf 2023655))) (node (node (lf 14026940557) (lf 981901273039798283) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 963886874261880884) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1103490773510832196) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293467) (lf 6125057707475405668378) (lf 3293467) (lf 3293467))) (node (node (lf 3825475593) (lf 837755296490618908) (lf 3825475593) (lf 3825475593)) (node (lf 16644571321) (lf 126451354222646) (lf 16644571321) (lf 16644571321)) (node (lf 119861130412190) (lf 6272640657369000624136) (lf 119861130412190) (lf 119861130412190)) (node (lf 3162443) (lf 7453277330577507614758) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 125351036878888) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 8486466160781729382484) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411962027) (lf 7231844329804901122060) (lf 131407411962027) (lf 131407411962027)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 954848892238331932) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 954868679756480552) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 9150566962934502342742) (lf 14430036163) (lf 14430036163)) (node (lf 13503521126143398363182) (lf 5903633724897170210836) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293049477) (lf 136347495333899) (lf 95118293049477) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 954857686519414828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1103496267847827476) (lf 5302214727) (lf 5302214727)) (node (lf 991329) (lf 7305631311597431685142) (lf 991329) (lf 991329))) (node (node (lf 14161240211) (lf 119854284357643) (lf 14161240211) (lf 14161240211)) (node (lf 105564995960976) (lf 125351842578484) (lf 105564995960976) (lf 105564995960976)) (node (lf 14430036119) (lf 5534689829625983565832) (lf 14430036119) (lf 14430036119)) (node (lf 3522857) (lf 6494001599448057430048) (lf 3522857) (lf 3522857))) (node (node (lf 6862900449933387776138) (lf 9150449837458353291292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 1035930176393625658) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772442787) (lf 7969822176946659196936) (lf 15772442787) (lf 15772442787)) (node (lf 3424599) (lf 7674674290458467172394) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 112159246352424) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 1026937269984591912) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613961) (lf 1117012562409160794) (lf 1613961) (lf 1613961)) (node (lf 811091) (lf 6125039689778361270292) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 136348770959414) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 1035922479812231212) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716465226540220432) (lf 1103512761596231716) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3211529) (lf 6494019608349008805910) (lf 3211529) (lf 3211529))) (node (node (lf 116558702747780) (lf 1117018059967332363) (lf 116558702747780) (lf 116558702747780)) (node (lf 31339772698647) (lf 1026926274868150326) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 7010438362724686807048) (lf 16711885015) (lf 16711885015)) (node (lf 3391797) (lf 6494001601647080685604) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 9150566931048665137180) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1053947873035288640) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400238163494748198) (lf 6789068428839538032652) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506533) (lf 7969930289725995352120) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7231862348606289805445) (lf 9329049640) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 125351842578472) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 1035953266137808996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007269) (lf 7969732111551181389844) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 1035933476472012864) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 981890277923356724) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1103489672657010736) (lf 14430134467) (lf 14430134467)) (node (lf 3162391) (lf 7969885235038023893014) (lf 3162391) (lf 3162391))) (node (node (lf 2214780937) (lf 954848888546983964) (lf 2214780937) (lf 2214780937)) (node (lf 3825655849) (lf 117655261069366) (lf 3825655849) (lf 3825655849)) (node (lf 14832853205) (lf 7453205256490795139080) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 7674674287159932289060) (lf 3309887) (lf 3309887))) (node (node (lf 4228112411) (lf 1035922479140667432) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 9150566957436944203852) (lf 15235326147) (lf 15235326147)) (node (lf 2040037) (lf 7969669056758351577100) (lf 2040037) (lf 2040037)) (lf 3342703))) (node (node (node (lf 106507) (lf 112159514787892) (lf 106507) (lf 106507)) (node (lf 31338833158153) (lf 918828887084285996) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871693) (lf 1103496267042521096) (lf 130305886871693) (lf 130305886871693)) (node (lf 8120901689) (lf 7674674278363839266836) (lf 8120901689) (lf 8120901689))) (node (node (lf 11879587985) (lf 1035944471588290644) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 116555749425204) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 1103500669249847366) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3490077) (lf 7969732114849716273178) (lf 3490077) (lf 3490077))) (node (node (lf 10330428900450144256008) (lf 1026906483658752028) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1531963) (lf 7822338323837052616762) (lf 1531963) (lf 1531963)) (node (lf 6510223393) (lf 7453232278088559411208) (lf 6510223393) (lf 6510223393)) (node (lf 3342667) (lf 7231952430489609371686) (lf 3342667) (lf 3342667))) (node (node (lf 87046201075363972919820304) (lf 102258474139688) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758931077) (lf 981901274516242516) (lf 13758931077) (lf 13758931077)) (node (lf 1071986469458690218) (lf 7969714092754625363980) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 85764591550475) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 126450682740776) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311429) (lf 116555749523540) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726093) (lf 7969741114352389636108) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269899) (lf 119852807651339) (lf 1269899) (lf 1269899)) (node (lf 10920724719606218129416) (lf 1053936877918666796) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130305886822541) (lf 1103473177566429196) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521802424) (lf 7674728321559367811092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812111379) (lf 981902375839809622) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 117655261069364) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106587207) (lf 5460866824533992112136) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227941) (lf 7453250302382673575962) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 918820090991263772) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 9150539925943575281722) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 6789167505832317108232) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 8781478932684030279718) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 85768349646859) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 1116998268757737512) (lf 15235113123) (lf 15235113123)) (node (lf 14564253893) (lf 1117010363385905238) (lf 14564253893) (lf 14564253893)) (node (lf 16040911055) (lf 6789077440436839301140) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 116553870131211) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 981879283209945132) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 1103472079396962336) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 6493992586751244533782) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 126452897726560) (lf 5704491029) (lf 5704491029)) (node (lf 3959873587) (lf 918836583665713206) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 6272559592575707807752) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 7969741125347505913888) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 8043735265026314502172) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 9150539929242110165056) (lf 12953575599) (lf 12953575599)) (node (lf 1603336999258325028) (lf 7969885227341442498568) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440987) (lf 8781478938181588418608) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 116557561364520) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 117655261069352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1117012562409291866) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 7305631310497920057364) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 963872584167505978) (lf 1433739) (lf 1433739)) (node (lf 130304007577741) (lf 117653515976756) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1103490771497566246) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 7305739397988488773654) (lf 3195149) (lf 3195149))) (node (node (lf 5838921751) (lf 128650377510923) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 1035940071326974006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 190221619183690) (lf 6051225685288554807304) (lf 190221619183690) (lf 190221619183690)) (node (lf 3359031) (lf 7969741127546529169444) (lf 3359031) (lf 3359031))) (node (node (lf 121506572181645) (lf 1026906484464451612) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194036617376) (lf 1053947873438023744) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911047) (lf 7674512144379207122956) (lf 16040911047) (lf 16040911047)) (lf 3539303))) (node (node (node (lf 581639) (lf 981879286095626284) (lf 581639) (lf 581639)) (node (lf 126455045701766) (lf 1117021358502264872) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 1117021358502314090) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 7305658332095684329492) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1116998268757737483) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 954875276826345524) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1103486374658949176) (lf 1744981) (lf 1744981)) (node (lf 3408153) (lf 6051252716781923729434) (lf 3408153) (lf 3408153))) (node (node (lf 5973155863) (lf 85769423487004) (lf 5973155863) (lf 5973155863)) (node (lf 66524279119913) (lf 125351037239350) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832738461) (lf 6493992579054663139336) (lf 14832738461) (lf 14832738461)) (node (lf 3227973) (lf 7969930278730879074340) (lf 3227973) (lf 3227973))) (node (node (lf 1319071) (lf 102258474123304) (lf 1319071) (lf 1319071)) (node (lf 15235375299) (lf 1117004865827766348) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 7305604284502109274124) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 85771235524636) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 918836583665713192) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 1035944470044786772) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906480301) (lf 7231952416195958210572) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 9328918580) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 837764096207568940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 1103496267310956556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16376496348) (lf 7969930269934786052116) (lf 16376496348) (lf 16376496348))) (node (node (lf 10403094675) (lf 1035945571099918422) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 1117012562409111604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104419557713788950) (lf 6124949611188743929864) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227943) (lf 6493992592248802672672) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 1026906483658768412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454618) (lf 8486484160886587736122) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772459235) (lf 7453277314084833198088) (lf 15772459235) (lf 15772459235)) (node (lf 3391829) (lf 7969885243834116915238) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 9060122664) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 1026932871938015272) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712327) (lf 9150611998930776129622) (lf 1712327) (lf 1712327)) (node (lf 7584210993) (lf 6125012668180596998164) (lf 7584210993) (lf 7584210993))) (node (node (lf 139275) (lf 9060483126) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 1053936877919010860) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 1103475378200330276) (lf 1695943) (lf 1695943)) (node (lf 3293443) (lf 6494001593950499291158) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 7516979211) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139475112869924) (lf 1026922976333217846) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8120901719) (lf 7231790284410349322248) (lf 8120901719) (lf 8120901719)) (node (lf 3506477) (lf 7453313356075991760928) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305635348) (lf 9150539909450900865052) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299262110) (lf 981890278326222912) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15906676901) (lf 5534689831825006821388) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 7453367412465659838520) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 6442778635) (lf 13221568645) (lf 13221568645)) (node (lf 56627600613411) (lf 119854284357672) (lf 56627600613411) (lf 56627600613411)) (node (lf 99740291233317385788735498) (lf 1117018059967332448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 6272631656766815633428) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1116994970222805003) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907596) (lf 7516635188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586627) (lf 1103512761730449446) (lf 6107586627) (lf 6107586627)) (node (lf 3326221) (lf 8781478923887937257494) (lf 3326221) (lf 3326221))) (node (node (lf 963857191810515078) (lf 136348502524016) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 1026937269984591926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853195) (lf 6051252706886319079432) (lf 14832853195) (lf 14832853195)) (node (lf 3359035) (lf 6789194542823244169252) (lf 3359035) (lf 3359035))) (node (node (lf 990878240020267148) (lf 94561624227880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 954875278705459276) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 6124994649384040972300) (lf 131407143526599) (lf 131407143526599)) (lf 3457387))) (node (node (node (lf 1630343) (lf 94565516541963) (lf 1630343) (lf 1630343)) (node (lf 31338833174565) (lf 918828887084269612) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 1103472077786349576) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040055) (lf 6789167512429386874900) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 1117004865827602443) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 1035940071326974004) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522515988) (lf 1103496270263746616) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195163) (lf 7453205266386399789082) (lf 3195163) (lf 3195163))) (node (node (lf 3825377289) (lf 8412490002516081475612) (lf 3825377289) (lf 3825377289)) (node (lf 8120705081) (lf 136347495694390) (lf 8120705081) (lf 8120705081)) (node (lf 1794207) (lf 7453223270889304653832) (lf 1794207) (lf 1794207)) (node (lf 3227975) (lf 7969759143044550311974) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 117653515960360) (lf 12819095703) (lf 12819095703)) (node (lf 11953868503918561476612) (lf 1117004865827897420) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407546245291) (lf 6051252709085342334988) (lf 131407546245291) (lf 131407546245291)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 864776894657298443) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1035930175722176552) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 8412697199984778100822) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129856929871) (lf 7969903243938975268876) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293082253) (lf 128652189450292) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 9150503889449974857772) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 1103478675661520916) (lf 5436465227) (lf 5436465227)) (node (lf 1958079) (lf 6125039690877872898070) (lf 1958079) (lf 1958079))) (node (node (lf 12013723795) (lf 1117010363385823243) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 7516979252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134471) (lf 7453115184498247565320) (lf 14430134471) (lf 14430134471)) (node (lf 3375401) (lf 7453223284083444187168) (lf 3375401) (lf 3375401))) (node (node (lf 120407060603027) (lf 7896044218846057807900) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 102262098362426) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 7305739390291907379208) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 7453277332776530870314) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 102263641554984) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 963886874261880872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1712325) (lf 1117010363386036310) (lf 1712325) (lf 1712325)) (node (lf 974947) (lf 7674539170375017906196) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 9060614198) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 8634103141776224976940) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192783) (lf 1103490771363348516) (lf 62128917192783) (lf 62128917192783)) (node (lf 3547567) (lf 7453232285785140805654) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747794) (lf 136348770959456) (lf 116558702747794) (lf 116558702747794)) (node (lf 1387139475112755220) (lf 963875879145439286) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8120967257) (lf 6124994647185017716744) (lf 8120967257) (lf 8120967257)) (node (lf 3244337) (lf 7969930276531855818784) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397525) (lf 8486466129995403804700) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362477601) (lf 9150566950839874437184) (lf 4362477601) (lf 4362477601)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 7674737348549831868472) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 126453166161960) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 7516979240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 128650377511008) (lf 129206375243971) (lf 129206375243971)) (node (lf 1728691) (lf 7231862348601457147924) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 963875879145439243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 102262098051124) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1103512761998884906) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 7453367393773962166294) (lf 3260687) (lf 3260687))) (node (node (lf 1543675913) (lf 85765396955164) (lf 1543675913) (lf 1543675913)) (node (lf 3825655861) (lf 117654187327542) (lf 3825655861) (lf 3825655861)) (node (lf 14698504347) (lf 7010483398720960593928) (lf 14698504347) (lf 14698504347)) (node (lf 3522875) (lf 7674638258362913259556) (lf 3522875) (lf 3522875))) (node (node (lf 2214846487) (lf 963864884028997672) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 8412697194487219961932) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 7231799293808627335180) (lf 16711999717) (lf 16711999717)) (lf 3244399))) (node (node (node (lf 9740061023700435124228) (lf 102263909990452) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 94565516607532) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793849541) (lf 1103489669972656136) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023639) (lf 7969786154746709934100) (lf 2023639) (lf 2023639))) (node (node (lf 10805715081) (lf 981901276328181844) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 116554675683380) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 1103500669115629636) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326235) (lf 6272631660065350516762) (lf 3326235) (lf 3326235))) (node (node (lf 5972959241) (lf 918820090991247388) (lf 5972959241) (lf 5972959241)) (node (lf 2031801) (lf 1117021358502264886) (lf 2031801) (lf 2031801)) (node (lf 6510288977) (lf 6494001586253917896712) (lf 6510288977) (lf 6510288977)) (node (lf 3195211) (lf 7969786164642314584102) (lf 3195211) (lf 3195211))) (node (node (lf 4362346525) (lf 126450682724392) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182403) (lf 963886876006727764) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411765419) (lf 7305631306099873546252) (lf 131407411765419) (lf 131407411765419)) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 963856087935844363) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 963875879145439272) (lf 11476983971) (lf 11476983971)) (node (lf 14430101703) (lf 1026938369496318038) (lf 14430101703) (lf 14430101703)) (node (lf 13503516619794991923246) (lf 6051207677487115059220) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479093893) (lf 136348770959412) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 963864884700430380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1103512760522489876) (lf 7449731147) (lf 7449731147)) (node (lf 991297) (lf 7674566193072293806102) (lf 991297) (lf 991297))) (node (node (lf 7748434236364146507923) (lf 1117012563415990362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 1117018059967332404) (lf 105564995944592) (lf 105564995944592)) (node (lf 16577650839) (lf 5682263782215928414216) (lf 16577650839) (lf 16577650839)) (node (lf 3162411) (lf 6789149504627947126816) (lf 3162411) (lf 3162411))) (node (node (lf 8043492070650799079562) (lf 8412634117704157593628) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 1116994970223247418) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8634112179769926238370) (lf 8781478916191355863048) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490135) (lf 7969822195638356869162) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 112155286634507) (lf 2483134469) (lf 2483134469)) (node (lf 94569074278532) (lf 1035944469373550632) (lf 94569074278532) (lf 94569074278532)) (node (lf 1777873) (lf 1026940569324912730) (lf 1777873) (lf 1777873)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 864793387331960843) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 1116987273641852972) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 1103475378334548006) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3227913) (lf 7969759134248457289750) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 126452897808486) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 105560632983606) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 7305586267904576503816) (lf 16711885013) (lf 16711885013)) (node (lf 3424565) (lf 6789149506826970382372) (lf 3424565) (lf 3424565))) (node (node (lf 121506572230805) (lf 1026906483659112476) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115288670369) (lf 105560633245760) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911075) (lf 7010429357724455305228) (lf 16040911075) (lf 16040911075)) (node (lf 3539301) (lf 8781623057767711047736) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1105927) (lf 136348770959400) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1117018059967332392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 1053967664647323748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007253) (lf 6494001592850987663380) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 1053947873035026443) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 105559559241780) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1103490772168654896) (lf 14430134419) (lf 14430134419)) (node (lf 3211543) (lf 7674755344256643710998) (lf 3211543) (lf 3211543))) (node (node (lf 3825475607) (lf 981870486713860124) (lf 3825475607) (lf 3825475607)) (node (lf 66524279136297) (lf 1117010363385823286) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853197) (lf 7674566185375712411656) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 7969822192339821985828) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1053936877918584872) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1026932871938179148) (lf 13624729795) (lf 13624729795)) (node (lf 16644882660) (lf 6051225687487578062860) (lf 16644882660) (lf 16644882660)) (lf 3408241))) (node (node (node (lf 221195) (lf 116557292929076) (lf 221195) (lf 221195)) (node (lf 31339370061833) (lf 954857684640120876) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912724033677) (lf 1103500665089097736) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264353848) (lf 7969822183543728963604) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14027071633) (lf 116555749425163) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 1117009263874179124) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1103512763877933126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522845) (lf 6494001596149522546714) (lf 3522845) (lf 3522845))) (node (node (lf 10330573028833030750228) (lf 1035913683047710748) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 34638576050203) (lf 7896125300132025040954) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401054597152) (lf 7674593206973476683784) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457357) (lf 7305739406784581795878) (lf 3457357) (lf 3457357))) (node (node (lf 106113677910173) (lf 116553870131240) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369674949) (lf 9150566961834990714964) (lf 15369674949) (lf 15369674949)) (node (lf 1071986469458493610) (lf 7453223273088327909388) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p30382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c27f44fb8cbe13ea280c65f0a011a1e32d86869f8f021c7e3419f810e067a0cec087033909ae036826aa243078c832c06b20c9447e2cd8030a23b181c347511b8e821cb63f0872ca223182c34750b580d64442840c60f05991bce04081dd06fe1bcc0c44721a1021c82826c06b03c64132212c06f08491bce14890b50de51d763d7875ca23309cc13b8d8ea22f3e8413a8d989d6f445c75b833b1f01445e1a083391d911df63af877ca22b1b14376c7fb0dd9444e036911183c60532880c06d2201426621185209f9f426414846d781123f3a05cc6d70171419e024806920cd443e0268fe6a21b0134802510b8202442625280d680f3008400d80788e171c2c04a504da09a0532883c06b029e413600c904ca20b0bc418e51038c6212f2880c5c904c943fe1d88208a1fb020437050fb8ed61aea358c06101061ac4870431180c20c4287cc7e50f85435e1e890d6a0b30b7c82c50f78eda1dde3fe8776a1eb022417580d688c3022c23046d180c202e436887fb0d7601dc00287fea1e703f410150f181e643ba232c08b08c943be03682ed01ad43a60ee807f21d143b606190eb81aa0c6a874c10b21cf0d0437050e5806a0252871c0c306390c4613a83111ff24162870c49700c20f4420950df80c2104a36ac6d5017143763c184bca0bf417c05c46d58daa1afc03b46db8db602e286dc0bf21b3034418d50d78bc6113a86ac6d101711ffe82d82588fcb1ffc3f28642a1a7015c09950d187660c423adc7d90eb5433e05f80d1063943361538316a0d3004c05c90690d551c9e3d78726a0db022483650cb80d607c428a814e8ecf1fbc3b350c984320b3a3b9c75f0ee5431e1dc831ca18b411484e470b8e1602e2861c053057e430610c823e8da71b4c05c506b86fe02e48358188a17f19ec1bb50bd821a414285dc6bf0d910a361bf828ca0a701b482950b981020a3285bc0fd077e42aa39ec7ff0e791d463ff8750a16b1f6439250b380d2012c826509f80d2427a858c68506f542be3c5875f0d9d42b639387af0d9942ae176831c84c70bb413150a98502429e3a0871b8fc21c6a852c0bf019641fa829c2ed20a51e963ff87a48db31b6405c478f8ffe1e3a851c325066142861928382a13f03e483f509d864a0cba82bc0f120ad426e25380d6a0a301ac8285095864a425284cc0b920d21c8238fc7fb0e3d425e10985b704bd1c3e3f7870e8d7f1fbc35f46e180c602e43708148a12b0cbc81f83828e9f20043a7509381fe0822848c72121020c3239ec73d065d1b1e3fe86c6a0c3190c83087b4a10f02040328213210e0a3c386908f8ffa1c8283cc065210d1c4e0ea81a90172024c385c6d10ff61b12359c0490096073a358c77301721acc36d46a98e161c4c35486b10d761dc483c508d8daa02e283cd07900ed422e05c84130daa1dbe3f7876ea1131c4c3d78770a10f084c12c508585162e7283dd07b0171420e048830b0d8e42063fe8734a0ff012c03c507d8116128c06b46e18dc21fbc36a507b8db20c3c39cc6b10e7141e60038412a0af02140e190568dbb1fec36e507785f241d60368262a0e71f6437950718462307a831d0630e1541be3fd870a8ddf1ff4377506d84320a923b5c7fb0ed541ae37790698ffa1b4a82fd05f0db1068604381a0a0cf03bc03c5065821a0532371c6e30fb21c42831c7fb0d75418640087e2849302241244fef81163fba82fc25720bb1ac438947cb8ffe1f2a82dc71301721ac436c424985ea0a82120c2410036092282cc21304ad1cce18580b90e661fec368505780a2029282ac06d05f2414e10b8262a0a307bc0a6504f803a00bc11f504d81ee01e20d1c08703451d3632f83f90ac613ea35bc6b70e9940fe81f874e844708841118658a037159c80d504b84a63aea824c0990925411e0c381aea08b1fcc821c7ff0e7941067f880308e8f20043a3503f90021cea81ec4cb09dd40ee2af868ea073051c1a450378646094c1a347e78fce190a81ac6fb0f231fd43c847a38f46200437c46e98cde1a6235ac6b50dd11ae635c87a30a8d40ce3d587b30ea940c63c6902f90021e8a816c5490c861e9c3fa87e6a0571e343ccc8010f3140a60928330a04f0e3c1c88329053d409619890238df61cfe3fa873ea04313342a4501f805600b42cf501d844e0bdc14f501b840202640e650198cda14b40a3850ea02f191c7e9501585ea0a72809c2f3053d40462b1860b08061222268c4cb09a2403e1f780130ec61fec353500d899213b2805c21b04320e4a804c3a5071d401e28e8517023d401603480f900f1400e102820303ca0f02800c11102653f761ef8fdc9fff022c25483df08c93ff608681329ff704cc01582449ff31c2c3fd87329fef030c06982029feb3fa47fa85208b9717042e586589feb19dc7f44ff38192033c0184ff18436087432c4fef895611927f6c4b301ad3fae2528fe983ce15d27f3c0f71fcb01a403c420b821a04d2102c20b017e08127f1c60f0d1d3f8632d866f0d0d3f7e07e83bf06393f7604584a908b93f6e0f382029fb3022c1ec8475094611727ebc60f1fab19247e9c5670d1d3f462f78fcf85ee0a827e6c21f05393f2e22485e88f6f1ffc3db4fc9889215327e3c11d033d3f167e28c070a4e30927e2c52b0a622fda7e1c4d709b200c2135c21f05e609aa7e0c4cd0a8d0d6e129835b0501) (ReplayFast.packedGroup 6 0x21c1c9520b88d611a46e0520983ca0822903c3730d0d48166e481651b5d480e301860708b948060ab81711d8947fe69c8d2902b6364a8c9c0ff01e2371a1a6c4992326105a1a2c3450c760d328fec46b012542b615590aca3f7015c09c50ad812242b485c51f9a17602428fbc08905ea035a8fac11b03451c8616b830b0e4242e28f9c2d704220aa414751f183d204540a751ef83d60e2417a83ae863f0e2480a4319863e030418c51ed859a0b3c0e2c1c521a147ae2b380a303a146c61cb91b0a3d3160c2d251e78992149427751e58f821ed28f1c7b70b4904f6087819c826f04f400c8136a3c313543a651df89aa13ea8eec745065d476e2ae84d509f947663c787b70b4618f427651d789aa14028eac199039d474e1ff91d189a613fa8e7c4d309f9473620185b2a39740fc85151c985320e4a8e3c58f0bf5471603f8083235a132c3d3879109dd470e3b28784a38304c428049418b2616440184929928224a28dfc12d036546f639882b4a3771d3c37c51b9853217f28dbc325070925063508940a36b086414f4f89810601f47c451af810602048d751b3874a1a641c682f71f5712cc3154f89897211c2768c695071d3ade7688eb71f563e228d8c1f5078546be2c285eaa35b132c2a651ab80ca1dc43b7905d211a002c12c51a9810a03c406b51a7865a469600c823ea347159c80d80d7234302140e6519f8abe156a87cd0f90b75467602a80a6873f0dfc1cf519b80ae09128ccc46b21c21f848cbc6c70ed946562099193a1f601da884c1e701fe442236ec6dd0d89464632e8244a31f16542fd4e1985b60ecc36c875d0735385670c85b71c29012602480a69da33adc7684fab86820cf47d5518d8c1e12427e3c5551f8d462e33b8698a31307a40a651878b62102c21c855d09f9461608781e1036e06728c1c0e1008211bc04a513b8c0a44ea848c2a90422424282fc07f00ca0b940ee905ea23f078c1de82088ba3167488f45cf8b9e174432c51818b3e196282bc0fd20ae070c02882c7014e04f48bfc56322fb197c347517b810a073a8bcc5650d1d45de068814c87c7419c0e443e187c60f8432c51758ee61042835c08105c241aa7e7c08105c20dfc7e75063a0c609628b9c7d50f4e151a18bc2ef01fa0ef418b517185e21a628b7d11b056145b6080831ca2d712bc212516985de0c6a8b3c025029945963508952a2c703cc18e5161805604ca8afc1f1029945763038600a2b7414400c8fe4a2b307bc17783b9075d455e178831aa2ab0b14347514f877a03f48a750c785de431a8a9c37f03ba06228a8c3bd0639453e177831ca29b0e8c06b514b85de07cc8854fed83e63fb28a4c5950c01451e29c84d30e9945162bc84baa2870f3420851418c120b4289fc75f0e2944f6086814e9fdb0bf47f6513b8b1e180289cc5ab0cb144de1928380a26b11bc04951338ac613f2898c0fb1fc944b63d9912d0db544be7f88242a25b1aec3b98077000e1042895c65b0d1d43763d990dca25300e403b51278d5e1cea892c3cd0825424616b9091051d1e7e3cf87e8a2071ae439d50e98fd6400409985ab022619643418376a1cb182416750df861a1a8c18550d781fe080a1eec1c50d1d0f6e1ee83db0cb143563a3873aa1a30b24347509780963f92844c2d904da420a843c1390aca0732841c0df007e0abc3ff507f809a3f92801d05d0d8201da7fdd08908251ffe03e90828e1701f4385471380ca1ffa268c0dd0e25133e26784d0900303b488146b1893a1ac2188c2d906211aa603386a88de70b84379428d81020a323fec2db21a11fee04190d68feb0b9487447ef80ce425a3f6c56520051fae02b8ffa8fcf126486f47e180fa43923eec2df210d1f6e02b823e80ef018403b418980fe062212bc06504ad025603e8094851f0204147418b80fe062a0c7c07f031d105603384148827019c209409180fa0242226c0830899104603384108833019c20c441780ce105a12dc06504b5097e032825e84b3019412c425d80ca09720a4c0630291112e041844a812701f4049429181020a42227c083089d063603f818c8fb301ac83f47d58fea1f9a3cec7f50f391ee63fa87b88d5b1fbc35647078fde1c1a3d9c7fb21a91a9e3fd86a68eeb1fec3ea47618ff61dd23abc7610ead1d163b087448e631d84398471d8ec21c7237fc7610dfd1bae3b086ea8f631ecc3d847ab8f661eaa3cfc7b30f3d1e563d987948f031ecc3c046fd8f661bf23e7c7e10f9d1f163f087c48eff1f843bf47bb8fc21eea357c8010d5d1f2640087c88f8320043e0475f8ebe1f723c5c75f0f151da63af87688f5f1ebc3ed47098f5e1c22381c7d90e051aae3fe86aa8ecb1ff43b247058ffa1c12321c7ed0c851fa63f586428fc71fa432146af8fc6190a009c6af00251ab635680128d571aac00946a78d4e004a891c37f03ba0b841cd505980ca4162131c06d04c54076044901ca0270224809501581124052800c05720011176045845c815b021405640a9810a02a222fc08b08bd118e045846284cf01b4133426580da0992134c06d04d10a9604482a4853b022414e429f81120a7a150c08905413f360448fcc8547022415144fd8cbe13f27e8c0891fa10536035814c82a701ac0a940a7810a029a052c085014902ae04280aa82a301ac0a8414f80d6053a2d9c65d0b65140e32f850289ff)) (q (ReplayFast.packedGroup 6 0x18ec929494383ca47da48ac23106661d043a187bb0f2a169431e84ee9193116424848bd8b0a1ed43e485e4913718542c385e490bf183c05182ce90270154056450d811602248a4434f8706217c28688c9112a0d3c35088508a1b0e0c44a88c910be0d3c28686a11165143642f8383118e022c8b383830176005c2868fe506ba031c01390751bae217c44a82a70192021401484251222051c6ea8d3b1d8e01d48cc8ecb0cde10fc34347c78b0e43e2286c383112a217c063802720ea459c286866f10bd143606480c70a1a18ac129808b01121a1c29e844306ba375c7b68eb11f0e178c409450d84a619ac04580850112182430082cf05a217fc2c082ff0456184c2dd87c70e3a0d74140434f8116022445c885d12860c9c129866b117a24ec1a785830c1219bc2ff86870c2614f429f90f9122a1324480434f9276250c42e834f0f6a47a4118889a869f250c4a485870192031c315866b10ba094c3a387c10d5e16f433786e90d0e0e5c29e834f0a1a245245ec0850112183416782d111360bfc11583552152427242fc0c7004e41d41c180c9011602242ef913b0c56217c45c885d1286254c4a4835f04a6227e7b68f810bc63e1a42fc0c7004e41d434d8945117a217c4a6889f04a618541aa8f869c47161470dc5a51bb747743df4dd79d923e046cc8eb7222e05741de8f2e9263418c03b491b8bc63de2464c8c90d422332489c78d12171e642874907824e496a47dc5950c42180a44ac931112a459247bc3970d3123ce11785a8912b0e0c44a88c712161a8448a48c78a7a48d2462c8c51bb611a46eb48c588d611b476c4895912a141406480c50aea02140128017010e203c2b088a98272073a44bc02720e922561c180c7018a02ec101831b079122261f688818fd21e54276487d8f2a1fa243bc567091d21c691b874290d71694432c7bb0e812186191902890970c8c19848478cf24262418ce3b035236d240ac3970789204e0a3891287070ddc8b380c70176022c04280170112009c32d8fe520ea0e0c84383bf0776205440988771062212c11f8861108e08bc44a913b112e0a2c432868f0ace158443e8889089238241578f9690cb223c06480bb0112182c43e84c5113612e41828f98908f0224423484b877e022443291ec9027421c1dd83bf0176005c7f2865b06a2204c2b2868f1096219443586a110e1219600b802724921834122484b802e009c153823f10ca1a8442588cc90cf11242f2484b90ba0224425486581122324428884b845a211e926884706fe3d046b582751ea1211e7a48ea506823cea412c6131043161414585e69027421c0fa8085004a005c0448027010e04e40e7868d0ac20b3c11f8813109623dc433812b045a387c72683411ca9204e1918813118a49544644813864602ec00b8fe510421d0c40986b50f2a214447d886b0256132c116891b09de059470f4821a1460cbc0958847045a2192409c81302561a8448048138176005c7f287430f2a1ad439d87470112021c48d8813103a211c43288f3045a387c29e8906903b14cc81e481591661a8445c4383a2ce0e0c4078025002e04cc29f8815019203142ba481589a619cc8e884290a41204e1938814901f022c043855d2495202629f91da8707009400b813310120e0c40988a9118e496445948099012049c09288809013203c095881c87070e0c01280170266031c013907522ce031405d881d0406202240ac66d028e388c1a44809908e02ec00b8fe51c3607e447d4383804a005c09980c7004e41d405d8fe506a2459c0448087070620544078809064e0cc439d87430e8e1e544638e1b1c7e34740a38161104213bc265856b104938fe193815d02ee388c1a4863909dd386e71e8d211c3a0d0413a8e43077238fa463c0bb018a080a1c1c025002e04cc1a8838310ee0c8c19887430f2a231a483c90702ca0d04735491b82fa34b41a08d24918f031405d88c9040614cc0fc91e71c9614f44634383804a005c09980c7004e41d405d8fe506a2459c0628085010e49741c182031c3614f491c8187123614cc0fc8e4aa473021c68f81652471386e70d8daf03523872483cd2d02ca3a0a1c1c3270112021c92f83310e760e0c71181470682241c0c38e2e9c47388c1bf8e1aa4bf021c4448885030e051c70d4383864e1d1c3a78383030e241c81cc66d207149761938025002e04cc1a880c50176080c92c888f06621d0c3ca856b1216496e264852909dd496629981f90d0a392a92bc4490bd5495626585330256494e27792518662493e3a28796a10f02140128017010e421c0e4524d810a02240438ddf1dee0aac77c524b89aa156a924c0850112021c16582d1077e491e34681cca2cf03148b345bf8b7e1962922c085002e0224013868f248746441685165a2ca24da920c7bb0b4548fe11791e8a47b16142d2523b818e02ec18d49318d3a1a6c4985239810a021c71c8ef3035a37b291bc79509dd48d633986869bd706b40d38deaa46706ac6fe523185da48b2112c225044e1962917c659044e0e4a916c21704c948ae05f84c4a45312741e8841921ee113a913c1010989489624f83d10b6e1062911c5b7082d4886138820f046d487e07e81e501ad48761df8318a43703f490cc1e701ad485e175831aa42b0bac15c921384320a72908c1e505de0ef41d7520f8b0a169a906d1f701ae) (ReplayFast.packedGroup 6 0x398410181b7038606947808e03226a042c0ed9115031520be306868e86131774417883306122244036801500423f84122883d1e6e3d1c1df827b1eed20f6138827511160efc7ac482f9122017c25a806f00d2213422285dd0bb60fac42d885310aa20bc25c8583107a168c1fc87bd10861e5441cc12b09e520ce448805f019a032c05e806b041221d44198f3710723a8418e885b06823cac3188f350d2e3ce243ac0cb017a08241848891019a02f4035831d1e6e09d4762815d1e550c2644880cd019602f403680691b023f843378875041235842ed831d1b262284184883890eb01ac0348d43003e005443a9235105e229409c8843025634c243ac06d00d236040358d43002a00842ee82451ae609b46c983b91b420d0443a8231116922ae1a88fe0912322443418fe0912322bc44885db24ba3644455493f82c2353a45bc8b704a624fa785c50b1d453b4e7a1827b1ee5364633988a491bb449c19748838462202a184c93f06122372415c26d04e2364a405cddb23d1017e2ee880b019602f4104866f00be0334034801500420914441882b111636446d68d61107209b48b68d929b2309c4769488b80d601a4424cead1ae6057478d482b8cde032c05e8209110600540108245019a01ac034801f1056222c4248139063a249c691815b1a69249e13a81711ca1212633780cf019a032c05e8069114a15d426a874d063a13147ab82751ae120ae426882b0a5a2294424488b819a02f40358069003e0054138826d111604e418e89239a72056c694488b8cde033c06680cb017a01a4452857509aa1d3418e84c51b21220e00a8021048a007c79b8f0b124e04e445288830a5a2134445823112453cde036806b00d23604487cebb02ba3c9a405c66f121e017c036806b00d2007c00a8021101622bc6c08ebb0bba09147a3815702ba39ac7938139077e22947bb827b246922be00f8015115e229409c8f0b80da01ac0348f0b1a6e05c47104f0b80da01a40b2815b1a49249e036806b00d2249a486c3230462160c8f4866b20c122be2ee8883002a0084122806d00d614b4457884d1116248c0a382311d45220e00a8021048a01b403580691092220c4868231124f358c47ec1651d45202e02f866f1016224445285db24ba22aa452c06f00d6134c29048918bb620ac448853311fa094c4524891915e094c493482b909a14cc421480b921e017c0358069002a00844158d431b5a202c91a8f0b1b2609b492f8d72901701ac0348d43019e033405e806f003e0054339852109a604e4698880b0bb605546b083bb0dd218ac26286071fa920ae487805f00de01ac00f801510563b8c44886730a42134c09c81571d1d22460358ee3246a09d47d483bf02ba3cda415c90f00be033c065806b105622442ba8f0b1d8a09d4424884d106620bc815884309aa157421b84fa912301bc035801f002a19cc29084d3027238ac03581691d420efc9008275105e04ac421482b819e032c05e806f00d6007c00a80210d06177412284c502ae05749308521228e04e47258e5d040622441388fd71055498691a8f0b04ea09c47ac525f8bba091292ec52d24b322bc49382531099243e02f8fe09157243c45582531091492669981671aa948de7db9237249234ac926c15f1a394926035806902d648e60aa8d3aa46f01ac7db80691a6634840ac8d549f6f3edc0ba815d02d2389a7dbcfb71c82058c70e4fb782ae05bc74c4fa384be1b8c0a448a19142094c41cc84d03f620e2450c8af03f622827ced0430661017e342805e9ebb0e941e24f0b819e032c91b85749a83158434748378256428c3a1879524b50cee92790a280bf148c32d80cf019a032c05e806f00da01ac034805f0a7a176c2ee8439087e14fc19d8fb11d963edc7c18d9b0aea48d413a827100763e8c7ae831b05860ae41628e131f3a1a3c03e82df0ac2153c2a882031f763c2c798846d093a134219dcd411f160cec1ae83a51092210c42a8853246a20dc33684c90b06143c193879ea46b21240a388329e9f09d41388f4e9a83032c05e82091a813e2e45786a1116d350603580691a823b2c6cd815d1e61350603580691f1635040af8d5e9f1705d40b18e9e9da721343528838867701b4769833b067a3e2a769c06d00d63ae419c8ed2a057132491a902b203148de32d80cf019a02f418d92272077183c81d52358256479a8f6cfe5003641d28eec2d90e2546663548258a2cb194c32b8228a29315840e85117841e43e61738258a15b04e409990a98aca13ea05bc413016e096284cc01d004600a40178fc309fd418e24b846908960fbc3b38778a05316543014f9981a6030c1044f9788f63de61ec845c9ea315540d14f49844641d23bdc44d0c321ebc3bd400386fe0aac7a881890006003c7a44f518dea41cc39386cb051a00140484f4985ae42b27a0c1db0216052279dc3bb07193b661f386589d930b7c12f413d837a04f21b5c36b06c627ea763c40900ae16ca75bc4ad0be60f9c22f47a98f9e1ea2721c7c90e7538fe33389a98d3a1a6c5b6487f8e8a1fe433f48199032049409589a8903325f40938af8901721fc405812b103121fe093812510fd224671f8853045a224271fc233045e20ba6ebce591cba142c70f4dd580da099401380d692a70c9c0c3902c929b15243d1c7a30361252629f874c928b16142d146398c72))) (q (q (ReplayFast.packedGroup 6 0x1dea001c2db00053f1e02d91869f1707748354f5583ba3f3a3ffc0df0ffd3d4634492429e9f0f3c831434d81ce0d321cfc2e1073d3d2e24d88008d63039c358431181ca0c4277bc60924d137fe07e911e9b1f00fc7c5494784ee3d3a1b7c2ed23d90dae1b7836a9193157c464493980724882497c4a1244524ae0709134924b0bbc90f428d85c20a323fec0e90ff91fee24e87fa8fdf0b8c3f7491d8442099a225c497089523fe176926a91f307b488a48cb807a3f5a42ac56710a922361788fde90df078c0a7486d822a4622416c0f922b51f8606d87e08f5718148e3478183da3d42397c1ed1f8d1ca62fa901c8be30bcc7e645e98be211f4160886d11f202a2159c88d0d1a01fc041807d010220b415987ab0c121814437893904660ad4394872f0e9e1e04460847311960fac1f688ff125617a47048de91bfe17bc14d8389048e015c280864f0d3117a649587ab0566181449c888d105a01f404180810c1221bc11982b50e521d3c46088cb205e119c03f85e91e0e3d2c02980ad0a96066448e45e992561eac15986051272223403e8083010218244378233056a1ca43a788c1119601fc2f7829b124a3bec1c486e90bd124ae3d582b30c0a24e4446807d01060204304886f04660ad4394902f00fe17c44958de30aae152c48e492b8f5617c415986051272223403e8083010218244378233056a1ca43a788c1119640bc03f854b123a155c77b900b124b014c12348f98036007414f80d508bd23a62db9198918301fc04091b690db0304061829f005e117a3d5c2b3128e223415987aa90c712cc17b80d6907f20fc6b782751ea920fe13682711b1d1eae41687ab08ce18443e885dd12a11f4634e892e8f571a3403f808300fa183449c91af0fa21e043d584730a960fac1f6891d11fe135427d853f0bd324bc34e89508567223415986a10bd118ce11982b48bd320b4346808300fa020449586090c0a21a44928233056a1cac394872f0e7e40bc3c0847307d60fb447c85e909f614043198121126a0da419b45e980fe020c26384d50a9a2462159c82d0566020c2f491af113624a4436860d0bae4a3a3e9c21720e917a6416869b056617a43e887811f121f343dc89250b0a4a2c4274633924a0fb429f88f88bd318342ee88728567020c03e8081107e17a43e987d10e621e0431982b2907f01f4040883f0c5e0aca41fc08300fa1cbc3c0862d08e120b603f808300fa020441686050c1a182c47488eb10c620fc2f4889b0bd6184c494863f0cea1a6431782b30e521d3c1c286a31182234a41fc07d01021f4c39882b3060a20fa416c82d127221b63508924905b01f4040882d10da23ac303894710de46bc11991bd0fa521b630788ea905b4a24416860910d94a2603e808104660ad439487c9235e4a242c189290d36176c9485289810201f411982b525121caa948c94b0c0e23ba416c8630c0e20b2947c69b10e54a36095925aa51708c42d2486d8c1e23a48d785850f9a1ee42d28231107d20b643691af0b0a1f343dc85a5046220b2460c3a51181223644c888ca5131ee42d246338c6611c244cc6a111314a1e29c84faa50b0e9434c528385da09a2940c22f24ff0a0c8f4927d8f6e1c6293dc02b0032091293cc21704cd480e90185fca4ef03948cc52098776482293ac3cd082948ce25682f70bee18aa8ccc83d23313b261098ec89de7015c09d4ded9bda48cc779527382e63472938c0f906393d4608e8f50a4df083c1728256809303bc024420b8096082a936c5990061112e1e784690895404e10f9012a0f304742ac81a29da73b4c13a9078a4d71724134497d8c0e166c22b85fa92df49ac4be896b046225ba4bec22d045e25f2935c95512c608cc4ab526985320b32933cd3102c638aa8e1c46f0082038424c83cd2386450c3b6876f0eca1e1c1f785330975470e237804101c214a429683ef238612ea932c07f0216076c83452638a5214b42978c08a4c30f3424c846f0082460c38586c9028a1dbc20850f98b6e43e292fc1691d4149760b68d32a4b3159c0e852378d921c1c11c52358ac61402900c4cb09d937de1078df6a32b150c2ba51158aae067a6f6c1ad034e37b283cc2711ea53f5e0d680dd01253f5632985009f170abc04a4f7382ba36ca7abc7970e8a0cda7a1ce3f0cfd3ce610987129e0b3c140d48e069e6f08cc19b8f2b90ca16a2776c2df20f11cd638287349bef09b48ee493f9a6a24fc6b94de782c234da6d4c6210d3134666d4846d1a31364632e860b1fa524b634d892c9a1319fc35787f0916f1d0438d828289a301fc26848b58eee1c32457c5b12335229682183369143158c8e7489191223bb40d58df6912306b40d38de6911716b43474875890a1a3a42dc4590bf5215630780a30925214e1e8844a909b21346908d070352347a426c84d1a1606ac6a2484d835a069c6844843846616a241ec011000a4652419c5830b450c260358069246d0056184853f002a176c92c86a1116e216a00ac3090a7a0052065c6bb0ed6104202fd19701250056184868500da01ac03480151af234dc91a835d1f15005606780cb0aea150c184843900da1a1402f806f00d6007c00a80e710663ad47588eb3093205bc0ba803b1c423a5c09a81c3034a373c89a846f0d9e1e2c25d86a1097920ce07380cb017a01b40b1923502ba055c7be80731e3e) (ReplayFast.packedGroup 6 0x845da84cd273100862b2819909aa00842ad91c1271d1ae635c87b4a74f4de49d386a50d422eac59f902b15c54e9e35086a517494bf619892fd0a1d4e964548574a747027c92c537386460d5c9b952e786464e8426392e6a7430c8c33687d4a73f06040e5539b864604ac9cd539d8a76473a9cdc53312294e663cf9018a72f1594982539582ae3b129c9c3eb0b4d4e462c285e6a45f48bc978538f88aa4c5a7fac3a511521ba40c981990ace14f42ed862b26da0bc41c683c50cae06e47fa842f08523ffc245538d8466388a940c25325014e2e82186e6a713161c3358615270f094c2dd48a989661ba2010c5670ada4d249788393071e006c010802b05ea08941d680d709aa22a29c2c1470cda13346edd0211bb6143a94ac4ab0ae913062609294a7071ea42f25381805e13929bfc4f1252225129bec32306ae4952925c5650332492a9bdc2332595481e3379206a6f30dcc463479d899a1e74810537787c210929bad2910b51222e2ee888aa4a70c8c2659252a6e704ac1985371839607340288138a6df04ac27949138992244a9b6c0d505ee4da29b5c193096615d29b4d18b0ae94d9e08c8150a6cb184c1cb86e8a557137495553639bb63f029b0d02f0a914b6e191822d25b54d4e9a98055039d4d7e2669018a58f04ac9634307860e0c14511488b911606645e49329874a4ca29aec4ab08bd222e445935d26874d0c58c535d9116418e34e933e9117222c8318c3d26af1a8462350638d3a1a6c61d488b911636449ab90630d42319c9518bef099611242a3935b8f4e1e4440ec12b1039418e4458c0917ce4d3462c8b6f08920c8c2a387a706ae04ac83152eba5d60cba9abc69d0d36315c6c8935709962f9422485470f4e1cfc5b68ab106460d64197822d14ad4d66353876307e14b0e961918aa6af222c9515355899615229a9c1cb039e03c4054436d86c227941b68ac0a6a30c14158534f8646199c1a3534d987a132c604534ba62e0e329a4c087004e4bc29a3cecd1b3a055c73f4a2786d20d8c5135303874a1ba42598575018a4c0a9a2c4ab08c14d069a0869d26871a84592534196324cfe34d8b16a67b161c30a85e6a677199c3328ac6a67314dc2978b00a66f3cec0e85323a6460e3c0f281caa66b0e3c1c88089262d4cce2968aa4a663021c0448390a04f12cc7f4488ba04e159432e888aa65f134c955532d817603141049086a64f030c2ba531786520cac018517b810e45ea813c565262e135440781990ada156c6c8845f005e4bc4328902726414c5e2b2931709a64c142808bc90cee0e947eb81b70722022481353178bba4c9c98b932b874a2f22993c5650a022f241d2932726530e441c780890ca2409a993c193036e15d487683c4a64b0e941e14a27944e2d02991c1cb039e03c410452a7a54e1242981c1ed26054c862ee8bc8a63f2db498ec6a316754c5e2699316a04f0e94813839126370bdc34c53198cca199c5ab53178cae193c1c781ed262b15d4989c4b30d314c4606a85748e530e343948658a61f0f6422f530d84020f12985c181071d4c26116832ea60f131c27d530589a614ec27d530381a207cc81353019fe208fa97fc1810a994bf6821879a8f3b1e9c3ce90189bb71e743d3463b8c76376a97dc05101494be60fc81aea58308cc9604bb7987a1a945db52f7805a007409952f58b321962979c0f301494bc61c9838f05ea0a7a977c2751b354bb632a838ca5cf1cfc3dc833525ce169a812c323024a0d5c81281b2a5d708b452c52e9a592483a973c3eb02421402972c86b066d45f62ae917ca5c70c84198527da4fa0a02970c23325bf08b451e4bc5989e1a945e250498ace4122276c3ed09d94b7609584eea5b70d5419751d987da476295ac02b053d494607880a486df03e41b744f3a4a213ca3ded2b50f794b661f685a2a5af132443852d5866a4b4e3a087bb23d14b46191866b0d5d4b3e544823324794b36964923ca5970c8c19752c990ca0cda454c09911514b1e928928ca58b051c3cb86eb02fd4b0e30985e49db30f9476c52c18462276295fc5270a62307a239c08f08e54af61918334a577014c05352b9868e435442552b781ea029a95ac79509e5289e1aa8a26a56708c48f45135825a44d2958c3ed20194abe1c992ad871a07ac0cf5035a06a479a955c6770cb14aa633c85d4a54f11942518492a383158c20291c0a54b043c09952a3a5421a8434d8c08a543301c34e8c1297932f2494fc6a30d3e1a9462d4bc997921a7434d8bbe97932f243508bc0a53b4a7434e869f15bd4a7658c86a515c94a6e17582a4a53300b400e8138a52f007412252958986035a1f3c3e708c940fe81f9136a52713c4948c7950f794a2625682f725114a3e33a85d4a5130a940178464a4d71fcc821878f066249a632084eea03b19ac80e52439d0218c473e522380620cac818c4df0cb113b626591ad206213b2910c0ed21b9487e39f87a6a38f191434740cd8042033415251bd862a0b4a8c4d1b7230f40fc84e45eb8faa1f342f54ae395c62f1e35186a5162d2b8e56f86a115c52ef65de86a50d46315a5decbbd0d422f1a8adc3fb0b650d4e1a9884aa26b1d14425511f847a16ca835c9cb025a304a831c73f066140763ea87cca0171a6c62b4fd786ee0f0a103c1e1040d3f3e10c8244902b07d440a4fcd8a621494584477b893e)) (q (ReplayFast.packedGroup 6 0x382e7058f9b1c1a0ab47ac4e0ba6c20aa41578e0aa6c338041558f4ca6af0bac150534d85d60a729a4c28b070124ae020892aa67f0864151526786ba0d94568416fa4ce05bc0ac8d42a64307ac0d151a5805646922c8c3d90061118e231859107b216ca698d25f1c9634c40ae8e2aa4bf4c6c92f8d42a63705540ab8d60a6330bd4152428f8bc60a3a986c3e508b94c1e0f7814e832306440e581e3023d46369ae855a928f46346b489471e7d4c0e1168280a5cf08b484e526d823219627cfcfa51ebe0aa47cf4aa7a4022a9a8c6d26d23194b3e17d8264a53b065c2ad526d84f609b46bc520f8aca3f0c018812f09f921de0518876a31b3dc44a38d8aa2f70cb432c516f8222044c32c514d8c121a3a816c5672319408619283231659404e08b8520a017084c7aa4ff594b2094c62a436d812e07321b5c36d06d5008e01193209f9319ec5e4436d86d20db2011c6091e56008c32e86091fa53cae32e8d4080470a642c786090c0217f4256808b0cba117401182990c123cac7b483910326035c18982cf03821a3a7b4c3a122993d9634d8fc49e57025c18a82ce944f00945134eab9e560cba6edd15f0a4131160cc855a988308cc11889e2978b3d347b285e31ed12efe2c285e4961f0c8c9c64ae58fe619fa555c69b0d3e2e92549c23113a9289e00b813922f524de55f82331649247e1d68193071d23762ed859e91170eac98d838c87d3159427e402187d2222c46e8021178a313a3d4c7a91f91237634e88dc91c314ac5f948dd87d2008444585498d4231821f4c02107d2247c47085490aca0fa446e83210cae008449b869b177e289c1b4850107d60d6c1198ab086b70d6c197493791c20fa499f48e191ba00841f48b19156608cc5b78933126e194419088e1177e0e949948aab2316064c2b88fd704020d5c06b880b0c523152470c02107d22c645598199265223821f4c69d07d200843508c66944f0e9499481b71fad0fa634e858511ba00842a48a93144e2b9435083a52652462c04381810c26311c1f485e50f52152a1f4c44708922fbc2b2832b0652195432b91c1129e00c41fa84fb0a260fa2572c56b152723745138a930ca22aae1d2932926d61a62549c1992651289e0108aab0d4a2a4c470c8dd064208cc0108a271c45237646e88e10042247e8058c5891c315245df865f123e238434d88dd15622c3c470836911c2237498c8b0f04661a6c2c28549177e159401083a5071a0a246208ae50e560ac417f8c4386ee0f02620c4c7177a2db2470c549177e197c48f88e0983b0d9452c48e1961e23740108ab3046615246208c3d0b0a309c2668b6f0cda0c8c470463b8c7616925dbc6790cb2165e2cb926c96ef0fac9834b0f961e1a6c46e8b1696cb0fd42804b0f91ba008458c48dd8d3a152446e8bbf0cbe247a572c7b90e7e0cdc19781210c7e4e4c28048dd977e2374010900903022b943508181186e40843d38b0f0f3a2dda587c4cd0b0a4e845bc4ae595a21e745844aab80424a7246ec5490cbe2edc46e891f89a60e9433b8729231523765db80210a9231046228585183a247c555856526922b941199009074a064c8f8838d16ca0a24809936d06464b9c14f88dd0f9a086410085e701ae184c0a386991d4612bc33a8eab0b6e310a572c54900423104587436b944e0dac5724bb78a9200845db8c4183320e3c32f84d50d2a48ba5ffc539239d23863218745065e0d5452c48dd85120e241e183c506a20bfc8b7832e8a93222c2a488dd11c22f1634d8c4c91c31a7446ec5490042222c6278c0d163e23749948181033231049ad935491bb222c0108bc48a9323742b58bff0a9223845df93290302402c2c28dda9c3741848f44ddb8d3630ec71f8b1716da132c191902c9a13125c834454991ba15ac5ff8021156630f49a68bbf2652060458c854904662dbc3d383230e7e0d5c1974bff8d3a2efc47088dd17fe132c0109329030215243d387910d4220745924bff804215ac9ab4bfba5224802470c021254523765df9329033223845fd8bff263234246118a9f16022d5c60a858504660c8c1ac84cb11b934264708bff0d36315c4708bfb17fe1a6c58b84c90a4e4c642c28b6d06460d646844bff97f62efc994819911c2008462c8c27269a2dbc2c2866d16320c8c3f4879525192fee5df9329033223840108c0518122a645f88bfb169a161498c84cd15ee08cc5dec32306b22372470cbbf265206640c080210d3a1a845de88e117fe30749be8b5e97ff4ca40cc818117fe31149be8b7697ff13242c28c4720421e9c3dc93a1259d2ef634e8bbd16a923865848b0f15a23f3426488e0977f00845e448e18cda23825decbf917fe498c9c24bbba49e13c2571d3610e7523860a38dda804300844459329074a1ba445488e115c52cfe98680d695c7196c308868f03760f14548c2f10bb618aa470c0212652064c4708195029a3fd2472c32306ae4b1a470c021265206649814021911600844708bb90d463132470c88b00421a843528bc286b7219490743078cde1a1c1a88e1a8043008418386a315624c7c5de858514ae176c11783030b4a314c3df871d06b50c1e0108bbf15224c7c5de858514460c1c117835d0b4a1efc38e828104a6176c5dd40218cb6222c9d385650d1e18449d386a50d42196c4708bbd11ca19bc2c28b3f228e2b8c5d583230cda) (ReplayFast.packedGroup 6 0x51c41674831906238b2a39cdef1dce06ac71d5471810a005c04480270c1a0914165511ba5ce446c1584e35835637c2448c8911c69507609f83489a233444a0e8d0d0552344aa0ec2ab055a359a6c1c0c7018a22541d74d759aea178c6c14d658ee65072688cd111aca0abc6c248b7916e0ccaa37c02f005a0cb29d0c4cd08924e843e685e49fab158c2018fd523994bd633a92f4819b0b4416980cd21e951b62c7802d05320cac8dc913b072612b40cd845ca23f0224045913a88131834204911ea8d70a6477b946985a2519e07980a6a8cb164c11d91cca8c719744175461a21a0f227cdc447177d3d4632580270112005c0428f9b1ea22252a2fc5571fd1514e07380e519c1096e107827104b53036606823114854b864f98b11045e29d2838d2c1155a08b45284c85a0e22912636c63f065d260e636865d0cbe260c4ea4c6d8cba197c970473d8e7a1d224c1c231153505ce32d817302da260c1bb8caa9307260c29a853718da3214a01c65d0cbe300451d823115ed321607b8c8528c531b60b88173135f196ca01498382e205b40ad81730242197432d865f1306514c5218aff181a08c44d78c6d04025184a2f83bf28c631dc637824100b60914017821910be102aa31cfe5221e013c65a4c6d8d1631b40e854618cbe196c57f865d181a290c1188c8528070ddc63a4c85a0ce443c6428441086a32e48e18cb6935f196c1bd8ca51956500c63a4983930626ba636d06718d9517e674843d18e92cfe9e08b3ea0c341842d149838cb614d4095812713052e965d3869b1749517617382d919c9516e107945985b20962a2bc09b05a511ee23d840a80bf0384150846b00bd51564e1812d1811514e32d853302562c624d7c65b0cbe2bfc09289ae89d726bc0958982808b011427552a988464aa2a28c6090b2a17f2a27c56327cd4e1e3359386a89b429c981544b864619ac1298355261216eca24c7c10e75511e2ca94458c4217f2a21c1f30ae945e632f9178a88308c41aa83231c4550fea1985d487cb0f942a98464a87b45bc018543b874a0f02a1cc397070150de112829e91ef184c47b543580a202b2a19c2f91e9150c60179074a85f03dc101542d8ac6100c27d53b189664ec2a15c4b30956463a706c1ed1c1950a61298327068d509e030806300ce34fa39ac0e505ae084401c82a904f60c2c39a8236a84b19e4288c5111e91508e8a586e8a7c71a341674a8b8aca4f8a536ca8b14da08c44e846b9899616141f685a308921ae2a10c05909f523e6304829907220e3432a811b11f2180286fc73721bd4a1e26992869bc306b40d38de091d31284474541f81b601daa0ec1d901d61b6a775c2f70549391e2b185029bcb37940d581a71be937966f281ad1dd538d671a8dc29c8b50746db4e399b9238e40d48e4a9c6738cc0d48e449c6b391c0d48e34a83b38bc0d48e3c9ff737046db8dc30942083c1e68ffaa8370f3410984a11ff5506652f89fb0466278aa0bc22d045e2c7aa0ac69b14b93b367668acb045a2a12766c231045e29aa44bc89701ad05e6766817902c2057c6ce41799d9a34ec0bc8d429b27364c0bb815d1d89364e6c98d38a7a350540bb93d09b2705846c954159ae6058469a4ecd82ee05d40ae8ecca827089414e5411805605427bcc4ab1ef1503e0b08d1ca81b087c8805015844a4052a05c5c30cb1502617287b2a80f0f4424e8412a61f128c9874a8f94ee428c547524d83da06721fbc1f102a505ae0b581f51f6e4934721424780b600c41fb8246a80b020403f8de28e430844154872087b700bc016832d07b51da63b486cea80703dc0f18208a803087c1799074a2ef4f74134811922ed4ffe0258138a7fb12a41ef8424a7f746ac20993f9801a004438953f787b24d729e9c60527a54fd622c919ea7e704340a853f185f609a29f7c1ef02a53e760958f9c8c7704b442546378c6e18ea9f6c4970979091e02d8246a7d715ac9f4c4ab08b94f9e303912aa7cb158c24953e39f8613ea9f0c4df0a41164602d8590a4ef0b6493b53df83c2067236ac0610da94f761118266a7b710940178266a7b312642859142a7af022417980d6854312741e88410844f0a8414e82270bf54f5608a88f889d70f3427583eea7a7163c2fe53d182ba3ab29e7d3cb21454f3642593cba49e479a9e4c0e500ed253e350894ea78f16548dc53c58332195c1c74ed18ca2066476853c3864a1aba499cd790b6e365a496c92d002a24ca944d1b905324bb28dcc60923710e7e0ee839ea05b028c8164c458ac23112930c5f72511473630591cc9b1f037c6c748c98c0e23228efc55d23bd21be086886e9c33018c930492783b23862246c271124d122e246868d09153fee2db8ffb21f14f0618a831301ad4efe43f90a2a77b0e941e2831526514eee33a86290d314ee609690a2a76f411c81190a2a76b1a6417b888b0722046c0cf53b3a75e1a641e183c127630bc490d53af87520e9c06b534782de4d1a9d6c2d305a20c4c15251bd812e46f2248c085011612429d5c0870116156a001c0df00054ea626584f0a74f135426c81a2a73307840d1539383a2073408791faa71f016409c53338062065499a42b185160ac291cd3331565390e7db8d55247234aa2f3ce430bcd4dae2018492a6c30fdc26b8500a06319e48184f9b810e02241c9459181161642706c1f3071d)))) (q (q (q (ReplayFast.packedGroup 6 0x12f20e9d49d02ba36bc2188dc301c6074c03081ef1b7e0ba40f48db100fe42343b794a30872441c20954a38b6e52862188dc2a93b5274a4fc1f124095276250849b1b8610b62168dc6a283034c05f80d10b92455c315826b22815046a0080811b71503615c831a9ff7039c36a4ff99fca341a356c4b1084912f6a089074889b125c1e7844c86df01e46d980eb081a110c21e8dc91b823fec25e84bf0c620dbc6dd44bd808e0f3424c80670f0e1dbc9ec9143082636bc28285b504d607c46dc808104221ab4082814e80f310d46e184bd1b9601e46dd888d1b7a110c6e4904d02ce36ba03cc079209a36ba7d1c5b505e636e403193230ede173420b8dc28dc350346d9400f86fe063a004c1df00c60d04004908d0dc21c3c007825e801300240058fa28faf18c407682d505f20bd46db8db90c323f1c6da8eed1ff21f5a371c2d505da0bbc6db8dbf04260d0412f86e31e8148863189220a4db045c936549b84220b7c1388258a933341ca4bc0fd1ee552560ae9493829a36baa48c42f1b8d50360b08dc8a7af022c6e284411b8e10d43c18dc2a7ab01a407c80d6a6470204170908ca61f126424b849b1b8637146e592498b8e4ff28e5c17b261d1e0e0758067092e020c8e58dbb24121e0c3c3908d03b2075c0ea8dbf1b5e36c408a9249097e4c3e8658dc8a49318c4905c6971b95472e21e920b1b8203e4075849708863f946e48019228a1e1c3b782a127b214140a88daea2a3110c6e447838ede0a84282878303ae07548a84783a412019c041849701d61ecc3c1844301d6125c6e491cb2289482616a82d705b20b746dc8db7281a372a8e5c43d241545466d791f11b6144fe2598dcaa1bb36ec13d80ed05ba18c4135830d055236e26b2c0f72326341c13d872380724242130c2610442087c10b82cb071a1c8c47fc0fd22a11c8e10f821705960984013806d0e46442c6e34723843e00ac6d982a71b7216d41be820d093203ac47f8dcb05c61c8a47fc21f042e23fc165472380ce020485c8723211e1dbc369841703ae141411bc14f1b5d01e603c8db705b2019c221843d1b9237041e681671b7a443c7f38db500661104107826d1b8e126407693d924ca1db43b88db1211e1c1482e8257068236fc11b83bb23de36e203cc4bd1b9603dc17d85c900f2099225ed04d1b5e359425e8dba9acb10f46e084a121ba110c6e491430ee241748868db51aca0bb47ef81671b7935962068db71ff60b9c2db820f04de097c6de83411ac912f607b8fe501ee10f46e090dd094201a400e804d1b6a44fc6db84412286371c3b6876f0c6203b48478787097a119c74681e709564d749eb85e123e636e289fc26d1d3216dc3b8905d222d441e1e68dc0a1bb14142218dc90a1636bc0f19106a123039c03b47d7855209b4186461b8c3236dc10b87d70ede00342da8266801b1f9c870800d0c3637121f2c4ab07c93ce60408f389f8f09b413a8db51a0e1e2630c87758882371a30cc2e70b6e128407686311262341c221910f1b9236cc25f87870f121dbc3d784130c320f2c1e8800d0bc23714255877508bd3cce2db84a10ede1c3c209801121f124c607682e704ea23a223ac475261d2006000800b12611dd60fa81d703aa36bc6d8925927a9186e24c8f330fae1dd43b78783082620041e58011079a119c30d8dc09e670b7431884990c39186e255808b05ba18c424c8f7926ba155c2a985e11b623f1c0ee81d503b636d46df8db31b5e186c6db85b704da186489f82588c3701ac0e982dd0c6203b424c82f901ae063407b8dbd1a0e09fc84894011b71003600682dd0c6203b424c80670db643743af861b08ce0f446e283cb0bc24d720c6c1d3239636cc85a802d020a045c08a8f3302a636c46dd850503ba36fc80383bb2412370c34b80c10186464c6e583af0c6215ac1be8205034a4c8c2b3845d1b8a0a843b687710ede1bbc3d78787031a186c2248f4aa39707544368db09e6721b46d881d503ba36cc6b2cdbf01fa4822416c4351b8610f46e0808105ce01942db84a1079a41346d9882d1b7e11042098d651b8d3a662db83cd0942106211bc211055208dc85c85c5a39642822dfc5c50b7d387628b851b0445358670e8d611e66058c7504e1da49205940bd8e989ba705940b881771c39373605f8fe494e329c415682a91ba529c66e682ab1d4d25b6538896d025625aa538c125024e29c2743d20b1d0d3a36a488e8d08da371aa48c46f08d2371263dcc7708f631eaa47c65d042e091225fc4990af212faa46c05b081511ee02a865d0cbe11ea9f6c46927da178ca45c7850eee113209dc059027511ee1ec847aa7db11a49f654038cb60dec1b58c98981b196c32f8c0d280614942958afea807303432d948b2805303632e865b181a500c2938c4f04622962606c65d0cb6197c292852b1819522e2938b18a15f42bc25e523184d648c416854898cb60dec1b58c74a90f0e4c0f5838ca90b51bc32c4fb7935604ac4bf4d3395922a0c1198b6682d7046c0ce41599f6e390c0b58d2102b234ca23bc4770a9e3de2433c58710cd2ef63338bbca907023c09681b4a903132429384eea8ff182ca3f4e399bda38e2a3fc56308061242a3ec3ff250d51ee00b802704894e0e22493830a8d51e615682ab1ca11436304850ca8ef183c7e95029811602248145475806a1ffaa38c0850112) (ReplayFast.packedGroup 6 0x52422dfc1151b62003c1a18dbb05de36fc1758db906fe0bb46db8213076a0354a458105005a423c3778291031e17842f1854308ca37121a1c3431b6e045c08c802b2816099a1a1c34304ea3f1c68384351b85129e25e85b71bee1e246da43438686126c2508ffe88bf10bc6e1434380ca12f41da800f022a36c403f8119022e522c01680190db21ce482e83431b7e117c68380791b661ff431891311b8d117e1da8065022a36c403f948b211a003c06a802d08be3ccc6e1445f8a3a10942da86d08687035417a8db9042643e41a18dc2876b003c06a80c1022a36c408c8117291600b400f8025016207540ee8db31b7e3fb403c892505f2372c6838dbb1b6e09d41a188e91b850d0e64183b4801f046408b802d19060d0c0078dc3076b147422f400f876a372c0078025003e074c1a180d701b2527c6db81151b62522c2db84a1094e36cc0ea93fa894f036403c88e91a0d117e2e58424801f009400f8343001e36fca4f8db708be370c21a84311a0e372413a8dbb124a487222fc025003e074c1a180d701b2003c6df949f1b6e019408a8db100fe522c082802d076a372c2db8fc7094236ec9ea89250202341c6d98dc704ee07546de80b90db21ac48ac90730f5e37141be818f0a86187c2f08464876b003c1cec6971b7d0d0e1ce8342873f12ac6e2439d801e36fc1ce8d0701ca038c6dd8dff1b650e76110877486871254a4f8db7022a36c4a45834303aa36cc25984af00f2372c6e18d070b6e466413b818d831a36f21a1c4950186003c6df949f1b6e019408a8db100fe522c36c908d20ba1dbc2598dcb068612a46e185b7073a00441e690f91b823f1c6dd843d063a4544683439d892a104a1a1c1151b6201fca458495293e36dc03284b31b9642343b78dc5095e370c2db83d10825003e22f84b308be046408b8c830b7e173c839845f094e04546d881dd072e527c6db8119022e0414016802b200e0d0c6e294a329423fbc6dc8543001d0d0e016845f094e04546d8948b03ba527c6db8065022e046480385cf0eb641cc1cb81050056320c80594a11b721a441bf8f8b073e19640c7839d06860cfc2c085450faa1bec1da81b4a017019464185e10d2219642fa900aa94701942f085f72017402c6dc500799061c446e19007093a3712388c51d0d59173e22f84a7022a36c40ee949f1b6e019403f8119022e522c64180b90e22126424b8dc31b8a14742e793fc8e23045c08c845f022a36c40ee807f2916527c6db8065094e02e4012801f03a6125406b8711072e00ac6418dc7221603ec6dd8d0704ea52446e1849d1b8a401c2da8eed1b7217dca5050078c5617ce2f986910cb13ffea488dc2894f007c01281d301b2088406b84a71b8d117e00f802503a6117c497c0d90442035c2528dc688bf372c08a8db103ba527c6db806500fe522c22f8725211a1dbc7ff85050a3a24bc6e14fff83a6054a392c117022a128424f8dc31b8a401c9fe445f83a6117c33c815288bf372c08a8db103ba0e5ca4f8db700ca01fc08c811729160414016802b190619642ca94a11b72084c1bf87250522178c6e2845f017241cc0c785431fdd117e016801f004a074c24a849b08be13046e3472580fe522c0828725211e41cc369818f0942127c2a18dc31ffe3712a50c38f0549502e64181d302a619e4a05548ba9160b54a4fc02b20e9527664185bea91736dc1728dbf05ce482aa28d41b1906387225dc49b096a371474684bb0bc60f3ca45541b805e45aa8e5c49b05d2423282fc0650426088413b833920be41646d8870f2646077c6d7811523954f5e6df81df031a36ba90ec1771b65450613a93c8a16f16d48a0509b8a2a0fda25dc221096a3714746849709751f76178909a88eb05dc6d987dd1b6e11d47e38dba8fbb0f3425085b508261dbc03385230fba36ec072827b05ba36d490290551b7e50040c693231b711f760bb90b71b6511d603c8d070202074c6db847504ee36f41df820888eb184c6db85b500f2341c0bd8dbd1fbe487417582a728a236e43ee941b0bc6370423a8dc4a3db14140a95151877a0ee46d981751b790b8e24c84ab0f06371487087710f5e50046dc82e31eab178c30f428f85c60a3a3c1c5b50f064a0c6db47838f06341c2da84990442019c0e985b71b9612cc178862b0d2e17846df888d21ea035c6dc808704263d546d8488d80d636bc0b18dbd111a3dca3c1c1d300f236cc9eb87831b8a12ac87793d51b6e0bc42db8dcaa28316dc1358db6a20f4174764422181ce03ac11041d383a6370c88384351a0d441ea4f94a103a7074c0f88dae8ba700ec6e041d383ce36cc0ae8d0722a2174c6e3849903a636dc28581611b6601e40f081e51a0e36c46df80e70fe9174e2e984411a0d174e21f949e8a23089415244bd81d20394110cdb300f2341a0e9c1d323da341a0e9c22101a2320c0e9949f1b9609a425e85d30a210886110949d1b5d44062e68264844308846e581d31a0d088688080bf00363f941108d0702ba36ba110c217043e36e411091071b6607840f28db1072a36fc1bf914113a336e46da8dbb05960aa44e851ed817e03448f65107817e034483a801b042e3f9468381d3220e372aa4ec0791b6650960b09150a203034488051079b6a09ec8a08dba83df41d46db41d3a93e074c0f38db283a70344641815d1b5e074c6db8269284a)) (q (ReplayFast.packedGroup 6 0x3c6d7948b0b6e00249148dbf0bc60bd46dc418981aa01cc0078daf020a02c411084bd1b8e36ec34882f105d605246e58db90dbe1ddc1ca4073883236dc1da8dc303a614140398221097a1bd46e38dbb01aa1a4417882eb0aea372c6dc85b71d9222d41ca4073876a370c0078daf0a0a10646db80111b62007c012807303ae077c6d98dbf00f21a5c6838dcb031244246e389311b76486c1de8f988313030406a8fe9074e065c1034073883236dc1da8dc300e636fc0c482ef05ea0bf46dd8db91b96020410985b71f8e47720c4c1890606113c6e54189801e36bc20c8db704ba0cf46de80731b7e0ed46e1850b1b9200446d880632916074c369908f04be0c7c12681891b760ee48f783af1b720df485c82a70631062613a8188863f10646db80111b62003c6d78063291600ac79c87131b72083c1c4831f23de36d490a82a707621ccc6dd425f8b6e482a12ec0731b7e129c9054073876a370c0078daf0a16372420c8db700c6522c1a0825d094e372c181908d0da61afc387825f081e01cc2e7818880e710646db800f1b5e018c082824f0d5601cc0c4425f801e36bca458063211a1c3c3b784191b6e0ed412f8dc2894f10646db83b51b86003c6d78063291616dc227908d0ede1c3c12f444f876a370c20c8db70b6e184c0088db1005a020404189291b723714255855708ca17e4947425d883236dc0088db1076a370c01680d504ba02040418db91b8a0bdc2ab84651b9617e42db928f125109762278dbb018210646db800f1b5e018ca458019211a1c3c12e8dcb05ee36e42e5905884bb0ed46e1948b0b6e3f1c12e444f883236dc1da8dc3001e36bc031948b05e20bac6e58db90b6e020482d8ec88833003c6d780632916074ca4f80d505e60be417682fb1b7236fc6dd8dcb0102077c25e86db0efa0e5420c85050ae910662e1800f1b5e527c1768dbb097a0be46df81df1f450e560088db1076a370c2a185570ff637121a1c4ab28bd0c0e0088db1005a00ac04080831b72371425685f7054a066c2324119a3564fe420c4011802204620c4c4431a0d00460088dcb001e36bc00f802503a60bc41ca8011227d04660078daf060636dc08c8341031104666dd8119031336fc008920a8233046425e80111b960c0c6db800f1b5e076c03f83b51b86018ca45802b03a60d0c36987f50de206243bb85051b720df425982a50bc217dc6e283d1232a113a1a1c3b51b86003c6d7801f004a074c24a849901ae371c07d818fa3260d0a08cc4bd0022372c1818db7001e36bc0ed83b51b86522c082802d01aa0bf417b8dbf1b720d041bf81190de2063c24e85431b8a18942324011860636dc0078daf03b601fc1da8dc3291616dc25080110c3e36ec25e84a70e22341c1a086e11b7d187e00880d5076a370c1818db70b6e003c6d781db020a074c17582ef1b7236fc371837f068214143f7870d0dde46540c740118dea0ed46e184a1060636dc2db800f1b5e076c03f806329161b6436d905d0ee61c4430f8dbb1f8e43e400881470831187e0078daf060636dc388833d1b7a0d046df83b51b8612840ed948b00fe018c36d87730db21ebc36986ef0b6e041401681d307720ebc1be861f031e17842a192711a0e0c748b680c31b8e11948708dc48e230ed46e184a1001e36bc0ed948b00fe018c36d87730db241741818db70b6e097e12f801108251bd600f802503a624ba181c3030b8700ac1334303805641dc2da8dbf0b92170c1814189801e36bc03f81db020a522c03186d90eba1b4c3778927073606246d983b1034a0812378c00f1b5e01fc0ed81052916018c36c875d0da61bbc8a9837f2246069449383b1040a36ca181c3b51b86372c250800f1b5e076c03f806329160414016802b060636ec25e907528021b4c36c80d51b721bbc3d7837f031e150c90184651eaa3712370c2ef05ea36ec6dc84bd04ea3ce2368c49b0b8e372a348c00f1b5e007c01281d3229604046df90ef068236da2e7c5cf00ed174e13a91410b9f001412b45bf8a2648121dac00f1b5e0ed4683843124090ed603c84330dc10e5606b93d529310d0e7b98d0686070bb4a4f41198dea1d7439386f10e1e084c1a0828d04ae0c0c891400f805a0d0c6e585bf001e1c446e1400f83a6003c0a94115841236ca007c00f0686372c17d8db705ee36e4109801901820bc46dd85cb022a36c417e8dbf06fe045c1ca83b5023204140158c8313a2173c0c786f50e4e0a3415382430a3e44e22e7c019001e03041a18dcb05f636dc1788dbb29163f946838065097a0ed408a8db100fe150c2e786bd0da6127424c8dc51b8e45047ec85d28b9f150c00783431b960bc417e8117022a0bdc1ca8db11b7e36e41bf8019018236ec17d8db70b962744109948b1fca341c06a802d0056423c3b2828d05220a9c2f0824308ca16842d88dc51b820f44224803b07e1172e13a8ff88b7f0d0c6e58119022e52721a1c3b5001e04546d8807f0232045ca458c83068636ec17782eb05da36fc6dc8db70b7e1c342e785b51d9220b419c8d071b7a1a442e58dc28d2336dc03281d309421b4c11080e31b8e36cc1df90928b9f16fc386800f068636ec1768db700ca04546d882eb1b72084c1da807f29161c9436985cf1b8643e441680751a0d173e00783431b760bb46db8065076a04546d8807f291616fc39286d30442) (ReplayFast.packedGroup 6 0x22c06b82ef05c736fc1a09492851f36ec08a819d1b720b7c0678dc7044201e46838061051a020436d875f1ea90a360ce8db905be01e4683811904ee36f46dd80b5218e4f5a131cdbb095e01b20cec0791a0e0464138819d1b6904666dd806d00de074c08c84af21e9046608c8dbd019e371c6dd806d00de04540e98db905be3bb43878263051a12bc06b428d9b72022c42b828d1b89098e6dc8081044201e4683806105e20bbc6e58dbf09364f5c8e54119819e371c6dd806d00de045403c8d0703a604646da819d1b723bb4386908f04c60a3c6e2808b01ae0bc41778dcb1b7e126c82f428f823236d40ce8db91b760454776870d211e098c0678dc700da01bc03c8d0703a6111c24b905f1b7e0bbc06b8857051b17042e386031b96178c42c42638426033c6e38dbb00da01e468380d5092a12a4258905f1b8a372c6df828f22a243320cec19d1b7504660678dc71b7601b4037811500f2341c0e981190d7641bca4d91171b72372c25890f4823301e43918d06819f36ec217806d803e033c6e1811503a6371c1318dc500da36e404490f521de36dc08c806b1b5e01e4683828d0d620b946df83b9077a0c22146c1d703be0c0a036cdc3022a01e46838dc704c63714870877120ba1264171806d1b6e0b7c776828d0d6209dc0c68dae80db033c0e9806d05da225a171c2631b8a370c6e382e3215636da171c11500f2341c870877120ba1db4847849904260b7c77686b104ee44146de8dcb27ae0a3c17790cc84c7370c6e3849900f2341c11080cf022a018400481d3011643bc6db8263023236e416f919904ee0c748828dbd05de372c6df93d726461dbc38784170fde141411bc341046d098e06781d3011643bc6db8dc300f2341c1318dcb05e2223406b428d893201e4683822100c20b7c8cc82771b7a0ee46df93d706824c8c3878ec884c701e4683800903a60b9c13182771b7a0efc0c4419d85d65032067cdc301aa067418e8115019e36dc00f8dc7227e125403c8d0705ce098c13b8dbd07724f5c358839e84c701e4683822111d1033e875868d019e48c2130d40120a60b42067c5c91b9601e468380cf05c6371a067c0d5019e03240e9910a833b370c06a831f0636125406a80791a0e018400481d3054e0dbc18e82bd058a36e46da8081042209c413e8db71b7a3f7c1dc8db303a236fc07181d905c21b6494182630e4e0984146819c86df320c347431f822a370c03c8d071906007c6e3831f22ae12b46e290e10ee61b0c848803922aa36d218fc4951b86045403c8d07003e371c110883d0d52372c87c82e31b6d0c0e1818dbe822b0c7c6db836f220a372c2db81151b850466175831c822b0dbc8828dcb085e10c42148dc1095e074c03790f51b7201e46838dc90b6a045408c93fc822b371c0e984bb0af204521b7c31f1b6e0dbc8ab831b1b960bbc17585b71b8636e46df80791a0e10bc2188dc71b92126c82f81771b7a0efc6d9436f863e36dc2da80791a0e01840e98313003e371c110836f1b8601bc2148dc100760e546dc82df042612bc06b80870052022c6d884251b8a147424b83cf24ca36ba1cac42900de01e400481d3057243d402e841b083e506c7f9436f803e1e0c6e3433d84e2083c01c909104721c24360431f8b6a4a0a12dc25b063300e48014303877a36ca17ec2a9061901e603c8db3052250946d742918012074c0a6419d833a36c212fc499224909766e18db704ba36d42598dcb12620dbc683425d8c3244fa103d4512201065e0e984af040e0bb40cb8dd4840f10c42578dbb040e0464212424d84420be417982fb1b7e36e46e581df0102472a103c221005e0f2c1eb83df1b82371424b826b259e36e46e5863127d9065e00481d301fa0626a4a8db2823b00240e9814d2409046e13a82d9097a01842da88010da21eca08cc51d240902c616e84bd24f236dc7e388e880e7163c2d9401f803e10fc6e4401f8882341c90e843f1b9201e468380090a4642d4902401187a2127c3b584130b6e36dc2da82a10a0a019c3b0871f010600240e980111b721fec2f18543003e36ec1768265041a0a441be837f034636c200fc00903a612f43d981df046d00461e8849f0ed642dc209400f82021f72004cc83005a0ed46e180111b62046c08e8009092a128424e8dcb1b8a155c2f984648013002408c8db280130ed46e180091b96007c03c8d07001e36bca45806300e602c437a8303225a05260ef839c803f00246e584191b6e007c01281191b6601e49d88d0704ea36ea08cc00f1b5e0574a128d068013003c6d78019023236ec0048db302ba40146834009816204646dd8073001e36bc20c8db70dea522c1da8dc30b6e002447f8dbe82330ed46e184191b6e16dc05886f500e6003c6d7948b003e00947e3811903ae36cc03c91091a0e24c46e340b180e610646db83b51b86003c6d7948b031202c40cb8dcb0b6e00246df82ef05ea36ec6dc8fc70fae3bb46e387150ee6489474c8dc51fb23702058c0d500e610646db83b51b86003c6d781050162088425e8dc71b761a4417882eb0292372c6dc86e50b6e441a0cbc073083236dc0078daf2916041417e82f71b7e36e40ef834121f9062603984191b6e00446d8800f1b5e522c08285571b8a020c0c481971b960bf46df81df21cd065e0c480111b62155c6e2854300e610646db83b51b86))) (q (q (ReplayFast.packedGroup 6 0x21942a845f18ada15bc06b45e58c42463c30186090be116662ca85990549174e2b184fa86870d0c5388dd08b9f51bc1f045cb8a4204346ed45c384a6051c1a5428d828e0a322e0c26905f20e322dfc29b045116461d286210dd115461928334897b08c425dd2d3066d12c678f8eb102ba35e2254c4490f521792253c58325b1128e3038fd2893f136c9ee4475874a0e72039c60500e5117e13f8d7e840f462c2fe8397040d113e19387e4885b1d141994427881a148220dc04107de1da4049441984661edc8218c6d0b49103e0958a9a87bf149495843d787da0eba1e5c36512290ed697b859f203e006c09943af864a3aaa1cfc5c927e10e761e183c107334ec434c419d895606721cacda508d6368a1b7c8c51dad0d0e0468a711d4a0abc75e43399f6e049c0928afa815703c4055430d9fba0c34222431fa7e615cc0a6431186fe1c82186c4a308b90c26069922a8197424424c80ca8607073402881ca85fb0a64a368023255d0b9e304912a85c7043c0cf42df80a24ada0f0c10f03c2067a148c0f1051f0144053428d824a0d5c0bf938b1095098e11892e484bb180416884ad1f2d095e303885a849b00bc14e82a305ee25f2121c243049a354c1388f1c849b09ec1368d5084873c3c6a782751e1908de304829905a108861d288a8840f0a241c041ef8462388a0e9c60f05a506761ec8464832f049c095897a831f063c093812b1301063e4d6812515f905be931816f0a6a14dc5f8418d811612ac90c418993960494592417980c6019c714416fa4c6309c931853317f1059e0f6929480234d1c00881671c4e05c469d416782ca056c695411d82f2358208dc4d3285902f61fc8e46816b18342d940798c120a64300406f88b24572036c6070c1e0082035c0f50149007e3078876802305bc0b3817b24e5003609b8e42801303cc15d9216800b0a446d780791a0e3dcc004800501fa48246dd40098012007c0068dc3052201e468385bf261d00361488daf000a01e424c818e80130a446d780791a0e05746d9800902c636f41dd90b1240900261488daf000a01e4683800d000a036403c8d0700c20a446d78dbf03be01ac846870f0f661aec0048db70682174a004c2911b5e36fc0ef80791a0e018400280d900d61ecc35d80c10012074ca4a8db30fa600446da406b9b7e0a446d78005018202f400480810106002c6dc8dc500d636d410c85911b8201bc03686bb20de02d43e98db6816b0d0412b406f800a030403c8d0704ea07ba036c00500f2341c00481d30292464c0c4406b852236bc6df80791a0e09eca088db7068220d2008cd6500090036a4b8dba800b00146e184af016a046c6e380051b8601bc0068db700da01e468381d300d636bc0ef81db03ae36fc6d88db323ee021c7f68db91b9618c400890ff062102d608d8dc7016a00146e1806f00da00346db82d900f2341c13a84bd0012074c08e8db9031a370401d81490daa1aec041800b20de371412b84a923ee0b8a0c6c0050852370a08ec0b500da00346db82d900f2341c25e80610102423403c8d0700da00346db82750236371c35f81491b8200146e184270239052601d90908237001422f40b580f2341c0359205000a370c21385131b8210b403c8d07007602d40028dc300da00346db8275092e42446e286bb02364ff2035c0051b8600240e9851d029d004600481d30286524a002c01f081a01b40068db705b201e46838275097a074c498825d0932372c0088db901120bdc06b806b1b5e05244018061211a1b54896870f000a051c12b4011801a36dc03c8d0700da24c46e58011073902c62a8819e802300346db82130102126403c8d0700da0b6413a84bd00c200240e98011211a44b43878505046e095a008c49900f2341c036800d1b6e0b6413a800903a6077c6d7801104ae1c5483786bb2282001c0a7850522e900460ef8daf00da00346db82d906720632006c0791a0e01b425e800d05aa0bec6e582f31b720be46df81191b6a085c0088dc7032e370c08a80b0832f01e468385cd032d02c66e080791a0e01b425e800d05aa0bec6e582f31b720be46df81191b6a00446e383cd24f201e468380610012074c2da87e7029a1dbc1268dae8023003417c8dbf05e636e417d8dcb05aa01b425e80791a0e04646da801104fe36f4217843f086e370c6e48dc108ea02c2008c2f31b72020417c8dbf05f6372c16a84bd00f2341c21784371b86370425083cd007601dc36a86bb03ba07643b580111b6236cc2088dc50a0a0d0a08cc08100c200e413d82a9042201dc35d86c10e3e1ce48f990b9019e0c2c1cc86170f65045602d85b104890036006801f803e371a006c06d00f2341c08a8dc3093204642da85c91b960b74318800d033a09ec6da861b0c39067625e80791a0e42440198007007600e43f38dc11b6a1dc42d882170e72090c153830c801b01e468386bb0ed6003208cc06d05fe01e468381d3245a36d401c827b21221b0439c90dd227e3752067c2d705f901b66dd806d019e36dc17681158b9a081a067c0cf1b8e36ec036806f03a6098c08a849b092e372c6e282f10116035a08ac26300f2341c08c82771b7a36ec036806f03a604546e582f1220a035c1c183b9266104566dd8115033a36e416f80cf1b8e088403c8d0700c20a34040908d0e1e3b24131806d00de00240e9828f1b8a) (ReplayFast.packedGroup 6 0x3b546d0815d1e6943a60298244a1cf089415145eb851617aa3d1c323101515363d1854c851b07e4296828c90870fac4214ae3830e2b8a86ecfab0d3143563da87c92721433633a8474a18f181c8bf50c583c6054a85ccf5d074a4cc485381cd216f064c82c50b1840207fc7f4886303320e42855c57101ad429e1d282c705823d740dc83909f7708040ff83bb11524eec06b4fb18aca476c27e84d91dad3ebe9e8893f927e3c6c0b28e949c270f248b483c29c230c949c643bd877a0e62707cee31db611a4770492d8cda0d5c4964d199c26345e68b846b08d2383a68bcfaf08de38421cac3951a3211a42378d169c27384c7dd846d1f61424e1969180a123360c8294ed79dae073a813d0270d31423e1bb83c89b7f0e9498a47298e5e067c1958728802b00546df4db1802a36c2431c01510c5423600a93b29b4700546d14d65802a35922cbc0150b2d11d600a84748e1300543844399802a0e622f8c0150be10e7600a839c831b00540c64bb7802a2eda83ec01520f9003e00a800e967f005459f4941802a2502845c0152445417e00a9422848f00541234a8b802a2a2a82dc0152695225e00a8896a0b300549e05053802a4eba820c0152761403600a93329ed300547b4500b802a483a260c0150981401e00a9316a00b005499a4943802a250a801c01524353ffe00a920c924b00544924ff9802a46a27f9c01523453fb600a91089fbf00547f64fd9802a442a06bc01501ad00c600a80309f8700547e14fd38c260e5c8c54f578f961f0a1b1d28d06c63d5a7e3c59b25553efe2e891b89c37160c3348e1a95cb47645724fb78c1e44aa2f9c5830be53e96432923e8faf132c09587d725b93bae09592c885eb0a9477582f50d313e8e051902d039e111c97f4fa18ace4f9a7ccc60728890ac6158923c9f2f183c05182d085630ac43df46db802a0e741d493b327821b6a7c5c11720a13dce01593809b5319d46d44f6f85324bb403c4f55802a0664925845b266902b6056881300a601ca79cd3c518893cce37485ef07213cc62e886589e3b0cac09945d1802a1742787c621278d3bce2af911c9dbf12dc7fd4ed7a73207421fac3f50ba53b2614881c3026604dc089874c9d7b0e240d04eab820243ba68ad26d029d0e561ca8d149d330f341f74e5f86460cca728c26d18e1253e72f8d2904e2394215bc08f056d24b60a3832325f9005600a894f0d3a24b2748c12703f2094c71e494f929e24b2724c5292019390e2ae91d69c534e5473b4e279a6e09b469a4e2582e205947124d938486364c0bb816127a209b469b4d1184e23aba1a1cd111c1605941a14dffa0de1aec8a04df78a8611726f4c5430315377e041807f1d21375630691789ba3051c75041d38146074a6b3c12b06a5162e1398d668b1316242c54dcb84f636021b6c20106d90e2e32c838b282511d61d2933108e9372634d869d14ad371e35089ca9b8b1a845cf4dc3864e0c945644dc18aca140a6dfc65f22de13d43844dbda1aa0d2a418d07125c11cc63988830834f069c0d581a91c91069e00281a71bf536ee2f18fa08e6351cc0d681a71bbd0ac639882b09b7301f40418de89b6f154c255930c9b6b1a7462644178942105a30ec49b05ba18c430e4db38d36341a3fbd23d0f761fdc7a14db19f8614026d2c3cd1b4936be2e486989b4b019c250908a9b4719646b2c4e309c200c2462cfbf0c623e922cbc6530b2d0dbe462836f1bb211bc76f4d618a4e14c4522403d807a06ac8fe4d538b0e18549c1413b9de604ec2d94d3b80f212b48dc4d079f8a316c61b85251825320e0b28f2698db01dc3af803700092fe614c90e497e31dd48cb918290c702244314b658bbe10c47f04b23a18a19fa58ac3a5071901a6034804b28792b4e4ec86a113c129c624d922093a351e4002497d839207442b093209263280c506853113fd24be119880a924f127487b82a091ff429c14347bd87da1ef496c48e98146183c95344a9899a061c25448b589b204ca446d42d0ca6473243bd24f2079216e0f681a090b3428c3a186fd03f2411a42bc6a3172d1a7e34f8b7a90a718848c747fb81c21fea41ec3fb00e520d6256845c8feb125c3fa482d84620eba188c0e50621200e108820f1edd20060ee81db1da91fee23587fa8ffb04940938ad28ff7125c385433b867640f2275c4eb024e049457f4597823e165a0f7c32503dd1fbe1928e228fbb316c2998c128faf493c19a47a98d3a1a6c6124789822e4c1a3c1d24d0ab51df63508bee8bcb16542f246e389461b8a18fc10d063d12fe07584be8e4b0344392400383ba000a24ec49d10a51dd624c91428ed3158c5b24765810a43c23afc035283d1d7629c91d28523070c14841e1836e07823adc07d28091cce1d593b48e4f015c8744725874e4db238fc15b26351c4e1ac934e8e230904122821927c51c36078919c82cf155c0b3470980ae410237ac133026e01648ef40b183da043c0df80b08de3155c7f746ef85ee17dc8da46eb888210f442a46e585f209a21efc58307be4a4496c46e3a8ee0082370c6570aaa40222c5c5830b164d6236fcb150d422c8a36dc20107911b6633594288da7159494346d18d0a3cc2358c72f0a411aa622181588d230c9c81c461f82424e7a30dc583270d18663a3878c8c2f1bac3d0460387da4ac492087928bf308cc8f445f38b4a)) (q (ReplayFast.packedGroup 6 0x49b688f8622a4cb419c88682cea4c702fc993524f811e2afa926c969146a023c4f14d8d8d362f926bdced31af609b46c6524b8cea177a888c55f2221435686a923ca3033fc48c046238c4a188c06b435f9352199c1af5241a8023aea1afc16f0d360d7a918d28307891e7e336879ea45b36442ef522b8cea188434c8421288548a63508b66a44b1a6c6034fd38db23f4c30d52238d3a2ac2910c22505e945d61d393ba8bcb165431085e5255117ae8ba86670d3a3dd49518ab118a62e5c61d85eb17c948763528a56a297094c5c74f578c12153c42949b18cea182431088530d3212ac1d4857486bf1a746e489a9254631341af8be48a9f153c34749a79362269426689a6971314dc5c4444f984a36d434d914b1eae1a747ba89a90f521fcc5cb8c3b0b0a113a2cbc6550b2d10863108595084212ac2f2928e9eaf0d8433f4c6591363d5c9c44c5598aa1a846324b4196822de290dc69b18a515262a48c4ea43312e47c94dc59b8a2e624d8c4cb099226c290bc69b0d3a2e5a8eac78d0e8e0d2a5a0c6a316811e7e3cf935e88cb475423252158f525204951520f8b5e45f251bc3ff00e514be29b852f153d149651b8a5914921494521520d9ed60f128aec9cb0d42270a3bec77d17cd38ce2978c2298131c949094bc398120fb45f348e98ace23a23c1d35d0f05227e44f8bee97732ee435186a518992ee65dc86a11785379630085fb0c4a484a4cecde51c660012444c4c911111b5e36b82490d3117be2f7899ca02b10047214489a356014411b42df851e0b7c0618eca87cf48045e7406ba54e014403580a50912030c1f34bc1887a13ea2ddc5830b75267680a869883f72f044ce81fb13853a6e9788e9b05c526765e0899ca2330fe49f24e9b81a20a7ca434d5787da4a4c96c4d3d9aae05dc0b08d3c9aaf355c0b28e9a984b1a6c61250d98ac64472270c1990ac2138422d855a9f5b47942d2424d8b36093422b4fa7a8d20b325e0c1f903ee2f023bdc6310ef52fb62d491e907da2fb2765c42508893a365f28531179d35d66b0844488af115c8ae491b981640f461f489f87da304a22ac455233d14463508c3c84ff0b2c16986090a2109de13b891b113e09fc6ba4e879d963eb41a08f82909b282c3508a028e631cc4426490f909209c44874bb78b2a40c45db80309d0b3a347438e849f2b09d47104f779a4609b469247318e6209c46f04e298d422de21cfd401073e4f4a1b0c69b06c105ee0bd8f8502ca3ac20bdc17b02c63aea6e5c62127a536ee1298de0905736ec4158d7304ea3d626ddcf771b963d1a6c3cd8704ea38a26c3ce6b02ae3aea2f1c69d13b109de13b827304ea361a13bc2771f2a36ec7d3427784ee178a7bac69b0d3a315a7b5c0c101a2080a79ed0d90405365655f86a11565361613f827d04ee3cf245ec8bd247935f660586a11801178e88c8d950bc6361248dcf6b12363dd26bacd751af9482e305917ea10b1a846104abda10a2af2904c6a1184d48160a38b6ea3fb03fc26251f785e218aa8f9cc670d423162767cecf1d9618c476050118852172a3dec1270b061ef2232cfd528fe100c2b1860b26c24a9c0298db128ca029406180f508ca40428c6c4d5231a0f642ad51ef87f2390a8eec46908de385a18ec089010a02ec063831d059d476631e84f09e6b40f490081211e69475e044808505a14566a2b80d68bd7161c26585ea95cb1834795435f86be2b926c3cd991b3e178c6c3452ba2b22bd42958af696ef16142d18b770d5d47562018e42a31b13548c644e989d225128e9c2312595472e168929b05a545165e584b918012b861298ae0a15715cc85551179f860a548b2419182a2054c08b8190a1230e94848403d81c200f2075c0eb228913d627a911690c30d5c4304ebd83d63af28dcc56123a936e603f8db88ed3135c3b4425d84ba17f28dac49727d90d9e1b3826282330b5c08c4a7185ba29c2399c0d10e6538660708e1884b709c412d51ab8c1251aa8a2c4992289416e998905aa353016420551a38cf2108c26985391bb54676313908ca333026492c444f899a113a7ffc3ad07563ffa8cbc4230cf2134c2e591d0a327443ca30518fa31646262b89052a30f0e9486e4f3587d63cd28bac69d16d90d861b08371141514d629a8b52a027404c32c49c18d3627028b6c12d2901456629885271601455634e8b16a29719943338b5c9dd30c8c5984e458a72474271ac125276d37867228de11c6a3ba22f5c4490bd5238695f88e08cc7198c8a551538cf2108c29c84d30b962ffa1b4c36906c2279226ec02d09ba376a5c4c52f1711454634e898c8bd70c9c2f5514b8cca199c5ad44f3825a13ca8a1c37708e944fe1458187231144e6307917e8e5307b43945131826e0012896c0d126214496079828ea2474f4c89d862308b9301e29a8537180d445e089938e9ac3030406a84c4946f358451b50f1a3e243c2885c69d12c1442606080a6a20f161c9c143f387e6402a113c2270bfd1e0e3c1810f0ab5441634e8830a203197c26a865891c323846004a37946e14ac51d50ff9d9605746cd50fd859a43a416750f9a84213f287bc1f301ad270634e89c0984b14dc2978c2495c72b8c85150f589662cfa314c6290c4e035a6dac69b1b6943c60868e38976f13745db48c5918a3ef2875d187226d3e8e2658bbb21453cd62b38fa29b43) (ReplayFast.packedGroup 6 0x2ac431c8c528bf7477c58545ef8d222b5a2f1c3a51b5117461b080cc86c704ac1b145bf9eea47ca2cdc59d0b7d14362ae918c898b0d548e9419584ea065222bc5951f31113e32f932e87eb166c22b43e789ae0fd21d7c4b321610db633a919c86bf1a3485c4359879e46d213fc0511d91065624c92768233039408c40cd875e0f9c0ca83a504fe0d7c18a921106b2188431380cc86bf065413f869307ce0ebc33d947106b2189c1bb86da84ff06541d283a907ce02d41d7827f0ba20db4908844f06b21314066857106bd03361d283a920a6021c042924701991316304850d28564162227c56522f20b1c26281cc86db02d41d783e7032a0e9413f85d128e2414c1b68571089d174610091bd012e1a3492384c583a2043c990436d8cf651c430491bd05a6414c25585fb0c8e0f74847427f832a0e941f383af0ac209fc18a92110ada414c04391a084ff0ebc2b08195074a0e9c1f3947106b219d42b69053237a0db404b86890f0209fa0cac3e7016a0ebc33d8c43062a0c4c0ca87a30ba2178c1ac86750c4e13141bb839d078600948d18fe8898b4d14262869b06be15cc8558897002e00a4042838322ce23b445c840b1a2e3a1a2f1c67b07ce310c18a87a32662178c33a83772339178e33d83e718860c4c0ca8fab0f4517462b08fab0c4e15bc2e88b3e832b0f9c33d80b5075e310c18a81950bc618841a7862303fe3f5a1f3c3e70bde1a5c33d8c43247643b48fb867506ee0e722f7c0b510fe0f9e05a83af0cf617bc41c880f074a18448bc906307ce36d241cc5ef0cf6203c1d383a506b248ac2f2c5950bca4aa4a1893e8901f310c8c590db21da15d22f7c0b5075e19ec2b585ef0c2245e46a083770d2b05bc2a08cf08bdf15ac05a83af0ac219ec3d183a7074a360c1bb86950be208041e480f3039a1e040b385df10a623ec34485ee86bf19ec1af47a38cf602d42f1d24b0d3117464078a2687cf1744118869d20421e8c9848e230e822f8c60287bb07cd174633f85e30d3a4e3452a43af9b9220e433d85d11326418c118869b0d3a26a471f91d328822e5c8108c5717ca1cec1d78b23101618243a783eb07da148c62992a323be18842ca82071361264e41c85d1074a23e44d4906328823dd243fc67b0c42177a41cc5d120c6372433d823110720e5c1d2869b0d3a27044d48be5172e2ac443f83af212a148c1f583ed030e4a8c8ef8c3a907308c434d869d135251041918f75101636a462947a395065104557467f86460c944fe463984661e8a2e8c0b51b6906563048ef7046e46f4042809d0a8e3da469d86550ba206548e445eb853246ac731848900320074721858d0caa4ab48e4458d80f234ec22e45378a6e38ca2a3c2991ede0e4494484ad216d14c61188a7687cf1a741f688310b510dc61f685a886d308c43d14359816a19ec2ef432784662772152c0510549066e2ae819b2319097626493c282771a6c34e89c12546142458b411fa2de04ea05ac361135237241ac80b5023e1594a3e8c24823f02d41ac90631baa21fc8db40b58d3609742f580b520c60c8c33d8e8d0bb24a8c333853118ae30ec62984490996161c8b940b58d360d6412e8fc906d2183432e90630bd6199c33f87f10e8e1fcc3c78323064e1a3c1f383eb016a194c32a864d0b26163417a93ad069e0b340e081c706e20c4c08f926921b90f9e33d869d2546480461d4327864e0fac05a86550c9a16348d943278cce19fc3f987cb0f4a1e3c19383a5107230445fe84490a8e3f0431e92c317ed0c9e1f38bda84bb489433d83691b3a17ac1ac83690c1a163c039825d0046447c83191bd0d36199c33f87f30f1e1d4414483eb0c720c9c89b8181072e4efc090899303fe188c7bc85fa9327072415d83c48c732e449008b848bd70da4572835886e318342c98941013a4eb21b4c69b0c720da41b8867b0bb217aa31cd063236e21fc29ac69b0ad63f121b8c35900420da61ac807307d6418c1b8922506d10dc63028f2a86d3199c33f887f0fe61e3c1b486a1153a48045544369954e2a621acc35906d20dc41ac4509825a18e4935867e86b30d6434d850916a62b3c4c9812d1c7e14d433f87f320861e3c7de450986b219ec28492a28e7b161c5de45098d3614241ac8fc91382455433d863b025a1a743a0874314ae2f9462b872d0dfa1e5490a873d1562023c11691bf056a06041459329172d1cf632e860d0d1e15ac2b4450986c226a403983eb06b219ec34e869b2546270458b904508c63f14265856b1875118e0968bbb0c750d661b089a91b920ffc1ac852323be1764039865d0cf61a7434d8f75162e314c5f28c3b04a6161c22485091562183405a84630ca619349ee83771f01142612983230cce08b4a25873d177a184c389834b0a120e5c8c587a886b31a7434d89a913822c5c0928358a4d30e5ca0e51b78d3a1a6c558487f8cce21fc96d4fbd90960cc49348b5286b30c8c1ac8fbd066141164d483591e861fcc4e0904306b219ec31d92a29f7b41147a14f5f853209721c2c4df0709398e8d58055046d367615380730b4210e421b843d06ea0dac1cf8f5f1f0a3ef419e8d9c870b19dc8094327a36e0e141938ace854b3e9c14780c1054934b67318d2d04e23952249c4c109254a3e2ca8621255149ce8338441091548e61828f58a2b7182c8ad452f8a5e48e2938cdb711f5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12360b8848d02ca388238fcd311ba6217c38f925c90bf374ca078d2087c30f848b548398a5214b451d46658cca142c7538d111a71203e69e8da08fef364c41547f19ce236240ab8ebe8fdb03548714769a8024a0c16547139db21172357ca03028e2912333cfc309fd19966bd8f528cc71b949f886e88c97490c739463b8202412231bcfd50169189e2218bc08bff1fb41e4445588aa29a20d3c1a71de2069c6f58e368bdf183403991ca89d313a41e144078c1a006c11e8407014201cc9d645938c1a164c11d85b28813194c2048fc28bcb157c7db45d58d42307a2cbc65b28ed09f613e8a588b171a844e345518d42258229bc1e3080914c62d085de8a5f408c0da4501825a290a274d0f3078111561b28b2484fb0d9458c42798d4209be137853113c109be117823313f1058e948928c82bf057c6a781631d2905d6137827882bf057c0ba8d3484f336142c58d6284df09e4137827d1aed106630484190aa208ac16982cd011a0a240da91bb226d106639d87430e9e1bf489b81b50512023487244059a2a407c0a743f5a5ee1da21f9c13120290f9e3518ade87af0f9c80584050262140a1b6cb191f9a2bfa112c2251f4d0d6606184c31d950c5e0448085059d0ae6325947684970fcc54542298e9a22d405e412fa0861d442f240ed803e3f22036c4310ba9007e1b083670572159c00f865f1fc60d9c00f865f05721b8c44a867b07ae01b40768677077a310a076c06d07ae0d9c00f82b909d203b433a801f05720d9c32f86e3112a0f5c03684e901da193c8e0864d0ca2431c1fa820103fe19ec1fc9235025e06dc0e185ff0456092c621935721de47dc114936908aa00c2125c4a50c4e122c0e1923481db197c86386e307ea3d0c3f987cb0d32184c2598fe923de135409081b70c6e3e6c8cf406d86ce0f5c100801f0cbe0ae43718895074e42ac1b383d70402007c32f82b90dc6225482990c704920c5c1dd83a7072e07fc8bc815307ea01b41b684a5031a12bc27480ed02130fe424540ed8cea3d0c3f887470fe6139c1b3856708ce027c0e181b9090e165c28085031b621754263820d0496110ca1380ed02121b7c20c8713150d03b673c8e731cde39f473d8e8101da18c41ac406d86ce0f5c0ff82b9074e007c32f86e3112a13041fc8201031a122c34b836707ae007c15c8567038645e42438503013e197c37188951b62083428084c708fa431c100905303fe129433183f51e86054c18b83bb072e139c23384af00da3dd40848443284d04267a187f30f961edc2c287f7128a46bc3f280470212403c1e783cd1f6901b67398e7d1d0218c403643d787ae007c15c914705720d9c00f90c70cbe1b8c1fa83a70cf616841bb83c90636026492c812f220a17fa1fac67b171214dc2978e11267101b63f887470fe6410c5478419159e17bc583401f86ce0ae42b385a100da183c7f19245238e192c30f83f5003e0a4e2b3860f248a471c7f1864b0c3e405c05191eb039a043c31d8293078918ee990869704ad187e1d2891f111643d434c43f58ace183c8e392450c3e0ef41fa461f90be0bd40e943f58ace183c05191eb039a043c1fa406d86ce0ae42b3867b0b4209041bb806d0d1e4414659406d8cf60d9c30f83770b420ae42b38a270402181c03692250c7619dc2b8908c8c7719ec1bb82410ace289c10081ff0a82177c33a917506da0ef436b84c1118a3e7c91146378dbe10649df8a8c8c4f03540c640ed81da03946cd461f8cf6423c1eb83a507520d9c15c91690132406c0809259021e068c9c784538aae122a149d1c70d3207b41788fd90346155c247401f8ace289c0ff8293062641642608453003d0a4e30780a30ace217c0e98297052609141fe84928a8f151c5fc43f5a72604e400d91ca87af19ec7eb42b986ce19ec2d080cd07ea08ac93d82b907ae197c2b2917921a218242ff85231f6204c4122821d0436113c61245ff8aca3d0c3fb87f30dbe1edc45285a902420fac7218ed687af19ec1b380cd0b420fd415c822b20c61a6c34e86dd25460f5c5cb42b9874a310c998831506260ae458a83910ca207b485581991b7d17c601792968bcb428c30f90a085370a6c80642f584320bd21fac24101990d9e1b083671f91026e3038299046e028404d83f5010a401c82d94871ffe188c22985fe89d313a499d429b8536416a1b3c5e506ce197c2b18fe30be2418c34d869d13522c3c558450992ea0a2c4b544e98cca199c31b8a8086cf17c433d906325460d9c274862686cf161433d836722a113a619186670b0a18ec28487410e761eec27486ae8c4f51048854367825a14241b389308be31794313860f22fe189c8318f750be219ec34d869d13824a8c5cb8509025a3f142b58c3b0ff3132c57145f1874a23e222cc60f0abe116477988c9248a191c04d8601052617c2313c6271eea197c86c85e48c6f08cc31b4627a0c6179433d8f750d361a744e092a30c0e14243138fc5288e500494745e58b4217923d1c02d033d1b7634e8d8c8bcb3f241b085d1045619ec831869d0d3609044d48dc906464b2ca20880b0e761d147ba8c530e9e1fe43108f0f0c1216542f28f43172e197c1038d068db70c9477445e5a2ea18847ab8f0f0bca26c22cdc3290b350a9615291ca8d270fb42784095812a1b747a045d18ba23f2233ec32320c1189e33e869b1352) (ReplayFast.packedGroup 6 0x10c47bf83cd0932104c3ba83f10cd216247d685ba81f3013c78f817102ae3e147588d3d03c647b43ba40ef9c06110c21a8f8523863dfa075c49b019741047c3404f800e013c6bc80cb1d62055484b8e608197013c6bc80cb1cc205b42218f848197013c6bc80070fb102e621f8f82809f01c40fa81771a0e3e12022d0bb2305001e02780eb01963c7c00380bf01de380c02281a9035a3c04730816b00963c72022c0451efa03ec7c180ef1c0611bc07c8f7112561b3c3c58f4b1f0e1a5c07c8f7101d6001c05c80cb1e3e195432880bf19863dec1e383b3133634547588147130903ae0228f7d000e02e40658f1f03ae03ec7c180d9034a03ac780804f01f203bc7b88e03248e0104237892b20921b2c36787030f163d2c7c386971ef60f1c1d982db11a207f4268857909323e142198f7e81d7013c0d280451efa001c05c80cb1e3e075c32a865101f63e0c06c80bf198603e40778f711c060104237892b03ba1b2c36686cf0e061ce43c58f4b1f0e1a5c7bd83b305b607f418784b71a2a34c43854045808a35e408880ea83af07640eb8f7b0f123ac2088c0cb1e3e02e400386550ca202fc66181611a2a3ac2065c0b9000e195432880bf198603dc6bc80cb1efa345421c817a8197032c78080bf0182030c7fc8e0301f63e0c237807d01ee35e403080bb20063dc405c80070caa194432b8cc31a2a3ac40ab81db1cc229c493181111f0e1a5c7bd82db04160a9c15782ab1e7e3db410d870920020a7427088c4841703ec7c1846f00fa01845388f87000e194405f86551986345475880351c321fec7bf92491f01032e05f80c101863fe470180fb1f0611bc05d90031ee203dc6bc80b903ba1f84362876124c6059c2a180ca83bb001c32a86510cae030466182a705560e2a065c44b1f0102e605c80f71e3e032c7bf85130a3a344c7c240cb83ba3df40778e03008203ec7c1846f0a0a1dd43b687770d8e082a05cc1dd1efa03ec7c18d7907b23dfc06585151f0a470c05c8e02819714140ee8f7d01f63e0c6bc83d91efe1dd43b686c700760f3406580c3017e030405d84b11ff2400c701817508de360a1ecc5130a3a05ea1c5c38b1ed907760ee8f850a2a3ac421d80071af2055c730811109ed077629181dd1af205dc0bd81711e3e0c068908e6083bb148c00386510cae0774215852083bb001c3288657022e14746ed418b83ba077c780886d1d6103ae21d8f84817303bc0788d791e3e35946294007800e013e6bc80458e463e140bd81711cc202fc8324007800e10d47bf400781de380c03e80f71e3e03e47b887231f0a03ec7c180d90176330c0228f7d009e001c233846b1f020f646db93f71ef22be42a18f010352075405c818b020a042c7988eb10a3e054205cc49900ce15e437b90730dda1e2c05c8701097e0c040fe400781f63e0c24c80f71e3e03bc70187231f0a02fc07587870f0a1dbc3bb86c7119639841058007082214142858c04841703bc70180f71e3e232c73080d9017e024c24e81a50352150c1718f00808b03dc78f80ef1c0603ec7c180d908de010407587870f0a1dbc3b386c727b23a6402280931d62139c73081a504151c8e2218d771c0603ec7c184311efe030c06080bb1af2344478f90031a761c8c69c822b0176030c0608f1f20063dc407d8f83006a0f346c186c90d9e1dbc3b3878b0eea097c1f88f4b0cd216ec8f291e89b0702ec06180c120063dc401a80d90fc2024c15382ab034a3db41028d7ba876484a391cf711e7e1c8c85d8d8e9a7735dc70180fb1a763e0a688c1f51a0d127606c80bf1196024c24e8d109aef03bc0788d069acb14540ae8eb09a0f3c7c6838d789a7b10c47bf4d3b88de34e621c8f7c8e4735e40ba87231e7d34c60318eb09a2705847584d119cc23e040d281a91e02043c88a4c05a27a3ac207dc0fb01fe02fc6024d07896205a428a93f31cc1314e0bb8f84980b3c7c6bc84b102d241947304bf98cb61b8a5fbc86521390ac6182822f06ba094c93e923e85270c94119923d05160ac471187b505fe0d443a794390781095e30782931fc6491410081ff0c8e188c12b4be59aca4a7401844e986ee13a25f1c95d024a27b25edd19f22ca35925e0d26d0c552ef62b3865d1fc514be092886103f214ba5ddc3771965169e2d3879523b110b63df832306aa10b25c8c9cd258e27525c4cf931f5209d46d64b0f932a04b45aa4aff8cca20aa57cc55727d12b9625290f689ef13dc9c74ae38d0a3b7256fc01b22c12aee07180e71d3d2ac610080d6955319742ef4a79a8322aa4a0b8c4114f12aa652f941715750a5614a8020954f40fc851406f8c1a163c011829900e63d7c0378e6295330c8c1298dbd25b521660928858951f008c47c4a8d860a094ca2692da8bcf0a2c2f390a28f730c14546472b84624d44395873f0f724c2431fc63f25152a36116911a950f172437449dd9a1a344c1368d0e938f08f411d8030932703c495d496b88de251e36487670ede0f3412f83f10b6a14c2498c1d1039a043c9ff417582ea251a48fc6a5144923ee54d92df15f12316010933e8a8f0e942a388f89173472432a8078916b4e24a24884a912f108c33c85ca8a37146c28b8ff0911703ec077848a90ff3dcc7f8485f82a2054c00c8dcc8ccb199442f887f04da35ec2858d3690ff35b42858d3490bf3b4c13d82751e15)) (q (ReplayFast.packedGroup 6 0x313c2ec8c5485f74d0c1ab8bc910c211344e182fb173110ee29c853f086610ec5b7444da6860c9484e90a3261208c40928d95189e37544e1443b8a7214fc2198c27099a4d0c291844b0e7610ec43089c28877148c29f85390866309c26693430646112c39d866d0aca45e421d8d950c1e518c304877d189e31642c2844922e5112e3368147121510ee19183570a7e4baa219d3430cbe1a8461b843317de2de4215935f06ae0a34224879b139616fc821856522f24b2c8a68605126e3182219c6a1186e4d0c32f85631fc636545bc935f06ae0a343cd89cb208636449bd8c6088574d8c9af4411824a270a202d1cd01690fc6446860b1b22100c2d585031d8e021a1f0c61b23ca20ca1ecd0c527de0f121e3c9b512f2265c3f789b887670d4442543a3961e2b421c5c3a307890dfe76689e5139e08cc502436d907e3d12187cc6b02e631fa181c4230cf2468c29c93e086034fcc9b3923483234fcc9b3819085f73b4423a42f58aca51f2178c91325190bb6275913085d70d84933836113f60d5c50642d5824e049456242b9874a2a3a155c83d016901e62c78079047608f4a36845b0061082e3039178837b014408781bd026504f6876813c8407132c79a41dd824a04ac4c78dc1169d076e4998d9e82d728ec5a68af706aa0c8c0b58c0303b6220c60041db8bba4a8a0b5c5db2545053e6418d50826b27bc1178a728207159c6c88103225612442b6856f026a080406b91750bbd04d60818567092204d40b5856d2256423c2b38491238e18ec09ec31b20a645c2081cd910ace1a24307860702061b8c32786530cae1b5c120814f03ba436c876923b077a076c8b28da306064e8c1bb813d020242320edc64f077a0bb40ed41dd829e423c0a781dd0c1e364430381030d121b8c120864f0dae135426d86570ca6159c10081ff144e15040b7820322ca20ac6d186b30ab249ca101c2030d3218a49f842038ada414a0edceab0eca3fcc09e9258829f176c2b3810309aa183c30386890dc6289c0ee8d910482193c36b84e309b6195c329866307c215bc8b2814f1b46027c2aa901b0ada1acc18181cf211a0ef409083510d0a20ac57f82030416076c3508c2109762c020edc1db16ba5104583429f9a8e3bd413a8ef883bb040c2aa81030c9e406c307856d212215bc30383e50d321a2437184d51b22090436b84e309b6159c513908d01ae18a41a882fb05e210149b88bdb03ea027c359805d0916048425a81ad0a4607740f1827993e61a844fc41e38cfe0cc20eec7430d6a1ec40bf857f0d5d06b60d6867f06862e444eb41ad8686273209ec13d0ab2122a0bdc2690cea3d22081c17b20360264081810108a5062e7548d6902ba3c42081c17b2036080404c856f0ace040c2ab888a820703049d584c1020505ee34486e30ace4eac2b7856d0c0e183c6c8905301ae4eec0bd818b0dd219bc2b5861305f647dc84683c50a6e04d40ee81e304f21a1427d81ac84f31a1441541ad8a46078c57f8203035a082e13c883084072fcc2998c1e83c7159c84b90671fca49cc0e7801d0de10776356946f26ed06b62a18467035a076c2c2923d117a1ed422387c124e6077486a8abd0c3616e43348b5c83bb1034332892683b730d42968c56835b06b435081d796d62abc1588c50835b159c91e88bd0f6e111c3ef855b24e606e424584b5085e18d433286a1060a2a7a0c5c5670ada15bc9d5905301ae4eec916417b831636440bd80ed2829062e2b3856d0ade4eac06b90532776181c30786891b221ba43378bf90ad6184c7e891f7211a0f1429b818b14ba1a84528418b86a2181c307818b13de1b7c4f989e5139a279c296828b028e1a1475f418b8c1e19fc569860704660cbc3a087bb0f9e062c41091e914c1062e4978a1682f7181c30786891b22278c5338a5f13f61b8c1498a1a82d73e5c0e9860f205a21548de82eb0ade41f209acd910ace0904051860f205a116415c91c708a215bc30f905902230bd416740fba0ce3f241b580f998aa001c68c8a3504a62d2a077c2331525024e24c846f012503ae295836c817312cc06b404f8bb645aa003c04f1e3e03bc6bc80eb000e02e2077c00708823e0a043c1370266044c27d4007810e001c8338d78800f03bc0278f1f000e080c0778087009e3c7c0f281e31d6208140ab83c120ae3982077c087009e3c7c0e18e6101de35e40ab81711d62426c7c240efa0ce021e0438f7d087a35e40278f1f087203ae7c2817b02e20c02065cc070fb9024e07090af0125021e701846f07d612d40278f1f01de03e4065914f010d032e0278f1f1af201848a780fb009e3c7c15391830d8a3dec075811105d2032a088cf7b01c201f408840fb809e3c7c8a78f7b01d635e403080e100fa001c07d81a512561b1418d82d50223062c3d940fb809e3c7c0038f3c810f3dec043808901164cc47808f6d09160dfc46140f981de35e47018f7101f61d9c0778d791ee2380c07c80fb88de1b243bc87870fc2363c7a582a705563cfc7c38f6d04321bbc17b829f1f02178422640f99ee235e4030846f008201f40278f1f0ede1afc3af817504f603e4730805701f604447bf9121086205ea088ce61009e3c7c1e6849908263a643ba83f10cd2139c2828583026a21bc8f181b71d621f0c78081db14e216ea07dce6100c20414086810f1d6205ec78081db14e2) (ReplayFast.packedGroup 6 0x4c48bc8f55229a181479989e114ba064c11985831b7e14ec18341cb8d3e113450c83a50dd22174110866f011a008430f865506520cac271919b039645e41af90a7040207fc1cc88630595072e046844d14321a7c42e80210cde187c32a832b09c6297432b8a65039628cc52092990d724d746228a4e89c7375430691fb271e16ca226ca57123e282c4fc837d011a048452b835703c61cec3a3869d14d211343488a470ce619942b284d3260a14ec808444d94ae0df44fc808d02420d5c0f1869d14d2196c3a087cf039628cc42e83970cca45e445486e90aca184c27189e1229a518c5328a5d177e1124527856b0ade291c82c852d0899138e52b89f90d3a29a41cb8325054e138c53286051b522974531826f0b0614fc18344e3872e295c1be89f9011a04841ab81e30d3a29a437486130e761e643a087cf039628cc2f3828b0c7a3f2c80c863a8397023409089f914ae159c0e58a1914160d5c0f187410e761f3c3a7869d14d24f9c2718a651482144c1cb85971b221ba44f0882514b9144e4fc93e714ca0c949a4913913c1138e273866483971b8c6c8865b14ba03b4534408d8af618d4289808d0cca159432f8dc914d219bc1d2869909c60ebc6df8193039515ee332808d0aca4e7434f408d8d3e259c289866513f2295c42e8a0b0c6a15ec29d939d114247443468a3310c214bc3a1808d011e1bf44f0852b0302402411085730652416408a82d28af727e452b828d148d144e6e48a690cca144c4048a4e8a27144c52b86651b9229a450c86ad12ce15949ce8a470a8615ec4fc83250d4a2894505935f270a1e840c086b7039640e40ff839727491ab652b89f90a2621622bdcdc914d2148c45586650a46476c5278a1913f2295c2968a4717fe15942bd8e3512cd1a7e6e48a688ccb282c52089f911ca1994523463b8c76291a332c9f91482295c9be863b8ad6293a289c513141518d690e8a2480df447c037462986aa2a322fdd2790ed10f5e2b283d68bd710f493945e98dba1df22ddc11702a1115e22b92708b13418c592457f8e52216a2bcc071121d124e24884928ab314e48cb4555825a1fe2049c041012514de1ab8a0a8a57049497c451386ae27e2253c53325b20fb45fd43e7899621f49d442039fea2dba0cbc3bb0dca35446c0816d02c2349485e8d3681372c5c04d8b130bb6080a04dc20307ce0ac40cb86df05ce026c3a5888f159227cc287846b094e0e5c1ae86d8894f129c5888583111e0ac41f381970dbe080c1738ac90cde143c235866b0136370c3f184c713e6094c2da86630e96182445486e9073a184c31283510c360d2c3e1813f028e1edc58091e90a7a14848558573045610d418a82d31ff21fda287c299074a151c47c81c10721129e34d85dd1631026e101852b05622b240cb86df094e513c0b585e51616132c7d0897b0f76176c589858323d208ac04d846b0cd6254a253c5dd16222bac1f387c50f760ac40cb86df0c122b244f984a70b4a4b64115816b0bb645f48bc853f1626198c585897b0bd63f84129861b08d6216c309862f030e1ba41dc8efe896311ac42d81871a99129e2c185db1625065e0cb82038d362c620cbc52b15920f9c00f8b190cb6065c10184a715d6176c58989f30c2a31941f084490a262c2a253c4b10561080e58084a715d62c040b584c90cda0ac42f28b0b0a52051c101879b0a1d080e0b582b10f1e080c483897a894f05ac2c285290c05065e1f3801f16322b242f082b10bb614f44f98b130c2a4e24632825307c21f0c22383eb0f6e1f2c8f4933d04560a242aa84a715d6451c840816b026e0c4c94181971f5639b2253c4a7089214da2aac2b1205a4e5c57584a702d5080e3c787a5040514de2fd816a87cf0f9c58b42b1856227ca28fd2830dca0f02158cb170a3e2c4c8318b1914ea2b24158852b8bba2c4228fd0630bb62c62289c3eb0a7e477a271cd411e7206648dc85e90721081e6ca86a116de4d0c1aa8a8d040e3152270d46f1f8d081e6ca934309a237141928675183a13841cb869716de138c3a49039184e15c42b585130e761d3c9a483810b7e0a242ca82070c0e49c490186892909144e9a192db14b1138e9a184d11b8a0c94821875126f64d241c08c4f0b7e0a246e544e1a686307462d8d9509a2371433a86990c4216fc3dc8a5889a32f241bb90cc897f208447b934880f30ffc30685b30c9a450a037c07900dd126e47f909c88d7126c5c985dd08d5126e24d8b990bb6127225bc2310b52219419944b59cfa1a1474744b18ac63f8a235c46b172d12765968b95142a0d7456a90211105126e00f869e88d71a6c5cc445b90ae2dea22cc36302d5114e7d284c488a313542ae855b08f2143221dc0db23f231b21b3c4eb06ce2062176c175249a0bb21f9c6231f7d0bee21d853f05f61a84623853f08a2365426a85390d4230dc9a1865f14d21154116845307e6426c5bc8377028e19b47548a99047e315410d92f488a714fc9a186a10a7230dc4e5828d16f111462ae853f0d424d0c32f8fe3105e45346308c6714d2115411884511c860484966445198ce0fac28692e906b606241928199173d0bee29f843b187a0bec52c444d86460d5c0a383310e761d0c3a386b5207220540bf42fb8a7e4d0c5b7832306ae14e4613866d028e148c1bb82fb0e821cec3dd874708960d2c31e82532516))) (q (q (ReplayFast.packedGroup 6 0x75a2dec5db096b164459044a780ea176c24fd0851865117e11886dc88a7026c5ab8c232882307a1d9c56722550d1e372923083bb05b41214075894e17747f0807504820d440cb875f03ba1a0c32d834715362a1412983b30e761d0c3ca84530c7a109a229d2dd0a662ab21d9c5dd1fc209043af81dd150a2a6c09583b2884f0c8c33587470f824b441a585bd098e04fc21343478b0608c494583690f7e29fc3a2812b213a179c53d86e314f907767f0868306a2196c11681dd068e0cdc095835e868f1d043a187bb0f2a48fc2b58629169e2d8c40e8b6683bb08b42da81dd16a63bac22f41dd845a16d4335825325b62a643a087430f761c6c3ca923f26060a0c17f807102ae0594415849f1235065e089819716ba114c61641978c522d64395888305120c841928b151651044e5408369154101d62ea85b51fc2065c83385fb054e129c1a883b10ce617743af843d088210d437580750226077411883690eed077621e906703ba2d3c8a282531cd23e4c0ad816d1d72413479241dd868e094c5a28b6703ba14cc25c84b4868f04ac18fce69000a399c5f88e6482274ffc08985ca80eb0a9c03a8c0b16e23134129853303973e347c98e0717e23e3a0cbc4a71fc20d4432d83b10bba17543af831f032e51dc03ac075028708c45a9866b0646094c3ba40758462160c03a8b49025647a443285e680eb0a9c12983230cd608c42c1812b114a397c45b87190e921f0c3a0806100ea0a041a583470c3616f43dd82db0286128496c88eb20f5065e2da8c0b16e204ac12981970b2e072a0cbcfe107761b940cb876102ee38f485e810a83972fac49d856b2316072c61f861318be132c883431f9fc217543af85dd0d06129c1a8877906d20c7c2cb877c863f094c2da8fe10dca0eec0cb876102ee0c7a3bec56b1fc21e1412983230cd61df45e58bd70996462c0e586130f8e2fa23becfe10f0a16d41af877d0cc615cc8c588a9039630e431590590a6612e46b08b888f0b4cc41c1477d84a60d7c2da84cb1aa61df40e5c573231622a40e5477d8cc643746258d610a6648623bcc779245117562ee84a71fc20d442ea8b5d06d230b23bac77523d1175625385d516b21de611887778d420c1a2eac4a71fc20d441b485d48eeb1ed43df87470e3a1d141a5828302ae1c223b7d06720fe0b4a3b0cfe107760ee4415927b23f6414438f44a78ea2026c25386a10ec1129e3a886730b6a198c2ee875f0ede15ac253476f8b6a3f8432d94771f421b8c12086d70dbe0e0c3b4882b20ce17ac705844714ee31945354769877204f406090dc8ebf19cc3af44a78bba026c3508af115fa2c3458e8583094d1d9e169804d0e211d962148dda8ec319cc2998afd0ebf4e5c26983e90852053a3a8c591160d1d2e93d91fa8e53094c1aa80068e472194419470b86fe12ea384c3551cbd1c061f693750d251bde523890d18591bc63508b1d20562dc2377caf317ba38d45c14399924a0e6236ec22d1541113626c84d7138e1132035c3f500d51b668ed89bc8a8b1e7421585450f3d1b368ff8e251b0d1ab6415848d8d921234356815b1c4d1b264a78f7704f609d472646bf9c5e347c13a8e308d670a7c6a5826d1a910dbe1b7816507291ab624689228d0f176c331445f96e248fc5ba427388be09cc977445f88be001a18fc10b1aa20c7c0b88e3c87c707d4735815502d23aec6c0886d07c507562998bcc829f134c2e5410b829e3a5a031c1d500fe018c7718d431dc2125c7fd406383aa01fc031815d021636b46d583cf1a1119c635086ae8ccb3c6c6a781711c7518ee5988b9d1b76266231acc49137e36ec5b340e78c6a039c0708d0a8c6b357c06d8dfa88d337d46fd84691bf10dc602d912e8537177414d8b6686c714fc2ee8b670536481a183c3631fc20c1c1b8816b0c6a176c5b4463596860fb42d487bf0e8a0d442c1812b0bcf0ccc3208d5686e32db414d931c860f0d8c32d86e320420c1c5b486710d0e0d447118fa116d50c1e81083630b060c1a1b1c3630bce196c14d853d02d62d5c095883724b611ac3c986e30f760dc45a14363967614fc29e816b06c62d5a2f3c36514050a6e14d809b003e2dbc29f8a030bb60d941188b690bce263409284ba8bcf197c2b2914d16d648f43da87bf0f921d1484e846b28ee45e45b68b43023618544338b608537026c2d088b3150634cc98f801f16de14fc50185db06ca2da491f87bf0e8a4b9c984833708d60c840908125017a26342b2802107d237048e7864f09ae4d9c200843d26a61a1c14d871f07123cea2e9c94912ed1646350809a8af73ea40b8817702ca39d479491211d8514de1638e128a270c8c95c423f804e005c11f44e3880611944468057010d13162c184c5046221aa043c0870a05113644680b48237066408d435f8d4205aa110cbe3024e04ac4ab41cb8c4a2cfa0d7c6a10119046e22891de811b282c34f81af13c2072c4b3808d13f2295c09b828d10c214bc5238741011e14ec26987bb1466046c2e9884314b906be0e5896714ae07e44fc853713f2072c4b38a57011a048434e8a691416212c3a186fd035e04dc0c08635141619bc0e58967011a27e452b9139051a291c2b5853b09a6293c2e581871fba286445c83a50e661ba42e39186839718d4332869f089a28640e5859114c60e944fc8a0b064619bc32d808d0aca) (ReplayFast.packedGroup 6 0x2567f08673001201d401e803f029e10a498280b10d1a451c8ef92f7083e117456f8267085e10d42ee87eb012a0eec1df912110560b4c7ed80d906de04440a68a6f045e2bb20a6c231045a2a52088c29f01ce34d46b78d711ac61fd46b540e782ca3a8c13a8ea681bb0144a338ffd0fed025600491470ce601d401e803f029e10a48ef92f7083e117456f8267085e10d42ee87eb012a03741ca80e702ee3c6478a846f08d1039e7b391dd1ec503767f080750bba00248a38673007a00fc0a78435085210bc56f826723be4bdc20f845d012a1fac26984e706a2037408880e70ba6261c4cf83691341044668681771c01039e0d48d4702ee3bf206ecdb91e1a039c78c8ee71e2a090c78b8def092e01041dc83cf1e9e3c4c1f7841b030604443b1409589a6139c06e81a7012a07e40a68184834f026c1188bde830b36e46ac8d511a8a357c6858d5d008201941078f4f079e0614807414d84e2053428e810a829b05dc78240dd872a09c406e81771e4237c42368f2281bb3e348ee8f92812b174c118899e807f451c26985dd0ce63f8432d939d23a210a421e840127ba019c2908ddb03e211dc012927b05020efc1dc94670e6234b40028db9012a00fc4b782a720b212540a681d901b9053671e82711a41037606e809103ba1b14088c065281102561438d22801300f42ee8075026e02540d3886d0012419c21e8441086a0174004843508823f8421e9067034e21b404a8075026e00f42ee83510221017602e800480133f840d3886d012a002403a8137007a1774339865b22ee0a0c12086c90772436c696814d00560064016810509be045c9a6865903ba167c0d585e104260ca437992f30e610ca668f82711c590a0e7f081a7007a01d409b809500120e0c2ee828305430c5418990aa83bb077469242879cba05dc71d4283878a0a0482841dd9cd605dc71e41a7812a01d409b81a70e3d06ae69382711c9d069e04a8fe100ea04dc01e85dd0ce60d44833843d088210d400280670222017612081ab00b9044600282a70bf60c7c0d381dd04a625cc25e898e812b3f8403a8137007a0efc04a910f03ce0a0a04ac075007a3f842ee8137077e025412082a0812b01d40048fe10bba00f409b83bf05024f7c143811106a20f9411592790be21afc1948095291a107426ece6b1c420594692441d826e094c20e84dd158a2b2c36683ed04ea34ba26ec3370e821eec8f48b2f23d2263c0c3856b16c510765618b450be62c9a04ac005054e119c7db8711006610746928d291a3a094c06f8094883b1b346c381651f290f96364826b04ce09a42fd908100364422143d0b5209a0a02088c1e71fc20efc09b85dd02220904141d42f1ed609a436441118ce60a0c29084db1fc207d409b85dd06a20a1c1f2811120ce10f422085eb03ba3a145c08aef276e2f62088cfe1077e04dc08882a18cc61b22088c67309ba17741508111065303c47ed42a1a91a111425291fc822319cc7f083bf0c1e0442143cfe1077e177432d914d0c123f6c86b942f0ad203c422283fd0e220b4a141c65b1fc219cc2ee8137077e0eec21a841d05020a0c1208287048a0cb402985172302196487285f523150a1e32d851a8507196c3648e1d04cd0a06015927b04ce1b22004c075026e00f400441dd80e226ac4e2899112fe08c445283230e320ccc14389a105fe183c3b38fb6834f22444ce8bf1034d01764b7805c8357224471c899d2386069a004c0430bba19cc32d83a500be4cc42b586e9048215fc1c880092011019e43686b080bb397472d8e5723863962004c6570caa0cac1948ddb086a10a420e86c92116002402e404384d624742e0403d8bba01d47f08351024200f48e8833905aa20641b4804280bf19cc1d288f90ad61ccc86e40438b22063a01ec5dd00ea3f841a883eb007a0ce416a881906d2160c2d183e10f6a184c3a387c123163f4c1d287fd12e900f67f08673085210dc21e80750bba0a04090865b09a6451c9ce84011bb614843468477020a21b49ee803d050605c402183bf0e1a1acc16989dd035625ba021c04328ce0772021c04302421cc46dc86650dd6019c15083d100be1db43558d7e8dd705b46ad405f80ce0a841e8805f0eda343c355c20f0d5519960b68d5c8507010c41583bf28ce37b414182711a36369c6d5805f1b590a0e7c98f8f1f22017c703403d80ea3f8401e882b1ae60efc0b48f1a807b04840b88d6d1ae235bc6a382a10eda1b1c01e8d0d02da1c343324281824208ac93c927b0502134c3b291d0850304841a8833905aa206412991e90f7e1c748af828105060bfc372c1711b0d0b5616a8989025625ca216c42d04850e4e1c98f8b07211b760529081014d179e26f90128bab38ec72e81611c3d172e0a781368b7b36040b6815b1aa2431469b45a7958e04944c544a785ce518c615938918590cce11883ed06661d043a187bb0b4d01d62ed8074885b20ac0b686c8871705940b88e1e83af045c81841d5a1b60e2a03ac075094e075c2de85dd0ebe10b40ea8c490bba1d7c2de81d706bf1a8421641d59fc21d7c1a8823103aa2d445a3812b07da1c0432084b683ab1d7c1af8fe106a204ac19184b707da2f840ea8914885b2dd462e8c0f046204ac2168bec83af16f47d085dd03ae2dd462e944118c5075e7d0865b0bba075c3508c4883af51dc3508b692882)) (q (ReplayFast.packedGroup 6 0x1c7c0fa83bb0852019c29080750cae136c4ae895f071e3e8c4ad407580ce1484263865709b60e3c0f187430dfa1e542788a39208e2842034d147026d012e0d785dd009605ac14d8a511fc219cc1a88961024a212c3a087bb011a1f1419188510bb6294c3358583125e20cc4ec83eb23a2477c2e58a4b081a107c21784350b7218b4317805f0ae612c482c857a80a31c8c425404b825625845018a2d10c21d043a187bb0f2a01a496c863d0d2500f60168009007a012c7f0805106a2280c516812b10961d0c3ca856b1496132c34980698bba2942028c75f02d5012e01e802d001217747f08fa106a229445018a5506464e342cb89d8807b00240d7402d84f200262ed803d1fc20d4403a80090bba012c115806904a600b4028927b02a249e43f580a50e3e16f41df86e4814b00f47f0835100ea00242ee804b045601a4129802d00a249ec0a892790fd61372028c241045601c4026910d0e220b9c0288069958e169c25d8b5880a3094c93f8b03136a30b46158125116900f67f085dd009601d43f5803d005a00241a889b7160a2d6c5e98c29024a0c8c1998bf500a2013488687110a060fac25b405180123f8403a85dd00961fac1a88b05136e0494614803d17a62d6c191833317ea476c60c927b02a2090438f81f507764edc5c588f9288230c2025cfe106a200240258b5b160a01440908075136e212c3a186fd0e821eec2ee8c29046200f45e9891115be099c09b92f707ee16a42d283eb0b02477c03493d1061a24fc0da83bf08da0db2034c65b0d0601a2025c051024217740048fe106a2012c05284bd16b102960258fe100a204841a8866b04a60294859909f078a0e5c28940a584a6012c7f0807500a22b7c1338351001217741fb80b102160efc052819681634f440698de71b0102960168fe100ea0144025813702420d4400485dd0cb60b4c34686090d060ed48b7813321f2131c48686f7116a30aa025cfe100ea014456f826706a20024016803d0bba0fdc5638ae91606094c05882a7160e029406980dd009634dc687816102160efc16986090dbe1854632846d07c1012e0048fe1005a0d442ee807507ee014456f8267158e094c0588885026e012c84f8fc305a61a3431340dd9b0210f422084350395034e038827b01a620ac1df857881a705940bb8e97077e3aba052c0a524fd02c658181350162029647e8f4680a33f841a88075001200b401e85dd07ee01441dd83bf014a034c563897915d22c0c12980dd024e2bd4088813501620e2c0ab8eac82233f842fd82d3012a1a3421e850281bb25e4002808f14e617ec1f2843d088210d418f40d39fc201d4004802d007a17741fb835100a20eec05283bf01a626d45ac8bd1024a21840028741011e1f1455082d30d1a129a069c0d306d2262a069c583024a098a052c9b7160a2d6c5e98c29024a08c40028e1f1caa023c1a08aa30bf63932028c075001217741fb8051136e2c14614812504621752028cfe106a201d4004802d007a17741fb871f00e20294563897915d22c0c05882530bf6034c57a81270f7a014471e40d39fc2002403a80a512f200b4563825306a217741fb871f00e202c42fd8de1160e2c0c8ed80d3050a0bfc1658ebd0789034e8ed8583158e221403a87190e2e1edc3e085a327120fac36f85030a1e216a052cfe106a201d4004802d0bba0fdc05285a7024a0da44da40a58baa117c11885fb16b2094c71e8e6b00a30584710403d8bba002403a803d0fd6090493d860f02a2014438f804d1f9e4992028cfe1001200f4120860f00ea17c401683bf221e0b3c10c824507fa0d647ed403d805a002403a8fe106a2029403880510162036405e80d3077e00f40cb8c3318520ce44e8872a81a701d405280d301b304dc025822881a700240288fe106a2029403880b108be217c03a80bd032e0ce42ea40b1958e2c145399281160501460048fe1014a217c1a8802d00a201d430785e505a60efc84f80bd0162034c5638b0515ea3a4404d40d3824a17541188c8516b22fcc9be8c16816325e44d9898b134a4e6c4da40a59fc20d44004802d00a201d4058860f0bca0b4c1df80a526ce47c49f989490e6225e44c589b7136a269c48640a59fc200b405883510012014489c80a481633f841a88009005a014403a80b1077e034c05280bd07f2477c3a6944f007a2b7c32b8e9b08a603640fc893f08be08bc58140d992de0f1a069d0db02a502c67f08351001200b402880b127e6431421640b19fc20d44004803d00ea00b4028882b0162196c05280950fee0d0c2b183f923be1d341dd81e1223a195c1c782a2816300ac56f815109190146135826724f209a494185fb003600ac06081511fca0d0c01ecaa3022629ca016c0750bba00b4135826724f209a4941801b01821b72016d067001201d401687eb048249ec2f88053048a054410d821d007a264c38f403d9fc2002432d80bd0bca13943418658805b419c0048075007a00b405280bd00a208a2052c0751fc204dc04ac0b10e3d00b6833865b02a2054c00c802d017e034c05284250c1e3edc43a8481088900f60048075007e419c03a803d0e1a0154a3387f6807b3f84833800900ea00f404a80b1877e1ab204ac03d0e3d00fe0a883d90032519a01ed2f705bd002603a86730bba00f40049147007e053c56f87eb086a099c04a829101b9) (ReplayFast.packedGroup 6 0x24058895912ae2584815895c816300247f08839007a088409b83510162034c4ff8a03251a20dc96381f90f2e27f41908e4b0dfe0eec985852a81a70a34472816a816314144f2809b028e07e471590c51c9500fe004850502a2431401f90f081230fdc715403d801200f441c8009007a14b42b285dd0bb6018c04884fd1b82131c1f58a511406026c52985830cf902467f08009007a159429683510242024483390b3213e07341e2809b03020e5c2e28f5d08d50246004803d0bb614b45298fe1001245e40988121007a176c03185dd0a5a0d4404883bb03fe08040db878514a2026c1258583005e401424e90a30e764f0c26384cd2152292c22886230dd1024605880911fc200242828565032204c401e85db00c617742968351210e0d1c125802f0136034c283916b01c5034e52883230b0604c409080dd01a64182071ce9d02ee34fa06ec3230b06131c9688e1b0e7608ac96090a3222e11aa069c3eb215102c6004803d015314b45014091801200f429685050d5d01a61f18f2680c719a43368a06807b177401e8fe1001214141a8809113d6018c9b393ef23e24fcc2dd838f07d2283c41b8a2880c721347f0803d012227ac1918a2f001219b4034806306a2196c05480b10aca45e48a68a310b0a034c1f580dd087a497a06eca310b0a168c83087bf099a1d1451590a30236283a069c9eb064600248ef8a2b0a8a28b2058c9eb06464b1c51440a9945e27ac12089d304663ab2052c32714b50246004850507ee21340348063034a3f84004835107623a84048839707723b1407480a501523ab405890670e3e350c06981c705823afc39087350d2204bc3a440a987623f8403483b91d8a037415381a520aa41fc75d8d4301a60b6416480a881bb0a9c76281a50182025c6ee80b11d5a1f4c75d82d90ffe010401a8edb087a350a058cddd1d8a08ac8449241059502960348fe101220ee4762808d034a0ec412080a51d5a02c407a8ddd2106422416b8ebb28023afa058c069011a02940488063210e00f46b08ae4812302340348063007a0f1404890ed244e02961208ead1dc612e4418409180c60f140348ea1034a0a9c18a80a501623ab406e89f5020e350c06980e3058e0af46ee8ebf0122084491b4107887a425c6e08e2b025628f206ec063078a0c54426806900120374833843d212e37746e08edb22920fb42368a39085605aa06ec06900c60f1418a80a5054e3a8476a81d9034a0ec46a180e301a60b1c6ee80910d961c0c35081fc81a7018c38f8069007a196c8bc912b1a824a648d481c71db63774236830d1dc102c618a927b20fe0b1438f917923f502960198fe51a8600e401a8ead05863772034c0690011027e0a3813f06fe212478d909702aa019a031cfe1007a00241d883bb077e07fc100809f001214147f083b10cb60eec1df90c500c60a9c0d28ed51d8a0b6c0528ead221e350c0e280a9a8ea3772052c2db034a420c6ee9067038606e41ee82c11a863a4c18887f0813f141486281a5048201a47568ed51d8a0b6c8418ddd20ce070c0dc80a91a86019c749803301ca01fc08388010daa01dc24a86bb0dda37a42ba40698a0a018e0d786ae807b3f8400485050cb60ec47d0856703223644a3b912b011a00f41dd83bf0042018c0a389e5140a28244fe8293139d018e12081a51d5a3b54762883105b6420c6ee9067038606e4241847d1a86019c7498ee31bbe00dc4008ede807b196c7f08d9128ee00f412085672256002428281911f420d44025806717f2017c034866d028e3ab475f8063139a27544ed89df0cfe212c3a0873b0f762dda031c2111d423f8415482ad1d8a37741dc909f090606f4243847d101e350c7498edb05c22aec01c806280d3090450489fd139e0dfc1458f4c80bf09249ab83c4807b3f84341803c8097048492f906724b100f67f0856709ce289c004808d1f42196ca3b8d910a0a0644025803d00be019c095859080cf09047158e5d028e0dfa02fc4e70cb64a6409c802b22de3eec2cf403d807a159c004850503223e8432d871f253204e401588dd22dd012e04f801b1fc23644273803d0ace289c7d0865b28ee0904004850503220d442ed86e305461da40d6403d8cb651dc2b38fa120ce17ac49885db03fe42cc0108fe7039e006c00c801d20f2424a004c009005a02343508a44805b0024016803d0bba012a028c60b2255012e02585510119012e7f0804b00d22284110835100a2176c02f8a3f13fe28f442587410e761eec03385f913a9019e4508fe113fe0c8c51e8a3f0b06211442084670ce60d442f28a3925a2109c12a84cf046a4b5202fc5db009601a4450822100ce012c2f28fe106a202343508a4b00be01d62aa846a80cf3f841a8808d00ce01d43858a0680eb0c8c35090711016294a033ca05064615ac5289255149901462ed8fe1009601a4450822100ce3a241a880510a6601d412090711cad01d62f280b10996118c501405191420142033cfe1009619cc03488a104420d4432d83eb0bb6019c03a80d3014a014651f89ff00a228f2052c351014a02c2069c86d09b64fd4214915f203e179a058ca01064613cc2998a4a814b21b41a884cb1f46118c50289fd1e6e4dfc1c989cf0532282203ac95912ba258c4b283230cd6160c79b89550bca0f9c4af40679fc219cc21e83eb009601a4450822106a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3da41c7403d84d203549ed40038cb6010c00180d90dc6012a001c04320ce002428283f70006026c296803d0026014402c80a5017e07b483f8fe51c72006c2ed85dd12e6099c4bf809f20950296021805100b2419c004850507ee000c04d852d007a196c337843d0bd6059c2558e390aea25cc4648553028e1b7c99490e70a123afa02cc1e7285d01460219067001214142b381cf02ce17aa021c0090a0a3f841fb803d0026010c38f83bb00a244ac3058241012a01641dd87851f76198a02ccf6b150e09a2028c5670abe498c7ed40438086159c2b18136808700247f08003013614b4282803d0026196c02892630cde016412080430dc60e0c09e86871055010e120850507ee3f6c02140599b220fc409b405180a2196c05286e300b102968f0813680b3000c7f0809b001214141fb866f070600f4120852d0026196c6a0810307b6016427a84790ab62f948c282231f5e00fc766404b8ace018c02a874c808714b47d7896f1d9a07e46e8403d9fc23edc2b38563026e179430780090a0a0fdc9318fdb0e3e419c83f876f01a60b42001c0ab0006177412040038bb602ac0258003007a17740218fe125060ee4004801301ba141486d8153012239747b08f471d5a0d0416a40438bb602ac0258003007a0024048801300123f841a880b1045a25b473b826d1cd6177402180a481bb25bc0748ecc816339747ac896d060a063a055c0030c1e3edc05880dd0bca012c01e80090a0a3f8432d86830bba176c43f85f124f6054408a835901550376833910d0bba1d9a058c60f1fc202c483382d105a6034e1dc86e90bd6176c91940b18bca012c00180090a0a0fdc93180ab9fb61c7a054c01300120f1457f84af20a50246294852d02d5012e0018fe10cb6159c3718d91009647ac2f280a3077e3b5c93d81d280973f84009803d1b220d4400480030ace196c3718505032202440548241025605ac2968ead0096051c1df8a7f24722d4a054c22d0462103a048c2410a0a196c0528dd7009e19bc2e740039fc200f409b865b06a2002400981210dc636442cb80a500063e842ed80910a5a0c1c5b340039fc200f409b856700c6364432d86e30242004c004835100063edc0524063826e419c85989308007196c0318003026d0296116823120e229b49e78a9a80c704dc8fd9477234900f62b1801300123f841a8865b0bba176c05e874d02423edc120803d1f421b8c02a806300060244296836281231c243a0873b0f761d1c0338091247a14b462840918a5a3122033c3230cda170a031c22d04623b3455c8ab7116a2ad202ad067216642949d381cc80073f84004850527e63ab40d280131ae6057478d83bb077e070c0db8f6110563d647008efd2802000c7a6403d8bba158c3a68fb70482195c32780090a0a02f49f981210bb6004c06c8adf04ce00f403180551d9a14b44244055801214149f98adf04ce14b402a4063802600242828fe10cb60efc7fb937715fd01567f082410026002441583bf007f051c2bc8d42807b3f842ee8241002600241a8883106c61c243a186b527a2051c0bf801300123f841a893d1028e3a540be83bf01cd004e0048fe106a200f405880130a5a17742ed8063007e478404d8067140500fe00480130a5a026c7f080090026176c03185dd0a5a00f41a8803f00aa019e19189611496294c5288125109613342c1912680ab00fc7f080b10012004c296803d06a2157426a91df23b6034c1f581210dea043c425855b0e82111c3bf896113b211cc516403f801202a4009c0131fc200fc02a80b12272034c090800906a22134033828d0122292a033c14713e2026c0fc935f0c2e05fa01fc013016200f4004850500ce4d9c899803e80cf00247f080b123b6004c03381471c5604944f884cd00aa44e44f580f507763b54336803d0bba176c4fa89f70b0602941f5870d0bf63aec19f9060814b476c84c8ff708ba47f470740678026002428289e5024a38ac0a285db00ce392c0fc86ae80cf3f8450380b10026279409285dd140a476c5008351076207d41dd83bf276e3a0c73b89fd05b6010c1cd8e6b0eb21c3c93784ba80ab004c058803d0012141405280e300aa279409285dd00cd01567f080090a0a00f40588013014a038c0a380dd1c56049407a83bf1d8a041c6ee80ab24a201547234107811e0abc4f58ead2416090207ace2b024a3a840fc809a81c74d9c0a890c521e213fc899881281bb273414689d8814b004c058803d1fc2002406e8adf0fb614149f981471d5a17742ed80e3014a27da071c50527e6051c56f85db04ce3aec3ed8ead0bba038c07489cc81c72b7c3ed81471d5a141407180e9851a41c2071d2f70bb62b7c3ed8ead22d62b8c2db8ee501c6030405f80c30c5603a4833943507f20d62074cddd011e27ac1fc85630c0e124a071d2fb22ae37741578ec481bb3f842ee812106a22794502837f066e1d043dd85db23d2281a009c03d001214144ac814700264fcc56f80dd0fb63ab42ee896e81bb00f40048959002604844ab80b12272034c048895e81a700f497b80b10cb6157437a84d523be45340cd87828123133449640139fc200f44ab89590646002405891db12be0244094812312c2051c3368807100a0d449af854508561e841ea86b720720d2c17282150026417412c85830bba258a048c959028e141404840b1807a) (ReplayFast.packedGroup 6 0x21b40a58117176e176c2b88bc92012416491090fc80bf4324169404f805a0ffc00a85de8093048409283e90db1005629c801526f1009e0138025009d00b60168e450092015c29c91df0da6451c26992f7215a043402f93e926f20de436982050a7204742ac927926f20de48a380fa80bf1b4c0248e4509a614e402b90ad021a00b49bc8379040a110408e404b803e36d2016c5390a0a00b402586d31c8a012494391df228e4bdc1bb82eb0792464c2ff827f061a03fc68c85e88097391402486d32002156429c8505009600b42ef85ab089d012e3698e450a720124886805709a608149bc8379215a043408e404980be4de42ac92870d1a451c72286d300924494168826b00be14e48ef92f727d20dac89285d100d2012c080909680bf012436991470ab2391429c8505005a0c5414785df0b2601e42f74049a50e1a3436991470ba2391409084d30a72477c282865f059a0b4c1448049051e0a4405f9065023a0d44038802d078a0e5c02f848926862a9c6e2405f85a60a4414780bf05c64ef402f4071a6f20de202fc67700bd01a61b5837501f10166017805880bb009c88f805c80b318242ce829700b1017e152801b04490176346824523ad01662fe88350c01015637789a280a30cbc04d404f80624cb4099404b8ba208141bd81fb000e3cb47888d551e5e37cc138846d1469010e2758e408083016c0268444807f463c31290aa807b3264347401d83ce02e2009c96b2305000e2ed80028013085c8744003802a0024282801d000604dc84b80630ac2498a001c0090a0a007421a8441087a198c00a809110be419c0018013007a012c0028e2b1d1e39ac7448e8b02f201f40a2814702820384237804109320f345a3824f04a241a201ecfe1003a419c00180090a0a196c01e83bb077e443c07b81ff0dd21e149d2862310c6350416585dd0c2100f633790672292072493181ed1fca4e946df801912f900762ee8fe10d060054001801300120d4432d803d008600fc048804f003a2c745658b1b00aa2bb2027cac515f62b9c02a8afc803b00fc7f083510012004c00180150086007456183df1599007601f84b500123f8401f8147002a02440018351002614142c182530c06013c3da878d1066169492d890707d608ac0908977003a20ac1df8068809f094c3a387c1068a4d9430d403f8012004c0278051007e3f84004801506a2004c0018043009e0144350814280a3013c7f083510012004c0018015008600f4341865b012201445a78bcb181601560a3825309723b8c8bb8f9280a33f841a880090026000c00a86f10085013e7f083510012004c001801506be010e04d816b0992010c6248be1046204ac38040438cd200fc5b3928d0646051c12991d4807f058c959403d80121414001830902a6005401e927b23f612948fe871e807b002428280030612054c6b08269085e004c57f84a5244d007601e8d7504d1005602191df001214147f08015077600740ff93a4802b176c00e80431b8204c48438a8b0bba42a400a80090a0a15940c88013068e013c173859b00aa00fc7d7404f802a007402190a91b8204c48438a8b068e459414a8015003a010c8548dc10262421c545834722ca45e426b80090a0a15940c8801300aa017c15e916b15fd010e34385db1fc210f43418015003a002428285650322004c32d842915fe45e41df83b90b5a3ebc01f914d0626437201fcecd106214b401f4015802a00742d79178802b00742b2865b24f609042f8947b002a42a46e0864f0cae45e486882c50086187c02a4043801214142ed916b003a42a432791790cae477c02183c5248e187c9904043888a477c00485051fd500567f0947b0be2090493d801d0aca196c02d82450432086c10e86832202005486893371dad00f62e6803c803b010c343801c808701442ae80090a0a498c7f0907f0cb63f6c004850507ee1c9c38f401d9fc2014434680090a0a15749318fdb225a0fdc009801d1eba0f141c1885b1fbe2b9482980a9095e12ac8339097087a3f943b785dd0036089c14e805d00860374027815b02da3a52027c09f1d59010e36f809b0a5a38e44b78bc4803b3f841dc8785008600bc00e92f700b2199a021c0510aba3f84004850524c60ee400193a50612013c021909709f21112021c0090a0a013c028855d1fc20ee400193a5061207b43c288a905fe1a349318fdb00260d4402c84ff0ca6195c2d98043088a01c483385db012a029404d852d1c721a844c040a58462126c23586a10c75025631a852d1c72162a02ccfe1001214141fb8013087a0252028c0090a0a3f8432d805109aa498c02c83b911521ba48ab914d15210166004850500a2135489680590fa641d40528adf0a050166004850500a213548968fe10c9e498c26b84d907ee196c05590d320fe01648a685db21ba0eec38f40ab8012141402783f70026029457f90970a050296004850507ee004c21e84290d0e2bfa02cc24121a616c428140519fc20144004850507ee000c00984fb21f213f497b813315be016428682e7234a029428285db009e099c3138afe814b156c32d83b90d1e17b43744059a1f213f4099802515be13ec004850507ee004c32d866f24c610f4457916f0bb61774214901f04ce0b9c09e8afe80a31cbc87c92a509f9012e16a833904a6051c75d8eb51d66373c8e18eb88087)) (q (ReplayFast.packedGroup 6 0x182c9b540198cee4ca41d2856b00421ccc2b9819f256a006207ac65d023d0006000935881d300046d240e780021a9a071c09b21d611aa070c46b0d3a371206ec12d10ee0cd2039c59300e64c62007c00f20bd03563428474816701749b74067816603540338c468173409c0ea4067961a176c06e80030a7a14fc60d8bfd00ba02e403340dd98761a945da4067906e4a3430c806680a31a743f9904300a1036634e805081ab1a7461d40b38d3602cc288406f874a01bc47c40b38166164205cc05d06fa02e2059c6a301661a845d7816b0006148c29e8c1516c2034e336814705e1019e5958a1300ce2e3a05cc0030cde176c342866308ea001c595914b142502ce29f800301a614fc00180b90a7e000c2ed80b30a7e3f841a880030bba03543518bb081ab220c19186a31671034e3518adc81731a8c51040b38d462eca058d371026d02be17b85f7286d02ae04a8968814f19d43378c550c9a191432783750e5217ec93c817b04ce030400d80a70153456c2ef40a5932a25a44b886291395028e5248969148604b49e791e7166644d43cb405181364084028409f8c0a153c3d5409d8cde025e1bb8090812b14044fd409180ba19d428f80070cde19d404889a91c52080a048c66f0cea025434f8dc901210256129807c81231a84101408398aa2dcc5068ad1166608c45fb92b281034f2c19b407f8d3a0ac203ecc5500f71a7490d402da2b602d200cc1a1033e0064016406f874a151c14c9289012e0e440f6862280870ddc394402b826e08140fd80428047121c92381d1021e13da002c06f05f9000600087d10d360006000809f00f6008c04f8091013e0014015801500fe01f404088db11ae13340fc894c81030014015801500fe020c03e86a501022422048c09d123101ee03d8816805701fc041802b0df61be439f902f0a96008c000809f1046236444388f5025a0d4c456402b8046000403f807d012200ac4118887237e23d2048c001013e01fc03e881710f246fc46a402b800201fc03e802b03ee06c2015c80d103600ac4084081899a07dc2a640238046027c5e388788047027c03f807d0102024401180a511aa46fc09686fb0e7e212c1aa883a80471a940488081013e01fc03e88db012a1d0c37e8023036502560118352812322c404f86a51145020600088270002027c352881680f71a944134023824a026a000c001000b027c47386a312a1000604f8005012a008c00280010d4a01fc04188691162026c159917902d646b43d3873f25b6213a015c07f010646b490f8d6680471a9448c400b825605aa002c8e30d42236a000c005012a000403f807d0102002c0f681f31b72378c93086e88017025400280010cb6165c00584ab268a4fa42708574801719bc32d8db9034647d43c0802b0cb2008c2ba80150015008e03e80830102382406a84b3095e166403d8928800b2fe404a80010cb6001433784ab268a1c4c14c8023070e1d6a02cc16b0256026a011c23700464a2475b85f10b190016000807d00b2001404a8083010238246dc8389032636e432d808300fa4e94159868f037637e4041807d02aa05b46ec85151c2d016602c80011b7206fc054407b9c2a09947024059812a00042558461046e0164011919a8003196c04880010156028c32d807f01060204005856522f2453416093451e0d002e03f80830016246422d816b013646b481988c0801701ec005809d8d4a2362005c07f0106002c8d6407b8d4a2352005c00b0d4a21e2005c7ad0eae230435288be800302ac04b809d01460a9c32d80af00160004059807b00fe020c04080b901a64d1478382bf057602c477d85d71e1216841358f0304da08e438390de816301ec32d80ab01a602c45dc40d3812e15bc6a082c10ada0e441d580d6816301ec04e80970172028c32d807f010602049a28f07058245e41ee80b08173472414c832b07220eb41f940b180fe020c04093451e0e3bbc15d8f09076e234c46c88d50d72237a055c1c10153196c159868e813f027c05480ab1242227405889030152027c05582b3113a01f48bc88290a5e22ea055c0ab0172000c041853f0a7a23c421588a681730acc0018523238a02c4093880d01720ecc43d40b98006148c041807f09da177444940b1810601fc9ad91ac8157000c055853d120902ae44380ab11ea22b41468823056645e2055d28d0f2e1d149b988ac8153027c49a891901522424001852300fe4e1445840a98006148c29d809b02d604ac8e240a5856645f204fc07f00fa027c052889d0152233c46087550dfa02ac41491bf056645f448140ab913a02a446788c10ea61f3c3bf872d00fa02042b080ab127a18cc8d788731296095c4778f8912a102ae32e809081530e94370856b122e02a44148199188a3b442b783910d32218c1d785f7277902a644e807f00fa0acc8be8903025a40d48df40a591320acc32d8d41014a45f4408881b0ad640ac40f40a5814a157489540a580fe01f409281b30df61e4439f80030a46017442583310c8213bc453409f80fe01f449a809b012a209c81288b0812b196c048c2b31a8101e664e8c970c62327a038c3a1241901a67398ec102ae362a02ec05d035e01a41ab809a80d3213402ec35d06ca013e2c88ace802f005c02e402da0b61e8c1c8402589a6197c01683ff0802013c33c91a322a60c0c01580250d1a) (ReplayFast.packedGroup 6 0x1d1408184ef25b60e5c8358abf071a3b445de8289188e495c5f740518cde2de4046867518aa0e7c394809d06e9012e33784550cee30dc41b8b9e8083270c0858c3c80630274053402d8cde1524337802d05d60c8c337867518aa160c01086770cc219140188a591492290c26480410146286c08f88810e760fb41978a3528ee3102020c66f148619dc5248a59064600843228041146a1b8c05593cc808319bc33a8c550b06198444440318cde19d42628c54805b19bc33a8c550b06008433b8645141a2d545b78b5f00ba08c43018b4b005a1b8c041402d96aa0e8c04040218cde19dc0b74019804a006200fc01f074a4cc433b83bd003a310a00fc01d074a007c1d786990122310a00fc3a503ce13a200ec0030cde03542ee80030d0a000c29e853f00ba007404686a10136048c522401d8bb6000c331800b0a7e017400384310872110c21f866f069e0ef484d865b02ea17c493d935d23f60f0403483a70d2e09d48368277003e0072005c00b0bb6002c33a86210d320eec1d2839720520ef48ba8fed00020104100934300ba07d4010802d00aa15ac5ea402183ea00840c48b7918b6272c5cf852f0832493a010c05d03ea00842b590c524123b3c01892048043017435089c3004230f49db846a808319d43108699074a40a4210908c807f2d7c5528639185d00c6714828d1b8d00b65a58be7051a268a010c4110135004617d85408017004400585de8023000c33780d500061a14008834f0cde0ef434b83c08023000c32d800b0bc21ba41a78663074e48441dd8fed16ca110c21c88c7213614fc00884ab1fee007c046805d0ce23b3a00fc05d02ea001c120927b038a47ec68c806904e60b6413a8d991b3e365c0ed83d10ef5004600186e924220d3c1d38fed00160eec29f909b08862d9433181e701ae080409b801100ba001c00e827500d1007609b8d2b03b60ce2008c137011a088402e864a8017000400580c101ee080407e80f100224f4c1cf82890bba31541758377000e080c00f8d7b0039007e000837705d6001c08d860528c60ae416983c1072e007c2ae80250866019a00fc22b01c60004a31856909d615ac08a40118d2e004200eca3705d900462ee800b01fa310a005d11f0016189400e400b8cba027c3d593d30e4a0632000c03106c204cc0258011045602d42038467004218348eb801f0016025c32e85a10bb200b41fd86531282110c21a93dd244204144019081062643741dc80071f723ecc03283cd008e0002018d063003e04cc1b081131e85007e04b81330096004433d8523003e163c88f8021047601446d9865d089a014a010c2ab0095007e291804b184a1764099804b0022007c05a860d23ae025c32e803f0ca6488484083130042437200fc00b0266012c008865d047608f42ec8435069e16ac1c2832d255600c2005c133009600440058041003e309401085d9069d008618a9188803f0d840108133003d00861b0804b0022010405a8d9100d6002c1d4860d23ae416425284af088a148c905802080d7012c1fd80b48083002c099804b0022518c3068041016a4204169848500e5010633d908f026608ac094800b0096004411d860d062e025c099865d0a4601042c780511eca1024029c659065a45bc1ff84fe80a30044012922480830044025823b0c1a0ea41d38133184a4c6416785711ff1002e33d8c430016004418a8313012e1a64989804b0ae617645e0400b812e002c33d90271fad00fe33d80a901690046025807b002204cc0058d91228e019c02e867b0d3a2704951807520c5008633d813a8023012c005807b1b220044010812f0c1610142b18637080601aa010c011009601ec6c891a50042434c23240218266012c04b865d001616ac07c40118096447c03d8d91012e19740058011074a1a642bf90090722195c0578021007e20f486185b10986122a010c3a5012e002c05c8dbe8023012c155807b00960044005865d012e163c3058ff1098e3794223822b00ba019c88180d8802301ec025911f00fe00442b184031f86015c0298e47087e0082008c04b0b1e025c32e800b01f2012c2c7807b1b22025c30580f500fe08ac126911f007e137c06080bf0062013426080510082146433d83770021014633d852305d6014203fc04b0b1e025c32e91a70cb101ee005807f0266012c05a8c09209e448c03385d900f6132c34e816a80ff04cc02580b50456025c32e80fb06c201fa07dd1a5047e148c61284d31fe203ec12384fe81f3469407c407b816a08ac33d90630b7e26a439e807a81f321fc07c917a826704cc04bc67b012d02461df809081db03b46da4133a17e11d200fc22b00a1002e00f800b1b6904be61283611e861fcc4e0878f0cf61ea4951916d20c501fe71f807e80171974099800b0b5e3502005c12f0cf6002c2b58540801704bc09b867b0a6a002c1b083771cfd002e097869d0016418a099c65d222202d2097d20f241602d2094c36100a301447a1412382d620dc235411f8cd2097208ec16b099204ac43890a2820304044f4411b95a2094c4fd4115954e2ccc5c693cd170d044e3f99043213a485a088c44b0f19042e0969252820f2aac5d385dd174a041c2ed8ba2820f2e8402e8b3515b20da450e410380ba40da080cae1158100ae1b5837b005503ee02b930080ff01fc591921681f3413c8d284e48043))) (q (q (ReplayFast.packedGroup 6 0x331c89486bb0ed6438412f8cc908f6331201ec04b0cb60024016869f007600e42da8dff28b500ee2da8009008231bc6568cb9032a18c465b85c7197900b6016803b18de09d4656403b84f63942016c03518e632c41388cc08027012c2da865d0cb6004c00480350d3e00b4658869b14f100b62da863100be31bc6568cbd032a171c65b40138012010401a8c7d1996338465c945304ea0c64a2d40098cba196c2ef80130082197432d85cd001209040168c7d18de172464086310b120234137822d157100b62e680090026010401d85c90cb619745e483b1048216d421c802d007a18c465e8d0504f600e453c804719fe149c1a640478cbe260c4f6403d8cb6023402e827b177500b66818cfb19720b7413d803901221aec360876b0e72501c0168d0108f6323a01dc65d0b9a002412080130082172403480470b6a00ec67f8cf9197a097c87d8090807718c4046827b196e00ec65a4009802616d402080350d1200242e48c8100a631f463c8c770077097c3b887af0c3900260098041001233ec2e48cff0c62023413d806b196d00262e482a7002616d4020865d00c201a401e8cf90076097c3b687730d8e1b0c8c180911922002465e403d80261a2c32e865b0d1218c42c4808d00ba09ec02a8cb319d200240328c8b007a049404940698cb601741bb8cee80c300d4344805380a601a2009c041006a1a2467085cd19be004c0308069a8020b32030c0350082173466f8ce1002632c402fc65d0cb60142009c0350cba196c029948f0012090466e803319120a9c009405380b6523a020c43f094a017c32e865b008232ec21780750bbd0106020806900be00d4041842f086e011c029807b00c201cc35d807f19624504656407f806a0244660827100fd01ce01a8689059a1dac837808900e6196c13d80e50122516c04086c1198a32fc39c92750552033c28286a1184a2aca044c035196232b465782751dd901ee03d86bb0ed641bc0448035012e01ce66f8cc119ba0f341388072812f09eca2d8081198a0f3420984a10d2e333a029c05f00d20104041842f086e011c029821f20ed01ee01a817719520244653406181fe250a029c2f9086e00d434482cd00c21aec03d8177006a1a2c32e865b0d120244654805d03ca3fe453c80531791024613d93c880c310dc3b5808900c2334c66a83cd0826128434b8cd6811332dc65a83cd0826128434b8cbc80c31dac03080350422022466f8cdd079a49d407385050a1604149838ca28113196c13d80e505ae0aa403b86c10e724a7c18540838b6a012a020c0690cb619742ef805f18de31fc3248041061e42f44234081806a337ca2d8cc680d310fc02f806900f7196c02e8bba80d3012c01a864500d231cc03d826d1b5e31c203dc069086e31dc025842f18f200d463980750b6a01ec638945b0e2a1dcc606927480f719146d74069885e012c2da80350cb600e40348cdf19e609ec07280770d7641bca2d8cc70b9233fc08c8cd501120bcc7f683c5179101a621b8039009610bc03a85b5006a01a466e827b01ca01dc35d876b20de516c66285c919f2303420b40698b6a00d41e6807b19b602041388cc10b9233940bb8ca9010601a413f8173192d020e174803501d2077c0b88ca3192e04348894081807216d401a807f0d761dac837841300e6128466085c919c901fe01a807702ee01a4654817104fe325a03dc3cd007216d413d80e500ee1aec3b58c0d082901d62da803518fe338c67e8437007209ec0728cf700ee0f3435d876b20de104c2508d050b923334039c20f016d01a601a80e501b63222023c06918ee011c637406b806a19743448217280243f4120405f8cb60ddc02e806b19d2016c01a865d0cbe1a2412085f12322102c23f805e80d700d432e865b0cbe017466c8c750076177c217843f0b6a33ac678806b000e09d48a086bb0ed649d4282852480d71a2c344806502e200f2034c03b007232d2032c057291d010632e865b0cbe03ac2928c0d046223846174035808200d407e90cf041100d602e80350cb6197c1df869480831a2c32f80690082419c49840418cb60ddc02e803500820192034c65f026e0174345865b0d1201a41bb803c80d3197432d865f06cd010663a8cab0d16197c344804102d207a401e810d01610196655868b0d1231d40208169227a00f202ac65b06ed00d602e803480a7124c06640418082329201ac0351ea20a8432e865b0482000453c8bba806b196c029803500022d02029c0530d12012c32382ef22c6098434b92a8806b014c3f68689063a0a9c867865b06ea0dac025864519ce1a642b5839927763f643108cab27aa458c67781d9291209846458061000e00d4172834108461fec6528ced0a2a067422240538cb60dd41b5865d048232cc028c00114f1012e32d8aa8808331d40ae8caa806329e4649402d81be0abc185400180023f22002c005000219bc5e4401f803e3d72010c01f2649001633780050b121644002c66f0cea315401086770ca200b4025805100a6309c5b78a590c522acc0208be700aa11ac002803118b23b4430a8587274230f2020c66f04fa2dbc3228bbd2076010202ac66f0cee309c13e883680a71a8402540518cde4a8a025c66f182600b4337867518aa008433b86610ca202345bc8c3706461324025805118ce161c3ea87e50fd2190c3e687490f2a) (ReplayFast.packedGroup 6 0x16fc0148f5b089201a200fc35b0b7d002e5e48081011a002c05c801f00ea0c9406c87410e761eec3a792b300fa165433a86210d320e5c1c08289288e115c346802f006a01b421488f309f6028200fc06b098a178c03e400b810208b40498605001601d407b806b010e4b6c3a0872d056e0bfc00f400b810208b403d809301b21d043a1872d0efe1bf40058095010e02b404782b5051244ec22384710afa15dca418dfd007a4a8204ac3250c0a01ec8bc803701ce495495040778b0e407444d4069812e024c034809501b601da07ec0fd179102c6058808281fb012c00d40fb895a37da07cc1ff156103de5e4917901eb00148a140f1813a03be350809e81db0f2401b80f30a6d0126031804881d7150c0d140678ada019a074c55700cd039e2b0806681cb157403340e382be062a06fc05d03dd036e02e87b881b3017497340d580ba22d2006c05d0019033e02e8882808b01144d840cd823a26ca05fc233213a1d0439d87cf0e9e0c9425f40bd8ad6019a000c00128a902e600085488073000401c403f800200fa015c001005502de000915c814b000405240b580021152024c001009102c60008206815f000421940ab80023652054c001126d029e000906a814700045e140a18002227a04fc001186d02760008c26812f000454b409580022bca049c00117dd02460008be6811300044e140878002272a041c00114b102060008abe80ff0004559407b8002316a03cc00116dd01de0008b8280eb00045cf407380022a22035c00116f101a60008a3480cb0004506406389aa019a018c03100cd018609389070a524b1202fc53d0005016e02e882c80af08cc19b4055943e2b6c02d80570bb6015202dc5dd00af2eac34d8bac80ab2ea4118805d093e202c1918b36801300241b840538012075a023c00909c101160048f5680830024251403b80123f8a01ac009287d00be0049432805300249174011802214fc00192068023000401482fb0c1600441fc856309f602f404386531d8d00a68a38011008a011c0208029245614c2014d1470082019c0238011268600a430780348053011402e915d188236546e2913f0b7d009e004914c802300241fc91470602158c01385030022182c1bb8443087e05641ee9118802303b42b183f9004e140c8a38010804f082c0208027005e158c1fc914711d2013427d8029038602645e483771c2500a6017804100523fbc0844029808e01048a38feb0075009e1fc8563228e009c2488052804f04c402391470c1e014c0148895004d014e1eb804d80020042025c0090dc5011e00486e30002011c025804100ce451c02e80450bb20e7c1bb80070866080a025c0470ac6451c02282fb09c5011e2688530808b2c7c5b98c4f185e0a344e4403f807e2c22020d1e1007b000417d403b8012158c34784830f02491a01cc6fb0366061c6e2403780121a3a01ac3f507f2158c8a392a701420044043403381de23ea018c0091a8100b62af806680430024a3b401b86ee0082009c00508e90026004865d0d12004c02682412322086493240138012110c00981730002002401a865d0cb61a2465d8a7920ce0b4a009c0090d16197c0318689006a004c16980010cba196c0184013a0ce00260048041006a012c2da8013005a006c6398cd11982514c776906f0d7600d432e865f225201dc6588033006e49ec09c8c96803700b4009804b0b6a002402080350cba1a2401d824124f60a9c87e801b041a00e4a29804519960b64a2c870f20de1cdc35d830b076200f2022c03528a61a2432e824121fa083400d82a724f6196c34f85b50cbe01141d8804700ee00dc09c8c9500f206542e38c9a808f1aec360906f0e72516418582d7197d011632d8689006a197412090fd041a006c93d85b506d600f435d906f28b20dec003403d8cbe01dc01b8139280500e60098689006a197401d824121fa0834167865b005a1a7c02585b50012010463e8c710c62516464087150b8e1dcc023402d801201740168039135e197493d865f04ea1d2c64a817102ae33348658ca0807300d402e805519b1004e02080350cba196c00982410432430c15391910066016c02b803919c231cc6448cdd192e460c237894719be05c42188ce2807300e400982192322015c02d80330cba090415390c300960024020865b007a09d46658c87198a32548c1846f0d9e251c3c58cc702e23d2c2e384311a0900f60208013218608648c8805b0066197412082a70096196c63e8c6918ee460c23786cf128e1e2c63c8f4b0b8e320201cc0132186010410c919100b6015c019865d04820a9c02580090cb61a7c01c803d18fa31a463b8631230611bc64089470b8e31e201ec65b0cbe00f46478c9d0876000404a403d8b6a18c401e8cc519f206542e38cf4807b16d40a486bb0d7a1dac363825f230632442e38c8c807300d46708c73191233740228148802700d401d8cb1001233041078c7300720104a298ce10cb600b434f804b0b6a197c00982a72252096c19e86bb0d7a1dac837870504b224e4a2e869b0646171c5218cdf069a097c3f3866d09920f4c830403b8cb60024016869f009616d402080350d1200ec01e8c7d18e218c4a2d8c810e2a004c2e3877305a6011e63c940704be31ea01ec04b0cb60024016869f007616d402080350d12514c01e8ccb0c62333c00985c705a6)) (q (ReplayFast.packedGroup 6 0x6c00a8019002600ac0018523002e021404580c5018e032448088ed119a00940048325003d005e000866f073a0ea400b8035003a0f240339058802f0004337839d072e008c00d802b0032004c36d80170006148c81e87970e8a00e2011c0170036005400c801300562e145e78035030e01742e2401780360064002818e802b017400c8013000a00ac00a801b133220dc4d640158002017c00a8005002d00862ee800080371a8400a40178d4226ea00ac01900260014235805d002a000401580030a46006402f80cc802b000400a805d00560064009846b064a05ac0018523025a4ee43a1879509de132402f85db002e033c24f40178002017c2ee8c1e802b000400c801308d600ac002816b0006148c4b0812d00ba4ee43a1879509de132402f8a44800b00040158019000a0804337801d17f2165c6c885671f42289c1ce908d072e0054810846b002e2ab4625828b00ba01645534017800200640b5802b002e0174963805f153d005e000801902d600ac001852304661f5c03340158002001400e8fa11b22165c5fc802b0006148c00a80170d421b6c0594017803235f4350802b00322e1454e8293182100560008005003200742b38a270cde080400783eb002e419c1de8d910b2e176c331824102ea06ba007c001087e000a002c001001e001402f83c307920bbc86d90ed063603cc0e6919501cd003e002800f01da0732007c001210e0f2418a800300ba1a0484684ab0032004c02f83f70d1a10e42ee802107860e5c00d80270242071c68b874b0002017c015801905a20a24553846b164e2df48158b7e800b001400c8012800b000402f91f1030200841e183c9072e00ac001805d0bba110c007831501e6090400a868d03a204842e2846b01c6009c1bf800514da00b425c823317a10056000805f0006110c8f8912b037e0562007c001000610e402f83c307920bbc84381eb001e01748f881810636035c2558015006e06fc00d40158002017c01083c3072e0f2401580190d1a0b1c0e88d19024217145938b7d002a2dfa010c00107860f2417780190006159c010804b144e00bc0f584c1063600a404c912b021e008c07580e9091500be1e183c905de008480d831a805b090402e802b003200540a380331d5100ae015802d01361a84578402d80021774027802f0b2200b41f68b1c805b000401880190006148c57e84c902223922013c443087e009a015c001005a00847d086df0ace00ac2ee804b0062164458e8ad714ee0a2c0c88acf028e19bc36b824104de3a92018c02b0ea100be00c859115f900b60158019013601742c88b0715fa26040fc8061159d00ae02f8000804f0004368868521fd006e00086a900050066000853f0005005e24584ab21190056000866d028e0c8c02e80030a4604ac7ce86e70e9205fc8d88348802318fc1e5400b9fc20002002c08d04622e6a000c001002200149a040098c1e475c82c9158800b0bac0028001001203f407080211b22010405580150171002600b800b001200141758bc9265613449429313266201f400d806f003200fa00dcfab23ee01c200bd2a30012038407880bd02560bac85187430f2a20742aa808880174a8c00482eb0016022404e801708d6155405e401781ea00aa005c0010c164a8c09582eb001600ac01b802d103a1e343cb902f0e8a4d540c092e32011002e95185330256002417580e10d420cec05e809e80134a8c00080090c1614141758005106e038499592c7006e4c4c1908e0d232a00b2004c2eb254620dc00280e102560bac05c928d0f2e1d1402b850500022f24055932b09a200d400b802f01a24372000c0010d4202d4004800b0036162441b92a08017002c05a801b0016162419280092542027c00092550179002e35080008013000400480ef2682002c00080b70d420a34035400b8036000400480af00621d043dd80630aca013427d83eb26821a8419282eb07fe02e40058027128a16fa018c2eb00124d0402680492145000603d8045008e518c00d809b064a010c2df809100a201f430a858700a605ac0008449099601dc03c40018c1a026c2df8031000200ec03c405380123754072809d09520222028c5d9008f006c04d80430b7e02e406f8082808b010c2df801b013601fc06d808280872f24058860900360df40218853008a011c9f5404381360144041807d013601e41cf804280a3006c05c80b100a20024051805b01050146192804500fa033c041401b81c2006c5e4403b81aa020a01cc05d0661005e304806f002e00da01ac02d007500be98991948053030c06080bb01f24662012c60f005a123a00cc0fd0031007e11580dc80332f2400c806b00124a849a080a7000a11d405e83510196494a00cc6a10161005605f85be8017162405c80a90016007a004c4d3002a002429c8896802b00240908015004a01f400c80b90b06005405c80510b4a1efc3a280288033005403e80090242009417a947d0d1a03949a080a5005e006401a886100e608b4032403580ba0cda017c0110b1e28dc76390c1209e44ec07d93d2803300240908015004a004439f8bc9015617a405b8019011e00e2014c0b901564d041198029066a1a841918078805302e40548589257a01aa004c539239e039426991d10eba0094008801505d6177c1818679234621b40048053022e11dc2ca837700a2) (q (ReplayFast.packedGroup 3 0x26c0b580190a46116411880210011003650188e51489000e008800b007a017400c85230d4a005c00a8003000e0084946812b001a004a003c05d0006002c29180d280030004394400380060004003400996ce002460f4011811a1a8435180108007000c080401b80060dca000c6630001006629e8000802f000c02a40158006041a009c003167900460018a22801f000c59d40058bb60002001c00100061a14002400d8f261eec0084009a5ae212a002c0010012006c00c80050006176c02e85dd088604dc0c78663011a0904695800704e2394a004c0010012119c00e80050032000c02f844307ee0032004c001001e) (ReplayFast.packedGroup 1 0x6c0028003001600f40b580190002005c003800e8003002c01e816b0136017400c800d0012026c24f800116ad0026005803d00b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30382 : (runProg 6 (evenMask 217) (s30382,get4 s30382 0) p30382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h100 h111 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30382 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,(R (R Z5094 u84 84) u91 91),Z798,Z798⟩,⟨(R u100 Z1753 100),(R Z5768 u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2770 u125 125),Z6955,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4276 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u52 52),(R Z5213 u91 91),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1965,Z6026,Z1965,Z1965⟩,⟨(R u116 Z3105 116),Z7136,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4580 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,(R (R Z5383 u90 90) u112 112),Z1191,Z1191⟩,⟨Z2187,Z6654,Z2187,Z2187⟩,⟨Z3469,Z7322,Z3469,Z3469⟩⟩,⟨⟨Z599,(R (R Z4949 u90 90) u120 120),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z5537,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z6814,Z2507,Z2507⟩,⟨Z3677,Z7591,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z5119 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1797 100),(R Z5797 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2862 127),Z7040,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z292,(R Z4318 u91 91),Z292,Z292⟩,⟨Z1073,Z5279,Z1073,Z1073⟩,⟨(R u7 Z1996 7),Z6182,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7198,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z440,Z4643,Z440,Z440⟩,⟨Z1235,(R (R Z5409 u90 90) u120 120),Z1235,Z1235⟩,⟨Z2239,Z6733,Z2239,Z2239⟩,⟨Z3519,Z7415,Z3519,Z3519⟩⟩,⟨⟨Z649,Z5007,Z649,Z649⟩,⟨Z1581,Z5611,Z1581,Z1581⟩,⟨Z2560,Z6852,Z2560,Z2560⟩,⟨Z3724,Z7691,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4149 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5154 u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5826,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u57 Z2947 57),Z7072,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4379,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1112,(R (R Z5314 u90 90) u91 91),Z1112,Z1112⟩,⟨(R u100 Z2057 100),Z6406,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z497 12),(R Z4699 u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1358,(R Z5441 u91 91),Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u112 112),Z6759,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3568,Z7492,Z3568,Z3568⟩⟩,⟨⟨Z687,(R (R Z5039 u112 112) u120 120),Z687,Z687⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5636 u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2642 116),Z6893,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4192 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R Z5183 u84 84),Z956,Z956⟩,⟨Z1921,(R Z5860 u120 120),Z1921,Z1921⟩,⟨Z3018,Z7097,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4458 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5347 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,Z7279,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4914 u84 84) u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u12 Z1404 12),(R (R Z5481 u91 91) u112 112),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u126 Z2384 126),Z6789,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3620,Z7535,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5070 u84 84) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R Z5733 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,Z6919,Z2719,Z2719⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4052 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R (R Z5098 u84 84) u91 91),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1758,(R Z5772 u112 112),Z1758,Z1758⟩,⟨(R u126 Z2807 126),Z6976,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5220 u91 91),Z1023,Z1023⟩,⟨Z1971,Z6058,Z1971,Z1971⟩,⟨(R u126 Z3204 126),Z7148,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4595 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1200,(R Z5388 u90 90),Z1200,Z1200⟩,⟨Z2193,Z6715,Z2193,Z2193⟩,⟨Z3495,Z7347,Z3495,Z3495⟩⟩,⟨⟨Z620,(R Z4956 u91 91),Z620,Z620⟩,⟨Z1487,(R Z5552 u112 112),Z1487,Z1487⟩,⟨(R u57 Z2521 57),Z6825,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3694,Z7599,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4115,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z5138 u84 84),Z859,Z859⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5802,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 Z2869 127),Z7046,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z296,(R Z4332 u91 91),Z296,Z296⟩,⟨Z1077,(R Z5289 u120 120),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6306,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,Z7205,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z454 12),(R Z4655 u112 112),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u121 Z1279 121),(R Z5422 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2246 12),Z6737,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3527,Z7439,Z3527,Z3527⟩⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨(R u127 Z1589 127),Z5619,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6869,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3738,Z7723,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4154 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5163 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,(R Z5838 u112 112),Z1879,Z1879⟩,⟨(R u121 Z2952 121),Z7077,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4396 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R (R (R Z5320 u90 90) u91 91) u112 112),Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z6426,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z7251,Z3375,Z3375⟩⟩,⟨⟨Z519,(R Z4712 u120 120),Z519,Z519⟩,⟨Z1364,(R (R Z5461 u91 91) u120 120),Z1364,Z1364⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6766,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3574,Z7503,Z3574,Z3574⟩⟩,⟨⟨(R Z699 u94 94),Z5045,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5650 u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2646 116),Z6897,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4227 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5190 u84 84) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1925,Z5954,Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z7102,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4539,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5364 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2138,Z6538,Z2138,Z2138⟩,⟨Z3437,Z7294,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z557 12),(R Z4919 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u12 Z1410 12),(R (R Z5489 u91 91) u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2396 u112 112),Z6796,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3641,Z7563,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5075 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z5739,Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z6926,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4063 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z5105 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u36 36),(R Z5783 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2821 u120 120),Z6995,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z268,(R Z4290 u90 90),Z268,Z268⟩,⟨Z1049,(R Z5240 u112 112),Z1049,Z1049⟩,⟨Z1975,Z6098,Z1975,Z1975⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7182,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4604,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1207,(R (R Z5397 u90 90) u112 112),Z1207,Z1207⟩,⟨Z2219,Z6719,Z2219,Z2219⟩,⟨Z3503,Z7401,Z3503,Z3503⟩⟩,⟨⟨Z626,(R Z4961 u91 91),Z626,Z626⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5563 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6834,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z7619,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4128 u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z879,(R Z5144 u84 84),Z879,Z879⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5807,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2888,Z7057,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4343 u91 91) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5295 u112 112) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6358,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z7217,Z3326,Z3326⟩⟩,⟨⟨Z484,(R (R Z4664 u112 112) u120 120),Z484,Z484⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5428 u91 91) u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2254,Z6744,Z2254,Z2254⟩,⟨Z3534,Z7448,Z3534,Z3534⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5021,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,Z5626,Z1606,Z1606⟩,⟨(R u116 Z2602 116),Z6885,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3762,Z7743,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4164 u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R (R Z5172 u84 84) u112 112),Z924,Z924⟩,⟨Z1899,(R Z5843 u112 112),Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z7084,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4425,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R (R Z5325 u90 90) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),Z6450,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4723 u120 120),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1394,(R Z5468 u91 91),Z1394,Z1394⟩,⟨(R u111 Z2325 111),Z6780,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩,⟨⟨(R Z704 u94 94),(R Z5059 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),Z5719,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z6905,Z2656,Z2656⟩,Z3808⟩⟩,⟨⟨⟨Z141,(R Z4244 u120 120),Z141,Z141⟩,⟨Z973,(R Z5198 u90 90),Z973,Z973⟩,⟨(R (R Z1948 u46 46) u54 54),Z5978,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z7114,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4555,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R (R Z5370 u90 90) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6554,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3445,Z7302,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z561 12),Z4935,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u12 Z1414 12),(R (R Z5496 u91 91) u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6801,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3649,Z7578,Z3649,Z3649⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5080 u84 84) u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1735 u36 36),(R Z5754 u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2755,Z6933,Z2755,Z2755⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z5112 u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z5791,Z1791,Z1791⟩,⟨Z2848,Z7026,Z2848,Z2848⟩⟩,⟨⟨Z288,(R (R Z4303 u90 90) u120 120),Z288,Z288⟩,⟨Z1058,(R Z5270 u112 112),Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z6130,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7192,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4623 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5401 u90 90) u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2230,Z6726,Z2230,Z2230⟩,⟨Z3509,Z7406,Z3509,Z3509⟩⟩,⟨⟨Z635,(R Z4976 u120 120),Z635,Z635⟩,⟨Z1556,(R Z5570 u112 112),Z1556,Z1556⟩,⟨(R u121 Z2548 121),Z6842,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,Z7638,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4138 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z887,(R Z5149 u84 84),Z887,Z887⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5817 u112 112),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u57 Z2940 57),Z7064,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4360 u91 91) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5300 u120 120),Z1103,Z1103⟩,⟨Z2044,Z6382,Z2044,Z2044⟩,⟨Z3341,Z7222,Z3341,Z3341⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4683 u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1346,(R Z5435 u91 91),Z1346,Z1346⟩,⟨(R u100 Z2270 100),Z6753,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3550,Z7485,Z3550,Z3550⟩⟩,⟨⟨Z680,Z5025,Z680,Z680⟩,⟨Z1637,(R Z5632 u112 112),Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z6889,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3778,Z7750,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4176 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,(R (R Z5176 u84 84) u112 112),Z940,Z940⟩,⟨Z1905,(R Z5848 u112 112),Z1905,Z1905⟩,⟨(R (R u121 Z2964 121) u125 125),Z7088,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z334,Z4439,Z334,Z334⟩,⟨(R u7 Z1135 7),(R Z5342 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6494,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z7267,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z4906 u84 84) u91 91),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1398,(R Z5475 u91 91),Z1398,Z1398⟩,⟨Z2339,Z6785,Z2339,Z2339⟩,⟨Z3609,Z7518,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5066 u84 84) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5727,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6911,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4263 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z981,(R Z5206 u90 90),Z981,Z981⟩,⟨Z1956,Z6002,Z1956,Z1956⟩,⟨(R u121 Z3058 121),Z7129,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4563 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5376 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z6626,Z2180,Z2180⟩,⟨Z3451,Z7309,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z565 12),(R Z4943 u90 90),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5506 u91 91) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2472,Z6808,Z2472,Z2472⟩,⟨Z3665,Z7587,Z3665,Z3665⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1749 100),Z5759,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2764,Z6940,Z2764,Z2764⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3903 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R (R Z5095 u84 84) u91 91) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1755,(R Z5769 u112 112),Z1755,Z1755⟩,⟨(R Z2771 u125 125),Z6961,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4278 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z994 u52 52),(R (R Z5215 u91 91) u112 112),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1966,Z6030,Z1966,Z1966⟩,⟨(R u116 Z3106 116),Z7141,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z386,Z4583,Z386,Z386⟩,⟨Z1193,(R Z5384 u90 90),Z1193,Z1193⟩,⟨Z2188,Z6686,Z2188,Z2188⟩,⟨Z3472,Z7326,Z3472,Z3472⟩⟩,⟨⟨Z603,(R Z4950 u90 90),Z603,Z603⟩,⟨(R (R Z1470 u30 30) u61 61),Z5540,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6817,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,Z7592,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4091,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z5120 u84 84) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1799 100),(R Z5798 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2865 127),Z7041,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z293,(R Z4319 u91 91),Z293,Z293⟩,⟨Z1074,Z5280,Z1074,Z1074⟩,⟨(R u71 Z2007 71),Z6190,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7202,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4650 u112 112),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u57 Z1239 57),(R (R Z5412 u90 90) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6734,Z2242,Z2242⟩,⟨Z3521,Z7417,Z3521,Z3521⟩⟩,⟨⟨Z651,Z5010,Z651,Z651⟩,⟨Z1582,Z5612,Z1582,Z1582⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6857,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3733,Z7692,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4150 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),(R Z5155 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5830,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7073,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4380,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R (R Z5316 u90 90) u91 91),Z1114,Z1114⟩,⟨(R u100 Z2069 100),Z6410,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3359,Z7243,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z499 12),(R Z4700 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1359,(R (R Z5457 u91 91) u112 112),Z1359,Z1359⟩,⟨Z2295,Z6760,Z2295,Z2295⟩,⟨Z3569,Z7494,Z3569,Z3569⟩⟩,⟨⟨Z689,(R Z5040 u112 112),Z689,Z689⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5640 u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2643 116),Z6894,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5184 u84 84) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1922,(R Z5863 u120 120),Z1922,Z1922⟩,⟨(R u57 Z3020 57),Z7098,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4459 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R Z5349 u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6518,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,Z7283,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z554 12),(R Z4915 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1406 12),(R Z5482 u91 91),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u126 Z2391 126),Z6793,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,Z7542,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z736 71),(R Z5071 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R Z5734 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z6920,Z2735,Z2735⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4058 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5099 u84 84) u91 91) u120 120),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1763,(R Z5776 u120 120),Z1763,Z1763⟩,⟨(R u126 Z2815 126),Z6978,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4286 u90 90) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z5229,Z1032,Z1032⟩,⟨Z1972,Z6062,Z1972,Z1972⟩,⟨(R u126 Z3205 126),Z7154,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4596 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,(R (R Z5390 u90 90) u112 112),Z1203,Z1203⟩,⟨Z2198,Z6716,Z2198,Z2198⟩,⟨Z3498,Z7357,Z3498,Z3498⟩⟩,⟨⟨Z621,(R Z4957 u91 91),Z621,Z621⟩,⟨Z1490,Z5554,Z1490,Z1490⟩,⟨(R u57 Z2522 57),Z6829,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3696,Z7600,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4122 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z5140 u84 84),Z864,Z864⟩,⟨(R u100 Z1848 100),Z5803,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2874 u120 120),Z7049,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z297,(R Z4334 u91 91),Z297,Z297⟩,⟨Z1079,Z5290,Z1079,Z1079⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6310,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3319,Z7208,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z456 12),(R Z4659 u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1280 121),(R Z5423 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,Z6738,Z2248,Z2248⟩,⟨Z3530,Z7440,Z3530,Z3530⟩⟩,⟨⟨Z657,Z5016,Z657,Z657⟩,⟨(R u127 Z1594 127),(R Z5622 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u116 Z2590 116),Z6870,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3739,Z7735,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4160 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5165 u84 84) u112 112),Z917,Z917⟩,⟨Z1893,(R Z5839 u112 112),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z7078,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4411 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),(R (R Z5321 u90 90) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z6430,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,Z7252,Z3376,Z3376⟩⟩,⟨⟨Z532,Z4715,Z532,Z532⟩,⟨Z1365,(R Z5462 u91 91),Z1365,Z1365⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6768,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3577,Z7506,Z3577,Z3577⟩⟩,⟨⟨(R Z701 u94 94),(R Z5054 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,Z5711,Z1659,Z1659⟩,⟨(R u116 Z2647 116),Z6900,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4228 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u91 91),(R (R Z5193 u90 90) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,Z5958,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z7103,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4543 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5366 u90 90) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z6542,Z2151,Z2151⟩,⟨Z3439,Z7299,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z558 12),(R Z4921 u90 90),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u12 Z1411 12),(R (R Z5490 u91 91) u112 112),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6797,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3642,Z7567,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5077 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5740 u120 120),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),Z6927,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4064 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5107 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),(R Z5786 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2825,Z6996,Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z4291 u90 90),Z269,Z269⟩,⟨Z1053,Z5245,Z1053,Z1053⟩,⟨Z1976,Z6114,Z1976,Z1976⟩,⟨(R u127 Z3255 127),Z7184,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4608,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R (R Z5398 u90 90) u112 112),Z1210,Z1210⟩,⟨(R u111 Z2220 111),Z6720,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3505,Z7402,Z3505,Z3505⟩⟩,⟨⟨Z628,(R (R Z4963 u91 91) u120 120),Z628,Z628⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5566 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z6835,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z7623,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4130 u84 84) u91 91),Z35,Z35⟩,⟨Z882,(R (R Z5145 u84 84) u120 120),Z882,Z882⟩,⟨(R u100 Z1853 100),(R Z5808 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u64 Z2898 64),Z7060,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4344 u91 91) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5296 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6362,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3328,Z7219,Z3328,Z3328⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4666 u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1312 u58 58),(R Z5429 u91 91),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u12 Z2255 12),Z6749,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3545,Z7449,Z3545,Z3545⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5022 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,Z5627,Z1614,Z1614⟩,⟨Z2611,Z6886,Z2611,Z2611⟩,⟨Z3763,Z7744,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R (R Z5173 u84 84) u112 112),Z926,Z926⟩,⟨Z1900,(R (R Z5844 u112 112) u120 120),Z1900,Z1900⟩,⟨(R u121 Z2961 121),Z7085,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4427,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),(R Z5330 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z6462,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3384,Z7260,Z3384,Z3384⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4724 u120 120),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1395,(R (R Z5470 u91 91) u120 120),Z1395,Z1395⟩,⟨(R u111 Z2332 111),Z6782,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3594,Z7515,Z3594,Z3594⟩⟩,⟨⟨Z705,(R Z5062 u84 84),Z705,Z705⟩,⟨(R u1 Z1675 1),Z5720,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2657,Z6906,Z2657,Z2657⟩,Z3809⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4247,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z975,(R Z5199 u90 90),Z975,Z975⟩,⟨(R (R Z1949 u46 46) u54 54),Z5986,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3047 121),Z7118,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4556,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5371 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6574,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3446,Z7303,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z562 12),(R (R Z4937 u90 90) u91 91),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5497 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6802,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3651,Z7581,Z3651,Z3651⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u100 Z1740 100),Z5755,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2757,Z6936,Z2757,Z2757⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4083,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5113 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1792 100),(R Z5793 u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2849 u63 63),Z7037,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z289,(R (R Z4304 u90 90) u120 120),Z289,Z289⟩,⟨Z1067,Z5271,Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z6142,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7193,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4624 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5403 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u111 Z2232 111),Z6727,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3512,Z7407,Z3512,Z3512⟩⟩,⟨⟨Z644,Z4982,Z644,Z644⟩,⟨Z1574,(R Z5574 u120 120),Z1574,Z1574⟩,⟨(R u121 Z2550 121),Z6843,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3718,Z7639,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4139 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,(R (R Z5150 u84 84) u112 112),Z897,Z897⟩,⟨(R u100 Z1859 100),(R (R Z5820 u112 112) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2941 57),Z7068,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4363 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z5301,Z1105,Z1105⟩,⟨(R Z2052 u36 36),Z6386,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3351,Z7223,Z3351,Z3351⟩⟩,⟨⟨(R Z491 u90 90),(R Z4684 u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1347,(R (R Z5436 u91 91) u112 112),Z1347,Z1347⟩,⟨Z2271,Z6754,Z2271,Z2271⟩,⟨Z3563,Z7489,Z3563,Z3563⟩⟩,⟨⟨Z682,(R Z5026 u120 120),Z682,Z682⟩,⟨Z1638,(R Z5633 u112 112),Z1638,Z1638⟩,⟨(R Z2635 u52 52),Z6890,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3780,Z7754,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4178 u84 84) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,(R Z5178 u84 84),Z941,Z941⟩,⟨Z1914,(R (R Z5850 u112 112) u120 120),Z1914,Z1914⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7090,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4443 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5343 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z6498,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3390,Z7268,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z550 12),(R Z4907 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1399,(R Z5476 u91 91),Z1399,Z1399⟩,⟨(R Z2346 u125 125),Z6786,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3610,Z7525,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z716 7),(R Z5067 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5729 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6912,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3824⟩⟩,⟨⟨⟨Z194,(R Z4271 u90 90),Z194,Z194⟩,⟨Z982,(R Z5208 u91 91),Z982,Z982⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨Z3071,Z7131,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),(R Z4564 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5377 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z6634,Z2183,Z2183⟩,⟨Z3454,Z7314,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z4945 u90 90) u112 112),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5514 u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u64 Z2473 64),Z6811,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3668,Z7588,Z3668,Z3668⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5086 u84 84) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1750 100),(R Z5761 u112 112),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2766 u125 125),Z6941,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4049 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R (R Z5096 u84 84) u91 91),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1756,(R Z5770 u112 112),Z1756,Z1756⟩,⟨(R u126 Z2803 126),Z6965,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4280 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z995 u52 52),(R Z5216 u91 91),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨(R u116 Z3117 116),Z7146,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z387,Z4591,Z387,Z387⟩,⟨Z1195,(R Z5385 u90 90),Z1195,Z1195⟩,⟨Z2189,Z6698,Z2189,Z2189⟩,⟨Z3489,Z7328,Z3489,Z3489⟩⟩,⟨⟨Z606,(R Z4953 u91 91),Z606,Z606⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5548 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6818,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,Z7593,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4092,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z5124 u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,(R (R Z5799 u112 112) u120 120),Z1817,Z1817⟩,⟨(R u127 Z2866 127),Z7042,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z294,(R Z4330 u91 91),Z294,Z294⟩,⟨Z1075,Z5283,Z1075,Z1075⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6194,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7203,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4651 u112 112),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1242 57),(R (R Z5415 u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6735,Z2243,Z2243⟩,⟨Z3522,Z7418,Z3522,Z3522⟩⟩,⟨⟨Z652,Z5012,Z652,Z652⟩,⟨(R u127 Z1583 127),(R Z5614 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6858,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3735,Z7693,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4151 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5158 u84 84) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1866 100),Z5833,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2949 121),Z7074,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4384,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1115,(R (R Z5317 u90 90) u91 91),Z1115,Z1115⟩,⟨(R (R Z2080 u112 112) u120 120),Z6418,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3372,Z7244,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z500 12),Z4704,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1362,(R Z5458 u91 91),Z1362,Z1362⟩,⟨Z2313,Z6764,Z2313,Z2313⟩,⟨Z3570,Z7495,Z3570,Z3570⟩⟩,⟨⟨Z693,Z5042,Z693,Z693⟩,⟨(R (R Z1656 u94 94) u128 128),Z5641,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2644 116),Z6895,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4216,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5187 u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z5866 u120 120),Z1923,Z1923⟩,⟨(R u57 Z3021 57),Z7099,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4460 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5350 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,Z6530,Z2131,Z2131⟩,⟨Z3428,Z7289,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z555 12),(R Z4916 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u12 Z1408 12),(R Z5486 u91 91),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u126 Z2393 126),Z6794,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3633,Z7553,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),(R (R Z5735 u112 112) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6924,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4059 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z5100 u84 84) u91 91),Z811,Z811⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨(R u126 Z2816 126),Z6988,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,(R (R Z4287 u90 90) u112 112),Z247,Z247⟩,⟨Z1044,Z5231,Z1044,Z1044⟩,⟨Z1973,Z6074,Z1973,Z1973⟩,⟨(R u126 Z3207 126),Z7158,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4598,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R (R Z5394 u90 90) u120 120),Z1205,Z1205⟩,⟨Z2204,Z6717,Z2204,Z2204⟩,⟨Z3500,Z7398,Z3500,Z3500⟩⟩,⟨⟨Z624,(R (R Z4959 u91 91) u112 112),Z624,Z624⟩,⟨(R (R Z1495 u94 94) u125 125),Z5557,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z6832,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,Z7608,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4123 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,(R (R Z5141 u84 84) u112 112),Z875,Z875⟩,⟨(R u100 Z1849 100),(R Z5804 u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u64 Z2886 64),Z7054,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z298,(R Z4339 u91 91),Z298,Z298⟩,⟨Z1082,(R Z5292 u112 112),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6350,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z7211,Z3321,Z3321⟩⟩,⟨⟨Z459,(R (R Z4662 u112 112) u120 120),Z459,Z459⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5424 u91 91) u112 112),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u12 Z2249 12),Z6739,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3531,Z7445,Z3531,Z3531⟩⟩,⟨⟨Z663,(R Z5018 u120 120),Z663,Z663⟩,⟨(R u127 Z1595 127),Z5623,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u116 Z2598 116),Z6874,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3741,Z7736,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4162 u84 84) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z919,(R Z5166 u84 84),Z919,Z919⟩,⟨Z1894,(R (R Z5840 u112 112) u120 120),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z7082,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4412 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),(R (R Z5322 u90 90) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),Z6434,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3378,Z7253,Z3378,Z3378⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4716,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1366,(R (R Z5466 u91 91) u112 112),Z1366,Z1366⟩,⟨(R (R Z2320 u46 46) u61 61),Z6774,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,Z7508,Z3579,Z3579⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5057 u84 84) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z5712,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2649 116),Z6903,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4239,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R Z5194 u90 90),Z971,Z971⟩,⟨Z1931,Z5970,Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z7106,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4544 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5367 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6546,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3441,Z7300,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z559 12),Z4927,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1412,(R (R (R Z5491 u91 91) u112 112) u120 120),Z1412,Z1412⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6799,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3644,Z7568,Z3644,Z3644⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5078 u84 84) u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1729,(R Z5744 u120 120),Z1729,Z1729⟩,⟨Z2748,Z6928,Z2748,Z2748⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R Z5108 u84 84) u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1789 u36 36),(R Z5789 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2826,Z7016,Z2826,Z2826⟩⟩,⟨⟨Z270,(R Z4292 u90 90),Z270,Z270⟩,⟨Z1054,Z5262,Z1054,Z1054⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7188,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4612 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R (R Z5399 u90 90) u112 112),Z1222,Z1222⟩,⟨(R u111 Z2222 111),Z6723,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3506,Z7403,Z3506,Z3506⟩⟩,⟨⟨Z631,(R Z4964 u91 91),Z631,Z631⟩,⟨(R Z1499 u125 125),(R Z5567 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2544 121),Z6838,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3713,Z7633,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4131 u84 84) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R Z5146 u84 84),Z884,Z884⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5811 u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2901 u52 52) u54 54),Z7061,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4346 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5298,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨Z3337,Z7220,Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),(R Z4667 u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5433 u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2258 12),Z6750,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3546,Z7457,Z3546,Z3546⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5023,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u64 Z1616 64),(R Z5629 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2613,Z6887,Z2613,Z2613⟩,⟨Z3775,Z7748,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,(R (R Z5174 u84 84) u112 112),Z932,Z932⟩,⟨Z1902,(R Z5845 u112 112),Z1902,Z1902⟩,⟨(R u121 Z2962 121),Z7086,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4431,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R (R Z5333 u90 90) u112 112),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6466,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,Z7261,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z547 12),(R Z4904 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1396,(R Z5471 u91 91),Z1396,Z1396⟩,⟨(R u111 Z2334 111),Z6783,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3595,Z7516,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z707 7),(R Z5063 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1678 1),Z5723,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2665,Z6907,Z2665,Z2665⟩,Z3818⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4254 u90 90) u91 91),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z976,(R (R Z5201 u90 90) u112 112),Z976,Z976⟩,⟨Z1951,Z5990,Z1951,Z1951⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7123,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4559,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5373 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6602,Z2171,Z2171⟩,⟨Z3447,Z7307,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z563 12),(R Z4938 u90 90),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5500 u91 91) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R u111 Z2449 111) u112 112),Z6806,(R (R u111 Z2449 111) u112 112),(R (R u111 Z2449 111) u112 112)⟩,⟨Z3661,Z7582,Z3661,Z3661⟩⟩,⟨⟨Z758,(R (R Z5082 u84 84) u90 90),Z758,Z758⟩,⟨Z1743,Z5756,Z1743,Z1743⟩,⟨Z2758,Z6938,Z2758,Z2758⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5117 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),Z5794,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2850 u63 63),Z7038,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z290,(R Z4307 u90 90),Z290,Z290⟩,⟨Z1070,(R Z5274 u120 120),Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z6150,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7195,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4639 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5405 u90 90) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u111 Z2233 111),Z6731,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3515,Z7412,Z3515,Z3515⟩⟩,⟨⟨Z646,Z4989,Z646,Z646⟩,⟨(R Z1577 u63 63),(R Z5578 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2551 121),Z6844,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3719,Z7647,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4146 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R Z5151 u84 84),Z909,Z909⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5821 u112 112),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u57 Z2945 57),Z7069,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4364 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R Z5304 u120 120),Z1106,Z1106⟩,⟨(R Z2053 u36 36),Z6398,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3352,Z7227,Z3352,Z3352⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4687,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1349,(R Z5437 u91 91),Z1349,Z1349⟩,⟨(R u100 Z2276 100),Z6755,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3564,Z7490,Z3564,Z3564⟩⟩,⟨⟨Z683,Z5034,Z683,Z683⟩,⟨Z1640,(R Z5634 u112 112),Z1640,Z1640⟩,⟨(R Z2637 u52 52),Z6891,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3782,Z7759,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4180 u84 84) u120 120),Z87,Z87⟩,⟨Z942,(R (R Z5180 u84 84) u120 120),Z942,Z942⟩,⟨Z1919,(R Z5854 u120 120),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7091,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4450,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5344 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z6502,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3422,Z7274,Z3422,Z3422⟩⟩,⟨⟨(R u12 Z551 12),(R Z4911 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u12 Z1402 12),(R (R Z5478 u91 91) u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u126 Z2380 126),Z6787,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,Z7526,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z719 7),(R Z5068 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5730,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6913,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z984,(R Z5211 u91 91),Z984,Z984⟩,⟨Z1960,Z6010,Z1960,Z1960⟩,⟨(R u64 Z3090 64),Z7132,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4570,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R (R Z5379 u90 90) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z6638,Z2185,Z2185⟩,⟨Z3456,Z7316,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z567 12),(R Z4946 u90 90),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1447,Z5532,Z1447,Z1447⟩,⟨(R u64 Z2474 64),Z6812,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3670,Z7589,Z3670,Z3670⟩⟩,⟨⟨Z782,(R (R Z5088 u84 84) u91 91),Z782,Z782⟩,⟨(R u100 Z1751 100),(R Z5765 u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2767 u125 125),Z6942,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4051 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u112 112),(R (R Z5097 u84 84) u91 91),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1757,(R (R Z5771 u112 112) u120 120),Z1757,Z1757⟩,⟨(R u126 Z2806 126),Z6967,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z996 u52 52),(R Z5218 u91 91),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨(R Z3120 u128 128),Z7147,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4592,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R (R Z5387 u90 90) u120 120),Z1197,Z1197⟩,⟨Z2191,Z6713,Z2191,Z2191⟩,⟨Z3491,Z7337,Z3491,Z3491⟩⟩,⟨⟨Z609,(R Z4955 u91 91),Z609,Z609⟩,⟨Z1485,Z5549,Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z6819,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,Z7596,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4095 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z5125 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1846 100),(R Z5800 u112 112),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2868 127),Z7043,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z295,(R Z4331 u91 91),Z295,Z295⟩,⟨Z1076,(R Z5285 u112 112),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z6294,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z7204,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z453 12),(R Z4654 u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1248 57),(R Z5420 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6736,Z2245,Z2245⟩,⟨Z3524,Z7419,Z3524,Z3524⟩⟩,⟨⟨Z653,Z5013,Z653,Z653⟩,⟨(R u127 Z1588 127),Z5615,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6865,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3737,Z7696,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4152 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u90 90),(R (R Z5162 u84 84) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R Z5835 u120 120),Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z7075,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4388,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1118,(R (R Z5318 u90 90) u91 91),Z1118,Z1118⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z3373,Z7250,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z503 12),(R Z4711 u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1363,(R Z5459 u91 91),Z1363,Z1363⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6765,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3572,Z7497,Z3572,Z3572⟩⟩,⟨⟨Z696,(R Z5044 u120 120),Z696,Z696⟩,⟨(R Z1657 u128 128),(R Z5647 u120 120),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2645 116),Z6896,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4224,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5188 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1924,(R Z5869 u120 120),Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z7100,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4463,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5363 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨Z3433,Z7293,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z4918 u84 84) u120 120),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1409,(R (R Z5488 u91 91) u112 112),Z1409,Z1409⟩,⟨(R u126 Z2394 126),Z6795,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3635,Z7557,Z3635,Z3635⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5074 u84 84) u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u65 Z1704 65),(R Z5736 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6925,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5104 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,(R Z5780 u120 120),Z1779,Z1779⟩,⟨(R u126 Z2818 126),Z6993,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R (R Z4288 u90 90) u112 112),Z267,Z267⟩,⟨Z1046,(R Z5232 u120 120),Z1046,Z1046⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7163,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4602,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,(R Z5395 u90 90),Z1206,Z1206⟩,⟨(R Z2212 u47 47),Z6718,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3501,Z7400,Z3501,Z3501⟩⟩,⟨⟨Z625,(R Z4960 u91 91),Z625,Z625⟩,⟨(R (R Z1496 u94 94) u125 125),Z5561,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z6833,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3708,Z7614,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4126 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R Z5142 u84 84),Z877,Z877⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5805,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u64 Z2887 64),Z7055,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4342 u91 91) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,(R Z5294 u112 112),Z1088,Z1088⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6354,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3325,Z7216,Z3325,Z3325⟩⟩,⟨⟨Z473,(R (R Z4663 u112 112) u120 120),Z473,Z473⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5425 u91 91),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u12 Z2252 12),Z6740,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3533,Z7447,Z3533,Z3533⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5019,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1600 u91 91),(R Z5625 u112 112),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u116 Z2599 116),Z6884,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3756,Z7742,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4163 u84 84) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z921,(R (R Z5169 u84 84) u120 120),Z921,Z921⟩,⟨Z1897,(R Z5841 u112 112),Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z7083,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4415,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5324 u90 90) u91 91) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2100 57),Z6446,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3380,Z7256,Z3380,Z3380⟩⟩,⟨⟨(R Z541 u76 76),(R Z4722 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1367,(R Z5467 u91 91),Z1367,Z1367⟩,⟨(R u111 Z2323 111),Z6779,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3589,Z7512,Z3589,Z3589⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5058 u84 84) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5714 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z6904,Z2651,Z2651⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4243 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,(R Z5197 u90 90),Z972,Z972⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7108,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4547,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5368 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6550,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3443,Z7301,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z560 12),Z4931,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1413 12),(R (R Z5492 u91 91) u112 112),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6800,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3645,Z7574,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5079 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u36 36),(R Z5750 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2749,Z6932,Z2749,Z2749⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4071,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z5110 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),Z5790,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2828,Z7023,Z2828,Z2828⟩⟩,⟨⟨Z287,(R Z4300 u90 90),Z287,Z287⟩,⟨Z1056,Z5266,Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z6126,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7189,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4615,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z5400 u90 90) u112 112) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u111 Z2226 111),Z6725,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3508,Z7405,Z3508,Z3508⟩⟩,⟨⟨Z632,Z4970,Z632,Z632⟩,⟨Z1553,(R (R Z5569 u112 112) u120 120),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6841,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,Z7637,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4134 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z885,(R Z5148 u84 84),Z885,Z885⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5814 u120 120),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u57 Z2939 57),Z7063,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4358 u91 91) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5299,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2038,Z6374,Z2038,Z2038⟩,⟨Z3339,Z7221,Z3339,Z3339⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4668 u112 112),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5434 u91 91),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u12 Z2261 12),Z6751,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3547,Z7479,Z3547,Z3547⟩⟩,⟨⟨Z679,Z5024,Z679,Z679⟩,⟨(R u64 Z1626 64),Z5630,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,⟨Z3776,Z7749,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4172 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,(R (R (R Z5175 u84 84) u112 112) u120 120),Z938,Z938⟩,⟨Z1903,(R (R Z5847 u112 112) u120 120),Z1903,Z1903⟩,⟨(R u121 Z2963 121),Z7087,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4435,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R (R Z5337 u90 90) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6490,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,Z7266,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4905 u84 84) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1397 12),(R (R Z5474 u91 91) u112 112),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u111 Z2336 111),Z6784,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3596,Z7517,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z710 7),(R Z5064 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5726,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),Z6909,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3821⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4260 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z978,(R (R Z5205 u90 90) u120 120),Z978,Z978⟩,⟨Z1955,Z5998,Z1955,Z1955⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7124,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4560,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R (R Z5375 u90 90) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z6614,Z2177,Z2177⟩,⟨Z3449,Z7308,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z564 12),(R Z4941 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5504 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u64 Z2471 64),Z6807,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3663,Z7584,Z3663,Z3663⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5083 u84 84) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1746,(R Z5758 u120 120),Z1746,Z1746⟩,⟨Z2761,Z6939,Z2761,Z2761⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4087,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z5118 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1796 100),(R Z5796 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2851 u63 63),Z7039,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z291,(R Z4308 u90 90),Z291,Z291⟩,⟨Z1072,(R Z5278 u112 112),Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z6166,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7197,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z436,Z4642,Z436,Z436⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5406 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u111 Z2234 111),Z6732,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3517,Z7413,Z3517,Z3517⟩⟩,⟨⟨Z647,Z5006,Z647,Z647⟩,⟨(R Z1579 u63 63),(R Z5584 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2556,Z6847,Z2556,Z2556⟩,⟨Z3722,Z7648,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4147 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5152 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5825 u120 120),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u57 Z2946 57),Z7071,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4371,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5310 u120 120),Z1108,Z1108⟩,⟨(R Z2055 u36 36),Z6402,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3353,Z7234,Z3353,Z3353⟩⟩,⟨⟨Z493,(R Z4698 u120 120),Z493,Z493⟩,⟨Z1352,(R (R Z5440 u91 91) u120 120),Z1352,Z1352⟩,⟨(R u100 Z2282 100),Z6757,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3566,Z7491,Z3566,Z3566⟩⟩,⟨⟨Z685,(R Z5036 u112 112),Z685,Z685⟩,⟨Z1649,(R (R Z5635 u112 112) u120 120),Z1649,Z1649⟩,⟨(R u116 Z2640 116),Z6892,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3783,Z7765,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z88,(R Z4184 u84 84),Z88,Z88⟩,⟨Z943,(R Z5181 u84 84),Z943,Z943⟩,⟨Z1920,(R Z5857 u120 120),Z1920,Z1920⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7096,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4455,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z5345 u90 90) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z6506,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3424,Z7278,Z3424,Z3424⟩⟩,⟨⟨(R u12 Z552 12),(R Z4913 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1403,(R Z5479 u91 91),Z1403,Z1403⟩,⟨(R u126 Z2382 126),Z6788,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,Z7527,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z5069 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5732 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6918,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z987,(R Z5212 u91 91),Z987,Z987⟩,⟨Z1963,Z6014,Z1963,Z1963⟩,⟨(R (R Z3095 u52 52) u58 58),Z7133,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4579 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R Z5380 u90 90),Z1182,Z1182⟩,⟨Z2186,Z6650,Z2186,Z2186⟩,⟨Z3458,Z7321,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z569 12),(R Z4947 u90 90),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1461,Z5533,Z1461,Z1461⟩,⟨(R (R Z2476 u46 46) u47 47),Z6813,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3675,Z7590,Z3675,Z3675⟩⟩,⟨⟨Z787,(R (R Z5092 u84 84) u91 91),Z787,Z787⟩,⟨(R u100 Z1752 100),Z5766,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2769 u125 125),Z6953,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30382 ok30382)
