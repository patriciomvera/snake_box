import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s41823 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 972885278631592004) (lf 57349)) (node (lf 6375858207) (lf 1080983764853276683) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 8265096208204882935862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690034775) (lf 5534689831825006821388) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 79174032212100) (lf 3260741) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128487) (lf 1080973869248479256) (lf 57727649128487) (lf 57727649128487)) (node (lf 118760746303684) (lf 9150666034429723279432) (lf 118760746303684) (lf 118760746303684)) (node (lf 57731273252903) (lf 6493974571253223391252) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957257) (lf 3441009) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 112160655638556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434569) (lf 8412724223781565628506) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941677) (lf 972859989864153110) (lf 1941677) (lf 1941677))) (node (node (lf 48930482233365) (lf 131948911853579) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911211163) (lf 1117018059967332392) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 666607517010395144) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147479) (lf 972868785957175334) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1204357) (lf 3490073) (lf 1071975465952673872) (lf 1204357)) (node (lf 10625756950164884652048) (lf 1117019160754192486) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 109963645616186) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 5682272791614206427148) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3211601) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550791339) (lf 1117009263874179096) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 8412697194487219961932) (lf 14698537163) (lf 14698537163)) (node (lf 1108012517094375590) (lf 101165002719252) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8412724189696705167388) (lf 12550856883) (lf 12550856883)) (node (lf 5839151123) (lf 9150621013826612281444) (lf 5839151123) (lf 5839151123)) (node (lf 16175194319) (lf 999900282681540634) (lf 16175194319) (lf 16175194319))) (node (node (lf 120407060603027) (lf 100064618528822) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 8855337969871575646252) (lf 12819325111) (lf 12819325111)) (node (lf 136904298930377) (lf 6493974564656153624584) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754200477912) (lf 1071957878195994672) (lf 140754200477912) (lf 140754200477912)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 1026906483658555416) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 126456320278586) (lf 127007083520195) (lf 127007083520195)) (node (lf 1013431976714764448) (lf 828753600296828940) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7527046286980976582794) (lf 3211609) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686285) (lf 15435874328) (lf 11879686285) (lf 11879686285)) (node (lf 100344827939109294114897932) (lf 136353133035596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500738633) (lf 6493974572352735019030) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182981044251920580612) (lf 123154362794008) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091763) (lf 12482723880) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307530437) (lf 76974068989964) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312604388730732592) (lf 999900283084193824) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 18143888187405) (lf 12483387450) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248493729) (lf 1026915279752052780) (lf 17248493729) (lf 17248493729)) (node (lf 122610245066955) (lf 7305703361494888349704) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105565) (lf 104465953521726) (lf 2105565) (lf 2105565)))) (node (node (node (lf 188423) (lf 3178801) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 1008900880973791256) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 1008916274136924232) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859779) (lf 972854492306014220) (lf 1859779) (lf 1859779))) (node (node (lf 1433739) (lf 3514795) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 9150404801462079504412) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8855473099850629562452) (lf 5436465223) (lf 5436465223)) (node (lf 15235375275) (lf 855785094336987158) (lf 15235375275) (lf 15235375275))) (node (node (lf 84023517546404981246148614) (lf 1035913685262712860) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 1026937269984591912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470535) (lf 108859906195526) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 855785095410728998) (lf 811091) (lf 811091))) (node (node (lf 121506572181645) (lf 1117009264881107028) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 7822257256844736544822) (lf 13624729795) (lf 13624729795)) (node (lf 6510321693) (lf 882780299124572168) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 999917876880851032) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548869) (lf 3326223) (lf 972886377069412422) (lf 548869)) (node (lf 14966595743) (lf 14630871130) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 1026920777310191670) (lf 125907571876035) (lf 125907571876035)) (node (lf 105784551419033653416149022) (lf 6272559594774731063308) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 109960827576452) (lf 3227975) (lf 109960827576452) (lf 109960827576452)) (node (lf 1333122667058085896) (lf 112155958018072) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 118760746287240) (lf 8043735291414593568844) (lf 118760746287240) (lf 118760746287240)) (node (lf 108203214782563847118798886) (lf 7969714097152671875092) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731940489) (lf 3359091) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914660876304) (lf 8486457122796149047324) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192781) (lf 126458467762266) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 828750302701420570) (lf 15906676941) (lf 15906676941))) (node (node (lf 10330573011789929414664) (lf 327691) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104466155389082) (lf 15435874344) (lf 104466155389082) (lf 104466155389082)) (node (lf 48933972287513) (lf 5903633718300100444168) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986667575) (lf 1071957877793341482) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335431) (lf 3244315) (lf 1071975465952804952) (lf 1335431)) (node (lf 15100813471) (lf 1117024658312331376) (lf 15100813471) (lf 15100813471)) (node (lf 8412634141899923931268) (lf 112162668904506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332287299617) (lf 675616916899020812) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 86321394720901) (lf 3342673) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131661) (lf 126450683002904) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 8412724216084984234060) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755045) (lf 891794097059708948) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 125354795368476) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 136354743648356) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 891797395594592282) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073901723) (lf 1035927979182309430) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 8043699245025388494892) (lf 12819292319) (lf 12819292319)) (node (lf 136354006204616) (lf 7969714090555602108424) (lf 136354006204616) (lf 136354006204616)) (node (lf 140754200232120) (lf 891809490222497840) (lf 140754200232120) (lf 140754200232120)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 102258474024984) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 918844280918343752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214430691488) (lf 792710507210866700) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 647185) (lf 3359067) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 900805692213231644) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793849485) (lf 1080980466318360660) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642281) (lf 7969714098252183502870) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14295408787) (lf 126453166161944) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 1035937872303685672) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237829) (lf 82471627325462) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011731837104) (lf 7969885240535582031904) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85837127663781805736280084) (lf 13422362631) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750240546976) (lf 8412724198492798189612) (lf 140750240546976) (lf 140750240546976)) (node (lf 999920078253867210) (lf 855785093397463048) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249018081) (lf 999906881764573252) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 11543085080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 8412697192288196706376) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076773038304280644) (lf 6493929535256949604372) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1695879) (lf 3457381) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 102265050841116) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 136353669906516) (lf 6375989323) (lf 6375989323)) (node (lf 129757540335786) (lf 101165136936982) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 819742003734659206) (lf 10469212167) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515703) (lf 14227767336) (lf 1515703) (lf 1515703)) (node (lf 103367511405016791359471638) (lf 5460866824533992112136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 101166210482214) (lf 2023651) (lf 2023651))) (node (node (lf 990878240020267148) (lf 123154362794070) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 7822320307239519846454) (lf 15235375299) (lf 15235375299)) (node (lf 15101305051) (lf 891787498379329544) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 7453376422963449479230) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 972886378143219782) (lf 286731)) (node (lf 12819095703) (lf 1117015861950873696) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 8486511180285328752694) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025195727) (lf 7231790286609372577804) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 352267) (lf 3162443) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 1080976068271767576) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500821782538) (lf 8855392030659290234956) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 127008828350631) (lf 828753600833699860) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456905) (lf 3375481) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 1026906483659030556) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298487312) (lf 9150612004428334268512) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897103) (lf 828753601236353050) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 50031738740763) (lf 1080958476085461003) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 7527091331768779194412) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769369) (lf 7305586267904576503816) (lf 66526963769369) (lf 66526963769369)) (node (lf 136356019617974) (lf 93465468338218) (lf 136356019617974) (lf 136356019617974)))) (node (node (node (lf 1597579) (lf 3440925) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 16643981323) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 9150539925943575281722) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 7010456379322219577356) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 112711552868493) (lf 3473749) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532859376786292748) (lf 14630469656) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132727140421) (lf 123158993305676) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243913) (lf 972858890352525332) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013756563) (lf 9060024331) (lf 12013756563) (lf 12013756563)) (node (lf 12349489300) (lf 900814488306286632) (lf 12349489300) (lf 12349489300)) (node (lf 51133264076821) (lf 136355548954736) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856913457) (lf 6494001599448057430048) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8043618172539944263818) (lf 1116992772475125814) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819308721) (lf 9150503889449974857772) (lf 12819308721) (lf 12819308721)) (node (lf 52232909840411) (lf 7305658325498614562824) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007709) (lf 8191327243009885143088) (lf 1007709) (lf 1007709)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 1417349) (lf 123151745089560) (lf 1417349) (lf 1417349)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 6778806307) (lf 101164465651724) (lf 6778806307) (lf 6778806307))) (node (node (lf 647215) (lf 3244383) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1080949679992406044) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464516) (lf 119860995244116) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 108807751488355205487591464) (lf 7969741119849947774998) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14295408773) (lf 1105944) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 954875276826345512) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573217476) (lf 882796794684669990) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140753663525040) (lf 972865487422292000) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 88521223397517) (lf 981896878281670732) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 8855464070661142249516) (lf 4765294659) (lf 4765294659)) (node (lf 999919527894007962) (lf 972878683709308936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105569) (lf 999907981276201030) (lf 2105569) (lf 2105569)))) (node (node (node (lf 22541666164741) (lf 3244351) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875298467) (lf 1026922976333217816) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333810761) (lf 123158724870216) (lf 57730333810761) (lf 57730333810761)) (node (lf 13134604257418583777348) (lf 8191029990041315360788) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 7600842271574581133446) (lf 3309929) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 7822338307344378200092) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1117015860944044118) (lf 7449862223) (lf 7449862223)) (node (lf 7584194637) (lf 855766399552307222) (lf 7584194637) (lf 7584194637))) (node (node (lf 819742003734659206) (lf 109960223064104) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 704552) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 7305541231908302716936) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 1071957877524906022) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 126453166162006) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 8855337975369133785142) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305045) (lf 8781541966586139164680) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 972881980096708670) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548899) (lf 3227927) (lf 111057654382666) (lf 548899)) (node (lf 53328528777241) (lf 1080989264223535204) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111478853765) (lf 126456051843126) (lf 117111478853765) (lf 117111478853765)) (node (lf 123160269373598) (lf 7969660049559096819724) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 1400971) (lf 3391821) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 1008922871206674456) (lf 11611234467) (lf 11611234467)) (node (lf 120410282221763) (lf 1026932871938097228) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805189808295) (lf 792714905257377812) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (node (lf 1499315) (lf 8265123215508996046876) (lf 1499315) (lf 1499315)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 1648379043718479918) (lf 855785094605422618) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 87421711769747) (lf 837769595577647158) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732412989545260630046) (lf 8412553061706957799468) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 103972048137830297449857048) (lf 675614717875765256) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1693419988264583256) (lf 101166881570864) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 7158066364012550996100) (lf 3244321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 900805692213133336) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 9150593969139103825978) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490593) (lf 7010483400919983849484) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 112711552966797) (lf 3408215) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1117015860944044056) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 8855473095452583051340) (lf 59928551661581) (lf 59928551661581)) (node (lf 57731273269289) (lf 7010456384819777716246) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 46730922074131) (lf 109960223064088) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512784544503578662) (lf 11543085096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 747674512212148236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 792721502327144480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888236565) (lf 918836587893719098) (lf 18143888236565) (lf 18143888236565)) (node (lf 17248542897) (lf 8486457131592242069548) (lf 17248542897) (lf 17248542897)) (node (lf 122610379350219) (lf 747672311913824264) (lf 122610379350219) (lf 122610379350219)) (node (lf 892989) (lf 891817192172601406) (lf 892989) (lf 892989)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 327704) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8265096218100487585864) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789603) (lf 891789697402585100) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 8412490002516081475612) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 9150593983432754987092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906463915) (lf 765694407004733462) (lf 15906463915) (lf 15906463915))) (node (node (lf 47832447000599) (lf 954848892238331932) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 1080976068271767592) (lf 135802505322647) (lf 135802505322647)) (node (lf 990910679573102740) (lf 909834885123358788) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974899) (lf 765703203097755686) (lf 974899) (lf 974899))) (node (node (lf 121506572230797) (lf 13691347020) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 126455380754476) (lf 13356277955) (lf 13356277955)) (node (lf 6241869901) (lf 7305766411889671651336) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 111063023288394) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 109956934729752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 125357748158536) (lf 119310502125765) (lf 119310502125765)) (node (lf 129757741859012) (lf 828747003763834900) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 3288473613) (lf 3285391) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 8412634117704157593628) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972615) (lf 15435874390) (lf 14966972615) (lf 14966972615)) (node (lf 7315497005) (lf 909809595080851478) (lf 7315497005) (lf 7315497005))) (node (node (lf 18143619768329) (lf 125351036780555) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178115550791936065562) (lf 1117015860944044072) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348761) (lf 6124985639985762959368) (lf 53332287348761) (lf 53332287348761)) (node (lf 958565) (lf 7969903258232626429990) (lf 958565) (lf 958565))) (node (node (lf 4228112411) (lf 704523) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128261) (lf 8265060179407863906358) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832803997) (lf 74773770665992) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 891820485338775620) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 909835981749305414) (lf 90117)) (node (lf 10805829787) (lf 1117012563415990362) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943860034904068) (lf 8486457137089800208438) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690001999) (lf 5682263784414951669772) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 900799099506311300) (lf 3342661) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112241161) (lf 1117002666804314136) (lf 57727112241161) (lf 57727112241161)) (node (lf 972888033719779464) (lf 131954818023496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61029808365639) (lf 828750302298767380) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288604689) (lf 3457393) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 8043735265026314502172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192783) (lf 9150593986731289870426) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 999881587628425238) (lf 16175177957) (lf 16175177957))) (node (node (lf 48929945329673) (lf 131950724382760) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 15301640232) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769429) (lf 7969660047360073564168) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 7305703380186586021930) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335429) (lf 3522841) (lf 122052770775120) (lf 1335429)) (node (lf 10625756950164884619280) (lf 15436144742) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182341) (lf 7822338323837052616762) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018385) (lf 5903633720499123699724) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 80999653353768227677749252) (lf 3244369) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 14227767320) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 8486484170782192386124) (lf 14698504387) (lf 14698504387)) (node (lf 1108016365720617126) (lf 855765300040679444) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 9150593952646429409308) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 126459138850916) (lf 14698586323) (lf 14698586323)) (node (lf 16175194287) (lf 101165405372442) (lf 16175194287) (lf 16175194287))) (node (node (lf 120409073885339) (lf 981884783385329718) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 9150485875051465343020) (lf 12819325103) (lf 12819325103)) (node (lf 1117015867454554312) (lf 828750301493461000) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140754200477880) (lf 7305766433879904206896) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 1080949679992307736) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 131953878499386) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445746397716005191840) (lf 747674510937079820) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7527046286980775231620) (lf 3227993) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15906250925) (lf 1117024657037197336) (lf 15906250925) (lf 15906250925)) (node (lf 121509793849541) (lf 1008922871206690900) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500738601) (lf 828750302432985110) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10182981046450943836164) (lf 125353386082328) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 918844280247222312) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530389) (lf 972854493581082636) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107185) (lf 101165808025632) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 33537319477269) (lf 109960223178824) (lf 33537319477269) (lf 33537319477269)) (node (lf 17248428193) (lf 1116987273641639980) (lf 17248428193) (lf 17248428193)) (node (lf 122610245066907) (lf 7969786148149640167432) (lf 122610245066907) (lf 122610245066907)) (node (lf 1941725) (lf 1071961177267748926) (lf 1941725) (lf 1941725)))) (node (node (node (lf 319495) (lf 3211569) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 1026915279751708696) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 1080973869248593992) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859747) (lf 5682272796012252938260) (lf 1859747) (lf 1859747))) (node (node (lf 1695883) (lf 3375461) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 100066027552796) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 126458065109076) (lf 6376005711) (lf 6376005711)) (node (lf 130857723248842) (lf 891813891356016662) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 84023517546408279848181766) (lf 1080949681536499740) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 1035944469373550632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907527) (lf 118755510911056) (lf 65427317907527) (lf 65427317907527)) (node (lf 811059) (lf 882806693175001126) (lf 811059) (lf 811059))) (node (node (lf 720662262378037388) (lf 14228185172) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 8486340043499488362550) (lf 14161600707) (lf 14161600707)) (node (lf 6241820749) (lf 7969876220142187741192) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 118759604682840) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 999907975236288582) (lf 155655)) (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 12214517814) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913153249393756454942) (lf 6493920523659648335884) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 1333122667527872520) (lf 1008918473160097816) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 8191075026037589147668) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10805715085) (lf 3391859) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 8855392004271011168284) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 131956025983066) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 7010483408616565243930) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573015638421438472) (lf 1138728) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 102816283967642) (lf 1117024657037197352) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426865689) (lf 6124994647185017716744) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 7453376411968333201450) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 16107044875) (lf 10805813393) (lf 10805813393)) (node (lf 8412670170696942895236) (lf 8265096210403906191418) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 6125012663782550487052) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3375445) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538393350157) (lf 131948912230424) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921869) (lf 8486511192379956658252) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498697) (lf 909808493958610964) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 126454307012636) (lf 1515699) (lf 1515699)) (node (lf 14698569875) (lf 9150666050922397696102) (lf 14698569875) (lf 14698569875)) (node (lf 1080995317645164718) (lf 84669375315994) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120409073868947) (lf 1080963973643681803) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 8412634126500250615852) (lf 105015911309487) (lf 105015911309487)) (node (lf 136354476007624) (lf 8191075019440519381000) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007707) (lf 7969903263730184568880) (lf 1007707) (lf 1007707)))) (node (node (node (lf 10000343173) (lf 3424553) (lf 10000343173) (lf 10000343173)) (node (lf 1417379) (lf 109955994943512) (lf 1417379) (lf 1417379)) (node (lf 1035937878814244998) (lf 8043699260418551283784) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859683) (lf 855785093665898508) (lf 1859683) (lf 1859683))) (node (node (lf 385035) (lf 3391835) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 918820090991149084) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1117009263874195540) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 8191075027137100775446) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10537312389) (lf 131950455947288) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 1080973869248479272) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237781) (lf 87969185267744) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507124990128) (lf 891800694129475616) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85837127663780156267462668) (lf 13422878792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750240481440) (lf 8855446056262632734764) (lf 140750240481440) (lf 140750240481440)) (node (lf 999920078253867162) (lf 891813890416492552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105593) (lf 107764488405060) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1368199) (lf 3522871) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 1035927976698888216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120437257) (lf 9150566955237920948296) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604257418583777378) (lf 828744804740546580) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1433759) (lf 3506533) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 8486403079600620503068) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 14630469718) (lf 7449731147) (lf 7449731147)) (node (lf 130857051963562) (lf 1071957876451164182) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 86871553228934) (lf 10469212171) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711622839) (lf 123151745466408) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 5534653800828964536328) (lf 1777753) (lf 1777753)) (node (lf 2023635) (lf 972878685722574886) (lf 2023635) (lf 2023635))) (node (node (lf 990879889489035404) (lf 125353386082390) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8338874188302428700867) (lf 900819986804178998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853205) (lf 7969885227341442498568) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 891817185193279550) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 999907975907491910) (lf 548875)) (node (lf 14966579351) (lf 15033491552) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 9150593966940080570422) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025195679) (lf 7305577262904345001996) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 614411) (lf 3195211) (lf 614411) (lf 614411)) (node (lf 10994520702001000833034) (lf 1117004865827602456) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12175256455500754599946) (lf 9150539935839179931724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941383) (lf 7969741118750436147220) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 3408249) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 1080949679992782876) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 125359358771296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856897071) (lf 747682207518474266) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85231410240267290920763402) (lf 11543085063) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 8412535047308448284716) (lf 4094009373) (lf 4094009373)) (node (lf 66526426767385) (lf 675614716265152520) (lf 66526426767385) (lf 66526426767385)) (node (lf 2039929) (lf 972870984980430890) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 1008894837821505680) (lf 16644137080) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 47834058006599) (lf 116560715481146) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025212065) (lf 7231817308207136849932) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 95118293049477) (lf 3490133) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856059404) (lf 1026943867054456856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 8855464088253328293964) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454243881) (lf 5903651740395191353366) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161240211) (lf 9060401163) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1026915279751708712) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 666609718516678668) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 828753601639006240) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043618171440365453450) (lf 12214919222) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819308705) (lf 112161729380396) (lf 12819308705) (lf 12819308705)) (node (lf 104576584825608357357961290) (lf 747672310303211528) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007677) (lf 972874283515314224) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1155205) (lf 3195179) (lf 1155205) (lf 1155205)) (node (lf 1876141) (lf 125351036780568) (lf 1876141) (lf 1876141)) (node (lf 44535120453701) (lf 112163608428616) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023779) (lf 972878683977744396) (lf 15504023779) (lf 15504023779))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 10469310492) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 8412724220483030745172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 108807751488355205353373736) (lf 8191102048734865047574) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 954848892909928580) (lf 196619) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 1008918473160097832) (lf 100617327796375) (lf 100617327796375)) (node (lf 990910679573217428) (lf 91267720347686) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1007735) (lf 999887085186564128) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682651) (lf 1008918476045942860) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 9150611975841031946284) (lf 5033730115) (lf 5033730115)) (node (lf 1810525) (lf 999900281473581064) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 108864000032838) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852209157) (lf 3277119) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875364007) (lf 12482723864) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 8486529204579442917448) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676963) (lf 675621314945531924) (lf 15906676963) (lf 15906676963))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 918820091662532636) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 15033172054) (lf 13893198023) (lf 13893198023)) (node (lf 7584194605) (lf 891795194960723990) (lf 7584194605) (lf 7584194605))) (node (node (lf 18143619768341) (lf 116553870016523) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576115739) (lf 14630469672) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106603545) (lf 630578721601978376) (lf 48934106603545) (lf 48934106603545)) (node (lf 1728691) (lf 855775195645329446) (lf 1728691) (lf 1728691))) (node (node (lf 4228128799) (lf 131950455947350) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 9150485880549023481910) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305037) (lf 7969903241739952013320) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 891820483728162884) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 972888577166475338) (lf 77978150488493595035746308)) (node (lf 53328528744465) (lf 1117018061242564708) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907571875973) (lf 9150666024534118629430) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926708908190) (lf 8191020978444014092300) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 3457357) (lf 1663115) (lf 1663115)) (node (lf 12550774955) (lf 1026937269984591896) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 1080976068271849548) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365720846534) (lf 855785094202769428) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 8412697168098940895260) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 131956428636256) (lf 6107603027) (lf 6107603027)) (node (lf 13503521126143398363182) (lf 882806692369694746) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 102815008792731) (lf 900819990092513334) (lf 102815008792731) (lf 102815008792731)) (node (lf 1432179320012783646) (lf 9150422824656682041388) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123709622493385) (lf 828747002958528520) (lf 123709622493385) (lf 123709622493385)) (node (lf 1693419988130267224) (lf 972878686393663536) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 954848888546885656) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768226848774) (lf 123157785346106) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961569) (lf 7231844329804901122060) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 6346382602072256233604) (lf 3424599) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 15033171992) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947140) (lf 126457528238156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642341) (lf 8191048005539336503318) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46731190542357) (lf 112159246352408) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 1035927976698888232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974708232082422267924) (lf 855760903269236748) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510992464) (lf 855785095008075808) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 18143888236557) (lf 1080966172666970123) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248542881) (lf 8855392013067104190508) (lf 17248542881) (lf 17248542881)) (node (lf 122610379350171) (lf 828755799051681800) (lf 122610379350171) (lf 122610379350171)) (node (lf 761917) (lf 909831590682116158) (lf 761917) (lf 761917)))) (node (node (node (lf 1613957) (lf 3440941) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 900814488306286616) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852103) (lf 8412670170690432434248) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892579) (lf 891789699013197836) (lf 1892579) (lf 1892579))) (node (node (lf 1433745) (lf 3440993) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 9150359765465805717532) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097415308) (lf 123159530176596) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040878283) (lf 7969786155846221561878) (lf 16040878283) (lf 16040878283))) (node (node (lf 47832447049751) (lf 85770967367708) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 13690830888) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775721031) (lf 107760394567748) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007715) (lf 828759099599880230) (lf 1007715) (lf 1007715))) (node (node (lf 88521223348365) (lf 116557292945492) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 9150666019036560490540) (lf 13624713411) (lf 13624713411)) (node (lf 6241869853) (lf 7969849198544423469064) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 122058139484240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 981894675969933336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 8855473093253559795784) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 7010456383720266088468) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3309935) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688745) (lf 8486421093999130017820) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714439) (lf 1117024657037197398) (lf 16040714439) (lf 16040714439)) (node (lf 1974509) (lf 972859988790345750) (lf 1974509) (lf 1974509))) (node (node (lf 48930482233367) (lf 125353654517800) (lf 48930482233367) (lf 48930482233367)) (node (lf 94905178124557991190806554) (lf 15033172008) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882121) (lf 6493920521460625080328) (lf 66526426882121) (lf 66526426882121)) (node (lf 958549) (lf 999890383050244134) (lf 958549) (lf 958549))) (node (node (lf 6375596059) (lf 1138774) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 8412634131997808754742) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832738461) (lf 8191327221019652587528) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 972885277557784644) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3260687) (lf 8191264204709729747014) (lf 155653)) (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 116560447045686) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690001951) (lf 5903624713299868942348) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 900799099506311300) (lf 3162439) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128457) (lf 13422362648) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514207752328) (lf 136352864600136) (lf 110514207752328) (lf 110514207752328)) (node (lf 65428391780423) (lf 7010483405318030360596) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 8265096193911231774748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395977) (lf 123159932829786) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177933) (lf 6125039693076896153626) (lf 16175177933) (lf 16175177933))) (node (node (lf 48930482233353) (lf 136348770959400) (lf 48930482233353) (lf 48930482233353)) (node (lf 104466155454634) (lf 1080990361923141672) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287332377) (lf 8191020976244990836744) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798679) (lf 972878685991010346) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597573) (lf 3162395) (lf 130849266532432) (lf 1597573)) (node (lf 10805829789) (lf 15435874315) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167502018) (lf 8265060181606887161914) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690018337) (lf 6124994649384040972300) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000833945388945089052676) (lf 3260753) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 123151745466392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 8855419052257054507084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 891794095449096212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 123155772080156) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 9150666049822886068324) (lf 14295916739) (lf 14295916739)) (node (lf 132507192058031) (lf 8191210137324945391642) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102815008776339) (lf 1026920779927552054) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 109962706092076) (lf 12819325087) (lf 12819325087)) (node (lf 123159866671304) (lf 7305631303900850290696) (lf 123159866671304) (lf 123159866671304)) (node (lf 1153058410315055288) (lf 7453376415266868084784) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 1116978477548142616) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 136351925076026) (lf 127007486173379) (lf 127007486173379)) (node (lf 1153045214564941984) (lf 828755799320117260) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 253969) (lf 3277145) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 16107044888) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 1026937269984608340) (lf 130305886871749) (lf 130305886871749)) (node (lf 57731139051561) (lf 7453205264187376533526) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10537312403) (lf 125353654517784) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 954873077803057192) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330785989) (lf 882787998591647766) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303419363505) (lf 1071957877122252832) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 33537319477261) (lf 1008916276754251848) (lf 33537319477261) (lf 33537319477261)) (node (lf 104465954111648) (lf 11543429164) (lf 104465954111648) (lf 104465954111648)) (node (lf 122610245001371) (lf 8191147077034557440008) (lf 122610245001371) (lf 122610245001371)) (node (lf 17181802716) (lf 909834889216999492) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 581639) (lf 3244337) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 1080958476085461016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 1117002666804428872) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069))) (node (node (lf 1302663) (lf 3391845) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 8412553052910864777244) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 130857723248810) (lf 972878684648833046) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 84023517546408279781031942) (lf 1080949681804935196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1080980466318344232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 122054045843536) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 891813892429758502) (lf 679987) (lf 679987))) (node (node (lf 990879889489084564) (lf 14227767307) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235342531) (lf 102266795671606) (lf 15235342531) (lf 15235342531)) (node (lf 6241820701) (lf 882780300735184904) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 122058139566174) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 108858631127110) (lf 548871)) (node (lf 12819095707) (lf 1080987064931844192) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 8412697182392592056374) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913153249393488019486) (lf 828743704692031500) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 106507) (lf 3293511) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1026932871938015256) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 8412670172889455689804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 720657311219318804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 9150539909450900865052) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 136354072559706) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 7231844337501482516506) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 837764098019508268) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 16107044904) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769417) (lf 6493929528659879837704) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 891806190077001770) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1204363) (lf 3293467) (lf 1204363) (lf 1204363)) (node (lf 123705863938193) (lf 16107266160) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 8486457139288823463994) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517664) (lf 6272586616372495335436) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068316686594672508940) (lf 136347495612440) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 51132458688581) (lf 8855446073854818779212) (lf 51132458688581) (lf 51132458688581)) (node (lf 57731273498665) (lf 81370840432660) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 1466517) (lf 131951865233436) (lf 1466517) (lf 1466517)) (node (lf 981901281160872082) (lf 131956831289446) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1974385) (lf 8191327230915257237530) (lf 1974385) (lf 1974385))) (node (node (lf 6862900449933387776138) (lf 1080963975456096310) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 8486421102795223040044) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117015867454554312) (lf 720650714149552136) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1007675) (lf 972874282441506864) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1122437) (lf 3457321) (lf 1122437) (lf 1122437)) (node (lf 15369347235) (lf 116553870016536) (lf 15369347235) (lf 15369347235)) (node (lf 1035941177416278150) (lf 8412634141893413404744) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 6913040483) (lf 882806691430170636) (lf 6913040483) (lf 6913040483))) (node (node (lf 385055) (lf 3440987) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 954848888546983964) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 14227783764) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500509225) (lf 720658410730946582) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108525670533) (lf 136348502523928) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1117002666804314152) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 101166210785318) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837104) (lf 87967910199328) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85837127663781805736230924) (lf 13422362635) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140749837828256) (lf 9150593961442522431532) (lf 140749837828256) (lf 140749837828256)) (node (lf 999920078253801626) (lf 909828288926007304) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17248952545) (lf 108863999836230) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1630343) (lf 3391803) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 12214255640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 119860189937736) (lf 48933166948361) (lf 48933166948361)) (node (lf 13134604255219359170628) (lf 675621313334919188) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1695903) (lf 3539301) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 9150485866255372320796) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 1026943867054456918) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 7305766419586253045782) (lf 1941613) (lf 1941613))) (node (node (lf 100065692762246) (lf 102258474024971) (lf 100065692762246) (lf 100065692762246)) (node (lf 16711622839) (lf 126450683002920) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 6124949611188743929864) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023603) (lf 999900283486847014) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 125353654517846) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8043681236124437119030) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 8191246156226359771144) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 891817186803892286) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 1071965570348154950) (lf 286739)) (node (lf 14966841503) (lf 15033171979) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 123157516910646) (lf 112713432342661) (lf 112713432342661)) (node (lf 123160269373646) (lf 7453151215494289850380) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 1155211) (lf 3244363) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 13690830872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410416455883) (lf 116561923440716) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941351) (lf 747678908983590932) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 792721505079361672) (lf 3424633) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1080961229026328720) (lf 1116978477548617756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461164236816) (lf 8855473106447699329120) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1648379043718676526) (lf 828755800259641370) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 85232590831888008332066826) (lf 11543085067) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 9150404810258172526636) (lf 1564735) (lf 1564735)) (node (lf 103971162662587912732344344) (lf 7969669054559328321544) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164312) (lf 855785096081817648) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 85764591550488) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 12482953274) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490649) (lf 6272613637970259607564) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112710479093893) (lf 3539285) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532865974057410572) (lf 1035951066443415576) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388872717) (lf 9150611993433217990732) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755017) (lf 6125012669280108625942) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7748434236364146507923) (lf 123154362793995) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1035922479140667432) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 666609718919331852) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722695761) (lf 747685504442744864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8043618172539877081226) (lf 12214255627) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248542905) (lf 8265096202707324796972) (lf 17248542905) (lf 17248542905)) (node (lf 104576584825608357357961242) (lf 7969741112153366380552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 958557) (lf 8781623053369664536624) (lf 958557) (lf 958557)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (node (lf 1876101) (lf 131948911853592) (lf 1876101) (lf 1876101)) (node (lf 48933166964805) (lf 954873077937373256) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876195) (lf 101164465848332) (lf 1876195) (lf 1876195))) (node (node (lf 1187979) (lf 3342687) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 7527046286976412385308) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 8486511196778003169364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960203) (lf 747680008495218710) (lf 16040960203) (lf 16040960203))) (node (node (lf 30238650343447) (lf 819740903148535836) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 1026932871938015272) (lf 105015642742935) (lf 105015642742935)) (node (lf 972894631594852500) (lf 882798993707925546) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974947) (lf 1071944679627227168) (lf 974947) (lf 974947))) (node (node (lf 86322065875085) (lf 1080976068271767563) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 125355869110316) (lf 5033746499) (lf 5033746499)) (node (lf 6510321755) (lf 101164197412872) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 1071965575314260038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3309887) (lf 40134926082057) (lf 40134926082057)) (node (lf 819750800901554310) (lf 918844280247222296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 8855464086054305038408) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369789637) (lf 6125012668180596998164) (lf 15369789637) (lf 15369789637))) (node (node (lf 1140957193) (lf 3162479) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 8043699236229295472668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 1117018059967332438) (lf 14966972619) (lf 14966972619)) (node (lf 7315693645) (lf 8191246163922941165590) (lf 7315693645) (lf 7315693645))) (node (node (lf 13745439023113) (lf 9060401192) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 1035951066443415592) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 5534689829625983565832) (lf 53332287348809) (lf 53332287348809)) (node (lf 135255098540210) (lf 891803991053746214) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6375612447) (lf 136348502523990) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 109963377180726) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101304989) (lf 972852292208951304) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7969885260326791331908) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 999917870841004112) (lf 1106053)) (node (lf 10625473221738958618640) (lf 15301640203) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377247941) (lf 131953610063926) (lf 125908377247941) (lf 125908377247941)) (node (lf 123160269275294) (lf 666609717644263436) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 1035944469373550616) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698520779) (lf 1117004865827684428) (lf 14698520779) (lf 14698520779)) (node (lf 1108016365720846502) (lf 972878684514615316) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 1466531) (lf 9150566931048665137180) (lf 1466531) (lf 1466531)) (node (lf 5704933443) (lf 136354475212896) (lf 5704933443) (lf 5704933443)) (node (lf 1648378493358686254) (lf 909828290133966874) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 120407194837147) (lf 918834384642424843) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179319744348190) (lf 102266124582956) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 136904298930389) (lf 7305604282303086018568) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775325369) (lf 999900284157935664) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 872488965) (lf 3326241) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 85767678558232) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 125356808634426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345441441) (lf 720652913172807692) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 7526974222789667537028) (lf 3490135) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234445) (lf 1080989262411497496) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114947084) (lf 9150666036628746534988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227529) (lf 693636812966674454) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182728842672787832836) (lf 116557561364504) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512780695877238806) (lf 1116992771199516712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726246480931749908) (lf 882782501033508876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510992432) (lf 891813892027105312) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 33537319477275) (lf 1080966174479351866) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416589985) (lf 9150539918246993887276) (lf 12416589985) (lf 12416589985)) (node (lf 121510733439179) (lf 7305676339897124077576) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020074998952721350716) (lf 104465953325118) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 918828887084204056) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 9150539933640156676168) (lf 57729796874311) (lf 57729796874311)) (node (lf 15504007363) (lf 76972793921548) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 3473761) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 94568469331996) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 16040878251) (lf 8191147084731138834454) (lf 16040878251) (lf 16040878251))) (node (node (lf 84022336846697872777953286) (lf 981870489734168604) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 116554004594728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 972885279906660420) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007699) (lf 7969786164642314584102) (lf 1007699) (lf 1007699))) (node (node (lf 121506840682645) (lf 1035944471588290644) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 131952938975276) (lf 14161584323) (lf 14161584323)) (node (lf 6510321749) (lf 855758702970912776) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 12348883024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 1008916274136809496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 9150620998433449492552) (lf 119310502125705) (lf 119310502125705)) (node (lf 61029942616135) (lf 6125039689778361270292) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 3342703) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 8855355975473992138780) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040845519) (lf 16107044950) (lf 16040845519) (lf 16040845519)) (node (lf 1941733) (lf 82470352060438) (lf 1941733) (lf 1941733))) (node (node (lf 48929945346057) (lf 126453166161960) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276715) (lf 1035953265466703912) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106505241) (lf 828743704423596040) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023543) (lf 91266445082662) (lf 2023543) (lf 2023543))) (node (node (lf 4228112407) (lf 1008926172627337306) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 9150503894947532996662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8265136760400524181660) (lf 972852293282758664) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326221) (lf 107759119499332) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 909835983359918150) (lf 286725)) (node (lf 12819112095) (lf 14630469643) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 1008906378532274230) (lf 117111478853827) (lf 117111478853827)) (node (lf 12913153249393756520526) (lf 6124985642184786214924) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 109960357789828) (lf 3211591) (lf 109960357789828) (lf 109960357789828)) (node (lf 1333122667527872550) (lf 954875276826345496) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 118760746303624) (lf 954875276960628812) (lf 118760746303624) (lf 118760746303624)) (node (lf 61029808136231) (lf 720657309608706068) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 3506545) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 8412670146501176623132) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843418185) (lf 125358956118106) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 6272613645666841002010) (lf 16175177901) (lf 16175177901))) (node (node (lf 10330573015638421454868) (lf 1105960) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 104466155454618) (lf 1117019159478976552) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426865737) (lf 666607518621007880) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798647) (lf 101166479114282) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204359) (lf 3195163) (lf 999917871512141912) (lf 1204359)) (node (lf 123705863954589) (lf 15436177510) (lf 123705863954589) (lf 123705863954589)) (node (lf 7822338331541218279556) (lf 8855355991966666555450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332689952801) (lf 828744804203675660) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017446539126980612) (lf 3293521) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 125351037157400) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 119860458373196) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 7969885233938512265236) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 8855464061865049227292) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 131956697071716) (lf 14295916691) (lf 14295916691)) (node (lf 16040911055) (lf 891797393983979546) (lf 16040911055) (lf 16040911055))) (node (node (lf 120407194820755) (lf 1035927978913873974) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292335) (lf 7822338316140471222316) (lf 12819292335) (lf 12819292335)) (node (lf 136354476007636) (lf 720650712538939400) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905708208312) (lf 891809488611885104) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 10469212184) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 7822338331533634011208) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1153045214564909216) (lf 7453250294686092181516) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 385041) (lf 3342681) (lf 385041) (lf 385041)) (node (lf 15906218125) (lf 16643981336) (lf 15906218125) (lf 15906218125)) (node (lf 112713566560397) (lf 1035944469373567060) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 720658409120333846) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108525670547) (lf 126452897726488) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 1026930672914726952) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 82471627128854) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753663541484) (lf 891800692518862880) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 51129505521677) (lf 1035937874518523976) (lf 51129505521677) (lf 51129505521677)) (node (lf 140750240546992) (lf 119858310889516) (lf 140750240546992) (lf 140750240546992)) (node (lf 120410684874907) (lf 792708308187611144) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018097) (lf 107764488208452) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1122439) (lf 3309873) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 1116987273641295896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 13422477384) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930162520133) (lf 6124994653782087483412) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1433735) (lf 3424613) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 9150422815860589019164) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 131955623329876) (lf 5302214727) (lf 5302214727)) (node (lf 130857723052202) (lf 999900282413105174) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 100615985488019) (lf 1116978478555529244) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 1117009263874179112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 8255242320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 909828290939273254) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990879889489084556) (lf 119855827861590) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161633475) (lf 7527172402059630149686) (lf 14161633475) (lf 14161633475)) (node (lf 6241755165) (lf 7453376393276635529224) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 130854232637544) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 8191327255104513048646) (lf 155659)) (node (lf 14966579355) (lf 1117015860944044039) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 119858981978166) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913148743045081579550) (lf 7010429357724455305228) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 221195) (lf 3342663) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1035940071326973976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 8486457149184428113996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143526567) (lf 6494001592850987663380) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 116558702215196) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 8855464099248444571744) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 720660609754202138) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 94567060389932) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 16643981352) (lf 4094124077) (lf 4094124077)) (node (lf 53332287234073) (lf 828744803935240200) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577781943) (lf 891806191687614506) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3326235) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 16644104312) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172896167501956) (lf 8855392020763685584954) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12986944727638820388896) (lf 828747003226963980) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 112710479126669) (lf 3424597) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532865974057410602) (lf 704536) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 42336231399437) (lf 9150593979034708475980) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 8191327227616722354196) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 9059893259) (lf 14161207443) (lf 14161207443)) (node (lf 1515669) (lf 136349911810076) (lf 1515669) (lf 1515669)) (node (lf 1744981) (lf 136354877866086) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 972862188887408666) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8043492070650799079562) (lf 1116992772206690358) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 860289795624386718) (lf 8855355984270085161004) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 96764003221552) (lf 1007725) (lf 1007725)))) (node (node (node (lf 13221568645) (lf 3522857) (lf 13221568645) (lf 13221568645)) (node (lf 1876131) (lf 5771690008) (lf 1876131) (lf 1876131)) (node (lf 1035941177349128326) (lf 8855355999663247949896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778806339) (lf 909828289194442764) (lf 6778806339) (lf 6778806339))) (node (node (lf 647199) (lf 3162463) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1035913683047612444) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 8265123246295321624660) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 828753600967917590) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14295474325) (lf 136347495104523) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 13422362664) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 101166210834470) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753663541424) (lf 8191327234213792120864) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 88521223397525) (lf 13422911560) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 123156845821996) (lf 1597507) (lf 1597507)) (node (lf 990912328639266970) (lf 101164197216264) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105585) (lf 972886383511928902) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1122313) (lf 3162431) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 1008908577555300376) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729259970569) (lf 9150593976835685220424) (lf 57729259970569) (lf 57729259970569)) (node (lf 13134604257418382426180) (lf 7969669061156398088212) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 109961632350236) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 1080987063388209238) (lf 7449731143) (lf 7449731143)) (node (lf 7584194661) (lf 8191210135125922136086) (lf 7584194661) (lf 7584194661))) (node (node (lf 100066162565254) (lf 102263909990440) (lf 100066162565254) (lf 100066162565254)) (node (lf 2039993) (lf 136347495612456) (lf 2039993) (lf 2039993)) (node (lf 48934106603593) (lf 6493884492663606050824) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859795) (lf 101166210678822) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 126452897726550) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 8412616117599299239990) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853149) (lf 891787499989942280) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 8191327250706466537534) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 999910174259544138) (lf 548883)) (node (lf 1318945) (lf 1035953267949748324) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 125356540198966) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926708908190) (lf 666609716033650700) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1269899) (lf 3342667) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 116554004594712) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 1008918473160179788) (lf 13893214411) (lf 13893214411)) (node (lf 131407143297191) (lf 7969786154746709934100) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 10469687324) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 126458870415456) (lf 1728595) (lf 1728595)) (node (lf 13503521126143398363182) (lf 765696606027989018) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 85232590957989897410068490) (lf 11543863340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 100067101294636) (lf 34638576148527) (lf 34638576148527)) (node (lf 103972048137830297584074776) (lf 8191029983444245594120) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1693419988264583272) (lf 891813893100847152) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1597603) (lf 3211553) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 819740897712504856) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 119859250413626) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179297) (lf 828750301761896460) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552835717) (lf 3359063) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686315) (lf 1080987063388209176) (lf 11879686315) (lf 11879686315)) (node (lf 51132458639373) (lf 125358016593996) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500754985) (lf 828747003898052630) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1220629) (lf 100064618266648) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 1080958476085461032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632900) (lf 675616918174089228) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 747685506053357600) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1286173) (lf 12214951990) (lf 1286173) (lf 1286173)) (node (lf 12819243169) (lf 8412670155297269645356) (lf 12819243169) (lf 12819243169)) (node (lf 104576584816600607743361050) (lf 8191102041038283653128) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 893021) (lf 882809992917844030) (lf 893021) (lf 893021)))) (node (node (node (lf 1220741) (lf 3309867) (lf 1220741) (lf 1220741)) (node (lf 125355869618308) (lf 136347495235608) (lf 125355869618308) (lf 125355869618308)) (node (lf 57729259987013) (lf 8043735289215570313288) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369789635) (lf 1071957875780075532) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 3375457) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 7822194192156302082076) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472097464460) (lf 8855446078252865290324) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960171) (lf 828755799991205910) (lf 16040960171) (lf 16040960171))) (node (node (lf 47830836387863) (lf 837755301926486044) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 1035940071326973992) (lf 135802505322663) (lf 135802505322663)) (node (lf 990909030104334484) (lf 891820486613844036) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974931) (lf 828755801064947750) (lf 974931) (lf 974931))) (node (node (lf 121506572230805) (lf 13690830859) (lf 121506572230805) (lf 121506572230805)) (node (lf 5570617411) (lf 8855473077860397006892) (lf 5570617411) (lf 5570617411)) (node (lf 6241869909) (lf 1071957875511640072) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 111063023091786) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 954873077803057176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 9150611991234194735176) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 6272586620770541846548) (lf 15906676933) (lf 15906676933))) (node (node (lf 2214731789) (lf 3211631) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 8265060165114212745244) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 15301640278) (lf 16040714443) (lf 16040714443)) (node (lf 7315693613) (lf 891795196571336726) (lf 7315693613) (lf 7315693613))) (node (node (lf 48929945346069) (lf 5771689995) (lf 48929945346069) (lf 48929945346069)) (node (lf 94905178124558541550600218) (lf 1080987063388209192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769431) (lf 5903624711100845686792) (lf 66526963769431) (lf 66526963769431)) (node (lf 991349) (lf 891803992664358950) (lf 991349) (lf 991349))) (node (node (lf 2080595991) (lf 1106006) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 7822338321638029361206) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804045) (lf 999873890375827464) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 8191246189211708604484) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 118754235842640) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 1080990363735162982) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289221) (lf 136351656640566) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610177917086) (lf 8781316788803793485836) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 42334217707533) (lf 3178833) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452195) (lf 1080980466318344216) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 13690912844) (lf 13893198019) (lf 13893198019)) (node (lf 1071983720075411622) (lf 999900282278887444) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 119857237147676) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 8855473108646722584676) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 101165405175834) (lf 16175194343) (lf 16175194343))) (node (node (lf 102814874558611) (lf 954863185621057590) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 8412616112101741101100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136903762026697) (lf 6125039683181291503624) (lf 136903762026697) (lf 136903762026697)) (node (lf 141303956054201) (lf 101166881767472) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 1859747) (lf 1008892084880637976) (lf 1859747) (lf 1859747)) (node (lf 113812943986883) (lf 8855473085556978401338) (lf 113812943986883) (lf 113812943986883)) (node (lf 1153045214564942040) (lf 6494001588452941152268) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7527046280383705464964) (lf 3178841) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15906218155) (lf 15301640216) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939107644646129676) (lf 131955086458956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454227497) (lf 6125039690877872898070) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 83418980732527781374738436) (lf 9060401176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503480342) (lf 12214255656) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400518164) (lf 891789700288266252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510795824) (lf 972878685319921696) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15944730714125) (lf 12482723851) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248493745) (lf 116559775957036) (lf 17248493745) (lf 17248493745)) (node (lf 121510733373595) (lf 828759097586614280) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105581) (lf 999903583229689918) (lf 2105581) (lf 2105581)))) (node (node (node (lf 73735) (lf 3522861) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 954857684640038936) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453641) (lf 116561655005256) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007331) (lf 8191327223218675843084) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 3490145) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 8412535038512355262492) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 125358553464916) (lf 5436465227) (lf 5436465227)) (node (lf 16040681643) (lf 792716004769005590) (lf 16040681643) (lf 16040681643))) (node (node (lf 84023517438318590189256710) (lf 1026906486276390940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 1008922871206674472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 999906877670932548) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007667) (lf 8191147093527231856678) (lf 1007667) (lf 1007667))) (node (node (lf 121506840682637) (lf 1080980467862077524) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235326147) (lf 136350985551916) (lf 15235326147) (lf 15235326147)) (node (lf 6510321741) (lf 7305793433487435923464) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 130854232637520) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869320014209030) (lf 3227973) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 1035937872303685656) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 126457259802696) (lf 119310502109321) (lf 119310502109321)) (node (lf 61029942616103) (lf 6272613642368306118676) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 3408241) (lf 3288473609) (lf 3288473609)) (node (lf 62125695639569) (lf 9150503880653881835548) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 16643981398) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941709) (lf 8191327228716233981974) (lf 1941709) (lf 1941709))) (node (node (lf 18143619751945) (lf 131948911853575) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 1080989262411497512) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882073) (lf 7305577260705321746440) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147495) (lf 8191327237512327004198) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 1026940568519524363) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 112162400469046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 999873891047030792) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8191327254005001420868) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p41823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18842894847866a211a8cec121066a44f28cdc03d014d466613f8307211a43928cac4df00be0f548ca519780be465622f8438a31f463c0695193913e143a8c8d12d0145463e40187eb00f5202640480d2a31b017c0bc815ea3170ccc13a51738c4e45ca8c4c7eb11451f6602f87d8a2c305e48b051878ffe034a8c2d0eb04cd242e491890b0ecd460e3f58864a303188430a517f82f203f413f82cf108d45f602f804108de01e28bdc33321ab03ac07290d4a2f3189c28950fd83da0e72423c05f2246234c4238265002a001c87e512380be1fbc40e9122a2334464135487391f221ca87fc0d321fe088a883c01b01a6441c3eb517782460cc242bc8d310ad45d6034821302d520b60fc808f105921fe487887e911f21dc447482d8732064c43a88d3105944b689680d290032004069510986ea034c8848192a0ab034c82a850ca2e7034c2899055a0aa1ffa8b8c03f00be03f40dc807922df203409e516da28608728b5c05f01ea028c03c91698fd61fda8b3c5d50a3e18042da51658c02344a8a8c06b22a10a3e048828ea2c70a1c426891890db248c436516180be03f40f8821d02ba457e88e8838a2bb019c02590d2a2b722a443b87fc8ff7215c46987faa26b025408682c122691f6e3ed88a8a2b30b8c13a51578f2e45563de891312462482426c9051099454e06c80e522411e663bb851b0b16175c3cc47e38fc622ca8a8c2e321a9453e84f862c9197248c4654915922e2452403c80701a522b649188aca29b08341d7514b8d5241228a4c3cd2223042c888480d901a247c3f4514789fa186a889c1092225437606c80df21b943b6034821121d9214e069910710a5214648e8850a28b243c421514390721fae48787eaa273018c13f9138a2831ccc38c40818212020289fc179043944f603080d32236059289dc0ed075d020e0258082a27300fc03b47f5923e1fd289bd0e1060543c6335876721e2238a89ac053017544ce4209131923e214a88cd119108544be11783cca24f018c893512d8ffe24743f95113812a012405d483f8092012c0f447dd911e1f6e06987dd10111f5641f88470faa1f6c3f3888d2225222640180d28fb3034c3ff88030faa1f643f388892227444c03d512b921e2222894c4f50c3d449e11b8266a24b0f542b2843ca24701dc002815ca22b445406951218096020288fc2ef00d60d1486a5117a22e034a88ec90f1031446e40c9119921e200a88bc80520fe057288ac807060a219e3ed8866a227002421c5111812a076c86e4815923a2052887c07721bf034c86f87e6905723e441550f9a1f220fa886c1f702b9442e48e883e904f247c4134885923a2212884c827220f247c4005105906a087a881c103043a440606990ffa1be20d20d8c097036105a609181689037206c47c8844a1fb057403b90fb902a43e648e87e6a1ef04f487ac83721e7247c40650f1925a2422877c7db108d43b61a38168a1d7211c06987db100d43a6010803304ad439e23f8086836b025c0da50e5846e09920dac12b0369438e18090e181a6218486fc91d0ffd437602880baa1b7013404050d981b2036c1d750d780d60bbc86ac23904e9021e0338086920701ac177823904ed1f863f08902a1a7043c04050d1812e06d2867c4f90c3d4336208886b8bee15423f2c7e510d5091612182450ee91e6629c88b30f321f8e3f1891aa197178410c862ca19302bc26d41c9831e0722863c31906611e963c687cb06da1e92862c7c70f41430e83c8038a18308ec029825690d324b443450bf81de187285ec7770f3142ee2f687c4a173056419d50b7906222be48b88ae90431f8c41050b580ae095a464c8ab125a2322859c8c9125a2442858c5f503cd42be45588b7925a22da856c3cb21570c4c18680f0a1531e242bc90a782b2159a852c2eb05491f7e3de89250fbe239c33550a38dfe17b424e84d0a14318ac84fc915122e236a84ec6790f86154284dc021006a109a84cc23d212f08ec1c5509589f241ba849c06702220202848c7c10be608cc10383c68c330f8430c446188c237d422e8deaa11f1f243d44461a10a37e42308de8a11b20fc48e8860a117036406e861aa11313e4109861687370b44182839b10c221be48e886ea10f03740768232a10b11c422d8dee888f01b4223408380ce043c04150838012001400084e108b6157c21b815f2103222c83fc8f9103541f607180e9007141ee3bc86710f7a239c48b8924a0f308f411f8774a0ef01b42798446a0eb13f40785073825214b2838c5f309ad41be1048616a0db1f2c3d447a78f161e9a835c10f040a08ca834c10f20cf019c0405065821e019c23f8082919f247446750638246054a830c5f309b5417e2d087a8a0bb1c343e2505b80ce044404250598a1a415e4429055923a227a829c2e70e55186604d84f30949185630c80ed0c29414612a824f0071413e3c185910f3141362fd87c4a097090415250498eee1e5c33590479226239649188e4a08b0abc821c7bd10ba241449350418e1a40fe2f987c4a07b1dcc3b5820b041a0d8281dc5d50b6940e6094813303c940de3bb87810afe1e6281ac133035d40ce3b7876b0d421a6c178827499af40cc66b857119dd40ce2bb8583199140c63bb87830f3140be2928527007140b62ea87ab0c02147c2d944bb8de2177c25d502b84c20a1a3cac7770f29) (q (ReplayFast.packedGroup 6 0x45a4052526d842605c2935c6ff0dd149a60109066a4cf007c83352658caa19e28e1c0692385498e16c8888a4c31c143e2525f89ca23820c9c37505ae20944288193002a0a520c9c37503f2064a92ec3a501e1496e382904ca4b3085483a52578e56495632d86e8a4a718a4286525187a210da927c72101e1493633d8448a49705ac01a8446a493087c05292478fea20da922c3df0855490e2f187bca483099c00c8438a47f13f4907523d859e19fc3988716a0eb0bcc83a523b8caa1ba291cc80f0fed48de32d86a0a46b1bec3745233842248c6091816aa45f11cc314807f245b450c10f522b87b248a627c8446a44f20940ca5223820607040219222a44b12d4052522385521fea910c629043d487e16387c4a43b0da41d7521b87b2109a90cc0370851485647088090fce223c90a5217a0f2095a90ac07b001210da909c56502c944164709104a32723848c952118a6604fa907c2f30e5543de87b821ea41b234c38c520b87b2113a904c31b0715481e1a39205842205ba901c67b089d48061b88192a3ff1fac03d518d81fe11cc8c651fd809a419a8bfd17f10a947ee34091f987a210e20b4c21102d147de27d80f0a3eb227c28651f38dfe1f128f8c12d06614716384904ca3770bcc0784767917a1d9a8dcc34702dd46c605191af8fee203c09e51a187b210a28cec3d908551fee05187fb05210f7e1ef83dd0ee9466e02982c7099e02fa8ccc1fb11c1465e03b90fb2219463639984e50a1d461e3e387a8a30b012c833486f90de0e728bfd14523590d960bc910c86bb0d743b68364900701ac4015179811a46ea8b8c063230944660319118a2d7041c8dc512589ce46c2890c2cf23311f5603287d49087018c421509182024682842c4e322f140ee1688306925b024c8d7492b85b64672494c4e92249249e08d9170924702348b549218bf6424248fc1f1238924760f8918c922f07c48bf490f89c2465a482c08d233523f6239908480f7017c03d407780be01da03ec05f00f901e602f807880ff017c03f45b38f5616ca336c7790cd919be3bc866e8327023c0c9426580c60992053c08d014d0a460488290832b023c0ca4197811e065a21cc0650871028e04680a2891f024c247443780ca10da21ec065087910ee032843a84d3018c134426d80c609b2133c06304cd09ae031826a82cb01840b2415f80c2057a0b0c06102c1058e030816282bb01840ae448d81261232248c0930921029604680a48977142425d453b8ef614ea29fc77b0a7d14f63bd853c8a731dec29c429581220a52249c09309251e5e3bb87968b6f1eac2db45b58f5616d247dc7ab20750dee3d6837a86f31eb41bc43778f5a0dda3cdc7770f3514de3bd85368527024414946718ef219c2334c7790cd119ae3bc866a91f301a489048bb922e22ea425c9171095239e48b88e691eb248c49048999246226242cc92310b1230e48788c2901f243c40748e1923a461a3e9c91d0fa5224648e88f490f32474448485f90f2217a427c879109d20ce43c8832904721e441148df91c2237a45ec8e1117922ce47088b2913b238444e48ef920a23ba44dc905113523a648288e88faf24b43eb487790ee23f2479c87711e5235643b88d4918f21dc46348a990ee22a2441c8771105234e46988fa91e3234c47848c591f2231241dc8f91075006e48f801a90fb247c43e47bd92561ef2492c9290f79248649087bc921b249c3de4909924a1ef23b3c90d0ecd1f5e484876680371f5c00d47d38fa6006a8b6c0fd00be45b28f7c37503f20b5c1cc51ad80c646b2886c12100c244328f2c1ef23c945660359158a2cf1eac8b350a581324292252c09b0949030e04a80c2817f025405f427580d609d213ec06b04f909e6035827884ef01ac13b427b80d609ea152c0990549412e04c904a889301b4224417180d205c205ec095017902ee04a80ba81830254060416d80d205b20b5c06902d502160338084a06b025c81a41af812e06ba0d6c097035906ce04b81b2889701b4225444d80da1132862c78b218941de1f09076a0b7013482d5065809e41928f6c839043947ae38487c4a1a701a486951e9830a087a8b6d16d00ed479e102816980d205a28f2c08f023606e40c951e38cc200e242ec90510b944e607f9138a3c31f343a851df87821f143848256a3bb08140b7c06902dd476e3e8903ea3b30b440818300a3af1f4482050d38092434a8eac70d09a1474e10486370465113e036844ea3a3082430f51cf8c6e4736104861ca397421c30e51c98e020b22872d12310eb234c43a48718f820f1a421c2db03f20dd4872839f1086243c438489790ee225a8e3c7f3104b247441251c5823205cc0ae51c3840a03c28e0c23904ad214e4298294900b019c026808481a7201406940818092019c04051bf809a41a286dc0d901ca436a8dec04d212546ee89680a6a31701a40b5802121a502260278088903304f4408c8f91021200e02f80d300be200c4878819231605728dcc45f236f1ccc28751b58e5e1c6a8d9c8850fcd46c602f80930fba46528ccc05f2331457e8af8222a35f0f542495119a232034a8d6c2d521c946ae4438893923e224a8d4c09905c203c23ffc05f01a61ffc48e87e700f6001c8c251a7822608ca8d2c7331719446e069911b02bd468e03582e301e14686235850ca33b07e4047919ca33f) (ReplayFast.packedGroup 6 0x263478389bd065e4ef41b78a3313324f5c4ab878301c2025404c802f012e09d44b786c9278e2464426870105920bdc1d883bd050e38c471083351cc606e40df8e229e0f025404c83111e0d4f5e19780950132025c0f181e9077a1f0c16453d5812a025c2fc814f03d14f1604a809727894f4e38d88d3100d4f4604d80992475499e06a926692fb007c12b4833906625ec354897c90671adc3618a168f7b1ef441981ca9c43025404b8e211c614f3e3c1877f13514f369688908a797038c06f809b012e18742e653c98f8a1c0c12b4e7f8136025426b4e778eee4f2271ac0991cee38d40dd81bf1cfd38d673b8095013238240dc8e34a79345549e3c6c90f2d4f162fa822f03cd4f0e1538e858136007c04c802f1d094f0628d8538a76f026c04b85eb1c55398e7318e010376399285cc789217139d628c85730a7138ae29185ce9c4338ac19a8e631d6607047104e2b812a025c7828e75038238aa783c707059139de04a8099012e38b478381c11ced3c2e92b86e69d0b48ec12b4e398d861aec4c14e31812a025c71893b71d0a06fc71c4e319c623c2a784c2c3062939e604a80971e1238bc0e08e78a2d300f403c916912094efe3f18538a77b00b406f8170a7771f8448652eda5da24229dcd3150a6d39ee3bb87951226239447a875b0cd538c673d81c11c614ede0dc81bb1c1d4ed6174824104ed4ece8be93b1a1f605729d7c2e3274d2d8602a80be87e72d845a883f316894eb612382490ee94eae46588d90c594ea604882cd100d4e9e11c8276a74b1a1c21d53a38242446a9d0c09309d223829cfc2851edd4e7616d820111114e6e311860ca733043415c80bea72f08341c081aca72b044c9c9c20701e14e462f984c50f894e3e089938d841203c29c5c4fb08994e2617082b7270f08ec1525385877a0ecc7d15383806a4d648178152a7031b0435d8c7aa6ff1bbc99d537d8d5e1ad43548c74a6f71aec3389047a08e1e5a9bcc4ab095238429bbc73d26eb1f8448c52b3a56610da406ce1902fa38023acc13d101a01e219fc10b1c2d0cde19b8759067d4dce01e9371895602929b7c5b109194db634b827ca6d746242875369a2d2028a9b3c8df124948460239210a6cb026417580f0a6c71bfc372535f88da14cc9af8078a6c304640908e02a6bf203409f511b80c2446a9aec237051d4d6e02d8038a6b319749abc78f0ee94d56187870d01620b229a9c4ef0cfa10e29a8c0ef01ba09dc0118084a69f1ccc183534d841604ac0b8534b89f2113298ec4f326394d261c090a4a68f0b149a2c10d017d4d0e1e481dd0f894d061d0832107094cfe2fd80b903d54cf617283aea677193433553398a3215b429c50f18c9a43c299bc7cb0f894cd62f887c4a66717c496753318be21542997c78d265b1f1c3d1532b824a06b2994c551264f1dbc33c50cd8a464332992c5230aa14c8e2ce930ea6431bec3e2531f89fa1caa98ec3e108914c6e3e387c4885f1c0c3a84425884a0094217531980aa131c98bc3db084d4c564598924a6271f243e253118baa18b2987c5eb0a46154a986c8ad11ca19a43b08536a6170fb485153098a46155a983c4170ab14c163e8863ea6071f3432453018ede19e402d83dd084d4bfe18d92fd85360e2a97dc7cd0f894be632a86e2a5ef1f4411783c8a5eb17b424e85c8a5e317bc97852f391b218aa978c1a30b954bbe20b909ca5db22bc29c52eb8f9e1f12974c8d911b622b448a85390eae42f225ec5090de212f2973c14d0aad4b9632c865700714b8e2c1853725c30fb426d52cd8a461722116c5d72599089e116822701e14b7e14d86e4a5bb45543ca52db85360e1296cc29b25af0c6c1c252d58126023428484bca5a7459c46692d1922a42f2967c7d10f894b3628d85b6a5970bac1c0914ca593018c446912b21de22240088266a58f024c27588e0a58b025408580f0a48f17b42e74f2587b211e42234eef843a491c0514ebb80aa02f275cceb903ee3bba75ccebb1d7207fc7924ebb83fa07e41008eba9ddf07ec0fc8eeea5871fd444351b3887246cc03d52c189f2080c81a85c3045a185a494c0610aca24a48408164a57f010c03080f7257e247c40a87f2a57f0704051439985a20e6295ec04101fe0a14237807aa577196c37152b985a2201c43a8398a56f17d40f552b58082116421c92b3a36601e2958c5e90be606bc01080bca55f012405e52ad841604ac0d652ab8e1a136281ac5c320694aa602d8257006e053c21652a781ba196c90746478e5e19f438b46418c8e1f0432052a58146491c10f52a382620c6c0d6516d83e645b2950c1fd066a057294fc1250406073c0d6529d84ae0c7419847fb85aa08dc3fd529b81f6011425a80a6a4771bf491d5299835a06c409985c8a2ff0b5411b8375066a45fa8f1c2150c39405e33191e2a00b048c8ba5003a00a138c2769002a00b405c2709004a52f00d40938129089e4a5634686930ee94a4e2d7861ea52317e43e2528f8bf602fa946c3e507c61dd2945c09105ae214c4048019111e10da884c09105ae4422429c09105ae0dd442952898be61342943d0f904cd4a161609110a5070f0c3e243bf877e1f128bfd17f05294a0628d85b2a4ff43e4132527d88fa021293dc3150f9e0f2293cc371075d49de27c844ea4eb138c470527380d208440785271807a11ac25a807924df))) (q (ReplayFast.packedGroup 6 0x1f12a28c17b03e2088a9e0c5d72781513e036845f08ea3f4aa26c02b003a10ac3848426a3d700ac00e842b23d6109aa25c3351fd55126a24847308ea4042a24d00908ee4032a23c7950fae2442a22c7e30f29510e445912b20fe2224007815e9bc3115c6f0544185b6211aa1fc4591ff91a8e2328eac8d3f1a8c3b4869ea87b07c47004f0583e23c1291cc1c1247150ee40a815ca873127437154378b8a186aa0fc70d0172136a4e1d41f138550d6015801d0e0a1c0c214543387aa12329d1c1f7274550c62f587c4a473029491c813ea8470564a0ec2611d9d46ce03680671b9611746ea50af8032001c8d9501380da01a40338d9908ba36424dec06d00ce36b422e8da492e301b403386b9086a37ba3d1c36f12e21f2c3d1878b283e251ca0e806b137a3db2805c7030cf13bd6020807907fe21f43f44dab8dee19c2505c3110799269e03480672845266e96180a492e31f2c4b8806d00ce0db44cd859f090a0fb41b789a6938f05fc76649a792e215ac3d1877d0f16507ca0e900b134e26f63408fe4934f269c4ee8a0b13de177428c8159215d0db63c6836d1331266e4de899a938701b403389c3202611d46f649c388be11746ff49bd937a01b41b7941f1b56117c7e8499b8f9601b403580691336270c1b787a30f16507c4e38ed31dea1a0478149c382b2270aa17c36f133125c6a17806d00ce25c4a0f9431230601ac7bf8283204d50c68c18067283e37eaa17d183137a507c03680671bf6117c807542d8a3214da4b8c48712e14ad63c6836b281d460e0368067090e27124f4c3d125690c0e8c18302938b50b44e289e90b1e270a4e2c5790afa2712a16c941127215d449f542b90fa0ff2a14c9ef134209844ba54279ba205ec6c754239d06508c6be806900ce50960b98d8ea84701a474180671b453a0e741817902fe39aa741ce8302ea3b0a40dc26d103605924b0d04d12c150866c981731b01507e07480e50c39506e2f691f29ef705e47a04dab80ce374a6c2c06900ce365c6c28daa937b0dbc4de4d8582e636124dec95101ca03a430e941b283e3dec07280e90c3a01a44d389bd13dd402e035836f1ed93dee036806b2046402c3408f7aa83f01b4035878b246d50760368fd0a8371e344cc48d791ae42a2736c17902fe39b2a0cc4651df9505e036806b08ca0a0c7ba4d9f9b3e0a046d04f3185060a1479854158bde1f12a09ce991af60a0c74750af8ace42bc29b4f3d80da01a40338ee31b9605e479e541184a60c52a07c06b00d20c641b1540d80da01aca05c6530d413e5e03680671b9609fc7cb48d7916e235aa04c7ed1116117c21b800900f1501e36f86e10d350e660f983988fab1f5413353ef841605aa8e3c0fb03f606fc2d89225238e4fbaa02c5ef03d5500e1e88455086d500628691ffa3fe228a9e1c0492785439e02790e6a7ff00940158031006e40bc2aa53fd89be12a424683fd10fe22529fdc4fb08914fe679c827f1e6d4fde39393f58cb61a6a9f9c4c727e30f6c25253ef823606fc0ca53ed8b8643429f5c24504e94fa62d88196a7cf080416f839ea7cb01840ff8806a7c70ecc1c253e18b8a18629efc2d504d91d3e02c8429085a1534243474b8e961efc3a753dd825e05c29edc1d526554f3e0fe8164a787042404253bd90ee1c5a98bc1e7256e0494868436782d60d9a92ac06902d600b40784f7380d609dc01780f09eb3244c47286689e271dfc3ca4ed78096021a75bc5f50c89289e1039364943f1f0c4f8c1e703ca014405f49c1893a13624d8c6530cf1227644e88ea935b19e402d93169353102420d8038934b015406149838136026492a494993163a1451389ad129226a49e889a526fe3a145138983135a25249e889a50dde4f0c3e588e511fe251407080df075e0f1c17b873c92934ef44a289b1129203844e080df0132025c4f881591dae3adc1ba83af1dc1285e6d78f6308b23d924d8c26101c22704513802f04ea037c1d78099012e3d6478983751ee526b67838a2c9307289c070802f04ea3a147838945136226b44c193d7143d26c65138e850136025404c89b1142e48ec38086e912f60b24373864b0dde0bdc387873d27b219aa50bd3cf144e3a149ed87971226239404d809924761c043748a170c961bbc33553db944e038401782751d0a251404d809927ae48ec9ed86ef13494f6e9e1809b012a026491d8701134a0b2417b873d26fe4f664738900a787026c04c870f278526c651380e1005e09d44a28a21136226149ebc2611edd4f0e38086e6944f3a147838a2d2786262c3598a26a7873a1478393c30f1628b451986c913154f0e7428f07128a26649e18a2913061b0c1298a18a7873a149e186bb0d92094c4bd53c3928a266474289850d7e094c50d52878f16266281bd28700f538d62f2813b1ce938c62f987d123e5388609b853893db1e2c3d149bd82b23b9a4dbc09b012a1c2426b49998f961e8a4cbc77306612636459853692cb1c0c3e2495f8bf6135a4abc6e90dd61bec3954945a77a0dbc51993c312ae265c4db898d12ca03840178275077a0ec412993d70e021e0c04d8099065e251448988e51332257c35d86ef0cd6192c374496581c200bc13a8f07135a3c1c1d883bd065e025404b81e312ca266671a8e3106ea38824c6c095013247224b7c59b0aa125163cb86bb128a40dc4f64957a786) (q (ReplayFast.packedGroup 6 0x109ca26879f127650343ce85a88f3f1e7c2d6863d1b4d24ee035806712e224ec4ee813b12c125063ce859d0f4615944a089eb12e21b144ba497180ce37e24a0c06b00ce50344f78df912771a046d9492f87621d42219d46d0d45017622886a3086605cc4e1894112e2017449d8507129650d497d405d88a21a8c2198173138625044b8892f020a07c412d845d08be01ac03384a7137a35cc6dc84cf138a05cc167805c938b096c033845f08ba46cc1df8dc6937b010c924443384b6117422f8451142246cc21989c5137a039406b80670056007411983c11b82109c21485490f8a1c2c05f8d729b83007401485fb1bb21f124e2c43304b63704508825b08ba117c0338d73045e2712219c25b142246cc219854908a200ac00e80291b820f043e286770852376638691de9b83117c4de443388a2117ca26802b013a10cc00e8427098637044de863d27213706228944e88671144a26802b003a109c07280d7086641c42fd8233137910ce015801d084e513426b405d820a07c408c805d0866088a6ded3670c5d36c62d786169b4b1c7c34f4d9d8b8a06ba147c28f10ae4ea2219c839106a4474470843302bd35fe0e080f71ddd35c6448871a9423517412d4a0d83fe13fe2b2815e84b713fc036825b1fa611d47e64931a61e109a12dc6a309fe24c412d49c581ca035c00e8233017a18ec26792ce92630ef44988175076624c4036806b138a3ddc8068fa91fda0b3c080827f28ad2716036806b08ea505c7ba8fa71fd60b3c07f9456926301b403489308daf09fc16794568b47168c235846f2019168e7f984751ff1096e27f825b00da3d2c23a8f4684b713fc036806904b61b5c2d181f112633bcc23a8ef68b4713fc351817f01fa00fc228806d00d601a44e28f751de63e9c08c913904fe0b3c3f38ea5102a188448e8a11201224c42d149c589fe1a8c0bf80fd00da01ac23a89c3043e20e43f589c522723dda4e2c06d1f511b5e36b89c309fe11d412d86a302fe03f401f89c5023207c487b49c38c42270a4e2c06d00d23bda36bc25b09fe1a8c036806b00d23f347ba8ef302320ec4a2591608b4707c408c817f01fa00fc02e87e70fd21fb440a88e121e620ec48e813f043e14bc31086030f46168a12dc4ff0d4605fc07e80d700da01a400e81b7038206e412d8ef31cb23c9c0f880bb054e44d401380e5035a0dc4034806d1de601ac7ba8fa7138a44e413f88470fce3fac428939726ba3e3212dc4ff00da01a423a8ef709fe11d4036806b1eee1a8c0db84ff08ea1b5c0e0806d04b6396a49ac5ed09ad096e27f86a3226a07c401380e5035a0dc423a817f01fa01b44e28935141a096c26f9006926b271406b801d017a02ec38680e5004e06bc2f681ad06e211ac03684c70b8a3fdc3e2862709c6096c3e88934941b02440498f8b1f4a0e0413f88471fd127160368027059e0b6c16a8fa3272e3e0a12dc0d7003a02ec15381f1023205fc07e803f00da01744708801222e1f9c89880772272096c506828f1f051b5e0dc806d1e5113fe03680670d46372c36b8dbd1bd613fc6d289c51bd21884033806d00d236440f8811902e6057c88e8839103e235407280d7004e0074082821f036e07040dc8d711b3a02f405d81af25621c342d787c50c6a37b427186089387189c4e1450183821402506c0d7003a24ce15e80ba8a0303dc05244ff80da019c6de8deb00d2364408c8d7f1bd2019c03680691b220ecc6ec81fd00d636c41de8dc1059e0cd4499810709fe44f4495808d1b3a07446b844ff80ce01b407480e509c613fc26f85011bda379c506861b0b7237c637d92ea9aff019c0368dbd1bd647ac4fa8d7f1bdd24ce035806d00ce36c40348d9101ae474c6f683bd076607fc6e08dd91bd20b3c083833509c624cc89e4dbd80da019c47e8de88daf019c0368de90dae23f46f54971805600742f894548daf019c0368de9138a1a8c0348d910232372c228802b003a25440ac817302ae369431d863d0c6e37b43e286d70e1a1c2c214946a8daf138c035806d00ce36c4a3786d7059e0b6c9c246d7a8e201ac03680671b62039c02e802901a622244158873228a25c46de82a506e21b6436b8de71be24fa49f38d9d07023762a38c06d00ce02440498dbd0db2379aa37c06d00ce041c1de8dc092e308dc16a91ad12e209b28f5c63d0c7611442ce91eb28d5471e02391c6a4930704924546d82e6254291cc04301ee48e24e2c06700da27146e54a118aba15d42bd87a314212716033806d08a227146f5836f0b5551ae036806728d2377c6f484691bdd51a66f08de508a637e2a33c4691bd1378622e8de0922f0cd448b4ea582f248b403b4d8192321e6a6bfc6cd12e91a8e8d9832f1afe3a9435180671b013a966bf806708be11746c347db8fb614426bfc06d00ce519c7528d7f08ea3aa2a33c32f2365519630089f6a89f1f143cf85aca367019ca2791b328ca373a8d9d44f08be46ca306c81f11aa1832a27c06d1f9a019c036944f1b9551962328fdca8c71e0485e546181fe09fc16788e122361f9c0028076a8bb01b4033945b08c2517422d8df8a8bf15944f986c713e93fd6a2f8ff508ee3fe2a2fc46d08de4042231c45908ca118c800545b88c6516aa2ec06d00ce11846fe545b88be119480f5459846e45c2893c2d5224d515e0fe8846a8ab17cc21354538e0e) (ReplayFast.packedGroup 6 0x4bce2ea92f2a9fb31bc2b78cf0a9f7332c2ba8c5ca9f31e0c3bf8c18a9ef05ac1ae52f3a2ce180497954f58eee4f32a79c35d0f2153c6033806d090953be170810d062953b61c383890132539aa75c09701320e222c6c5910aee163453c54e9a9d215fc2c98c60a9d329f42bd8aa4a9cf0c9c1948038a9cb03bc06e8314980f1e043c18c06a9c70e1436e8774a9c304fc87a821ea9bf08ac1e5436787420c841b354dd8d421a74a6dc4fb088d51e63849478a9b306342db48cd842e079245dc8cd117642a2a6bc8bb1199535602880baa9a7147c2d954d18c02302aa67c5df0baa3282681c2e30e912c8e3c7865f0ee92c7658e8d030bb62c8a58ec5d50bc22c72a65d4cb0baa177c65354cd8e0a17dc97554cb9962176468254c99952176468052dd8eee4b72a63c7710709453e8a790bca98b0fb42ab54c38d862d6aa60c5eb0a46154498783db00b210a2a5fc703136152f6a5e85df0bc22be2a5ecca90bce2c82a5dd4bb1962179c59254bb8bbe178458054b99a26177c65b54b78bd6148c02d94b580ae155aa4bc703292d52ce66885d9192952c6190878d0ee95136383944c999f333c2ea85db1609333e66785e1160552be190838ca95b1bdc47a498d931a23aaa55c5f5035e0e2a58cc5e5163143262fd90c8a91352243ca4b198bae177458c54a98bae178c65354a787ee4c32a52cb97178a056453454a3821602eaa50c5f30c7d5246a4888eaa29719343bf914aa93f1e3c1b1549d8b8e1dd29dcc77b2771526e0ac88b51046061aa4cc05301854e462f79390a92f1f1c3a34c8b86420e841c34af795ee322c57885df1609322e2f085e719152bde2f185dd0bca2bdaa4ac0530179524e3548f12a92322cc29f548f89ee1d3298ac52b0356172a688d3150a7d33d6688856d19e952361be8774a91712040278486a913244c465902ca90f1b3435a8b7ca16742cc2db548580ba272aa00c78128014bce46592f2a8e31bbca3854838b064b8c3cd548180664342a3fc18d03cd4b8e2fd8913115a4b8aa3ec53d28f722cc47543e987d20f6c33c5479882626c2a3bc20b025606ba464d02d11924ce2a3ac571279951ce35d873ca8e31aeca37c8f528db244c3cd546b8ca61e2c34d54358b0a50d247ec5770b1a3152230c46111f951a69868912a8bf041c8c9545d82761e62a2dc7cd0c89427e84f879aa8af016c26d5455882a136aa27c20301e151361888deca8970fd49bd544992261e522c0c5810b0615b463254358b0215b453c54098aee2a5aa00c57727994ff60809400a62f17d498b52a581ee4a92884c1f9221148be080922e90a707e44294141808e05024dec0f713794fe60809408a7af0f4c9fe4f319e624fe29cec6b727ad4d3e083934ea737018c9ce51e981fa47a294bc4e3273524a60ff89288c8f13bc323522389f64a5a8b5c2cd24454496272916aa24304048924ffd81fe44827fac7811ff93dd604a8f7483930e440e44de188ca3782231c4631fe94fa60fd93e8938317b44e053a589de4e929c0c6a92701489607d9224a72b0b949ca52d58de24b52a0fc7050ea149c607d9270a10b0414842503b820640eaa0cc4e71259249e0bf8926924700f4491496f8be225ba9efc5ef27bd4a3e121928e9bd3137c6f44dc1841e3702a0bc20f1b3914060218500a81b17eca0f4a0b8f9e282a9f7c20502d54fb609593eea6ff1a9c9bf536d85e24db299cc5dd2671247e030891e920b03d4482505f8f92417a827c777209d4be637e92f89eef083c7bb5035841e40d2825c2e920954f9e34387d4a7bf068c2e653918346172c3b9838aa70b13f417680f0a6fb13e479253698a1218aa9b3c38107954d762cd863e9d6f08bc75b52fb847209d2958c6ad0dee4cea957c2e304f505062998140a51f0d0c13c5249847209e2857c6ef0cd109a68578268a3d71dc435051df82f251028d9c74126ea1e6a8b6c0ff0fa944e687d8078a1ef05fc01f916ca0eb0c6c1c347d5a15e1f52809c4fd042a186a804c23727bd30d658b839118692bd62eb8af49ffb15c428c856895eb17942f18af49ff317c42a94ff782261902365c6bd0d953fce3c7844a9fd71af435886c71a413fa622f85a29f9b1e3c329869a9f4f3e9c35786c916913e9e5a686b318f929fe54186af14fd11867d2846091fb3e946fc88fd1bf93e96a2d94489f471b2c63b86c9168d1b2e36586c717013e361fb83f516853e2e35386bd0d7631f27c1cc7726fa31ca6ecc03d1bb13dde09993ec9eeb019c08490749e8f04249574f278096418a779c23b04ad3bbe29185ca9d4b03ec27291788393176c0e44e598cbe00e26fbc5dd0b0639ea6f6c7cf0e9937a61e984a90919379e1c583ae9bb303d49b480769b8313d4a1b4db3825643b2508c6ff0cc2126c37149eb8bea1f34a2949dd85c609da4e2c0550175270e2b985790afe33624b8d2cf04652586012844692831bd433446a38dea412222cc0d7003a4a3c05d425b8bf607aa02ec06900ce017412d90131b25096e12d805d00d2117ca0c405d84b61a8c22c845f08ca01747fe493b8bee155a351c25b00ba1a8a3cfc1d101791a8e03394688867175c28d853680bb017450891b304b61a8c219895102ea11443cf894112e2019c4b0893b286a369c2d5863728be37da4b0c0670782369a49dc17508a21e7c2a487c48f3f019c015801d0856)))) (q (q (ReplayFast.packedGroup 6 0x1d2ab04c76b0eda04d2b03c109017d581632b840f0cf136360bf81731b19580e3b8876906c1580641387e8abff1a543ba55fd845e4adaafdc78f0d4150062ef9400abf3080c86855f7864a4342afac039033e53b2adac2552b694d6618c9358a84b0d3c3ba4e839d06368ca128d7cabe71eac3d68c36abe3149c82855ef881e14942ab55ed8e3e1b92a40c09701320e2a66cd48119b2177c64954818bba178c6574f85a9020a92729cf851f360aa47295465a8ca336c2f18cb0aaa7026caa955eb842a0e1aaf4c19f028a07a2af3c5dd16d157960a281a103d1578e83b869eabc31b3435a8b88ab130684ac455df85c20b9c37255dd935a4be2aedc2e10549574e0278086aabf0cbc7f1522588c22a12856c05b0cf1078638187cf2abe1f3c381929103c124e6022922483c31f3c38187c503c21c0c49c822b044a42b418882c90f9e0c4478382972ba6521407855d98e061f3c3a850ada15a24e40e981dd2baf573caeac31b0661574e3818721291e4be2ae7c3b320e924e61298939215b17ec7d5c7030caa26b4adc4f79841a43426f9cf791be609fc7d549398b0219542fd81e10e0616b412a831b010e573c91d92f90e3e1c8449c81d719164c04aca493981320c6c3e781e30662066c0cf838106d242b402e81711d1224e2ae7c6550bf61c0c4d6555387b600e2744d5cf1d12360c0bc8e6e925f003c47044598232057a0f0c1e10f9e1c0cac9825300a61f3c38187c50f9e02542fd8459017e036c06c80dd021a554c90e83ca83c31f3c381831b25d607840ec8331125e41d2ae8c261169d573e6d48d9502fe3b226d4c17302ea36a2801c4e9200557361f384a4ab970d8c1af821102d557266e88f9b04fe3daaae3c5132b8b04f487988a0aab30364aac55c385de09daa7dd4fb0b9d06660cc81e5040a04d2a37c77728dd56e632a95b8ab830dd452455bf8bf6126c26855bd88ae37aaaddc71f25f156e612794e8ab6b4144ad295b4ab6f1e3c7af8774ab6b051419855b3807e01e2ad8c6f9056956a663f86b7169d54fe1ec95a4a9d31c0cad492f88b1b1634a745539aa7254faad7c3632b5b04bc3ba55ab96d210cc5b955a98dd21c8c15255a7828a00e2ad2c31d063e00e29e6c77729f24f327afc3231ebd568e5e78bc70c022f127afc325007137166cc85651bdd36de6e28f5f050a36da6e2c28105063712ad0c2f104ed51860319460ab3f1d5c29b522f830a48baacec1a10b9d51962ee85df1929281650994651409566e6ea8f9f04fe3dbaa1ac5f9205e00e40a3855298ab50d462a55999562565e3008aaeab2b1e443ba559383be1f124afc0b912bd56163c69584ab2317d4989558f824e04a43ba5585864a0d7a6dfd5851eb60a0c6df52ab8bf64aaaac6ca2f130e1adc511558ba7564c6c2f784a490a708dc4295317844e03c40569316ab1314ac2e555878f021dfc67c558585020a146d755838de239daac0c851106949761d1925caaff1c04abec5f5259d52ce056830f059152a6a5494b2aaf70b9c18a557989f2121a2c9c57f153d161e2c58a848af715ecabb85870b262a5aabbc57b18be162c53c457b8ae215ec62f4589aaf21624abb456faaf61624542856f155d16262c4857318cd55ee62f8ccd0afa2a8aabccccb154215f462e5577950615bc556548b890e522c83355758f063072ab9c1a30b9d55c627a863eaadf0f64225556d8d5634aaab5c76b0d4155a636086c30d762d2aab3c1591dc955963c7869ca14f146485355638ef251c21fac3f707e9535e2fa86489c43175c28c878902b2535c2b3818d117207944568e20aa6f54dc15a55618f9a557e2fa87c4aabb0dbc1e4555b91262282aacc0dd0c3d0fd61fa8c50aaaf17e42a94ced956615fc67655558aee164455354018eee5002aa9c7cf21560f3289bc739226d396632e8e5896472c8c01c555183460e1aaa7c57f157555362058556aa97016c2149549806e095a6c0cd810cd54b4e2bb92d2a4b71f3c92d5547a2b614326c0c8e91b01551635d8a9e851f0b3414755438b1615c455254d78f120564a6b5541a9be03c2a6bd4d70b6940ae476884f205554fe68285d719b5096e05a825aaa7317742ea8cd0a75717eca9c502d8baa15e49d5902caa7b05d476d553b9a16459c67e55398e0a4c6aa9bc85f11d94f669ec87409efb09847be553584c21a22a6bd4d70acd47de03691f6aa6700dc296433b82b221a419d4e2b8bf2068c71548bb8a3e180445d9166aa631d448de8484aa5f4a34227551da8f619c2a8dc3ed20153156a8d8c550af229da630d51d18c215cc53e52d38f024b4a483c9070c55235e46b862aaa5b535c816473d8d921cf2a95c28d056154a617e873caa4f1424a92c6c923670bf48d9552389161342a90c18d20e9547e8798886aa3b15bc2c48aa4aa3715d42c78a96aa3316943d4490791be241aa8bd5072a2b01540f455138a3e1804854551187da10caa87c9a90cf1543611c86a0aa171efc1e648cd831a2332a3ac78128e942b60cd90acaa13542429b50ad83a642b2a84c89b1161428685090bcaa0f07940f4810b017d54160118037084d540e3ab93b8a6af194c9ab42af85fa0abaa7ec49509a153ee27a861c91fb14649dc4581a9fa160447e94faaa03407c7a88627204d53fea738384a9fb5404a7f94fcaa03330c66c857b18b153fe2b8858718c1) (q (ReplayFast.packedGroup 6 0x2649e88a1b0d5a1afc51095ed14515cd63408dcaae6748244a451eb8eda47aab98c61d2e5f17a42e7495781c6038404d809912ad5cb60dd821eae5715342155729a25610e2b93c88f1e19482604c809724115c9638486788d4b194c35257238e0e4c6a712c0350a52491c71285c8ae432c7c2f08d04ae3f00e40d594eca6cf4d9c164571d877641d2b8dd5d500ae5bdab8cc3930bc223d2b8bc7c30e8d51ce3779472ae2b46f41e6571385e61b92b88c4f7241d5c3e2e2906ea6f71bbc9bd489d8dea130444e8670ae1b221445f5541ac3e5502b85c70f25bd2a1e2ef8a868c8708bc32157098fea1402b83c88510f55c1682c964cae0703ecb2684ab13355c060809622adff33542c88a9c956b160c2c58ab4adfb162c5535641808e5902accd5991575438608390e0adf71c04b7cc65b0dc95bde14d82a304ad5bd62fb966caa6b1e1ca9a5679acf24abc3a456f39ede3ba419a8fc0ade3080c8d354e3870640d4a7146a5ad321a92b77d58f00715bb61af8363042256bc0b556eba61a512290cc02324315ba602880c2adcf043c119561389fa584a9ecd3d90ce15b9624e93deabd7083caf5563784c258dab71d593099e1c2c5b056e1885a166c2144f0383ee07ec7814d9180be3642b6fc0ff0206041c6d34d9180c201946c856dd8c4e0882b6dc05f01fe0b3406954e1823207c4a7056d98bd217d40d756678bf2599ab03c0492c0d5276a4e838aadaf1e0c9e356d58e020a6c1c483850ee204c4a0b86e8abdb196caf656d38bf2155ab68c71f25753ee67dc86811ec15b3e16d826a9e2f02440478f16a7cf13bc9f356cd8abe5892b65c0f500f53c360f98105101138ee2fb85589c6738cc0df81b91c7538ce71981c11e1948de91b872aad9300940424d2bad9234ac5c08b8b0d4e2e1a9bad3750e815b26b6496cb16fe1abc5be56cb8d521aec5c256c98d6e1b0c3648d1e9a5734ac69286b31a4134ae35686bf1a555b1e3628d24ad8b09fc72156c3850a01fab60c27f1da1509ea13818502f23b92b5fc03108515af601e80a2ad7704840af56b9824206529d6d3ad05495ade27a85c527e14a66106838125315ad627a93f0ad6707c40bc9634ad6316bc0d756afa75a429287fc2d121fd5ab616d88e0ad57157c2ca56a9807a01e25cfc6f30dde2e7a5f5c7830f022faab53d1a925ad389610781ac9b1b084c0b74d7b9c4a36346bd4e2d8122023c71650e185a643849a7517f9c1e38047018e0722fe3822b51c1f12d455a960f896a12d47457c0ae56a182e63832b4fc2cd060d5a767b283351f715a6e44187fca4430414910569984820ba413a5697a5f65a56026969381b6419ab48c20503c95a3e0b7816d01b20084042568d89e60f84227568ba3825a2618c836900ae0cc2b43d2c908725a16009801922e1494e22d9252ad0713c4272862a9ddf1bf4777568189e21c72b3fc06100c60cf2345c6a90d1559f624e9246acf7048c0b6567985e209eab3bc6110c7d46ee39091ba860703fc181807aa6231804988567589be143ab39c5f10f9a4d72b38c5e5027614fa73dc6bb0dde1de473d87550ea61f7ab37c14f218d2ed62f7931a94c313d42524a5f976a29842c18a5e94cf2ef45e6858514cd2ed62c8858b176959b637f9336acd717dc26d56698cb61a72b33d02f0aa15996a4787210dc5598e1d483c4acc3128c2e4565f86d2431ab2ec39111e9596e08384e321c559663e783caacaf016caa94dbd872236f2b2ac70725d55806343867f1fa545b6167916ca36f041c8db518f80be463aa97c03f023606e407e81952c0201e2947d28f089e54bc01b834d04f1594e0ff855d08b159462769402ac9f13842af9402ac9b139c1ea8436ac97046c0f7819484930a9412486e2ac9318940fa91e8ac8f04aca0b535f807e4d7ab22c1f702bd590e1dd87c4a42707fc909564187a211547a4c53307f938960bf81791cd135ae7148d6b05063892777c6550dc93b2e2f58eee9d9303fc03d4e8b80da01a476485651e9139c632d92de9b0b01a46c28ecb1d1605e47384ecb82ea05fc765563f83461dcc1c34fcf9f9e1594772563d8eda0e1ab1dc5df11e9148608c85210acd3dee7738f7b1ba54da62ef9368ac73063c8b35637862e0ce2b1ac0fd043a450c03c5633882e402a8a7c5dd0b06453a9bad3750f2d58c60ba81731b5958be03480671ce60a0c6ba53bfa77e1e52b16c565123958ae48988ad2859503e3c7940ea5bf1c0496f5629882e26c2b13c6972b414fe627093f8a69f0b4c9a7562582e65892801c5ff200557962f795e4abdb1becaf652ab81724aaaab9c5ef2ae5333e3e88eb696332c646674f75842a3dd24e0c6ff13814b562ef92d4ab1317bcac453258bd64c92a21c12327dd4e0e01b9382a51707e494550fd85be43f288bc061222d4ae60f992b889ab0184a2144d389aa1f0c269562583e21162b11c46b008201e2959c077000e099a48ec17927f2117c83f891d002e001495953a3811e4e8ab10c04d218552b63bc94acac3f0c3c18580f0ac3b1764484561b80b2426c0a9561980960212b0bc8e50ce1585602c8426a16f0c7c19841c98bb6146c09d8539216e0722b09c2e7271d3a7674e8dd102ea3b92b08c6e520961a92b07d5df0629583604a809b09b156f62318de32b7a37f2807d027201e11946fd560b89d216c4a1947258e4a) (ReplayFast.packedGroup 6 0x5f968338d68afc713ec22757e1842205c2134c46505061a0413457df89ea386abeec275006605b2bedce0d06964542becc11323855f5e03583530eea0f7c097902f0a595ede26f97b6afab0f5421c57d38e7259d2be8c45108de11241ec8e10af9f19ecbe6ce172f970ba4704809105c6382c1788e1f00c20b2c08384e50e664f4abe4c1fd00c20cd440d8889227a451400a826c9037003c008881aa8bf1ccca2f57c7af7e387abe2c7391c2d56b609695aca33f467c30e57c382f25f060b88e00a2e7138c8b957bf89ca385abdec2152f771b7cb98d7310c3d29460888e0b14a2387414097b99c0e4c0e88f8e0c94a3043c7028e170222382c23e8e1d1c321ce40bd862914aa29443e687510f864c0abdbc3d3091d5ed682d8e0aaf671a0470e57b180ce044407852b7a56e591abd7c1f305a22382bd6c09105ae2222262c0c9019e138426f84e309ca384c70a8e1b1c3e026cb469613098a382abd5c0c9019e0cfc08984e109be138c2728e0b1c26385470d8e1f098a5a329adc3df26b55ea6706834b1c015e9e0838453114659d439c8e1caf4b1cac70f57a381b6037439557a188a638440278451010d5e7e1d88e0caf3b139470f579b877a3832bccc10100f55e5e08387390a255e5622f845b08a635a470c90651c215e4e1a58e0caf230d14706578f87aa0f4c7098e112f1b11ec044578b80c620248b888970032124aa2cc09128b15e269a78e16af0f041c16e827f08be4f9abc2c10303ea5de2bc1c4e11c2d5e060838e16a77b5e0470493bd224d5e0627c821500ce0bac9b28381021e3ddc70281f11c0206d4956934d0b760d64bb993acaeff19fc1409127109221dc398867f059e1c52bbcc7310cfe0a041679751ad9e004413393bda77a2122b67c2cf00c64f4a91ec67f206e5d426d9c0cf1c2e191c709923d2d9e36cc70756cf840207e470d85c51c0548f63988619094e143c91e94af91a6229a6d9ce170c8e384c1f0806d03da20cc6d98e0303ee07ec7008e1b0b825a340b5816f0042196cadb4db38b8a386c0ff8e01122f36cc706468d9c2e19ec1679037106601bc17b87ff09c213942718e131c3e386c03684c51c0a045492c8e0f122e3804109868d20ed40de0018011206d131633d820909f201b434b8e071c3a0b3c14088330e5203c470b810f1ad211d487c8e15098a41da87cc09309be1ffa262ce1d1c2e043c6b484750d2e381c140867b041252bc707868d1c02131419a8e112d9e43e495e468d888220cc140868d0cf601b4bbc83332d9e442c3f3807b007605acbbdc12f2b6d52be087820909f2473caac84890b82131494a917f86a205ba262c6971c0e387403688332c26382c1408e010b7213149f086df0daa590c8bf44c58b721a5c703806d1c3a20ccb098e0b059e129c2628e17020e1ce4b218e0f03fa026c03696131c16387434b8e0705024df410484f51c1e52bc70193e12ef61ca442380f1021e35a2a57ce0f013601b4b098e0b1c3a1a5c703828126fa08240c6977f2ef65de438f86df1c1252bc1ba8c26aeff211c6b4804f021e5df623d8084aef748ac346806d07b6026c20a84112ef256dc09785c10a595de60b893dd025a4a52423ce01101a211a9a7c6471c3935c69da8e088c8f0b4c08384e100ca11746b8934f050a0a046b48e0d1c0e46fc88f8e051c1e07ccbbc93530026202443b8646aef30b4c44688d30c8d35c633e82d30e6613846b88860aeef07b40b757758e5e385abb9c0ad03d5287e3828a1eaee328ec51f858314895dbe863976d80ae054abb5ca632ed31be454657678dee1bd45d957658dea297279fc58b0b22334a761cf3f1b4605f47615763a062305a345c64d0d1539960be8183030a399289fc0fd227d299e52f8a66aec317ec2684eabaec23aac2578e16aec312d42548e14a3ff04048ff9674aebf0f449a9575d89f6589c34b8037089d5d6e0f8855f02c55d66270862908b6144ababc02508915cee048973aaeab016c216516981ea45a2ba9c4a92cea4c9e99388a0aceb12a4b3a575185ba0a0c3ff56c5820211cc2899669a31201e2acdd15b0a1d3cc60d490749c931c7cb344e3fa23613546b9c017086d35be1c5820d070935b66b98e3f1ade0a046b64e3f85060a1471f4d739c925b146b94dad9b7e566a6cfcf311b3e36b2ba6c7710dba379aa09c61b279603c26bcd4131af2361c13f8e94ae7304c40d64d79ae720a046bc4a878bba2a1a3d4c7c72e9a0dbc3d4574f8f5a3082ba6c6fb2e9a1bec3e3861528621692ba6c6312635379622f84531bc95d2e4d684248b73130c2dc96b4ae9317942f38c8eae8f026c04c9234ae8b142431749fd8a3215c429c4833a7a220ca4bdc70913f920ce419897aae87146c09d8538ae8300bc12b4833a7a20264af68832a66b1f3499a573f910e4c9e449848ea60f166c9814e39882e4c9c4b749fd8bee1074b0649d38be2166c9834957813252043b895ed12ad27464fe89d30baa27424fec5d90bbe27f24c2c59b1ff120ce419898494331f3c4b2497b930a38e44bd86c9143138e671c8984ae7b1c143a3573b85ae445ab9cc283050a3a3ab9bc36f250d495e3df9256945317a43e249838e02260a510c70d209923ce3b687710d351b4e01e86d32d9623cc3f84a1b82ea3a6a19dc7890675168e23285a2930b26141b69209128a4a1c4a44985930a))) (q (ReplayFast.packedGroup 6 0x8341078e011c1e386cbe4855d088e11f470c50fd873a381470b825f02c6381c87e808f0006003c701820b041a3804707817922724a8287ec39d1c0a385c12f824302c6381c0f68e1d050621bc3ff8e1b05b6189c707917b00fe1fb487dc83b0445436e454850c873b385c12f824302c6381c0f691bf0406081c6b48e031c1e023c16d91fb0ffd097e08081050739090e33d83651c26385c1218d69237e381412f847b08fa384470c862906ca384cb468e171c2a3aac1e98263a64e143212fc3651c2603b406c96c90891090e33d83651c26058c70381ed01da090c86d8449263a0f6470a8e11012601048fd918e8487058c70382db04c6097c707917b21f6090a86dc1631c0e45f470c97eb1c3a0a0c87e800321b545f61b28e1302c6381c0f684791c3a384414190e50082387c8c7915f8122024c70486df1c290d960b18e0706ca38041088e0f05b6385c1028e05020a457c6b4845f09c24e94343917d1c3d4e963ea91fb850638728bece1706ca38041028e05020a082c701808f03da058c70380630422383c16d82131c36457c6b4845f22e61cb407680eb0cf61caa8afd15f22f9465e2299250a2bf385c27083651c02082c701808f03da058c7038063040a381408282111c1e0b6c444912b0426386c07680eb08a245cc39691df1c32156c21d93a50cf65e921b2ce1709c2058c703806303da0d9470c915f1c0a04148cb85651c3608541078e0f1c064d8416d8335011e222488b912b02f235a48be91df88a211fc70e91fb1c21465e70b915f1c0a041427081631c0e018c0f680d9123a35a48cb8e0f041a380c04791df2c4e2224895843b08a22012b13d1df1c2e457c70291971c1e085470d862709c2041448e8d6906ca38640b18e0705ba0b541678e1f1c12382cb13845108fe10ec708912b1146143436f8eaaac4f385c8af8e0509c2041448e923da0b635a28efc1632f66381a8cbce1722be3814270810502c6381c16d97b32f91457e70b84e102c6381c8df82030412081c6b48e031c36383c080856512550d9670b84e102c6381c2af83651c0a46fc10182071ad2380c707810112550d9670b81ed020a18a40bd915f06c9435641c822286cb05ec0b18e072eb60d9486a517d81b2201287dd0fb00fd45ee10382111c0a05e470050fd82c6381c141886f1c3611dc03f87e70fd620549cd8e0f042208347008e030aba4d84b2250dbafd6058c703806303da443c0478e030416083486d50e585060b7491e486f82c6381c0f68213042a0824700886f1c1d436e4238e0ea1ab0cd4707486fa3be381227fc47521f90e7670291bf1ad10d960f68211041a0854700936109fe386a121c2070422083470290e51c01058e86d82431c3a43540b18e1f237a382c3988e0d1c3e0b4c8df8e0506660d940f683451c1e40ec4378860871b5e44707424382c6387c7008d6922fa0e7412141639c020364075823904ea058cb1383331c2647f46b481791c0a080c10493611c360e3490950fd89c6463a1c6c81f111e08e413b96270cf6384c70e84ed08ca4762121ce05040e383c1018e0301d6090c13a81630666387c886881d10ea43f2121ce05040e383c1018e0306ca090c120838d1c110e766b48179073a387c11c8162873b35a40bc80fd03da5efc8bd91970006001488b82d305b20e7470597ed1c11465e0bc836522f603f40f6919700ee003c9d85197a2fa017c1b281ed01fa45ec8cb910f1c060b7c1068e0eafbb03b406c896188fa2584042436586ca380486dc0eb2fba38321b2c0eb21aa0ccc86d8d6906ca45f40bc80751c3e3814101820904724e9c9b08e1b2c4e19ec70992130aca13b4bfcc81f111e10ea1b2ce1d1ad203ac1428e0d1c164bec1a583451c020d94ae0c3bd1c09058e07582771c3a589c7098275066619ec0f680d923fa35a423295c11c3613b4bc98e010aca47648408162ab83084c10a82091c020d94702438d871a5702bfbd7eb2fe7436c6b457f18e5a414abf5ce19101a06141028e04a76717c42ab517d9c3a3834bdf80eb2766381c8be8e012fbb0d2cbee53b38cfe0a0c16e81ed276638041028e0501fa5fac91e53b385ba05e470282071c1e0cd4135884510e643f28bec1791c0a3834030917d0202385a8ecc565087545f61038e0f05be082470d84f10406380c04781ed01d6034c404887310ee45f438d867b04f64ed419991ef1c1145f61de8e0b22471ccc70b492f8026382421e867b27690e7670e83659ad203f4075839d1c3e24bc97d93af2ff20ccc33d8e1308ca5fdc70d820f1c060d9440f907f111e1fb403c8009121e385a872c3651c0524be1ce8e1f1ad203f470781ed01da03ac70582d1050a4bec199912310ea219c1cc91d9060e0dc4153872d20961cac704869706ea384c70197f7041e386a1cecd691c1e07b407597f1125e382c1ce833325f524be6b480fd2fe6380c1078e1b09e25fc40f680eb01ca037c02f8e0d04724becbfb93af06660d341a18e130d221dd4099935b1c2245f49d9892f0fcd0e7607e828521ca0e72bfcc0eb0d2e4e9abfbc0fd0aca13b448e8e16afeb0adc18a57f384725fc46b497bf0242023c0f680eb10055fc616c82df05a6382470797ed1c155fbe1998274afdb45441d69388aeff01b441980f126ca0bbc1728e091c0e5dfc70557eb88ea385abf4c2dd09ba1c6abf3c101231d) (q (ReplayFast.packedGroup 6 0x1246c01834f1c1e124470683472eed124626e834f1c1e5e4c70380630256380c04780c71012225c4298e1f092213cc7099789125b5e7c70544918256380c04780c709ba5e4c70380631012225c429834f1c1e385470f84dd011e031c0318809112e22243f5912b100e234c97c84910b62386c27c8e131c2e1a1c1ea87170872141c247449189ba00d4010849309220f541e984a71c263844214845108f611e46b48e1d23720a0c03f485389ba13ec27e84f71c26386c4968e14869f5e4c70380630256380c04780c703f20d3cc01885309ba13ec27e84f71012384c70d8e15112e24b62d8892c90a70d3cc01812b1c0607e4bc98e07011e04bc09680c7005a032c429867b252a384c70e981330363824bdd86df1c36385427685b12f15606e063823706ea449cc0cc841302f44c414a581381960a041418e0b2f6235a2429c34f300604ac70197931c0e00d4c07981310a63852c09c035069e604cbf18e13300604ac701808f018e07e4bc98e0700c6603c404889707aa032c9498492b0270d3cc01812b1c06023c06381f92f26381c0318035301e202444b8e1b302638542d8981589260f54c0858139c06214e03186df10a63822c08d7e31c25603ebf1980daf06384ac05c4e31c2d0d3e1a7980384be385a1a7ce1f2ffe04ac701808f018e07e4bc98e0700c6600440388d3069e386cc0198098cfe3872c01c0c72d010d3ec00803524ee384c7068d8d2f26381c34380630256380c04780c703f2201c877812f025a0084199834f20121dd470497891c161954b7b9388b00313bc2758e132d1a3852bffc0cb2ffe1e3c0b757ff825e04b432d8774af275e4cbff46998d221a643ba47d9abfe387c277867b011e387423297770fb1031e1658033018e09d4c018e1f3002384c06380d1022e032c1998325301219ec39395ff1c3a04bc2958e010c3e386c909881f111e476422e8e16b013031c1659807806609dac01c0c7059600cc13a82df3006383ac02c035300960060639801071a031c01a82df1c3e601634b97e2b0075e440635801818e0b2cbffc03304e95ff69f48e1482cb0594840964cafe7117cbd08d68925324a470056a584ee57fe34795fe818f381c16a8e0905b6383cb528381018e0b7470f80cb2fe65fee70d97f7af7a14ac30f57f39c0e0b5470482dd1c3e1b7c70a82db1c1e5a941c08e0306e20b3c70580cb005a0b2c06397b11ad2009c9ca8e051c2e034408b80350b624fa4414882f0fd6225c249849100120f549bc8e131e4a536c70c845125415a9670382cf1c16032c01682cb018e0b6c707802701e20b547048033061e4292063ce071c2e0b5470482cf1c160b6c70782dd1c3e031c1658117019613f470d97f3075e0edc19983251c0a0ec436e86272b5e0d64b528e00afe70b7470f84f71c2a13ec70983d509fa386c16a8e0905b6383c068811706e20e0470185b127d220bc44b8492a4f349e49f451b9819620348dc8e0cafdb0a0c8bd491783fe07ec1008e011c06245c70757eb819605aabf4c2391c0d45ce0fa9172afbb19fc16e828304ce212443b97e8aebb00cc06597c109ca097c33d80612eba5f7470382411c12387404882d90e5e4f4abeed75d2fba024411d8e08afbb0b7403084e504be08d4444914504da5e9619a8e0d2f370ec4707575d805e00a40ff81f103fa386c7028e0f09f24e52b64c1fd0fd6018412f97ad1c121f9c442800f002e238416d82d11c0e382c8de8d69276a19ec34b890f1c2535c60fe806104be05e4b2296c90fce1fac442881502ba003c00b96271c3e5d7470984e1121e5eb433d8d70ad93097cb51c16300f159160fe806104be000c004800502ba207c88e93af111e19ec4878e130d2e387cb13c4e505be2222764c27f1d91509670994250cfa3872a12ce1307a2138422884392256228c842872f1c39500e7088e1307a21384032809b08a2097c06584f52806387cbcd8e05090a019c08897b1234646a41728e071c12383c34381f32e525eb2a01c4f501960b9cbd88484a6c3223c708825f01964d8470984e12eb2593ca0187331c02156c70f8e1b0db605ac6c68e0d064a04bca12536188a218a49b08e1b09c64e96bcb8e1ca6c30f8403684510c5215ac12f8e1d09121ce4bcb851509ca129c70f86190b820134bf195a525294c9e12f8e151d56137c286531d89f6032c17397b110663872950c0fd252f061403c517d85b20a428bdd3af1c0d135626a843690df387491483e107b2384470b84d31d5611a453a439d81960b2c16997b11c150d9614097b481975fcc0658e1702c711d470e40cb9c2e097c0b18e070196138c70d83651ad247ec43743659c2e032c26f8e1506ca384c1ce8e1921fb11f483b439d82c6381c70b80cb09c6386c10a8e0f0426380419a82091c0a083c9b0825f0c5205ecb5140cb9c2e07b41ce8e0521fa35a40658e0f0422083410a8e0126c2386c8bd917d1c3215740af881f11aa4a5a8bed0fd1ad20d94bee8e12a2f70d9470980d902f63864121c47d1009032e70b825f048643f46b480cb073a38141b28e1302c6381c03181ed01da036416d80d3107645ec70082131c36189c11189612fed45ee0b18e0700c6385c12f80cb03da0b6c444914506ca384c19a826d002a5f7488b913982f63862065ce1704be0d9470981631c0e03b4049808f0196385470183e10416) (ReplayFast.packedGroup 6 0x46fc70281f122724c9c7075139a272064470091bf1c0a07c44378db3004e00b4065844314a2385c70e80f104be0bcc17282ef1c3e382cbbc8e06a2730084043486f83223804010919f1ad24d84707913910dd4d860678db30cf609ac19981911c0200cc993c3351c0e5f3413a486fa33e35a426e81911c02009c01680cb10de03c417997c690df294443791b99c2e138c70d5139a272021a8cfc4dd04d60ccc0c88e01004e00b401980cb233e46e40bc97bf1c0a387c9b68e07066a383c17997ab01e1467e26e826b066600b401980cb233e036c70e82850506382c8d18e06a33f09d48cf51b9a372032426e803500fe114422351b980de137413581911c02009c3f3910b1c2e13149b08e071c3a0cd414191b91c1e38341d88114a37336cc33d826b0322380401380cb066a449c70793651c1136ce01a8db3089d467e8fd8e069b6709ac19981911c02031c08b8035006603bc26e84f909e613ec13e8e1b1c2a385c70f8e0703fe024c12f919f223636cc22551b582f238126d9ce0108a244e46d98d68a33f385c12f81911c02018426e84f91c3607fc06384f31c2a024c47087e704d600d40ac855d0896386423c847d1c22588c6b4426b8322380403080c7022e00d413584dd09f213cc27d8e1b1c2a385c70f81ff0126097c404913d1152157470c919f0896114423c8e111c3a1cbcb3a519f84d613e470d81911c0213740ff8e1704be031c2798e150126018440388d309f6387c33d91b51c3909ae01a844703221144135907f0fda4c9c6b4919f1c0e46e470593e7101a11e4b51c34f1c214f9ebc096c31c394d8627298051c3d46e601991b905c64f9a8cfd3271ad209ac83f87ed103a43bc22880c72582467c70580c923714c9e135881f1152114401691bf08f611f47028e171c223864314932726c2382c8dc931d2f39467e22880c723f6467c03d52c184fe3b248cfc00704c909ae22881911c025a8c7079731018a033c0ff81f103ee46e470d8e051c06382c8df8131026635a49608e0704fe385c8dc8e0b018e00d4065844f0cf64a541358e1f10921ccc454919ea5830bbc9605731ad46383c22881911c02031c08b8035004e00b40ae9139089e35a433d880d02f23c947028e0d1c22385c70e93950082097c2628e0b27d21ce41428e07231e1a5c1a2874b13555a8e22881911c02031c08b8035004e07f40ae844f0cf644e46b4880d02f23c947028e111c2e3874262804104be46e49f48e0b1c0e1ce41428697231e1d2c4c053e9850640dc88c5139a37e11f489c8e04a37306447008061018e00d49f482e305ca0b847038e0f1c1207f404891b9300622229f4c1911c02031c08b8027005a032c07897b101e6044c70b8d691c0a05e40f8815d222e41fc00187ed2d454b060168027019603c40c88e01006607fc0f881f71c36381470192c102621a6413b53e7af7e387c34b8276a40700ccbf751b9a28a480c8044491866609e21a7d2bd1c39064601a834f1c3e5ffcc088191069e387c1788e0709220bb47048237018e008406d82e71c161f64bd982668fb309fcbf2449183220d3c70f82f11c0e04ac70182f31c1e0bb47048375046e031cc0c434f8322124470582e105c6382470387d910820d3c33d9127237a47ec6b4434f8322124470582e31c0e018c1a7812b1c06023c06387d93002600c40047d98256380c0c884911c160b9470782e11c120dd41718e07046e031cc0b4491832203bc097812d006a124470387d91c261a6422747d98922381cbc091b91ad249e4706812b1c0604b409780c700660d2c3ec8278a4f30a1470e51b98322036c93450e5850238726d9d0e51c391246bdf834f2f025de470e434f832203bc06d812b1c06009c01681fb03de07e470d8e051c1e49648df939505de387c6b48e0b1c0e0d3c70997871c2d0d3e065977f1c39064601a8027005a032cbc98e07092203c407981911c3e0d3c70a91b91c2649e470297d91c164f9c22384511b6638729f3c02d004e032c24880f124f2381419f81911c3e5f64705873309ca03ccbc98e070256380c04793e72d9d49e60c88e1f2f7e04ac70181ef27ce064470f802d004e032c24880f101e65e4c7038063011e031c93c53e78322387cbc998091c0d46e60c88e1f2f7600b401380cb092203c407997931c0e018c0958e03011e031c34384ef237238140f79279900e234c38e51b981e646fc19f979527ce35a21a7d1b91c26064470f84eb09165eec01680270196124407880f3069e383cbc98e070256380c09780c7022e00d4227867b24f25cc470d51b98322387cbc98e070d0e606a0c8d7bb005a009c065849101e203cc1a78e0f2f26381c031812b1c06023c097812d018e00d4c0e8e15303e46e4c0787750dba5d347048333046e46b442091452262224c4448295032260528dcc491303e1cac39680cb025604b4097834f1c1e607470a97bb005a009c07880f31c06031c08b835923720ebc1b890ab1c160c1c431882727d25feac0fc0cb025604b4097834f1c1e607470a867b252a606c709581d8db61b7c8dc8774b0375eec01680270196124407880f3069e383cbc98e070256380c06384e7303607bc70291bf067e5e543ea8d68b037023c88c8333240949e6031808f03f644640698333105649e2c0ac65b30295eee01684912f265e2e7039777b02638728dcc3591bcd))))) (q (q (q (ReplayFast.packedGroup 6 0x384c0c88e0100c2031c34387d9111244ac8a2978904da382c00c84391c2e117c8de8d688fb310f470d80751c06009c01680cb0126385427a85c52ab203c21c6c43d1c3601d470180cb01de0e340498e150923171430f438d871a382c06d81571c0e06447008061018e0084444914510a6387c1768e090fb246b21c6c1571c0e09ac70981911c02018406382e705c2387c7048687012243ac8044157887a386c0ab82e91c12024406382e31c165e040c88e0100c20bbc70781fd1012225c1c680ef0196187a1c6c0751c0609ac70985af0b8a506470a4157887a386c03a8e03026604c40c88e01018e045c013802d0066032cc018157071a387caff915f09fa09f40788333227a07c470282310c390e360ab8e1704d6384c0c88e01022e00cc4018d6908be601c33d843b111641fc13a8333279e0e320abce17087a386c03a8e0304d6384c0c88e01018e00cc2af8e190922055c4978e1f100635a40bc8e050c6e1ffc70a881b224124be03a8e03026604c401996a48923385cc0180751c0604cc09881911c02031c08b8033092235a48df8e0503e2200c70f95ff22be09f41999116900709ac7098e1d237a191c70544918322380470b9803018e045c0198491100607f47078033227124b627e91ce8fff13d4b87449184d6384c22f843d1c3601d470180350196024c0018e1500f213d42e284a50fe2185c25388a90c42143221ec0330922381c3ff82ef2fde124470387ff05de064470081ff04d6384c2b280751c0604cc09880c7022e00cc909881f111e600c89e80910126004c7048e15087a19ec13e86e106ae1dd240dc67b04ed1ffe707826b1c26045c0c88e010ffe484c40f888f223a124470381ff0aca01840639803227a5eb449747ff8922381c19981911c0207fc01982792f9e09d2248c1911c021ffc19a84911c1d1ffe1358e130ffe387c34381911c0207fc2b280c7022e600c40d913c8923124449647ff8922382c0c88e0103fe09ac7098565018e045cc01915f227a1ffc19a8e0513bb0edc70747ff8922382cc0181911c0207fc1358e130aca031c08b911b227a1ffcb504491832238040ff826b1c26159403080c7022e0084bc084911ad246fc70288531c3e457c88d880902f6223c495ce1923be021a429c26b2f12384a248d781032238040ff826b1c261594063827f2f664b24b42843c80eb09ac70981911c020184063808f03ee124470380751c1624acbc0867b10a6386c2b284ed1012223c8ec843d08a200641e891711c2209fcae98d6890a709ac709978310a6383c01680751c16277401380cb2f02448c07881911c0207dc0478061018e045c400882723de0ccc1d783712406065a8f7c08f0922381c0c88e0103ee01d47059781125619ec06390e52231214e03a8e0b0922381c0c88e01066a214a03ac0751c3e124470381911c0207dc047826b1c26031c08b8027005a032c1739803224603c4bd881131ad2381470b817909c238343ff9116a24701d470f81911c0207dc047826b1c26018406384dd09ee13f44048e151c36385c4479122925701d470f81911c0207dc047826b1c2601840638e0b2f0247bc404888f125613dc27e8e151c36385c891c3d50aca5fcc21b492b9c16064470084911c0e24ac19a8e0f066627740c680350042009c01680cb2246064470080cb031a01d470f8e0b13ba24ac19984911c0e0cd4707923d1c365e040fb80c7011e01848f78801104e045c06583af0dbe0dc4bfe523d805a009c01a8021075e539cbfb838aa3df064470084911c0e24ac19a8e0f0666382c4ee80751c3e06341358e13006a0084013802d0196139c70a86df22470ebca738de6925709ac70997831c16214c707978100ea387c0c88e0103ee023c1358e13018e045c065913d0aca157c70d8e1909fa48fc37d861d0c6a1d42429c9dd2f0201d470f84911c0e064470081f7011e09ac7098061018e009c01680cb23de20044959123112615947048e1b10a603c436f8e1507aa124c901c5af2ab147be135980c93bb5e0403a8e1f0922381c0c88e0104d6384c17982ed1c1e382419a9783224501d6c01826b1c2601d4bc48e0a80eb064470084911c0e5e9403a47ff866a5e6a03ac26b1c2613bc0c88e0103ee031c04780611012223c40390ef0922381c3438117222e446413697890032382c21c845100ea48f2248c0330ffe1244bc089dd1c1512460c687ff23de00cc90182e905de382470784912245480e3ff9806a3df09ac7098191004e00b401980cb09ba13bc2768e1f1c360bc413e80f1064a04d42959558a33f0bbc89cd79104e9448e0c88e01011e07dc0638061100e21d48f747ff84d6384cbc1819104d606343ff82f130061a3c70081f7011e384c03080c7022e00d40108027005a00cc06580d320fe480c9098e1b09fa187c29595b704e91ffeb0488f30d361dbc09a426b84d60644700919f1c0e0cd47078e0d0ffe07c46d9c3b31c091ffe0c88e0104d6467c7038e0d066a383c3ff886f8762382a3ffd1391ad221bc6d9867b018e00d4bc0827f224613ec2238451206e1ffa891c0c710de36cc33d91391ad209fc70f93272246387a993d7812ea1467e89c8d6910de36cc13583330322380403080330d2e4564b4c82751c3e38747058e0905de1cc4bc082851c1e07f49d488672d3d44e66d9867b04d60ccc0c88e010066) (q (ReplayFast.packedGroup 6 0xf5470d843920ae42123ecce07073e3874419806701960a0442280f10fb2385a422ce1d05020e7c709868106ca387c8df8e0505da0bcc7048e0f224e423481d4843873e384c70e86871c0e1a043ed97c51c151f6e1cf8e1306ca387c70e8833237e381403380cb05ce24ac70b80f11c2a097c270845d09fa0f5470d84390c4e44ac451850d26f21a6602790668d0f0d9470f82f1274d0e7e34c8e1d06ca387c98e8e0b073e385c39c80db237e381402693a71c0e0a043ed88a710ce40ec4ee8e0f0d0e38023edc6991c3a0d9470f931d1c16385c39c97810fb65f8a420c0390fb70f641f08e111c2a11a4b3a46998d3238241b28e1f1c3a1a4c41980751c1a019c026823b00720cac946469986ca387c98e8e0b1c3a1a5c70382810cf60e7c70b8739237e3814893914510ca40ec4ee8e0f1c020134343ca51010d0e7e1b28e1f263a382c27d8e1d106646fc7028067019603c416582f105da0bcc7038e091c1e0a0411b839f0cf6099c8a288652f8a40ea1cfd1bf1c0a0d9470f82f31c1e07cc1768e0901224c747058e1d05e2381c140806305965e0470b87392076218447084df1c2a0f84bf143659c3a20cc033807506ca19ec33f867d1c0e384c70b825f09ca1cbc0268239274e00e406d83cf07b20f841cf8e111c2a1144ba9439f810a4d44bab436586ca385a1cec2d311110d961b28e131c3a191c705905b073a38641b28e131c3a191c705845d0e5e097c8df8e0508fe384440d94252256386c45194030d0d0e761cf8a2506ca384c70e845d0e5e097c2778065106646fc7029759114622a4895843908760f542ad855f1c2a386c700885309ea0e74404439f86ca384c70e86471c16044422e872f04be13bc3878833237e3814065869f23460e7c34c8e1108fe3864bac88a3225610e421d83d50ab65f7c70a469986ca384c387869f073e387441980cb0c8e382c08891a308ba1cbc12f91bf1c0a206ca12912b1c36228c27a8687acea38521cfce1d0c8e5ed21b2c39f0d0e382c34c870f073e387470b872f0d0e382c42091bf1c0a13e470d86270fb63454320847d06ca4d4470347db8e1e0e7c70b91bf1c0a13e470d86270fb6345a420d1bf1c0a13e470d8e170c4e1a645c28b750fb7516c3e697168d33110c82d4687873e13cc70a8093237e381427c8e1b03ea385c3138e1d0e5e097c26e80dd0e1e0bdc169874b0d0e2e144bf84430fb602249bc468781ba03bc70e82811c0e4e9c2218804873f3874419806700ea0e7c8de8e0b0502381c706804d047200e41f1832b0d324a3a1cfce1d1066032c1cf8e070d0e382c08891a28d0f0e7c7038239237e38148cf8e0f03e6385c2728e1d0e620bdc3878e170e9626044bf90e089d72244430439f9c3a20cc1ce91bf1c0a0e7c70d81f50d0e383c4208e0b2f021cc4275903a90830e7c70d91bf1c0a07d42788e1d10660e7403380cb022246a4704980328b11a1e2788e1d106646fc70280cb2f0a382c17297b0873f3874419839d237e38141cf80cf03e607bc7078e032eea4ef21cfce1d073e382cbc097bf2ef113ae0318e1d1066019c03a886510c2451496382671c2a08d41f0804d00710e7e70e8833073a019c065811123525ec470482e51c1e0e7c19a8686873f449c42288731082224c08880750196210c1cf8e0306e243442d785c51c2a13acbc7849287330e640d649dda37e381403a903b1c1e43b4706492f859e138422e86812f2e228c89591452481135627081f102f6116c2af84d5002638fa26ac17b08b61352495c4f705ce5ec2429ce05019607d40f78e1b1c0613d495b9436908f46fc70280750c4e45d470d44d583e2157c26a481b89c2114c8fc4803a37e381427084fd1c365e8431393a48fb3384c70382cf04be13749a78e1f09fa386cbf989172f665a1a343c1911c01058e06584f902c60b8c3438f7282c713e4705844f02c63864239825f006e0f3c1ec83e11c22385426f95a11c3e1cccba9416389f24df40b18e11089e5a3402080311c2a38743ec8e0b050a1ce48ff47d981961a1c8d1439986e20e62346c1792f511a1e95781131c0a385c1a2ce0d06660d2c1a28e011ae2383a21ec27f059e5e0403a80cb0fd6451403f92c1101a0ccc0b8438d84fe0b3cbc0867b21f238543468e1c84d738040fe8846832301d4bf5415785c644e2063c1f5274101d61358e132f06385c06380751c09031e1358e1302ae381cbca802d004e0e3470f843d1c36584c70580c7237e35a4bd9916c818f0e3470f81571c0e10f470d8027005a01d470291bf2c2635a413f8e0a80eb0e3470f915f300601d40ab8e0704d6384c0c88e0100c2031c08b802103e2247488d88891ad205ec895892a871b600c03a826b1c260644700802110a6382c70b838d1c0a24748498d68871b214c7058075032238040ab8e073006031c1358e130d0e5f244ee4075b00609ac70981911c02157c70c81571c0e10f470d807503e207f47028e0f237e24b46b48e1f1c2e5e1c1db8e0a80eb09ac709838d1c1e01d417282f31c165e2470f40758fb2055c7038e0d071a383c1358e132f6601d4872886e80eb055c70380751c0606447008061018e00cca2c8e0907024d249c482a721c6382a1c6c26b1c26064470081571c0e10f470d8335071a200c70f915f09fa5ecc06381571c0e00b4bbb911890070e340ab8e0704d6) (ReplayFast.packedGroup 6 0x2447048241012638540ad80d72cad0d3e31b87fe869b0d0c00780030666064470081fd02b603cc1b28d69069a382c0898e171c0a11ac0bc93b100f10d361a1808f1c06003c19981911c0207f40ad83651ad201d4065834d067e38140bc815d22c220740db887507310d360ad80f306ca35a41a687ef10ce38741428739060d0d361b2834f1ad10d0e0c88e0103fa056c07983651ad2017c47087e71c2e11241a196a31c150d0e0ad80d701aa01d47068343069a13fe11c935a8893056c1b28d6902261122135c1911c02383c0fe815b01e60d946b4826b087b47eca20426b866606447008e0f03fa056c07980dd06ca35a440681791c0a0cfc0898e0b04fe09ac7088f251c26117c4018003002249fc764426b80820e34235918f0fce0044885826484bf19ec21d415b8faa384c135815b09f2245c70d415b84d6385c3ea8e1300da13fc703825f06ca35a406581911c0207f40fb81ff1c1e380c70d9365012e49647048e1f0e66056c4208ffc82b71f5470983651ad2097c27f8e0704fe09ac0c88e0103fa383c065806d26ca382421e87e7221646b40ad8a4e887b385c3ea8e1306ca35a412f84ff1c0e09fcbc0838d00fe384422883d9088d09ae70b826b0faa384c036825f09fe381c16783651ad209fcbc080750196210c704843d1c220104235838d231e1f9c04980112216385413284f306664d94346443d9086382404c826b0faa384c036825f09fe381c16783651ad209fcbc0805f01960f6421e88890126385427980f105da387c422867b206e211e2289076908b13fc7039809144910f63ea8e13087a111c21e8e1704d61f54709825f09fe381cbc084fb09e6387c70a87330126112c33d96ce9087385c13587d51c26097c27f8e07059e0d946b4827f2f02017c04894592752222433d88d30fd60e3470883d9087a4fec8a08e1e887b0d946b4825f09fe381c13f8e170fd60e3470887d51c26114423c843c871b0104235979884d7385cc058e1b04be13fc70382cf2f020d946b4827f03220e341358e0f0faa384c03684e509be387c70a809b24b10e368dc87d51c264df47088e1706ca35a406787d51c26097c27f8e0709be11ac70a838d2d192106199807501960554be047d59c2e097c27f8e07059e0d946b4827f2f02117c27097b30fa9200e02f88e11112463c90a87e7228a001c03f815904c9191e2dd81ae89ff191c1788e1f04be385c39984e505d2382404882ef1c1e0b2c070806b2f020d946b48075019608e4401934f1c26387427f8e1b02c619ec13981711c0207f4be544ff86ca35a402f8075040213fc470803b113e2102401c3651ad249e412f47db91221c623ecc32b26b5191e70b806b0196387441980f1274e0d946b48e1d08ea097c39c828505ee191c709869708861d2c5a5464784be191c3938e1e84bf382c12f8e1c8d1b383c19a97c08d0f010423591fe88cb0b84bfa4449868a3812222c45f2f310e7ebe18e0484bf097c33d917b04be20cc065867f0d02387c709826985ce47da12fce0d04be0ec41b28d6900d6381c141806d1c26600c70782db2f060e7a12fc83306ca35a403a80cb04be0a0c3438e071c1a468c8a88239069a13741a1980326b6384423782691c2627a434695c084d33844279844309a63aac629425f84d2387c41983651ad2032c224825f1c0e1a7c16e87d9235203c4704980305ca02448938e0f228a11140c88e0103fa0cd4bdf93e8888b0d946b4846f08ee384470c937d2f7e4e6c70d425f889209a470f88330196468c12f8e1311e6385c1b28d6908ca20cc03a915104721e3c9ad8e111036010444787f12f31097e26e807509f211142218e171c36097c01d907d04e25d7212fc3651ad2385c23a872f04be5e643f787f111e222a436885130f26188431185ab1c311126224917a848b091413b444984d2387c1b28d6901960b743ec91a91c12600c893910b0fce112470984ef073d11261b28d692fa20d946b4807f00f601040c88e11101a0f6423c84488fb30b741b28d6909ba600c1cf8e1309f213cc70b8e1b1c2a1cbc23a90f92fba07ec10082371c06383c704838127110e7e23287d484d320cc1b28d6901960b9c70b80f104be11d426e84fb09ee13f47098e151c364654049888d2256223c87787f1073e4ebc1348e068d0f0d94bf68d68873f20cc70b83651ad213dc70a84fb1c26465444787f1111a43bc895809309fa386c26e847504be09a47038695073e5f6c03c8e011c1a0ef48da439f86ca35a403a8005008238448a8823926b60ccc1a9892884d30d946b4807501960a0c9cd826900fe383c19997c3076e38121b2c6870cf6210c1b287db1c150d9670b88430d0e19ec1cf8e1306ca387c70e883300ce032c270845d0e721f6417880f109ee200c70a88a307aa5ca2421c6870cf60e7c70983651c3e3874419806700ea036c0888e0b1c2e138422e88431c0e1a54706804d25f608e41a180392bfe4d6c1e783e71c2210e470a912b2f4d210e1cf8e131c3a385c22e84e10222382c07980dd01b61a1c33d8833237e3814c0982cf108a24ba343c39f1c26387441991bf1c0a1a1c70386811086036c06e80f30222604c7058e17125e0b3c270845d108b211ca1e968690870e7c7098e1d0d0e381c34083651c3e20cc8df8e0500ce032c42187d91c160b9c4958e1701e23854270845d09fa))) (q (ReplayFast.packedGroup 6 0x3e2472b82a91f413bae7a28eeb02f2375a8b8d4f702e1410e1c980a10bce0ad682182b4a2c31de43bd8c5aa2bf1be4b8c51418caa078489cc41320153186666858b155d316637486e305da1caa62acc5518c2316454c857d1985449e02c972aa2475a6413d82ef070909161b0836305de091288cc2e5062a036499e510f9e663b3c0bc8daea2170bbc13e50f98a4a57c2826c6ff2099242e3d68317121543d6270850ea1df01141fe969b01491f7603287dca1db0d9434e50eb8aee518a872c56d0889438e6428c710aee319a82bd0ab2cb1404e80b92348e870bcc10a901303ce13f43a1905aa05b1af435d8c848e87415c816901303ce07ac092809709fa0e847bb91e30fa240fc3e2878f0e86438618c8774a0af404c82b81e6a12714643c093bea11b00a400e8256a0af085427e861d0fa201b40359013042a0bcc27e903f20ae0f347fe92370f1e416e30f81a3075d415e10a82f309fa187c0d1921ca07f380491f47439cb24a9c025874302292476270891ca06f07c410f50138bde17d4809502d842a496404b81e7278a17bc8a34ffd8e8a1d0c3e24feb830248827c6c18124213e2e0bf952e9f071dc419283231352402a7b9c7cb2ab92e6e1c9839117353b0e036953e9a231dec6884e9d835a06cc10785c887e33a741f88b54933703ec01e899b23293aae946844687e7008c019815287e30fcc74e83f1168d3a767c683f29cd7042c0604e3f893a36cc85189350ee2015492240cf8f5a5972064c595117e230c4428839086e033c064821e9c3f13b4312855b086e5c342ca4e1d8c32120a70dc181244243d49084e1982364d7a70bc4e926dd38560f3805103c9384e02b805303d13846380933696470c649ac8b229c1f1c1ca184e0d824a06ba705c125040606ba704c10b1c0f014405e4e05863e05b2701c52b0a524142700c7cd264135f6ad2877496fb2fd46388c67117631b2358cb7d0d4e1ac45a34b7d96921af45be416382c63fac6be86c10d6a347a6becfeb1afa34926d9c6ff287135f63328feb2ad935c6377944a942300dc15282ed142135a633183988fbb5d7c27787dc943f1c1c50f4d3587023dda043c04d010d34cea9b866a99971eb41c894f4956b142439d4a518e0a1f3481f4a4f8df65b44af68619280d27a6426828693bb1f3c38383110ea1270e391924e93030fdc4a0497f883e24ea4afc75b209124be3cd81871042246a494cfc11f0e0dd479149178f0233aa448c5e502764bb2437c9c310de162c2c88cc2911b2ad4b7f4875813613d49c648738c0240b2437c9c319e2270c2c28cca90c3180467e484390862ae4550856d1559214e19095f6908b3a744228e6b0306363a422c17d02ee35f2421c8432a862a62421c58328112106ad086e4905f03ac13b481d86220f1a406c4f923c5200ea138ec28fab1e3c9a692052c791ef63878eee8d1b203c09f44c58ae21112226c76b029e5b4c224c3ed0ce1111628c83f70bc614da21ec021028a541a21ac70105361ba21cfc9c108160e7601c866305460e6624e926a871b1c344af43658ee21da41af434d89c60804470434585e64e4a1a1c10d00a602fc89a85fb25d60c5219fc06708fe50d2183c103073909ae025927c84cf138c07d84ab0b620654417882b112e1fe42468009014909963e081ea8323041493a41639f064e047c58c8082b70154aa941578e5613dc37440d181fa58b2065c49700eb1bfc95d4073898e2d82008c0110666058c0658e0680230d94039815b022a058c70380111c1e08e40ab401182b6385c0b18e0700ea064470083651ad201cc70281790022034406680f305be591470f80770fce5b24a1d424187024e5c9a490d10bde5dca0b1ce0d00220b6c70782cf10dd01d60ad80dd01b60354bc580731c0a00441b28d692606383c1688e0b1c2e0d148a8407382b6044c705801105a2383c16797b88023056c06b801100e6131419f407386ca01cc08a815a80e7004406781911c02056c07980dd01b603541b28d690226385c702807302f2381c70683b11c1e5ddca204073af06384c1b28d6909c6139470d8e1f0d2e058a008c0112f7200441b28d69032238040398e0d02f236ca039c07300220644700815b01e60d946b4805f1a6634d403a8e0b04821f9c3f687ef04ce20ec4338e0506020c1c0f8913f04461bcc47085e10726023c3de424180e6056c07983651ad201dc13280030481099e1d98e0c84cb056c0c88e0103e2381419f81ff1c3603cc1b28d692c4601fc708979508e6384c9be8e18848301d47058073032238040ad80f301ba0d946b4805f11c2222488794610fce4514003807f04ce114421a867b089a384a03ad79f002101ce0ad80dd01b60354bbb4011832238040ad80f306ca35a470781fd0022382c0898e0502f2099421e8e06802309041b28d69002209fcbf4826a8023056c07983651ad2017c0c88e011c1e07f40088889228a23843f3824101ba01d470882651c0e0cd4a2091192582385c33d8073088a482c70942658482032e0ad80db25f501d61b28d690082032a008c2411c1e0644700815b01b6035c03a80910126000c0088e091c2a08ecb2b8e1104d6032c3f3910b04ca4bec7034265866a0992135c15b01b60d946b4827f04ea381a065c15b01e60d946b4807501960e3403b833f073d0906707826b1c0e0d0c1a68e1100ea) (q (ReplayFast.packedGroup 6 0xc6483380d526b6045ca978e3d223e431a71ec10503e23a8c0b9891f210238f272ec45108f611fc13c835b2d2a4e9cab3825309a938f651e8f8f1fda401c26f973a947b13847d444d5a74e1e3c026823900ce0c64833808101aa0b241ef95ff0e1a40bc216435b820a07c403082392d32454413a90d72492036c16582f10cf63c3c1ad90111f263fc481484e101221cccb13911522560a9c1548fa900e639821adc10503e2018431484d51f1e405404884e52202514213cc1f1002611fc23d82391d5a407c80681730232157c13c969922a209d47c88faf05960bc40488103223613bc812427988a211ec806847f203e157c0098ead2d9a207c447964d2032013419991bd20ce020406d8e5d274e4afc3c794072041004e23f847b1c7a0d6c7aa82790026407c806855f024a3cac0408e5d0376051451e427982f6557a009cf55024a045c71e835b03e25a5c199847f08f611440ae911d1072004c8088f290c524b040408e5a8027045c0f8833302ba207c447810502520494192823909c209e433d843b0872157c0098f2f2bfe40a48de82d31f6509e69da8f1704f13d56b4b804d1eaa419a7d4c43b2faa157c80d4f2f83e2138426a911702423cba787cf0f1f513d5611c806701aa036c7aa956c86b75a5c033913d11f2048c1a9835b01aa13fa89ec32f1dd13d563c793a69e73048c8a9816a9e1f3ebc26a8fb29c7b11ec8ae8f4b1e9a138423f8f51009a08e403391bd2d2e419c0408f390666035406d80f31c7a4e9c046878f2ada045c1928123024a04a47668f0f2bfe157c0fb8f5505a644f2ab6c32d26b5559e23d878f27e93a8e7518eb11d5a3aa474c82d109a90d2e1a59696aabb1924104863ea8331954a0c8c588a8f151c839554d886a13dc96f4f058f5a3112672cd1919f615b46724ebf846e0b541484dff81ba036430e4dc59b8a37fa75aceb503de07dc75f4eb59e0a3ad2aa1c7010cc60a643724a1b94363722a9fc29b239136a66d486448b2715c42c951578eee455aa9bc06b007209dc13a852b26ad54be27b95a127e214acaff4135835614ac09a5527820e11a4be952c3a32e4b0c94d538581324e128ccc08f233154962ae92b6818f137c08280c723e90dfe106837f2e71543e3008c66a9df53bc7a686232a0153f6033804b2ddd53be312950082c7058c7f154d79fce58047b754ab8cc2128c375545f89ca517a810cf911cba0aa47d74fada0421cc47d6527b81d60364108820524f546c608d81bf2361529e3e883c6a80b50140f14077807e03f40bf8076a80b50140da54a18eea0cc4094935aa92302441668888a3574e848d5964ca90f178c1fb9491130151d63b687710d39271626b89c509a12f4ea3a8cb50df22f4aa3ac6f70dea2ec2a34c4f727e1518e24e8074a8c31c3c6d941c9843216140e454598ef21bbc067544b841e06c2a20c5090e8150f638f973ca877104c932401f803e5afaa1cc77f0d6e1e5aa1bcb250b062c3aa19c4f70949509e0bd8d74a84b1bc43778cb6a8331ca495d540b961e178466d54099d1a58c476654038ee209129f4cce70bba346a79dc771064a543a5aacb550dde2d6274dce9b1e7605cc77042d785b60b5c7ab53e7825a5f8274ece9d0b9d302e3c18c0aa7a717dc93047898f12307a960c1ef2581477e37a91dea79f175cba14f8b83de3e2a8ecc4ed23b1135608284d49c4b05ecbad4de5820a5d6222ec45d1bc9126624c8e248d171dfc345513f83e244fa9dec0912db54ec607f96c2a75317a4b3b51b789ca46da9d2c6fb2cc94e7e13f939ea743139ca19539b89525eda321c7d10c85383e3e78e0ea32f13848cb5397857253ba860c2bd21814e4e02691c09257026c495538d8bee5532944c70525114e0e07a96a8a70300f4b65537982ee594a9bbc55b2ca14dbe0dc964aa59b17ac9664e0983b63822705c1cf1c15499637e9264a6db1becb684e2d811a38b20dac20b03694d9601893829c4315cc710536180ce58829afc77b28e94a2e032928aa6a30c94ad7534f8df6562a993c6f92a4d4ae608192b8a63b1bcca924da98bd252aa2c4c1771b5115ee2bd8588897b177c25e53118bda53f2360c6c1290d4c0e1ec83e30aad4bb683b84d6a593042c75d479f82161e7a861c05721854b0607b972ca56f07dcb5d427984f209dc19982cb222d0d0e1608342a54f13a425486271bd2556c848528f85525af27c2c05507b6131c2144f798702036406d8f791f0a0494bb94647841e04940eb8646a4ff0ee43e2527d84024f4a93cc7cd29410bbe177827aa33f19343548571233d49d62ef83f70b065baa84fc591213e432a927d4690f3549062ef9744a47b51ec4c0523782b224ba77dc1591df548763c39636a42b1f3c189842ea4271e2ca35940b23db0bc497d519fa33e50b28b3d167037a4c428a7c5190f02160c2ee90bd229e244c488891b115a22dc46f89fd285a159c290862b008e07c40b9813d020a203c8f640ad815a04528ffc4892416121a40cc81901a52ad63788ab4a3f71dec97651f98b3a05ac091812f1ff147de3e894d6a3df4ddc3cb51df8bc6529a448c77b112146e60ac85731cdd190e2fa8642a36b1934a9a51ad87261bcc48451a38afe559a8cfd47b0cd1465629194b7242d20763e7881c855f1bcc157517b95921acc5754f89884a10ac02a9070831f342c0c78b2c9caf) (ReplayFast.packedGroup 6 0x9fc76f83bd065e3b347d1962e92c7166c3e886c913be27f475b89629aeb14ec4fa81590b3627840358069004e00746ba8e69199e259c0a9813b1ccd35d62cd89e100d2019c013801d199e259c0a9813b1ae939a62cd89e100d209fc74f832f1cd2333c09d89669d3f166c1de8e6393c21f4407280d700d2009c00e8ccf0c8a259c0a996d90be604ec05e8e628a7701ac03480671e1e2544771853b13ea05647678d8f05063ba229dc59b0ad61144035806900ce40c429d8e9f02b23b3c1418d8e9dc71f4407380d70c6e18c41e68f090f893a7e2b590310b361144034853b02b23ba229dc91b1042244c456862100da01a44ed90111d3e3cf429d8ee3066a3bb279ec1551dce07d40c34e9f80d2019c09b813b1d0608bc4ad453b8c4201a40338027003a14ec74f90071ef53bb679e8eed076e3e5a808c06d00d601a40338ecf1eca36bc7b6815502ea14ee276853aa01b105c16182569c4317fc7105007845e054a473c8e710613fb62b9942c9cdf01a4013801d02b204ec0a98e6e8c87190c4b38069004e007477889e1129a054c09d91b89fd7019c03684851e1e00ac00e941f085e5b827f4c5e91c013ed62f593089f5f54f474b4edb80d601a4b608eda9f531f344b24fa380d2019c0b9817f1b313e466cf81c11ad93e3e03480671b8e05d476f4f5382423d4a7bcc4e1086d050e2d3852f02853d562d784a48a774f0430488d12256494421b851d0a753d4e2d781949e9b02fc0f14f4b93fa255279cc14f1d513cbe38087c49e571eacb0e45038a06441a794c6f524e93c3e0368067090d3c0e0fa821e9dfb0c6caa84ef9829e265cb694eed80da01ac034969d1dd93bdeb7b92d69de317c49ae47a38b421e8a76cc5f1260d37e63b9909706a5348602c9514970f4ab4095934d04160d9a5c0c77507064eb256dc7810f062682362c38f07222b6a35cd0530dc91aae35586b91a421b1463e46b98d721ab463b46ab969a2e043558b8688bb11746fc943f20193af602d929c9bdf1b8c37482ed275911767f4845d1bdd3ab620997248f43105c2cf87a10f7e1f049944ea98bf21562751c7690ed6167c97749fd8bca04ec4fe4e8d89562412068cfe51fa613b47e98f431fba3ba40688dd49cbb1cbc39c8fb49cb73d1c88985f323a9396604b944e971717a42f8852c8d971b2cab48fa318ea1b345bf46cb8d963204b638b8a8d971b2c7d186bf1699391e7a986292045004e00980869c7b4994b7b48538b8a214a712c5c109ea5732429c853070a43426d4c097207a1a4470640c78c4e031a605d5590c811c6e13c94af0e352dae277843a8e37139416987330e3505962b2816496cb1e046054aff89be12ac286915b014d2bce048808d0126391a578c7930d3528f638391e090df166c2f88558908740bc2ab469b90de210a348c77506a714ac1a9439b820e1ccc1cd43538a5200e21a5c58316c9004e009969706a60d2c79c833080275a5c1b6801289ff0f9c9ac4013ad2e0da427f969706325a5c026906701b64e9c3c780d500ce0d840098e590d1f04941984013809a419cb4b80db274e1e3c06e80d901aa46fc009823900ce1dd41988133205e53f40a984410a520f9c0eb84810d363de486895590b4e36a4a2d925689ff5a5c026906701b64e9c3c780d5010246fc009823900ce13fc34b868f09020c64aff902f0662563c0a990b10b4d13feb4b804d20ce036c9d3878f27ea5a5c026906701b64e9c3c780d50472019c34884411ebe53f4198416190de5dc2009c0132d2e0c640b09697009a419c06d93a70f1e20cc03384ff0cb6563a479caf115fe2bcc57a935e89ab15c42c18b6a86b745741984161acbe5a5a009c16100263bf41a58fdc80270584009847f009a08e403391bd11e65684178869525f60d6c8e082a709aa0af418c91bf20ce0264863935b2bfe03cc1a581331ce63c0475e8e291d9a010c0c091b086b723cc17892fb04725684347867b0d2a46f4712845108f6004c0b08a3d09c2013403384090cee104c71e80991e7654dc1ad97d71ce63be476f8ebd2faa041c44387f51cb638a415e96069cb7010c0df93709c7b499c33b840911e60bc497d82392b421a3c8de8e2508f6058451e804d00ce3cec4d4977b08125684347867b05e2138403284511df23b7c76c953706b6024cbea8107059a3af4895888903da3c0c48fc4fd0c3d23ce0268239123e46f4712845108f6004c0b08a3d249238f423d88f3066138f6924867b047209d416590d709c201948df834b1d9a3be477880932e4e5f52712c04d1c4a38f4b4c92491dde5bec8e04e3d8472013448fd567123d38961ed804d00ce08e4aa9809b08f65684178869525f63d7ca978413280e13548e04a3d9dee0d2c7e9427989ca1ccc2894161ad2e09e40b091bf1e99058611c804d02c2247eb49827682c309e423f845100ce19ec139891f09c2058440f888f147a476421d855f1ea2409c087887482c30ccc13c801308fe46fc7468f51023205dc2af8160923f09e423d91bf1e950d6e2048097135204ccadb4279802611fc23d845103e209e41ad83331c7a4ed433d95671c4a247c40f911d111e20e472e90111fd606dc0e08e5b057a444a72ec67b0dbe28f2712ceb11d521384712855f2ff138f68de9695274e114423d847f04f20d6cab3878f0cf60ccc009804d0472019c72e93930826)))) (q (q (ReplayFast.packedGroup 6 0x31b42b784c198e2320c62f844509821e8e2c28a848983195462f8c530a121eac636974f0f621d743d787a30bde2bbc93283ed0a6e22c444d84bb0982122c050843517491e8e32a86fd0f5631b44d693010b9115be97a96e50ede261a222cc7918be31c46418c53084a1e8a1cec8db0f5631b44e7974f0bd2269c22285230b3a4c8c2a880590ade0e741ed8e2b0b9e0dfc1c083df29561e2c91f456f8dfa4c4a222c8db190615bc22249b398f2317c629842507ee3572222cc5f0f5631b463385e90f921d6c989941b0dfa314c63c8445116223a44c086bf169d269e3d58c6d0bd2236c3e489a70b3a18fa4d3c8db12b7317cba787ab18da1f244ad8aef0bd24c4ca0d86fd0e02314c63c8425174a0fdc0508d3d1cd6191246dc8db190a319c2bf8a8491b7269c64189b3042a17fc6388c850f5631b43a992d1133e236c63c93690caa314c4efcdb3139713f430e49b3803a5d3c4d38c7119061eac63689cf1366317c29185eb259a4bd498a84a318a614248288c8318f240b46b349b3ae9e273c3d58c6d1366269c6388c85190614bc4cf8c790caa261c62985090b5a358a4d9c5ef12b926be4cf8c84934f1eac63685e9190a320c4cf8c7913471bf496749a1803a380a4cfc7b10f6639ea4aec01d03462574978814b1bf11e8e28487a2930f17b424e8399253217321facc5d07ea31da4bac2a312cf00741a996610071257618d81a32dca384c97e950692b74f7ca0a86d927210e7600e84292cfa06ac1ce49558f5e1d6ca4986a91eb125463ba894d803a405a4a3c98128f611123dec28d0f7924fe35f8c7290d715dc85047a387ee356a3a6c6fb0e9903a6afc81ea81cf102c43540e5870206c206bc78f089d01ae2b292c280d300740a595a680cf1f343a3405d84e25592015d5ad02d5007600e836f00ba272c00e92b512a200744a389550b421e8c07480e5140a187400e87cb13424a1c4f7893f01d2039c07280d700d601a4033802b12ea50a44a6910f1b5e08cc0ba85ef1d221f140e785cd269e1c044f94955803a4a1c03594291ed525464ad895512a1256e00e92b5136525560ac801d250e288c4c3894d80d601a4a0e4947928e15ac8c14947803a0dbc2b5908f0039250e1e883fc926f15fc91b453b8ea61d749df41ad8a3247ea0c3c5e51cf5050e38491da803b00744c3406d8dea3caa014c7c10799009e3e8912e803b52144a8814313ee14ec509806d21d6246c46f8821122622b42bb8029035a00742d380271346267c2f78f4a804f01a40ac8ee512b6277a00ec5d3142603a407280d700d200ac013801d0bee17e42f580bd094a08cc0d7895d1346086486581591d16061c7118ec51d6618bc2a491c71c6506b6875891b11be244445b85770c02147c86590a9229e25542fc899e828727dc03680290a76284c07480e500d601a4033894d135e15e40ac81431406185c3008d971dfe3b9c769827f0b4e152c76e83bd1b09050e509894d0af217ac2f789e10b4e39bc4b3406d93ee28bc1b4940f2cbe00a429d8a130aee04dc511958d1e26244c456933913c6152c2a789428053251c0a18adb00da01ac0348067005600740148dad04ae0b0c941927f06ba06b4208874f0662269c8f58937129906b6034814300d6019c6d68947003a00a456d8257058649fc15b92d7250614ec07480e5004e3be430e81ad1d9628147bd895095b728640a182531ae9250e03680670905050e6c989470a76039406b806b00d2019c00e80291e1e0da476d832f1af23b8c12b8e9f054e53c41f689431f1e3e8c6cf8233078206dc90f8d6d008603e405187f7101e050c08c8d99129709fc76a4943929a250c4a58adb26f53b8e20b94f09b27019c29d89471db601ac1978d79142603a4072806d00d200740148485082e095c79783c10c3a367c6db89510c4e05fc6c94edb80da019c00e8029077e40342424e9f8f9e0074014945304ad364e0b98d929cd341fc9fc494792a2278c29d8a2f128e39a450985dd0b22085c4d98e9f0c5a4ba475bc1372cbd3a7e03680690b4e27dc1b48fce9cd314ec5098a2f0b2240c448988ad1426177403680670b4e27dc24183ed1fd9251e29d85a7128d398e38086e49b8b0ed43e249f58e0a4baa4c7c31704ba0e5c19c494780d2019c4a389510a76284c4c785910b0a27824a3c80312a114ee29d89dd0a761f44072806d00d6009c00e8dc50bd25b642f885f50be63c3c0a9863b0c6242347f5965f13ea398c19889a723d624de4a3939d126d398e074802b094a0ec46edd0752b7127d64d7894d13ea05647314dc58a761f4400e8029279114ee29d83690fa201ac0338d751b8a1f141618dac9b8b14ec013801d0be217d40a9965e9aeb039c06b89f3862a27ca29dc53b136527f62c5813b290d27ce03580671b59279e17e937493b7174c067453b92a214ec2ff8f0f0ad6166c51787832062244445b89f7214e278a4c7c06900ce258a4adc06900ce263a321cd95066a376a29dc53b0fa2256c4ed864313e9277e03480671db636524edc06900ce27dc2bf81591b2a3b6c4c7c3bd12c70cbc744495b8a7615ac2cd8d750f0640c44898915115a258c4f986c913b61ddc3e880e5004e333c4ad85e502764f3c9df89e70a2e1d742f485cb235a19143e281ad131e0ecc15f92d692c715ac8188913115a05644b1806d00d601a40338ed51b8a) (q (ReplayFast.packedGroup 6 0xfd66408c5107ea16b463748978dee1bbc5d047a38bae178c625475789c61432370c6bb0f760fdc26287550eae26348574669a7721d5ca7a45c38bc60fdc79487550eae26344a045ad8a123fea262d1df28910d562c58354898302e495581e90916536225fc65b2c21124e2fd966c888b242c33384328847175ca3844218f06455a20fc6c30d522d221cec0332a650d568ef946c83971bc437a8c7480471eac636974f139e072c011841f073a0d5220fc01d0caa127493582a3083e0d4c2109264883f007424e865524d60a8c05590a308421034b8f435580461eac636841f0f5631b41aa85ef15de314c011865503965d3c21185bf247656ec21a82a107022e94a4c80a11a76124ca58827b17ea4d3422244938f5631b42f485810b5a350a222cd37066a34e2211c0230caa072c37d89ad0f5631b401181cb2e9e48ec97c85d10e425ef483a441f8a5214ac44d40238f5631b40e58023073b17ac6f8402383961eac6368023093a4db463f85ed18f21bec85183ed073a4c6c642858112a90e763d58c6d0396008c85183ed093a4db463f85ed18be31e437d87b10f5e319c8cf89de81570074b3e81ab25ea127437d838120261b9c92c80ab1269008e62f8c79084a008c1aa8c5307ee1eac636974f0bde2bbc1ce85bf12b60e7e14d94c708690e7683a974e86ab37c40e5402398be31e421287ab18da008c63383550bd231c42b685a513650d56ba787ab18da072c1cf876f0df60d542e0936d0dc61c8481f91e286ab317c62983f706aa0e74577439f8ede171c1c09234873b357c3d58c6d18ce1dcc629974f0f621d743d785cd25fa122c83b8ba51aae02842ad9509097d0d56ba787ab18da273c4ae402383961eac636802306aa17a43d4839c86ab072c37d8e0126360e72011c39f084a317c63c8c5307ee1eac636974f083e17a46388355094616fc1ce8423004611143b886e1071511160e5974f29621114af6878b291911165fa8c7f221657446a84423803a2bbc62989cf2e9e539c97e8ba50186028469e4355803a357c0e586fb0f5631b44e689cf13925d3c9b685d11ab206ac0d4838109d2404c3738d55004a46ec9fd80f31aae0f542498895112e44acb2685650c0a351440497e106aa0b546a8441f83961bec3d58c6d2e9e172c1c08e01263657b4642858112aa31fa1cfc1cb0df61eac6368bb52ac20e762c085ad1365072e00e974f0f5631b41ce84450a4617ac0e5839f139e130420f84a30b8a53b220fc01d0a4617ac32a839f083e48ec97c85cf05460a84a7184fd035600e43958693081e0faa20fc01d034638ac25194ec873f108ca5a41cb8f5631b42228523073a273cba78c79098a127497a967d1c5606340d596d515de0e7c04e81cb13de2534028897e873f00741cf841f138113166418c53098a31c428485c30cd2314c3d58c6d088a17ac291839d2e9e5b545778ba50142350406189a500a2155a334c7ab18da0e7477e974e8b8713146298c8318e214243d58c6d088a17ac291974f262a172476588db1ac9131600e8c530f5631b422285eb0a460e744e7974f0982184c63384c52daa2bbc5d280a10b86167499191f9298215442e79219134a01640d58d431a6e00e42af83d91a7d170e629974f0f5631b41ce84450982131457796d5174a028463c95210397320c81687ab18da11142f585230f621ebc3ad87b3135e15ac9878551026e0fb40e588e70cd1131629181a31c561e8c36c838889831eac63684450bd60e744e7974f262a4b5ca5b8974888b00743d58c6d139e5d3c22286550982127493582a3214610842068353007206acb3e44c1888a1314638839d19065d3c62985090982170cb6a8aef174a0284a4c8d408b87195437e87ab18da5d3c4d689e2898313142604445898a0e743d58c6d2e9e11144d1899f0b8641d24cfd74f0f5631b42628445190631e44d1899f073a12744f196d513de1da4b3e86ff25ae538c71f49efacfa12749358db305422e0427e878b0e55278eb1f9572933f32142c0899e93471bfc3d58c6d093a17b44e7974f262a4bd43b7926b0546259c8518055126913163d58c6d0bd2268c26249dfa62632123d1c01d0bd2068cab99415094618e470a94ec898b1eac6368c670bd2317c6418c79098a1bfc9898c850ae2267a262cc790f5631b43d18c6718be0e74641974f18a610941fb84c50f92277c0d194152aa20e2436c87732ae5277e629974f2daa2bbc4adcba50142526469e44c58eb63214816923d09891e8e64187a30f5631b42f487ab18da273c4d0974f0f5631b498a85c90946226e00e89cf20a11e8e3d58c6d18f21e8c24e86ff25ea14a47c490a28f47317c4ad8c530ea61d6c642902d208e26021cec7ab18da5d3c44d87a30a460e744d3c987070259f21cec7a3113608541ce8c711906314c2848c710f5631b4ba7861d150a12847158aef239608646a547a3913608541ce87ab18da269c32a89df18be0e746388c8318a614244f187a31ac5278e1ce8c711906314c4d38c5f113617fc3d8875d0ad64da446c88ad0a6e27861f69264934f226c10a839d0f5631b4ba784450bda127437f89870702173c30e876b09fa38fa4c3c6ff093a0e64373865b247d226e1ce8c7119061eac636974f0ade314c2848d65113617ac76592cd262a236e0d48c6720ee05ac6b085651a8d226e1ce974f0f56) (ReplayFast.packedGroup 6 0x2e220cec2250bde06744f84b47911a1adc3548f3f14a51b0611283c8883f1b0420f86c118e62d1a124c2490dcd3b964e789dd1c071e3c1b496892d16380c12b4ee3ad12095a76dc5230bd63a7409285ce86c70d1c1b14b538bba178c5a94b038bb22c0a769c6fb0e3e1d1a0b3c78f06be0d84139816724a93b1683384889d67148c3ba4e9f9282313a745c4190912012c2ac4e7b96ba15dc5af4e6f856e0e1272cc74f09090eb6874852c87570eac1d680f09c9b0d7c1b183ab24e5268e01289a29c7f4fb483a434786320d1c8bb816a98d305446344e3387b2536a715c61d041e173a46dc32111b60e1a630cc611c4715c42bf8aa2955f388c6798591155d388e2bb954e9c0700cc19195ca9087210c07841b3824a06ca6fcc4fd05ce03c26d4c3692cdd273e4e78d638d761b0c5c648978f5a225a677c5f90ee6278c20c92e698ff31fc677857f156d31fe2c88577155531e620284d098eb1be48214c69829200e2448c5191121317e2f4864898b715fc2b88a9a98af1e3c17282e721d9312613895fa9843196c6274bf5828e00e25f4c5df0bba32325d2c2d106992e7e1a98b2295df048c1b149cf9a4e1b245c146e1824a054a224c9f7145d108e2118aef18f2320c3778bf50f062fa4011844908462bbc0e58393174a1b8463c8bf519062fa45cf8a85122221a4377878320921d8c85c8c66938f23949bf46e1872a4b62211cc7919061bbc5fa878317d2008c21191570dc2317c0a7937b07da3aa44e385aa8dc317742f18c7118a61f44826442399062fa45fa81cb173e2464426891311ca31e43778783139e108c2fc814f089a19c41f6914b20922d3c6b2855718fe192c5d2852505fa537412c828688471eec6418bf5150a2e7c63c878318be162c3708c531842108c6364c21a09a1f4463887bf150a146c3cc92e3026e02d4aea83b51ded24ee0b994e08f470c6c12892fd033e226a2c3c3f70ce1072e0e58c84898317a496741cb97ea1e0c0e587a30046308463c8aef0982161c49d8c710bc231243e786f527a6314a49dc5f11c01161e5778c790f061f3c3bb8c5f0bca161c2c090bd1996244c37686f5115a314c85d8c6d088b146c222458798be31e42c38aef18be1e0c49d85e5115a2a1409d853f07ee315a49dc91312761e5262bca5118a5312649d91568f47072c3d18bef8f9e35b249dc6c3169d1e8e0e587a317ea1e0c0118c2118f2317c2c08c710bba42f4489889713ba2e9244bc38f29591e8e47381cb990a1b2c5fa878303961e8c0118c7919062bbc3778449a2ae17842f385db18e2314c44b8c6c83971b2c5fa81cb029e17e43d184490ad63aa46248d63099e4b3c871444999061e0c63c80230dde1e5496e891311ca31e40a789c718e217542ef8c6d18a6148c224893a938f2a140a785f9045e57f463381e5278605649a68e73138e36623d1c7a309812fb6b4c95e28f47072c9ea814f0bf22fd43c18c2118f2320c1c78ba51aca0fb49bd41cb990a1b2cabb81cb0f4631e464186ef00462fd462f8783098a4b7462985dd18e2225e3e8941a8f47321436581cb2aee108e3dd87b918f22fd46418c5f0dc21e0c629879512264c2c98641cb990a1b2c0e5957717ea1e0c8b0842318f1072e0e584c198420e4457741cb8d9632145f695770395108e0118c8318be31b43ca86ef0bae45520e5c7a30f061e540e58c5f22c2008c641842318d9072e48988cb115a008c62d8c690bae146c9e0843328de072c09b83ed0982225a3d1d16100462fc45f787a328e1311e11791f697db3214abb8c79184231b462f8b9f12260e3c45687bb0f724c348ef851b27820fb409b8c531226232c5d284c18bf613025f4cc79205a320a5cfcbeb0f2d1e8e5f485d717d9072e48a891322c2008c0e588f50f46315c7958c46912f225c5cf8c749b2f1c9c39480f09b27152c1984d85a0564ac26bec5e122ad35d602d89409adb17e49904c738d6e31ca6b3c6f729e935962ab8c4d8a4e149412885ad849600e2035cfd31caa3f947ee8ee900d63f2a0e5c1cb0b5a31326b1c5f9261e154c29380e89abf16c48d541e983d2357c25584a91c99357e7e284b51c9d07a67288fd7095e3f1a074c0e903d131262fc930f0aa6156429385250852357c02a80e897cf31240ac8be69ac3053caea47fb9caa00f407a87fa9abf34842144d5d8d963f8a0b2c1ff023205926add0e9035d210e1188648803b00744214d59803a4e126abc01d1cb1355600e8da88d2300743484353803a0d4a6a8c01d2185352e00e94a09a8f007479d4d45803a43e26a1c01d1f0521d600e88749a8300746be4b23803a2c8a69fc01d20ad270e00e89c282b700740ad4d3d803a4d6a3ecc01d0fb134ee00e9656868b00741a24c77803a5502627c01d2b6d312e00e971e976b00749724ba1803a504a5a4c01d2d4d2b6e00e9666945f0074a7f4a27803a587a511c01d2c25284e00e95f4940b0074aa94a03803a56d24fbc01d24b927ce00e943493df0074ad249e3803a3d7a4efc01d262d273600e94e693930074a7649a9803a26a24d9c01d144d26be00e91a8934700749b2499f803a4e3a4c6c01d272925d600e92c4844f0074113495d803a49624adc01d2155255600e905081e300740784039803a00e24a0c01d205d24d600e903291cf17d470048dba7da0d8244dc94d25bd16b637a86ef189d))) (q (ReplayFast.packedGroup 6 0x472e1b7906ca2330f3488c83c895af2b5c2f38ba6a377093c00e4445915a1112881c5090de22ad492093690e825a0c16981f5220534069e18dae91e71edc4794b21857a134a4e8d3b713a1176e68085db164146e608080789847177c61151b1871635bc70651a98cae25528cfc5c5041e44a28c1c86f04963eb24bfc97f06613af68b68ebca2ef0bf47cf516d9df24f542078a02a2c317ec05c82512bd250341c6824b1409456e86b969925ad4556a068a0507193af60a78ebd1df1454e2f0946ea29f041449d501182de4d34b3d96909e9b3c040b7967b2d1e08147588dfd02fe3d4262bc16f269a59ec06c82051e9925fe3b9897e8f4717a480842e385c6315a211c79308451aae90487a28b87160c2e1441f883e1aaa13cc10704f11e263c08788a17703d4947495f8ea6257a85bc1052175405608290b6923b03f448e4d43a7aa4052600d3d518012d8e9ea8b6280bb197c02e40e5841a039224cc5ed0931195e32b8d42a27b0d449f3512f8a4a4e32885c5dd29052d264fb8b48a20f137cba94d338dee34ca120c20d04810cfe027833ea20313f4bde50f985a6517a4afc7af12bd266e255899a9c33060c70c50ed82065eba0c8c1f50321099e0fd8266989753ac62550c382165b8a85dc4e124a542de0fa96dca16309fc8b64d45a7a23512517d4eb145d42beb3d8ee8a15759ec85b816c926f086449b43ebaad60faa854d4cf2991429e34d8fe292df3eb44b7509797fe179c571508d865e0072840c1751e01415e19794c50ce1414666f85dd1a25411eb9085d50bb62c9258dc5d50bc22c6a606cadf0bb630324bfc31d18d225fc4f74fad8832101c634894113093e6e2a885591cbb14946344ced85023e6a357d1bf2e29151e2a386af0d922cd25ccce5d1f592b966768ae507262e62676c38f07222b62583cbb707262c1a5afd1dd234529c6531838f14e12d4eaaa8cec833b03640ce4b5196a62d7c2ef8b50a02f10446b25015829e3514b694f4b8b36311a79fccd5126b0b049a241338266255401b83e312692cde5ac86b71971151e2a38b36991305bc902820507912c4e80b85e72029164e2c98cc90b162aaa57ad42d16251f8e3f1904e91e72bd447985e70bb63222581cf3f2e923d2a479c7b10f762bd458188f28ebb1d748234bfb97f6179c56f4c098f021e0c60450479922179c5855043a0ea4b5c0cd82a101e1408e2d38f96835306a481185cd0ee657aa811c1a90b9d2a9e3548aa69e13408c7844cd38ee20c7418f8ca99352402a5f4cbe919a632a281fc33102a619d4ac74f099e122c1a79fd7491611300e6088583180504d619481349e773cfc79d503387262e72818c37f041a4cac1984c01829e3be41988419080e27ba5fcccb70bc6337a5fbcbf717f2178c6004bf78bbe17745fb502f982a160c602502d80d227bc198502b844a0f2a812d025161e178c58050258bca179c64a50238bca178c57c50118452404238dc1070e354086278927ca0370cc4874976ca033543449a4acb874a4b5a337c7610cdd1b3656585e50d992b3e1c98ace9bc3042c1644b638bf2053caf78b630aa5377eaac8644831f063c62145a38b463784a338ddea02f2c6c2ec8af8a02b176c6504fa98e1242ea7d3c5370cd11d762f285e315f914de3ae85369f4717942ee8b249d3b17a474e41a786a6069c9234f3d8b521182772c42707b2118273dc555003a17c42d545418cea150253fca7f150138e609196029a871034b924a9fab1e054a26bc6c9153d02c605884d699ab014c02b81ea9957195c292909c97af0d4c2e44b859e7a32ac2f18cd496eb45743244b638a4e2552565cb510bce2b32366c5e31595151e35b8bd68697151c1a586af16c62dd21a5c34b16ed151e36486b71a2a160c670436581d6036418a42458ed21dc43b78245024605ac075821106c909c62a382710d9a1b2435b8d2c8d9b2e243578b8c8d6b1ad43c98fa716961adc63d46b58d9a1b1c35a8b8489ab135473d454786323b94329878f1066093c12a869126ae350c1ef85472cbd350e9328ee484e33b943818fa32ac23b9438182711a863e8cac38e391f5217a480a90170d6e3424671945d1581405e5b48a5928ba2dca80acad30d6e2caa809d2830c8940463098644a01b31a42ab50078f9a3b4a7d1cee504e23e8c7f5c41724c93e8e6a187931dca3e8c1384f2d9cbe3cb40dd8f4e90834ed44204fcfa37e078a7e3c8331f8d3e8e3818833242a5a2412785a71f463f1e4d48bb50cf13e8e3e780351f2f1964a454d038e424fc232cd7e30e8d09de13b95a11a050d9632c827706c9350e7728271287620cc6a1870313621e3c329841b049e1a445274d118df234422a0c5410ee93e3ea4a82c89ebf597c0a4895484e309c47af4f898c02345a7c1d3110c393d7eaf095a884e33b94a5f805b0ca61e3c38188331ebe5814a6e82711d3d3d7e7af94bf00b61c0c419930121362c8a7afd4bf00b6194c3c78833081a537413880391eb3563cb2f4c5b98b65bf46624cc794822a340508a62953b3d64663857f15393d662c5857115513d2e2f18afa9e7b17742ef8c8e9e772acc2c18a9a9e57101c4f94f298dea58ea789c3530ba12d8e2c18b629e1f00dc01282569e13179c6464ef797b20e3c6204ee59dca31ce6398ef699a7178c6694ef797061adc6914eeda8860d72639c6a90d86) (q (ReplayFast.packedGroup 6 0x152c2a1877520f2384432a8ee29b270cd485c4133826636ba5f3c3b917ce3ba26c1c45d190b108c6424caba26a4522122ca37168a0544196824f048a32ac6c14245848a42743b589412dda03849d34d83ae6629322bac57521c535c6127840f1499352e02d854d25393176ab7846097d7495c1e24b45a396107c5a24b7d8bee102c73f8a4c968b4c942c6c58d14f3438c6388615204d29de2d58999266e294e3b68d92949b27bc91f450b8a0a142c5484a458a9e102c73f8c689473265c2ab458da4b215d62c68574946f265c2aa46d79ed605f476746b9afce463c07a8e508cfb41dca6d86ea8c87108c54145bb8b7619fc3408fd48b773d9433e8f7087733f747e584b51ca9061e25a8e288047021c01187cf0df60ee40c383bd0ea1061e01187cf0df61d441dc86b90046277492a87cf26421bec18683b72712190caf681870b524ebc9c5835d08c21b5a1dcc0230f9e1bec3a880230f9e4c841888313226a16ec1b4836f128a0cac1d885a907721c7c4e18a390f22118436b838520ea0a8caf58f310dbe069432085fd1a7a134a36bc1cb24ca3eac26195b88b77008c18683110f9e1bec92a85bb0e3e4e2c32185a910064892321ca4d2a3226649c38e310eda1da437489ad203516ee01187cf07731bec3a341879dde1b943b8901a82cb4b4404c8ef3129a46a4aee41359de64b42099cf6508be3da2011c18724120c6c1dc9267149a456c2d4857b0d720cbc52493e32b9e0ecc1de86d724ca008c83b956f25f204cc94a4023830e0ee435c83c124ce29348ad85a90af60cbc524831b27c60ecc1de86d70dfa1f14ae7820324ca09540c68461004623f40b28135213638c45be4165804615ec2d481af20525b642dd8c5d0d6a19ec51b8b451f5e37cc6db8d951b6a37ac3218164946f3abc7538d831d263a5c80190b091fb49d46fe46d78d9643047c08dfd1e023ac47308fb31fe23d3407c86d68d7329342d4926722b60c6caea805702a60494094907507160edcb8d8e3d0dfa40fcb0d96430f2238c42618075252a118435c43b9830e0c6c9338a4d0b5215ec1dc832f14923a2401188fd20ee28dc9328e3325f128de2bd85a90d9628dc7a88eb10382398402990c1148a49ac21a80c280472a0c5258a8108461b24129802291fb061c5268f3c8773061c526857b0b52499c8ad831b2412575492a805707e6054c401812520ea0e2cb8d8e3d11fa195437e8d4b2c360ee43e28791098601d451c9224949b0c6c1b787cb2baa546402b81531c620494b0d8e3d071528e6946938a82af055c372402380462a0c5408a5b147229dc5f586f3072617948ab4a49a40e38fa47ed5c914b11ae662a928e830f1ae447e85a9149215ec0c3824f04a6195437e8a79054a0bb492b86e31c6226b20c3c6b9149215ec47e83bd065e0da42d486cb039637f47d98eb11e9a061c13f8f8124925a6497d865b05e2495c3758e3120ee1094ade4a498d7223f42d4857b25c6094c12786550dfa28d496292650dfa195491d8eef20ee5d2c27b849d1c6241bc2308c711fc128d6089960e830f295c5248a35149a29545298391030d290e17682a491fb1ae447e8369065e0cac2d4857b1486093c12986550dfa29e415280eb05da05bc3718e8920ee489253cd2650dfa195491d90772e960e6471884c3077e11846388c830c2a3ec480e8739204d290e2bd85a90d96072c6fe8f511d623d3451b81c11cc2014c8608a43148a1ba49358701018529163b4924524b1290e83b8f852b7928de5218a41148a28dc51d87831ae123f635c92dd24aa15ec40192e304a6093c32a86fd24ca23f41e683c50fa240c4852923b1dde41dc98c974b09ee0e648f18f2c91fb49941f686fd0caa1ae42bd9389247641dcba583991c62118458c80231502296c51c8a7914ee1bcc1c988fca5c74b7435c857b1ab941f6968905302ae198483e52dd8d7216a2968c6e50dce026c4a646b986de41b44cc928706da1db43b4833100ae1ae42d281531c6218ec84d8e1124ca43a235cc7cb06de3dcc800911922764e2438086b8968b2b2409d8b44a58b0a9485294a724ad40061b787cb07993feea6d87469bc740047fd84751bc54b0e02c842a9f5f4b0c13f8faea5873a4c0ba8ed0a57f0af41c54f2dab3211847968a38a51b536c349928ca56b0a0c7b28f331d9e3db47b4856512394ace2358f68a51f57245a7527d9f7e3b9c19a8f6ca4eb3d347585273aa9210aa8a8d15121ae0f1a7a6c1751e99499eb2f96890dc2322a92ec035004a054a92ccdfd200211ac80f525781b603ac119514581fe0b3c18088650fd645149595255a1560c648fb436386321e3c1af83a906321e3c1b15253846603ac18a50299a760f6c127842a98e331b4a878c70a03300fc01e80108b4703f4111445d8b4611724a2c36924122512631c76f0ed640624bfc32f0aae4c0c3b5876f0896111ca6e80ef25f51af669886bd1a51163e2a6857d881625fa2bac57d0b1e15d4556457d957215f46784b99973240a47d98733203d2fc663d8a8117e2318ca118b4a8b3b16748e5486190c2346a91fcc69066148f60ac8c1898bb31546328aed18ba31bc5418bf3043238d409d949aa46f1c344b851f99a3a08645974c1382b2304a430c8611a1544ee077913a920f241c3a051f78662015c83151bb882e0954b1487c3065e46ea8efc1591d9d) (ReplayFast.packedGroup 6 0x17e40b18d4304a6095405f86770c8a036406e94310c3d058e011801f0b52053c2fc85ab045e57f43e8894502c6487caa54163829e17e47da8d6519aa377c05f401fa396008c122801f0bf605940b1840d136e280a0b1c023048a007c0b281e1188e15d402d80c3085600c401a83dd03962c8c0b141cb82ca42ac17681cb10890bb6122805b0046007c0b281e108560f6406184610c85072e1228023003e05940f08c470aea42ac02d842b07b60f641ee80c31006073c9238fe305da072cb8e904c85db185480786bd0d8e21820f0d3d5029e15f20b2c023188e0cbc195894506d2008c00f85fb048a030c0db857503c2059438491c52352093c6e283c1207206640f2816f03423a2430a9599204e37ec7a78eaf1fde28dc87b41658aea016c365927311fa059432141e18bf64cfc1e0905c82cb016c2fd840b0aa627cc3b5876f047225fa00fc2450046030c00f8b630af6426ca82805b0cea094c33b8427260255f40188ee503c2059459182ed07e2200c53f893e87e305ac93d966285db597c011822503ba590c42094f682cb07840118245003e2d8c061805b0af619dcabe8ee52136541469d825302da059491d83f505da200c422938703ba073cb21907483c3008c122801f16c6030c02d857b0cee55f477284270062094c84d8369065e0fd40b688fd1d120784112822b0d6a365c0b2401f87e2109400f9219029e35d42a94245a4ca09120f0cc6517e6078477d43f594ea2a045418a7d14964c9c52d424580463ce41fa87d10b0209140618c8506d235721fac023209a008c62380231e7215ec061824507ea108c13883691fc509166f1824508d211ac6fe42459bea11bc80f41e1990231442848c6e8187008c3e780c3048a07841b7841f0e0645b4ac89518883f030c011824503c2107c9d58424883f0fc41b793d50b1e5c8caa541e1804616a42d594cd03c227acaa54245a39609121f8c5f90bf61092122c0c30f9e008c12281e107e2053c25f855287e3008c0f080c30f9e498421242458186008c2fc85fb03c21092061cdf1004617e42fa85a50046030c8e581e0818727748e580230bf217d462a85fb0bde1f0c3e780c321d23c3c2968ffb2b7a29e412288332d122c8a122c61518aa29e463881cb1ffe37ec8ad83f105063dfa061c41f0d61008e043802301861f3c2aa82450a924c82122c55500b6091419780c30f9e008c2a285530a4a4f4c4b284288a8b0914011832b0aaa030c1b783690bee151452286750eea19f43c84a4593ba552a2aac0c30f9e008c2aa85f1264128e6b188d988aab091419780c30f9e0dbc1b480230b564ffc2aa85590ede1f0c8058ffb18c62d1233ec71f26da2fb4af644bf8a4a016c9e9842888bb1c7c25f40c3848a0dbc1b480c300660c740b6845d049e0cbc12582390476072c321842317464b5c9f18b4d19020bf41d88d7b1b3d11760118245018600dc127832f047e08e422e92190bee19f42a9876b12ff537462e467d8186093c22e9219048a0dbc2c6ce310b551176122836f0186093c365832f004611742ac92590be215d222ec023048a0dbc1b4845c8a1705645b840c3848a0dbc1b4867d065e030c36581cb0c86108c524915b169a2fcc63281591ce6366476a817f04fe3b341de8ede8187008c12289450a1619f402d8941065e0dbc1b4841d04a619dc061858d1ff24c3c2ba897f0c2a31c46fd8e5f146e2d0c59880a1159128de14282831f6245647bf497f91fa24fe80f87a5950229d42848a7c8cfb008c122850b128a19f402d832f12821e942a985f7234211823d2c50b00b619f42c6870104ad19f6011850b081e19dc2c6846120ee536c97c458d848a0dbc01185ab0a924b3a19acd99066a36e2285c245128a0dbc011832f1f6a142c010802504aa1b2c33e85550ab22e2c2c646b1a4b229e233ec24506de008c4a2832f0a1609541b485ab0be225fc6c14237846e45aa22ec5ab0be225fc22e454f9bbe0c52285c9411cf50916043824488c7322c1d093ed06b90c7e2858ab70a0e2a2a122c023048a1bec3e7932108c615142a795d506621db43b8831f063a34ec4ee8dee88c7091401186fb266a1f3c990926508c616ac6f58a370e3e57b40a8944d1de5118e4cc8a5320d90916011824500b6118c7428d7106c6016c6a5954b0d9643a478782571de638c46b4894d0cfa37ca231c023048a0d8c02d870104a6092c522933314ee1b2c5be930f066215d400f8a791d863e946fe4363933241b43b6854d0661091601183632156499435886cb0f4a3a148748f0f048a38c43e885f1147205446558ef3129a19f493286cb08ba2f9c3214245a4ca3c3c2d58575048a4c9451b8dfd0cb629e40a884631de619f23d2c701266629dc2ba8fe28d634994011836321561f2c4cc906d250e5bd48a8876d0ed20cc40a8854b1c224cdc7798f0f018619f422e8c5303d21b541dc8bf10b7624fc35843638046597cb4487a51b2a1534522836327a2103c7af4363ad121b2cb45954b04ae3bcc1b18e311ad255bc6f9c46114f12916011854d02921c04129824b26661b2c5228d3b0aea007c2148dfd129a0f647d284351db629e26cac0230f4a5a2493286cb1b2a3c3cb458363089637ac71880c308ba0ee46294deb8b5609126cac3192d12597c011870104964ccc53b82450cb6260c4d18e9e8f4b0c64b2f87a50f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3804211453d87ee14f2735d00718e5397e596896912d6440a56bcad70bc6179456a4d558d5a46d20d3c021034d0d1e10883468a771ec429d4d478dfa351a3d1c7d10f4515d6330857481cf149407347a19d461e82192c7731aa9059e19281669ca31f4480948918ae622423eec2df2041115e22b87dc9c7f04148b949a787a6441a0d3c0df034d0d1e1a3920492cf35ec4b340ab8156269c2b74d4781de5062203c5ff29dd0c8e1918d46867f101c19f4c7585fa31d2714c6f50dde32fa708c4352a9a12926fdcb2d019e310a6facb25019e30ea65cccb91be71e0c6024def99be316ca2293ce9bd757ac30e4de38e020a6c96f8d6f1b2e055a51ec3111479377e38093329737257c5cd44c58bc60fdcacf84c49a67269473596e901823ed46994d838be2360a49bcbcf172e2b74534893717893776ad193689b731f3c37d94311945301e2e18c07098936863e78ed29b2b2f3c5d985c3177d2cd617e944096672ccc3548b349b0f0a8c6014d839be211ba6bdc097013617326bac9f30b1623f6bb588fd2ec935c6aac8ff69a4b34945d94bd7940a2f5a57fc0fb15fd35a630884a12599340e32a86fd0dd2340c7774d5d8eee14dc48987950ea6540a29bc8ad0a6d063e0c78a109ab71dbca014d4b8bf200840a680e89a7b08141ae4d338fa217c46ef426f84de055a692c6f90de22f7220dc41b0812284a68fc3a31bcd12ee48c87e11226226425d4d0f84c2338a67ac7d11bda1924aae82311385337627e92f8998b13f49824cbd893a36ccbd189c48a6f14dc47a44bb89762ad4245870f25f132e68128c33192a2c3c5b48ce70f5a0e44ac1429d853a1122514c7cd145132d658086f915b932ce5e28b17235a33f24fecae3180a29b44fe858b0eaa13125c8c6f50dee2e42655ccab20662ba25cdcb9b22ad32ae1c7839115b932a68ab94f50d6e2a7222ec6fb08b9324e6718cdf19262da2651c71f2bda4db4b4c86190d3d328677792f9054a03bc9f84c93a5622efa646c1450632092c0348d3d09fe4aaa642c2831eb915062a091949903053c2fc854114b743a45e180e900a6296a638d15d090d31be9e8895498cb1c0c8f04c5d810246f41644c53a2663afa628c04f20d2192219ac3351bb9311e24b80f085630bf41584c2b8de62d12601c31b071635bc6ad4bc39c26541a5d3c5ef034210f22d6d3d5029e359420c84070b5924d6029893496ff3d2c00f4b6396c6324437c8bba96c71bcc3788ba68a8345b45b18d43065615025a6cb4d28dd2d565e18b5516fd2d365a6915697e732e437a8d1e96ab1bc45aa4bf18432246c46f924097db33d466e4be78dea32425edc76f0dc52f46128824b14992f0e37a8b5497732f0c0508c9c976b4574b8a4b67849e2ec226ac4d516f22dbc2b68b6697632ed46544135a1d204d25a2c2fd23dd27d62f689f496372ee45d886f117b5176e58d85da968703a45a1951694ff29fc5a24bcbaaf247fa5decbbd192602845864bc99cda5082373c6e50dce19842524bb98df21bcc65e47a59af63a046d081751d810c7e18f87a4976f01440a94baf8b4e429a5d1c9c30dc92c8ebb38b228d631ac46344b9b8eaa1af25c5c4fd18b12df67d1940a969f16cca69851b19892d363bf878318052d1668786f317912d0e02a8a5a8857178c6154425884a10aa598c7770b16146ca234b23996e1be45ea4af7882259aa573c3f728fa2602561ca951546170c55d4abd8f2e244c8ab94ad0dde2f7255bcc7f26f62d4a541c40718d128e667f8ac702b2307a0b1c1631472361a540c6f915f129fe37b86ef179529e60a886c4884b10943778a6294ef0d4c2e54a5b94b603a2532cca32296328252dc0bf01b24342529c4050dfe56fa525c1a30bde14a425185ce946f0ee465b4a11aa76346a363c6c7146e349232ec661142215d21f5c65d07d511862308d1693e727cc37a86f7174d29161f0843f18b128de37786f5197927ce5db86f9191910862108c168b1b00d42c649eb95d230a40508b9c936f1bfc9358a430dc525fe2e991f315ed24fe37f906091fb1bdcbb447df8d4e2b0a365c7ad18851b1e37886ef19691b164a0896e8d7b1de43ef4169a69a05a41c346b189463b6a33eca67072650da33ad1651a0d190e6cb869e8b534e2483e458f854a055a2c6c4a31d3916060788443090d15f677683c48af70e3c8fd4575893649aa2aad4fb0b95154e58483931771153e0cd83a48a931f041e181e68a8b37547a181791dd112fe3d68c3c88df11bc37986f10dde2eaa237c46f17a21be4659446f8dea1bdc5d743a5874a41d2230cd090c0233e2215c42514c910a6a7c90bc884f3474686860119fd109637986f71579107e79b81731d29103637f815687eb092c128902c87e3286c770436396d22d045bd8a5916e6072456942ed8d8a2e6c57342459b5a2d3a106c6fd2af9078675890811bf9072e0508d3282cb0e4c05095b082c750240bf81791ce5030e7c88d7880471bec3a8401f810e008c0b184930046058c1b7801f0186009c2fa822f1e7e57f2061c16306da008c0a58163003e0dbc97b802705ca17d411787cb018624d40f3820d0f8a0b0c1d781a30a9d007e011816306de007c2d283631df1058e00f802302c616ac11793c50bea009c2d4814f1df207ac02d957d0b1e4d1a0b1c01f0b1a008c00f85a9029e16acafe87d1045e) (q (ReplayFast.packedGroup 6 0x225a333d4b313ed180e48d88df12321f84489889925aa440a0c7c18f142515be9a6817106520e1a1aaca7318520d5461944ef97fe0d5460244eb8eba32ea258c9691829126637b86bc884743342cd84ee831f0a8c51740ab8cca02ac4e780ab067638c436186a90cca1f3c4fa89dd287a4f4c58c8e9729f22d1c59986031acd054632d86ff0bda1a2405b849d093201d41cc82990072069c0588d9681572d943cb891b11be244445b89130d1602ac19d85f7003e1044258870d2c1a35940a88149155e232c3bc84ef1be22534823839f2be6063cab186ef186a37d4211945922ce30da211cae3148e544c58f40ab8f2e244c47284b1067602ac3dc842324120e7c325866a88470cec258868b01561ee43dd879712262464477842309d61de43cb89131bea15bc0678c3718665174539456f922222dc49b8ae289d71e5c489877909d637ec985937a88471de44fa944d0aa615bc3878df506c619f421180cf0e323554620442395c6355459540ab8f2e244c34584b10cce201c456886d11ca007c19d86ef19ce335c60e8b2d0156342c9e78ac4815728b438680ab016e12742118c430dd20c5c146829906f20d4c0c6967c8ccf1e5c34584b106761f3c4fa944d0aa625fc387856f06c657cc3338ca88adf51343908f07053615bc96c4667923223bc48983630cda19f4333902f1aaa2a7233ecc051aaa338a333c91911de244c45687790cfa199c35187192a6a31042228d088e3329b45f281c9181d1a8e60a95351a2d19f629f843302762ac2336d4370cd912c634584b10eaa1d4c3c18b97182a2b8c74086f70bc21af2258c68b003e0cec258867d0d4632ac19d84110bee199437f84ef1806430426d46a389de1ebc8238b9a8cfb12c4a66833a89630cec3c9868b0f2e244c45687190f7612c43dc867d249e0fb47408911116e428c3518393164a24de5238b1f2a262c5a38cc68b0e321ebc403c95f22ae3e8c5878d7d19b51ebe3d787b715791c663cb8913115a23943458793067619943e789f5163250f464986a30d9b1bdc5cd46a394ce2b745e393cf14d11a2e718833a8d1317b49e580aa8cdb1de45748b0f15c6111458f441590f247d21cfc31b0cd902de05b8415138102ae24e8435073e1dbc055466d85364b6caa6856fa6aa27da277c49d0dfe148c20892cd2cfa083c7c144eb85364b644c3856e8847192c85183ed0cd90cee332833b2986108c3dc914b0cca1a8c128824b067627645808cbb0722196c614829b063610d4256c6cd0716128c0d580388847199421184ad0dde199435182a706762d6c5ff8e290f06154c3cb8cbb12320984326884d11de1a2414382890d160b4c07f84ef0e3213ac18246a38cca0ceca61866506761a8c6d08a5d0cca11bc21184ac8d470cec21186a32ece12b2351c7b9229627f2301cacf16650cee19d8c731b42273a256d4bb17350cee21184ad126e299437a94bb17360944125914b0c060e44403831b25b64bf41ca833b0d46192c36684350bd606aca0b89668d471bd43518d810f0625a62c88a6c86772dec60a8abb1a361e0cb6b86a319e624443b1833a900f30ec5f28c43168229ccb6b859117e1180e5928b2d15c625a4569896b148e1424b6b87830b224dd48508919162e0bec17f86030c0a1f844038ab515ab234cb404a658dea299432587550f2e244c48c88e50fc219c41fb8cb919ce39b466d46b18d623ed249bc6f5084612b48a5895f29762e6c74087830d461e5c3b189131232244448d88e50fc222dc46f867107da0fdc2588937155e397c1c98bdd1bba2f3a49bce810f061e5c4888869122a32ac3bb94b71f6a3bcc09b8cb325ae24dc1ca83932172291a256c9dd0959299637a86a31b021e0c817475d9a2e170c67145538e3e5132256c7cf0dea1bec6f885d3095a50c4651914b17362f641c98b2a895b37c42e986f508461e4c8a58b9b095a19f460344ad9b42154a211c4ad08461aec35486c316b2401c5ab4423803e12b4211824b04a21d744ec86c48ebb1d7421184ad12be2ffc58090250f06455c82483910c9630a4366870109811d7621184ad0eba1bb437784c115fa55d46528ddf192251745484423895a1d7400f845121d229942cd8bff197e2a543c1937b07da327c0b68423065e468a532c75d08de12b44af8bff16022d6c65f902517661e0c1c98e7693fb2eb41c98afa8ebb1d74256914b13f929765808393176527f63e886fb1da63fa499a94f914ca2bec547945d191d1d7651e875c93cf2ffc65d8d5516b51d7637684c10dee12b45c88d8317522b543c189f328ba2972256c4ad1cd6273a256c6f513fa1e0c3cb891311ca19c41f68e95003e12b45cd875d0be2377c2cd8e8b264a3bcc6018caa8ebb1bd44fe8e950f061e5c48988e50ce212b45cd83f70d46192c2588701098232e4366c31b05364bf47088d6f006a06ba25bcb09072230b2258cb0f07262efa256c3ed0f06007c22887d10ba612dc25684b10f8a1c04a4c86cd0b36108c5ba9325065e387472746cd8eba1b344f38ad69d2b27f43c18e949d2f1eac5b94e958dea1e5c48988e50ce20fdc8a586fb200e4cd467149fd8dea425c5cd8e811bbe27f2749d5d52e360c6c8d84e8195c60e4c5cb4e7f9e0e513440e8a0b0e4208c41a24e7b87ee585a736d70b1569397e5928b2b162e2c7c65185772a26397a211c5f110de) (ReplayFast.packedGroup 6 0x196424246dd8df602643e786dd03c64d240cd8d3f0e421d1a36ec7cf044a08ac4b5443d8f9e1a8a20dc01f24ca08ec04c843d08364e2436e874a887b007c381809904764994204934917161c8421e87c10ea224d44c6806903c510f6932843d13512e2e3e787468e9b384c77946a384760a949c487230e990fee2bb9488835300742f7849d0d465b940d4876f07f52dd691d8d47270d24ce2098655227251e43848c592476037449b84d300a624ca5acc4171a852d5e5a2955b1bd12d1e25a905910352106029921f04ad03e607c949084df4ed41378840968b137c25490909683114c87a44ed902a22142b284ed1ae62832599c04100f25c0407e8f349663487c5e14b2182da05bc01080d920cd16267448e65164216240c08d8896433994a138d769633363431f4b098502370a580c1e102ee060c6cc4afb8be647ca577c0d925452ba63d281631af2367c142828102e6362a56dce871b4e05d47634ad780be01946e5468b8ed61a2a567cf6509da3db2561c7691ab52af69da95c30709240e48183c8956f0edc557cde11f1d14b6aac852c953b5a349664a738e12195465e4a65851a411252ec4132145291632a81568dbb1b7436f94e8945f1c3c509c6551b65284637993bb2a5127f6a88926493cf08e442047bb8f961eec1e449d9847209da2bac78f0ae927164ee968a93830c4c5d1498786ba510c1e4496b8df6270c3a34969971e1ab469749638ef23ca244bc6fb0be2225a481d1a7078d23de3c795ed2096392244bc59b1db24a0c67a48038f5a2e721b0c31906c2431c125880286c30c6487495cb12064e9c1b080eb02d520be18c90c7029605148e095ca9007200cae18aef2b95200e1b0835f105e48c2124c6ab079a0f1c11583a704911eee69e875484931bec07889c3291e09220a6c5f9029a3484b69475d829a1064b694755ab0a53da38ccd1d0bba33a2360d3ed0aa91aae1d486c08d171dbc3b996ec8cfb33041fb8ce88cdb1de48784651abce2dea327cbcf0bba2efa2bad49f0246572a296d129138911769b6907708b9102e125840b14991016202857509362c82281c099012a0b22277c0b31a9513ae27f936c89b35bec37487272b99102e2fb85750816126c15e84d8898b3cac56d44b18dde2fca226c5fb016a515a222c5fb016a51521fdc6ff20e21b8c93580af1ab10d560cf838a85ff2e2c371425d893600e200ec6a30ede19f200dc0ab0cca006c00e87cf264217bc2fd8ca318e500766b1801b8156006c3e7801d0bea4c8200ec01b01562fbc578801b0f9e02ac6b6801b0f9e02ac92d93210bde328ca7c8795123223bc48988e501561de456184ef09d64cec37a9767192a329c4f384450e1e1aac1aa401b8156006cabf82ff00360944125801f0156097460093d50bf2053c4a0801d07da2d949bd8797122623941fd905684bb2bc412e43fb8dea32fa12ec79305fe1e6c48988e5122222dc456801b04a2092c00f80ab1c5219c41f685a7158613bc12e83ef1bfe3b121f7c5ef2b12259a12ec25d098a32c464f9513194d097666d8ccd2a26334200dc79305fe02ac332801b04ba3a1478785f5045e33544f78ef30716068c2a78257047e2dfc874852d199e485c530861f0f221c9c375425d8bea08bc66a87d122320cbcafe80bf126a1eea00dc6650156006c2b58af11e722d941f68ab680370bfc332846f229602ac6c0879b0c961d54489891111ca232c45b867107da006c2fc814f089a2f0c7da818d1902456c1f785030e1e1a746848d1725a633e200dc2ff003504e64b1880280371994237879b12262394338891110d2246442688ad1b02194432787630ec21d548a58d9528ca2b0c277967f096213141fd8539197e2d6c4eb813923662d1417e801b09ca0a1c47b825d0e3912c664a8ce716d24c9c66d42ff803e02ac3c982ff0cda475c34d91d7003e12c4336c5fb27aa053c80b44b18b4e1c342fd8fe30f8a0cbc1e0933e85ff38c433280ab0bf6007c25889131222232c45b86ff23e60bfc600814f08460f045b2875d03ca04d40c6870f07de140e5088c2b16f62dcc9698b7087df2f145348bcf172e544c5e342ff95e212c448988e51d0a02ac17f86f707de153c281868b0cda25a2345c6ff0bf6196c38c867d015e54e426d83ed249d19b6055854f0dee1bfc258891311ca53e43368dab168a0fb46c0870f2192192c345466da2962e22281c6ff0bf61994649865b0e3236ac05792e087df12c448983ef19ce346c44b8c4287df12c448983ef0cb61bdc37f89190fc2216447280ab0bf6140c4b582fd1b5651cc1f684db0e1e0274a9586e48a071bdc25889131be62da46198b4528c219b21f7c6f711ca1994a7c8c9312d64ac477b8df71a2d0bfe37f84b1122221a448c87e11d0a02ac5ee8a69179e2e5c5df86ef0bba493c1f682ff0a9e452c5ec865b21921c6217fc6ef0bba493c1fd83ef07da1e0c4c9899516721bfc3328b9d131e261c3b086510c9a442c9df8bd9015e02d409c81350e1e365c8f7873b03da0bfc2814987862e1eb43c18b3121462f1a4b5cb7b16722d0444bc5dd112d25a65ee8b8d256234b249bc6ff100f125cbb047bba1b2537a3d7c44114891d760a6825a8ea725044a844b18f361e5c3c184b08e33365c34546a3893a55ca345c6ff26c61b8c1508c468cfb17ec24e8db32dca06a44e5466daa72))) (q (ReplayFast.packedGroup 6 0x3da406a82bd04762694779841b1ede36b439c8b4b081240b2066c67b0e5a5e8a03bc10d1eb63da4271846917e6042c79981091b5e01947b484e308d203cc44f87d70c1100367b6800d00ee3d9c0668e410faf04343eb40cd9eda003403b8f67019a36bc08887d78fae3d6a066c0771ece033423480f30fae3d6c0898f3318623a440bf81c1245a4e0a3ebc2d3059a1f5c7b84c3180ee3d9c0668f6909c611a407980e50fce1fc446788a90a1a129c30c8c2b8b5e182a612c1bb1e210396037846901b203949c140779ed2138c23480d917d2228c45087eb11261fd403b8f5b021a044c0888e411e6636bc255850127063a44072d231221d01de2348f6905a20b347b08f5700ee39040728f63180e308c6d740e59bd224e42d785b1036e03947884c2381ba0f6423d8446980f4e7c9c0407785ee11a4084810b1b5e3ccc7b78dad276201dc88792331d212fa62348f6901e614342558e41021a2fcc7ad400d9ed23db4271800d1c820424086810b1eb601ec6d7805f1e663da4271846901e6227c304c6092332443c46ad3ed1e21182602f88a3113e1fac0c8800300f101ee2348bf31ed100367b48f6d09c611a407980dd011a0034767806103fe2384404889f11aa143425384b509563d8c7b386190b5e18242ae8f251ed500367b48f6d09c611a407980dd01b603540068f33021e5f646d78f5b007a2fa403d8bf78fe222a45f9d7971edd2fa66d7939f1eb52e160c18e90941f36bc01e805f1eb602347b484e308d203cc06d84ab15fe143415382a9113e3d5c8cc834d270e3c441c08f60801b02347b48f6d09c6085c5c28879032200345078f670956123a507c05f1b5e41dcb46847d0c822c847b787a704e2283a5c2c4691ed203cc06e87e7113e143425a84ab1ec63d9c79290771ed611ec6d7803d252d11a67b484691ed611c62388f6e96fb3a4454cca191ecd11a67b480dd15323dbc2348b519e4a3d8a54cc4511ed204cc7b284532ba63d8a543cf11145f4fb4767447788ee3dba50cc1b703763c440928d9c91c7505c788488da2d220be15487d78dbe3d5a3dad2311d9d1e1e887817f200a3a42327d2311d21124e2808e90833b1f1c4f6401da8ca124c0ce801d0f1e2df432782a706d220ba328c49d16e9124e249819c803b007400d819d20a2124ea3c801e833b1944249819d003a1e4c695905100361c661b48bae8927496c5be419d8ba628649f49539145e007432786c90e8e240448a879b2872223200ec719003a174c99b84930dfa0dbc9438b8516fa54e432782a7174e06740b58b510f621ed45f483610c9a4ac45fb924911c60c5c3c382610fae2a1c54c85e30a32325a54cca871532477c6614a878bba177c54391df190d124e2498b7c88570bf46c2401daa722df400e84930ba62df4a9c93370c9e0a9c0ce842b0742068c77e831b07460dbc37e971b1bcd00765be8cd9003a2fca327d4652a722df43278251017257941258b7d22aa193a5f9cc310bba30e25f8c3532b3a00e25f2c49d071910ae5f2842b18492f962ee8c2295332a1c54c4bc38f1e1a425dac353189d2eb62fc814f1ac92ea68a08d0324c92d6e18d819f257e57a2522c70d088a4552385c70125b60a6c3b8815686d71c2c14d8a4482d30c6caea8bb502d236b41db854486c30dac3c6928706c12af607e9104947b007c3e6863f0f861d447fb8641045228f4a4584fb1d0a256a551c451003d27ae2e28a60939308642f0862e935b0244931497f9eea1d0a46dc72f0a1d20c641b8827024206543cec5af0c291e2e0dd8e5488c734fc115c22b01e10e869a082a306420e8455e846285ff0bfc2e443a18f1e0e841b488da88c70da423146a59dde4be430c86a48e8f1bcca9442f18ca61e2ca6e92fb01de0bc4223946a8e8b1b24615445f9096216a1f4c45f0a7d073604d870307d2073425280dd01da1f3c4b541cd839a576229fd01900f107360e685bf0db6370438183e9013614fc98a89548a7f4e240e685bf1ffa3bba0e6c6550e060fa436d87470e8a50c44d6853f039916f66e48f6105063f0229fd2151da61c0c1b69022839b026c38183e90db6402c1f6805b0e8e1d14a0a943109ee25fc7fe85bd1da626b490a895b19a635044e491bd275e50c449a89dd19563e5c3c8856b0f3a3dcc198927b042e04dc4f58ba9039a20c4457853f199a2a8c5b48b5b18092ea65238ad3162e2b8c5adc1591ad527ae6558ba913d61eb45ad8a691a222a525adcb5b1a222ce45cb8bd9294a50725adcc9f19762ffca118b5a97532c3c5df80a119291d1e38183e90caa4994372805b13924e2236dc7030f9a1d1c27b86db201628a49f84749a7121d225a1c0fd00fd293e032809309ce2222132c32f04c913ae2fc930f2aae3aa42938b4288bb57b422e829b0835117600d84eb17521e3c32d974708ba33bc759844c88bb117432d878f21c111763c7865b2e8e1c7c291845d0cb6293a5d4d36d0936196c38f8db32e8e23dc527c05d09de3a7a382c05b082e3bca033c7cd26421f0c3e6823b01321a8c8f080671da61c8438291bd149e121402d8ef31762256c5d1c1a507492e466e68dd30b62366a527c4792fc6009471e47058e421f3476991bd23fd1b762d091ca889b293c3c78ca28837007c20d8705089a3bcc33ac655227110f633a8cf68837106c779805700a610f411d86dc8cb3) (q (ReplayFast.packedGroup 6 0x3dac36b81830da23a42149c4a7001a3da42558f67096a3d8c1ed89eb1e2216e406a80dd01b61054799899f1eb6071c6d784690dbe1b547ab82cd0552170414988d110a91b4606c92308b830dd4b218f60882b071c6d7803d00ee3dac00684691ed218a495081850fd21fb43f887f5107622a49608f11082a3d8c2e084a709561b422e0c4691ed203cc06c8501014a143474884df153110560e38daf00ee3dac01e846925421fc445487e90fea3da4314800d01b212d449c8b450a022df2110ca191d21071e03b8f6b001a11a47b480f301b204240878e411e6618a40e38f63096a08840db81c103763a447888a191c1a3d9c2d784df082a37a2110c1091c823da40e38f63096a01dc7b5810f1e6618a40888f5b08d203cc49c87fd11521f5c28a41c7838e308c7b241c7821239040878f3300ee3dac0068f6901e617047b181c7094e12ac7b383db2d6a27ac2d78f11037607bc1108195022e04848ba8ece844318a441288350441071e7b484e1021e3ccc0848e4100ee3dac006846901b242dc45188a12256224c3fa85011d22071c00484370abe1ed20e3c1091c82043c0e38f328d9f383478845c1821e3ccc0848e4108d23da407984b5008a42dc45188a1225621fc3fa964f128659040528ecf0a5e3a440db8f2680ef00347b480f300ee3d942e08e410d9e04440878f5b1e6620bc7b184b5008a3dbc39c8b411142224c3fa81c7a406071a417d0e70d9f00342e080dd00ee3d9413191cf1e65098e7208daf007a3da4270856b08d203cc6a7821704c609143fb8839112a228c0e28f630d9e143496084a709561e1e78886d1ad6e3d9a367cf6901e6188484585af038e12ac7b385c51e2206ec0f7821c838f03cc06c8501014a4e845be41c5a7061fa443e87e7110a00f427084b524e24a6c8cb85010a1e250c0e281c70de606b22e0c00d08d20424086810b1b5e3d6c12285c127623dba2e0cf69001a01dc7b2810902163ccc0868f5b09c211a407980dd0fde1fc443388a90b82144c3108dad2076478c7b045c1821a3d6c3eb8f6889270e541e242459e661e1c6d740e582120fb40868469090a091203bc00d08d23da49be8f631ede01dc7208109021a36bc6d68f5b257a1ce43f7868711e23d9cb46867b018f1b3c3688271003501de06e800d1ede4df47b184691ed203cc25a80771eb6044c0888daf01ca0c0c7b880c72d1a3d9cbf896748607139446d40c79ec63da425a809d001a11a40799295018e3d9c26f850d01f318846ff40e59e66228c45087eb0fea039424940c78b82389449f908a80ef00349be8f631ed212d404e80dd1ede11a417b873900ee11f46d781151b5a01ec31b906f0d0e13947b38f712d1a170494a4077a6963aac64186930e9500367b480dd01b2036c7b684e3001a189c799810f12ea044c6d78e411eb601dc03dc4691ed203cc7b78c070e724daa03bc00d00ee3d9406c80db01ba3da47b686271e6625d472086231ed612d45a8407781b2036c06e8f691eda189c79989751c82043c6d7803d02263d6c23480771ece01ec2538509096a03e47b18f7127e20b4c063939f0605031e7b484b51ec63d6c15480a11eae016c11d83ef1b5a1d2c568407b80ee3d9c06c80db01ba3da43138f3312ea39040878daf02263d6c271807b05523d5c36f8f7105a61ccc892920d114d01ee06c80db01ba3da43138f3312ea39040878daf02263d6c234890511a21fda03bcf690c4e3ccc0898f5b01b2036c06e89751c82043c6d784e308d20f5425580771d1a1fdc3f9912b10f25934300848c80ef3da4255846901e6123c44a88790fd6227c9c082fd0a1d00367b48f6d09c611a40068f6500ee390403d8f33021e044c6d78f5b007a031c7b384ab141e2bfc17c93fc818f043c6d781131eb6031c7b484e308d203cc07c850d11421fd4417890481f3044c7ad810f1b5e02340328f6909c611a407980d9096a1b7c7b18f57059a03e4898885710024f940fd8ecf1e2204ac0b540f985520b340328291046a34ec46880f903f607fc788812b1d9d23463f58c0680f702340328f6909c611a407981f500f638fc44482631b5e04447ad87d78e723dba03dc0c71ed2138c23487d71b5e04447ad82d1059a3d847ab807b1146228489588930dbe3d9c1ea84ab2c9a385c24685651e2216bc767838103691f5e0fa8f6909c611a407980dd04c6228c468850d094e12ac25a8f671ec630ac9f8426380de085c23480d917e5031e7b484e308d203cc0638f6707aa12ac13140c79ee2031c7ad81111b5e044c799806508d23da406c87d7168e42144518bf38fd64e0c327c64f221d2d1e0638f5b02263ccc0fa81111b5e3da4271846901e603743898b471ec62fcc45188d10a1a182c25385af27e12fce23480d922561fac8ec93831d9e193e0bf864e8faf3ccc7b8808d1ed211a471f80cd8e5e3dba063c08d00ca3da4271846901e60b4c13c889f11c246640ff8a8680ef00347b280651eda11a47b4810d02163d6c79980771ece024c0638f7105a61ccc71f40c79ece042c799810d1eb604246d780651ed23db4271846901e61f5c7b180cd094e02bc266850d018e228416882cd11263d847ab960b25323c423ebcb4511421826449939a819b3d9c049810b1e6607d40868f5b021236bc0328f6908d218247ab82cd2242033471f460980aa04347ad810908d2) (ReplayFast.packedGroup 6 0x1fdc06c80db01ba25d4720810f1b5e00f40038f6901e64a6c74680a71ec63d9c25393f0825b039474880d901b603744ba8e41021e36bc00684690fd64e0c0ba822081cb0cb400640078b5e001c0728f11025a39040df8e9100ae00342d7800701ca3c440968e41037e3a440008ecb036e1dc43b68a9e825b00342d780e51e22001c0858f33037201da072c00d000e06dc57740079ed200047b684e3001a11a407980071c8202340728f33021e044c6d78f5b00be00f4131812d1d9e0a4cb5c8f11038e0a3c0518f61174a1fca149c03d00be0234414882b0fd61fe4069938105f2028a147c1131eb6043c6d7800d08d20dfc0e381cf124605d4748426380023db400681fb03fe08047888ecf1ec20d449a642219d9e04b609693ee824f12d4aa3893881cb00047b68f6901ca4052088c5b9221d03960008f6d03ea3da431384e3106a031e467860a80f701947b240079ed200047b684e3001a03cc06c8109021a042c6d78f5b1e66017c003917f1ec20b4480a883523322352003cf6900023db40858f330c4e04240798ecf221e40dc41c87eb018d0006006846900f63ccc0ad80011ec6001c6d78321008258d4aac81111c8201ec79981271e2206e47488051001a00047b18007064203942348daf16661f9c43c8f6901aa16bc6f48f6707c227ba093c0011ec611a403d8007064236bc59987e710f2049c0068f6901b204c40d79417052504460008f6308d201ec00383211b5e2ccc3f38879024e3ccc0068f6901b206ec1108f111ece04c40d785af1bd1001e093807b1e66003406c81091c82001c0008f631ed204247208127001a01ec799815b12721fcc4128111227a0dfcaac8ecf1ea63c42088c11100f60f12093c0011ec601ec2348f69036e049c08881091eb6390425a89390ffa22a48db8f7112fe0f12093c1b700023d8c006807b1e66056c2348daf064203e60209634805706540908ece8003003403d8f3302b63da407980f91b5e04440848f5b1c8202340008f6b26fa3d9403284e10056049c11e8e9103c6010c0e380a30fe6124c4708f6105a61d0c7b8423d88fe3b5a093c07b1e6603e46d781091c8200047b5802b08fe4df400687710eda11a47b786a1159245ec57586b719061ea4576402b801a03640db800783764a8c788400181f236bc0848e4102223d6c006807b1e66056c2348f6901e60364314802b036e06ec1108f111ece071cb9c84df15fe0dc41c18001000e0a3c7ab402b805603e46d781091c82003403d8f3302b63da4910883d115208f409383d907b63d947b384ab216d08f67b4802b00f63ccc006815b244220dc3fa862901f236bc0848e4102223d6c07992a5014a10540bdc4ab07b63d9a0adc1f303e23d8489e8ece824f0424720800d0eda1dcc06a80431d22049c9b0402b80f63ccc00687710eda03640bd802b1d9d03e603d8f33001a3da406c806f06421b4476781f101f23dac31480c70fda1fc441d88a923d2098c7b382211c8208f40ad422183820882131cf6909be2fa20adc00d08d203740ad93f3024e04c42d78e9104833e2c78840f980f63ccc3688ecf03e201bc190805f001a3da4079937d1eca1384131810d1eb61b543f594911eae091c07c8093011e3d9c788813102b503e6006806f00f63ccc9be8f6504c604347ad805f0da23b3c0f88f6909c203cc19086d50fd652447ab82470ee6036407c8f61060e3dc41be910102624f6c12046d5801a11a40798079007e01da07cc06f00f63ccc9be8f6504c604347ad8f6909c21b4476781f10642017c876883501f2168a368c00d01b216e6096831902e10c8603d800d0ee21db406c802b221d01ee00687710eda037406c810f1b5e01ec01591cf0dad01ee03d8f6301aa037406d899f1eb603644ba8e41021e36bc006876d0ee611a47b48321094e12ac7b383db13d63c4420a8923037e3a440938d50882b003406d80d5054e0aa47ab823d00b62734152432188d2003406d9169054e0aa47ab823d06360a9203dc0d501ba036c06c89751c82043c6d7800d0eda1dcc2348f6901e612d403d8f11064249c48b481bf054e3a4409380571aa2485c1e786651de90c8603d8f1101b2036c06e89751c823da425a808d021e36bc02f80d5133e3d6c00687710eda11a40158ecf0dae07dc87c892d1ee101ee06c80db01ba25d47208f69096a03544cf8f5b021e36bc0068469038e24148b487f300f621e431b908b1b820a4e2d7829280f73dac03d86d6838f00343b8876d0ee6036c15382a9038d0a4e6f48f66838f2e047ab40c79b5e11a49c18b431c8204346d6407b83064d347488321253d01de1968e90801b01ec72080771ed6071c6d7810b1e6606140868f5b08d200349cf8b42801b3da40068f6509c201ec72080771ed6042c7998629021a3d6c2348bf6801b0a4c7b180771ed6071c6d7807b1c82042c79981851ed204347ad800d08d20f6493b867b1ede36b439c93b10fde23c4063429380ee3dac0e38daf00f639040858f33030a3da4314846907da039459987f111522d147b3848920ed01ee14980d501ba003406d84151e66267c7ad81c71b5e01dc7b584691ed216e49c191690fe20aa44548f57231a3dc436f807b0b83137c7b3429381aa037400680db082a3ccc4cf8f5b038e36bc2348f6905263dc427282d30e6616e49c187db0fcd16e60e38daf00ee)))) (q (q (ReplayFast.packedGroup 6 0x133c4b882050dae11e42a68253258505de1108f63048a05dc07682bb1b5e1b5c7928e41000e3ccc0bb82031e2208247b68f65057604cc1228ecf0aca099c7b382071ec20a3c06f80a700c203ec0468f6f056e3d8478886df25163d5a15dc2211ec6000434c42678956357a0bbc2451d9e0a3c1108f631c82001c79982671ed61b5c0bb8daf1d22020c7b7845108f60aec184c3b71ec10aee7b2855f1066029c03080fb011a07f415d8f6d14463dc42dd962722562daa15dcf6501f6023431182b712563d9c2559704856f3dc42dd872f0fb9099e0038f3304423d8c14782451d9e439c6d781751d220edc2a6805904ce18ec31b92f71ca2054c33b82c321d1099e14780071e660f0c1228ecf000208847b190e71b5e05d474883b71ec207f40308e4101f608cc0db81cf26863c4409082b71eda138c13391091ece1b647ab42b781f60234000937d1eca13848848f5705c2356443a8f711ece0b7c8969372848b0a3c1848daf05760adc0998f65000e3ccca218e911c824fb478881bf040a05ac01680a7008605bc0008f6f04e209147b382a91ee216ec34f872f18fa4cbc63d4309800e3ccc102816b0042060215dc451056e3d940038f3328863a4472093ed1e2206fc147820502d600b4053804302de00047b78271048a3d9c15485bb0d3e34bc1db8754848b12ac4cd82450d66091a15bc0071e66510c7488e4127da3c440df820502d6045c1108f63057611e423d82b71ed50aee91590771eda099c7b342b7830636ba154c2e709ee470a147c00104423d8c34c8daf051e0a9623a8f6e851f0a3c0db8e41000208847b186991b5e3d6c02d82a91ece026c1ed8c070fd21fd485d82a51ead0aa60038f3305523b3c1028e41000208847b186991b5e12ac26f8dad04890aa614781b71c8200041108f630d3236bc01e8f5b01f605d474880591ede36b441984752f321fa43fa937321763d9c7ab83db054b08ec816428f9eb61f5c1478f6e85270a9c57f428f800208847b186991b5e3d6c72080fb000e3ccc6df828f08ea301c5648c830fde1fc43a5886711520a4c8e98f6d09c6143c0508308852720cc36b820513850a3e2288f5b04423d8c720808d000e3ccc0008daf1b7e00f4bcc828f0fe2474c23c88a9159e5e5c310823303da081c35c82d11ec10a3e6d780071e663dac36b818328863a42131ccd720da3392123c0fb2b360292122c03d2f321fa43fa80fb014a4ff40db862104650886000822108a211ac4028dae8443390425a83ed000e3ccc0e38221048e0edc1224247800e3ccc0538daf00be12d407d808d076e3d8412382a725361ff43fa88a92122188413191a703da200415b82d684c7001c79983c3054e4a6c3f98f61014e0894513826305ae0b7c15d8f710f8a4d0c51184f703a63a447b68f67238e3c42131cf6101f6023447081fd03f22a1a123c0071e660edc7b080a71b5e017c25a80fb011a000412381b712721fcc3fe88791152143c396831506ca0b2c17088e1069a07f40fc8f6d27363b3c7888f670256214c9a64247800e3ccc1db8f61014e36bc02f84b501f6023400082471142227c454889304c60a3c18a82cb11c20d340fe81f91eda4e6c7678f112c8e3d9a147c229014e03ec046895b051e3dc416f88e1069a07f40fc8f6d1d9e3c443089476851f288c7fe863b1479098e0038f3307860edc7b08daf00be02348d396f103da0d9440482d7074a1a8a123d0910a1e18843969252848b3d8404b8099013653ac7888f5709a60dd44dc4221838e36bc7ad8e4111a2084625a87f7112a228c48291b705523dc47ab86df2f6e3d9a0e3c04d030106169f78ece814f13942718f7114463db2003c001000e36bc0538ecf02e6461474841818002419a096c4b521dd029e9f680071b5e00040538e91030204b47b5417f800204b693490e71ec63c4474881b922ea3db4072845108fa3da456781050c4e049c088c0811c8103960008804814f001c6d7800111f1001e10b806f02fe443c7488123048a3db400380a702da05ac9f6857501da3c44905968d1ec63d9c2d892a71ed1029e003806f042e06147b582451eda05fc748910f1eca2b3c05380e5022247dc297854d1ec6285c02082111ec23c4404781f5024603f402f9075025a44d493d93891c820a9c16b81bb232104b61e88041011e07d407e805f00de353c7ad82d121da22248c7887b225636fc4a18401086e10e437a85610ac605b4336833306e64ae2088c2110246053c97b80f382da169c3c6835e81cb01bc10b864e814f01bc10b93ed221d01de36f8f70801b24e47b4400782fe01da000c0d9001a029c0038e41021204440038e41021236bc0868f5b00023db40538f331ed203cc0878f57057a0392087c1f50c4e138c87d93bc81cb001c72081091b5e017c0868f5b00023db40538f3303ea3da431384e3001a1dc43b6877301e6036c12382a517020df47888f61011e43fa003c0011eda029c7998f690c4e138c23480f301ca1434452883b202a043c74880a71e66001c06c81b703761b3a072cf69096a03947b1410f9ed200047b680a71e66189c271846901e6010c0e081271ec60394aa380a481cb001c7b480dd094e12ac9f88f66814f00047b6800d01ba036406d8975022639047ad80e51d2204b441480a7054e0aa40e38f571e2207ec12382a5037e046c90040a7825a) (q (ReplayFast.packedGroup 6 0x1fc445487e90fea04142b584511a9e07140dd8f651e2213e4107861c81f300ac0038f632e021fbc43381050ad6007409b80011a9e0144a6a8e0702a61b841538253094e04a478890c104be06f489a8f57035a3d6c39b82cd060903ce00397010fce20940158137147628fc9388e4100a2054c37081171e22065420a88c881a7001c0018f6300de3ccc19d8451036e49c472081d51e2207bc07c40039e6600ac16280031d9e048c196923301e5000e19d84791eca138423f8ad71b5e04142288007000207c420087ed270601e403f8e41000636b4069919b05960d0a200c1b7107644fa162c33b08f23d94270847f15ae36bc02c8f33020a1144015800102a61b8408b812902463c4475a8ecf011e24742b28f6d0c2a16bc162882b032a06ec7208ebb098e491a162cdaf000e00043f680d305964e0c03f8e411b5a53541628342832f3da419d84510056001c00081971ec6016423f84791b5e3d9420091d302a6418c7b681171d9e15947348a0c88033dbc4198f691b5e040400381b703b6390401e93830fd21fd40529373094e3d9c1ed8a030e9d065e0cb915d1b5d065e003800100be0404b8087e7102a209420091d304663db40f682050406081c2718ecf1e220e947b092b7024244348cc839714de18040cb4401800e06dc0ed8400882b21e49cd4401a4e2390207cc00701f236ba1baca1f26350cee19d802b18aa3daa19dc02b0b49059e8318ece8057001c7b4802b1ed6059c1ba833b14f90dce2ae840086770cec7b2837307b23da40158f6b02ce188c200d2291ed90dce2008daf1ed200ac7b5816706763d947b1932506e60c8600397010fe222a45a283208803059c000961886eb000423384731ec636bc02c808486bf58646d7433b80563dac7b4845b02ce0f0c633418389a6475488941679ede00ac7b58f69000e0d7c1ba8417080211ec0b3818308860cec31486231e6647347b6433b95662ae435d82710676117463f41839ede3dac00391ff1796060c0768f6d2462157476741678f4e059c5e58a9c88033dbc0158f6b1ed2001c7b283c315122a942848aab230e36940c143c38ab6157c7b68383a00a3b3a1bfca8d15261aa454743759ed63da40038f63264a120430c8f6709522a2c1b9c6290c463ccc84a8f6c86bf00ac866816680573da429780010a9a150c7b1802b094e097c1a8d1851b5d0d3635487de84bf097c003810100825c043f487f110fa22a44a183fd1eca0f3c1e98f671ede026cb4683031ee2488c3498d50864341dc7b342bb84be0a3e0038a8484bf0004229846b1eca09ac6d7402b8a9a3d8c7b4852f000e097c228802b1eca0f4415d831f1b5e01041479700863f00048c242bb8a9a3d8c2288001096a390470480511c0e3ccc0db81d51e220aec8338dae857707bc00380f88057167c228854d1ec6150c2978007000211f46d78f6f02020104b8088330fce1fa43f8882510fa22a415d84b5095239047b38e0900a2381c30c83e12d1a3ccc0db81d5028e16bc6108f111d9649b40f7802a8577001c549840306061aa435d8f71151e1c7c548425f8a9a3d8c7b4852f000e000412f8f6504d641dc6d78f6708d6010415bd70109520f4c147425f8a9a3d8c2a58f6908a6097a147d42b0fd1097e003800114ea16ac18f84b51c820144b9180be82cf001c30a8166848b45d47b64221a7463b3a0c1caa902ef2a9c5564167ab323db2003c0071ed104be8ae8f32800f05dc00380811b5d001e0b3812f02ee001c7998001030608cc31d85f31ed6381c5c2418382ce05dc0038f33040e0814767817510e24a14748416782ce04bc0bb80071e66000411481831b5e088488894a31d2200840ba816b1d9d08860bb81670fa2487a0c1cf47246e444a0b3c1770102059c7b280071e6600040978233040a3b3c1048f6d0aca080c788808f040e3d840f6908724ae138403281771b5e04cc08081751d2238248889285094e20747ad90f905a23dc4444872b2256097a097c1671eca13840bb80071e66076c0e881df1d223c441108daf026605d40c1803f1d9e3dac1028245025e099c1a3816f0d161eec2ab85a6825f001c799820503f63db48ba812f0d821852133cdaf011e099cb2192831ec23d6c1688dad2fcd099e000919a848b05dc0038f3303b63a441108daf03063dac0ef80010c7a1f14122919b1ec509160bb80071e66074478881db1d2208846d781831ed618dc7b6863d0c4209147b385b116ad09160038f3302ee077c3e281db03a2132c5984221810205da0b3c177010205dc0038f3302ce3a4488881db1c120004110820523ae08ca110c177000e3ccc0b38e911c12444438682a703b636bc110810100be000476786d723a63db47b784e303fe091426489710406081c7888f61011e44d47ad8dad05a244da122d11103b638248ea91351241059e6d782211ec611ac08080071e6605d476793ef27da00d47888f6f02ce49dcb4697e31eda3d9c7b885b1095237a4aad830282cf001c7998daf02ea3b3c102816f04423d8c9f7824502ee0254000844302ce0e9c8e14245a7da3c440b7868b08d641dc9258f6709f23db42e885b118d908860bb80071e6600041ec82211d2205d40c18ecf1ed6081423c937d02de4fb434594db20ee3fcc7b68f110ba23dc47b385b11ede09c423a872f18d64cb4641422187b238240ed9111099a) (ReplayFast.packedGroup 6 0x227c3f588e100fe0b2c0798dbe8107048c76781251e2207dc0478061005a0f640878f6b0006188400380010106114423d8daf1ede3da407a9383024e1f9c0dd88151e6654947b6820909f2488c0788f710596497a041c1231d9e049478881f7022e043c7b580030c42001c1b9815f223a41fc41c87ed25823ccc0418daf08ee4e0a087c0030302043c0de82111ec601642a683d9233a58542f9870925d908467b482bb037b06f40008003001a46146d7810f1c8200f407a81810c42001c228847900f23da47b78f630fe21fac07c88a904220c0c28a8f5b1ee21cb4abd41bd821e39040c08001230a36bc00382a71ed206f4228847922d212d47b141bd837a3d9c83b8180837b3da41538001000646146d7810f1c8200f431082a515fd043e0018001001a381c2f994d5230a36bc0039135057a08f490f8f5b1eae3db431e96df1ed2043c79941818002000c8c28daf0c423d940c08f690266138408080451ec615340de84a70a1a034c451423d8c6218d490f41bd808a3d8c080800d0006188400380011d76585472083db27063d9c3f884ab21b506067b28f690006166c006925d08a200048c28daf0c42138408080451ec601647b780d3114614342899797094e1cb43978f5b085a3dc41739410808b00340018621000e03e4b809189212100360018621000e06dc0068e4100a2076c0ea8f331e2207bc0228f631ed2041410f88390fd65c040c08dae808b003472081db1e66075478881ef011e06dc0018621000e3da4082821f107220f43f588a9008a3d9403284e1220a06f46d78133168604bc28982fb126a3d6a0decf69008a3d94270800d1c82076c79980030c42001c0db8105000208f47b5845b03790116000804504d75e346d74045801a39040ed8f3303aa3c440f780030c42001c0db8f69020a087c41e88a910721fac037804516861004097c4a7098e17042864045854a3da2006c003036e18840068f63008a36bc0978f3304d63c4404b8f69060a1144099847307b23dac5019126860b03d40039383060a1fb47b6883b1e050b367ab90bb1eb509ae097809d000617d4a3f412f808a00347b181b70006073c78883431b5e18847b48f6f024f07dc01e80f5000e11d403e9383094e12ac3f387f11ece209445496b90b5e4fc4a3484dd1ee21cbc2894045825e3da4001800d1ec60114000823d1ed606dc3108007024e3d9422d84e1037b002447c8ece801307c481b855f001220d2093c0592ef9011607d8f68801b003407a80f7025e36ba006c1b700061884000800d1ed6011413596191ed23d9422884e1024d01160db8007037a36ba006c1b7000200347678045000e06f69388f68808b23e46d7400d808a06dc0018621000e00342af855d1eca3db40de81cf1e6640dc41b87f5014a129c25793e11ecd06f6788812103ee13e40018045036e188400381bd014a1fcc3fc88251076065481b85af23a23cca0dec4b51ed100360db81bd0ff200320dec1b700061884003907f10764adc81b8f11039e3cca03ed38301ea49ba015c2cb01e100166d7800700fa4e0c6d691351c81000e0018f6b00560cec7b480050c5231c4799402b9ed200140018f6b0c523ccc01583831ed900160158f6d037a3d8c7b4833b00020014a218ecf059a139427084df1ee23d947b3847b013621d47b780a71eb636b439c872316ed0b360158f6d000a000c7b582cd0abe3d941c1c4f923990b36002802b1eda06f47b18f690676114400083831eca0b340fe81f71ec23c4409281cf1c16191ca0b85af2c863d9c8cd91ab095639021c1c02b1eda08240de8f6300b23da419d800700020f6423d84f91ede36bc419810101e20b2c9d18f11024a4a7c14e8038859b000c7b58f6906761144003908300121f9c16691b91b5d0b368ae8005837a3d8c0018f6b1ed20cec228800700023ccc082800508f623e47b28ecf0abe13840f88009106a5142004c885102a10dc00b815e800b3da479981bd1ec601640018f6b067611446d7800500120b347204009820a000470384a7098e3d9c26f850d114622843f588932542002424740059b5e3da4799802b1eda06f47b180031ed60cec2288007036e0c1472081d51e2207bc910800510623b3a182c105000e00f49c187e90fda1fd441d80a526e64b042538786800b06dc6d7802b1eda000c7b58f690676114400381d51e2207bc9108839106e20ec3f58827254200140ca85af21123d941e193f88057000c7b58f690676114400380010c46138c01581b7060a3b3c47c8daf02020e0c79981f52c9248bc41c883d0fd622a49c1850d1c82129c200c9351b590e0e1828343a8863b3a183c6c91edd0c160018f6b0aba3da43118007154900ae7b480031ed6188c0de8f6300b200ac00390631d9e157455242cd8056001c3708c25147d0b160fa8007114a20ec2d1425fa26a3d6a0dec1bd038b0c7c6d741bd80060fb419d806f0911065e000830705a23dc44ae8f6081e7466c1a140d39ede10c46d78007000244ac3f5938300f201fc72080091b5a243c8cd85bb05ce0d0a001cf690002065c1a880031ec63ccc082833b08a2001cb8087f11152034c07c80f31eda189c3ab40f381e60e0a07cc001094e12d47038e4081e700ac92e80071ec65c043f388850b4e03cc8cb8f65250e49da079c1f11ec60cec07981bd01f239020dec0072e02))) (q (ReplayFast.packedGroup 6 0x12ac41288a91ece026c0fc8f6509c2144c31081771eda3704b5a8f110b5e4dbc0c08f3282ef03ec2708513000e42142768f331d9e4fbc095817683f311e483b41c59ed20a946d741c38002131c75d809b07b60fd45b041bd80063a440e08627060906ee0008088830702340018e91000e000408c81ff2236116416588171aae1fd42808f328303000c74881bf02361f9c3f488250fea06540018e91037e00040fd81f91eda3d8427a89b3131a0b320bbc4b51ec603ec0018e911e2206fc08d8043000e000428286990eb236ba0b3c00705ce3d6c081c1030439057e08c85650c1a2832073d3772a3e4842066c565145d0036000800d2f1a00341ec86211ed2000c74880071b5e00fc08080cd088e03b426e8f6f08ea59a409340cd9ed236bc08080031d2200fc31080070002114423c80791ede1f9c3f687f11066205441d88a901ce049c26e84e5019a482a093c8330002144cbcb872f1eb609a47b840e79ed618840018e91008a3db43209379040a3b3a022c0031d22001c1098209041e3b3c7998f11037240da006c6211ed2000c74880071ec6003402281ed01ce36bcb8081010fda20ec09384e31eda18dc1078f331e2206e410f4127800e3da46d797010fe222a4310810f1ece424425387a30c31039e076800112c101160068f630c423da400080450c6e3db427180e7048636ba073c007000211acb808101021e1fc47b388a901365a3428980e71edd01160068f630c423da40018e91000e00046a78f33020a011429a81271b5e017c2359701021e1f9c3f687f11ece205441d88a9013613cc83b968d01e216841658f6f02a605bc7679625206e06e40e18f1100fe3db484281910e6a4d7c4a7415385c609c46d68a56824f000c23e9077024e3b3c9f6817e824f3d8c7b48f670952041431080031d22001c0f889bd1c82396c0db90370c1220da022cf691e6600340018e911ec6188400380451eda138c0fa81271b5e11f483b8f67095226f40a0d3c31c81049e082862100063a4400380012e021fb43f8883b1152087c84881b70382129ca4a8e40808b00347b186211ed2001c31884f9008a3b3c0938daf021e3d9c83b85a1154236341388f6e824f11f4925410fae0246245a2404589f23da4799810500063a447b18047000201840f8893b036e07040dc8e411e2239e407882cb00fe3d9c022846b1b5e060c7a3407f89f21242022c09309be12a482a400d80063a447b180471ed23dac2998467001a3b3c08c807f1e6619040f884f91c3606e4788820f008901fe0068ecf00063a447b18f6b0a66001c03f82091eda157454b40f99b5e5c043f490f30281039e39780cd9b2e3dc203fc00d1d9e3d8c7b580031d2214cc0038001152e24f42ae8f6f211e3db4550863924ca25acaa28a9a801b0034102918b1ec63da43108daf00b31224190400d9ec63da47b5846700063a4429980470c8213e4109800d0bea0794022c61f0b5e17149eb8f66801b3ccc7b18f6b00063a4429980031d22001c9f68a3b03723c42001c003001a043c02c8f6300fe3d940228ecf02463da407c80cd1e4e36bc0938bb71c81033699294430c82084c86740459ed20c7c6d780cd00fe3d9402c8f63008a13949118f70819b01647b1810f1ed60004066845108da0d7a066c0cd1e22057c0e28f3300b23d8c0878f6b001a000c31080070002020c3f6883b2582390404a805129aa381c0a980e717a1057e02c8f63001a000c00081671eda18e47b480f922ba36bc093815f1c81059e0668f11021e3dac00380012a4a41fc3f6835100b23d8c00397011ed1057ea6a90411c0d033602c810f001a033470593252ed90336066810f0c82000a066c059021e0034001903526625db2041c041254101fe02c8f63021e3dac00680030c42001c22a807f0a5e17c42a8812901063b3c2af96ab117e221440a84ed2c9a4adc7b688e31ecd020e001807f0be201640878551025214bc7b183d11ed6115400394431e66387c122407f801a01fc720805102ce00040878f6b00b23d8c22a84310abe319c8c2848280ff3da40878f6b00b23d8c22a800d0006188400084e101f203ec022850d1b5e228c47c912b2c9e3b3a02ccf6900b23d940878f6b001a001c000845b00fe228c3f580831ece0334720938306a103362638e0680ff01647b2807f019a043c7b5845b09c2000c310831f1b5e040428684a7090e5852066c00d24b9020e0878f6b08b644ac1e1964c80ff14bc7b2810f1ed6116c27080030c42001c1e18c670b2a417c20b88bf1ede22140bb843a80b301fc02c8dae80ff3da403f8e41007a020c1ec810f1ed6000c310800708e64e0c3f888a9024e129c2558f67013613cc30c815f2d8a06040668f70830318840008f6f2f2e3d6c17387a301e1057e00084e309ca3db47b886131b2e113a093c007021e3dac23993830fe222a43f6883b01ea003400186210a1a138c27284df1eda3dc47b39417013622347888f5b2582029c799407f821e3dac00680071ed201646d7810108e6049c45187eb00fe44d46d6405980b20004bbe408387b2043c7b5800d000618840038001022e048c0928ecf1e22018404781f7010639047038f6901e60dcc0af881f1152049c0448dae824f00347b480011c0e043c7b580030c420404239812e81e7131c7b384df000e0004228847b1b5e3dbc080812f1146) (q (ReplayFast.packedGroup 6 0x26c000815f01e1003e0828623000e07d410f883d115220e4461880f106a026c24580031d2200042338f8d210a002c007807d005606420b3c0d7010a39042458f69009e3dac31185ff00063a447a384c709923d8c71d8533160a18fc3e49279161a2c2c1838acc81af0214720848b1ed2013c0248f6b0c46138c04d80031d22001c00081b71e8e129c2638f63008e14cc23381670a1a228c895911d10fe230c9bb937907fa100c2cc8f651d9e0f3c05584f3255a035c4f18e4c82cf3da40428e41036e041c12f404f9b5e0404027415f85960124b038039054e0a5c11a95431eae0a44ac08166819318940018e91000e0f3c1ed83e11ec63d9429984550ab60322042c0031d2202140448f32810b000c7488085025b3c440df8016810b122c09680851eda17140af8f6509ea3da400b81b72c8e41bc0bd8ece82bf122c09680851eda0824000887509ea36bc04d83e102be3c442e28017036e06bc0d88021054211220afc3e100063a440df8847030104b60af81bd1ec613cc04e8f6b00063a447b48017096a06dc0df8f11040604b476781831eda4f842e2893f0c35060e07d84e30aba060a0dec0012f19057e7b28f6b00063a440038f69002e06dc0df8f11025a3b3c0bd87ff1eda188c0af417b80063a44003862102be3db42e28639282e18cc01a91f314c1057e27081ff02bd04b6101964720d604acb6c9304814b000c74880898382005a042cdaf01ea013a02cc4f90c32129c0018e9120ee114430f8045041e082410a8835107a3c447998f61115206e40c98f691eae1b7c28684e51ee1013e7b58f6700063a446d7803f00be001c7b484730c46138c03c96c50fce1fb444288c500fa013c7b1937700b23d9203ec8cf110a138c3118f6700063a4400384f309ee3d947b8855b0e5e2dac3428f790b2a165c38987970c0e0f5c29891992165013e7b58f690c4636bc23984e3000e000c748803f00f21fc4454850d094e4fc42d780439b5e3dac7b4847300063a44003803f00f21f9c40a93791d9e010c3f888a9119e188c271804f1eca156c303404f824e3dba021c0031d22081410582411e65005e0018e91000e3da400b804f0112046c788809700b602146d780431eb63dbc6d684750e7237645688b4b054e4a742048a02808702140278017014a0a9c021845102660f64a728446808702146d7804f00b6000c748808902363c4404b81191d9e002c08b8f6901f6010c003800100fa4e0c25384ab0fd63d9c1ed8a0513d608ec7b68f5709c606f479982a9076e3dc47b0820113590216027805b00063a4404481191d9e046c788820b002e3da402180011ede0214834845108fe3ccc7b58629025a1cbc39c8f711eb624ac1738f6705260c52096cf69009e000402d80031d22021423d8f6509c211fc7b590691e66114402181c502f6091a052cdaf00063a4404481191d9e046c788820b022e013c04e80071246114409983d908964d349f7878f06ce50145c340899ed2000c7488043000e04b47b58089027a02946d7916f2705029602780012f1a02920bbc3db12621862052cf69009e04b47b58089027a000c7488043000e3d9405284a702ee04fc4058813104a231c1088f6d0ab6188c2ca421187b6000c74889eb2d6a3c442d7936f237e3cca0bbcf69002e04b405281771ede084439c91bd1eb508467b48f6509c204b47b58089027a03ec0018e910086001cae341778a5e3dac310850904c502967b48f6509c204b47b58089027a03ec0018e910086001c00080a5048e1fdc3fe912b101e22a409f850d216e188c2b68f331eda10ec43a8f6f0e7216ec1738f5a827b116c4238f64811304b47b5804f1ed203ec0018e910086001c0008f67095602943fb880f027e04f46d7817708a202220bbc04f000e000c74880431ed23dac7b384ab027a36bc07d80a50ffa22a426f80010a1a15b4b81978d1ec904f6239807c825b3da407d80031d22010c003812d1b5e04f47b391af26e504f60968daf009e3da407d80031d22010c04e800703f23d948b783e8825b439c027cf691ec624e43fb880f000e000c7488043027a000c748811902362a1a00bcf6901f6000c7488043000e05dc7b5804f1ec6119c2998939025a1fdc00b868c809f05dc7b5872d1ed2000c7488043009e3d9c25584df08e2091a027c21107b205dc7b5872d1ed2000c7488043000e211c10e8f6d0c46138c12396c5094e36bc30c804f08f624c210ec211108e05dc7b58f69000208747998629060a09aa10ec211108e0f64000826b0303026c0018e910086001c9c1807d094e18644f585af03023c42108c1771ed61cb47b480fb00063a44021809d000e3d9422d84e1048e129c2558f6701360f6c0e28f33042227acb5a8f110b5e46fc6d7818107d108467b48f6509c23dac396800700023db431196c50d3236ba0e2c4e100063a44021845b048e12ac7b384a701f6001c3148de5114a20ec10f92c103ea3c444f58f6c82ef05dc3968f6901f6000c7488043013a07147b2847d20ee3d9c25584df014a1fcc3fe887911521444108906526fa3ccc3138f6c8423188423e90771ece3da40038f6309a637a42d786151eda180454441c58e5a3da40018e91008613840e28f63096a114c12341c582ee000423f808882ef1cb47b480fb00063a4402180071b5e49c47b181c5270601f43f387f1094e) (ReplayFast.packedGroup 6 0x4df427c844707c6003c9d9800c801f13e422383e3269600142d5800f005738ac30a400f8f8227b2002c0031d220014799800f01123902010cdaf003311449e1400f80423da40028f3300b23db431384e300563d9408284a7001e006483b850d08fa0b146d7405980563d940028f331ed2041400780031d2241dc03b845108fa3c446d78f8b0b5e460402c4077841e01fa015c0051e663da40018e9100563d8c00380bd1e22023c08d81ef0372030403e80a70136000416580f1042a01dc7b040c189c201940828047103102f603e80210996132400787c50c6a370203ec0211ed200ac7b1845309c200147998105094e000c74880071eda01f40fa8627043e14340dc88a31e2244ac0669196814f00847b4802b1ec6114c27080051e66041425380031d22001c27a84951eda01f40fa8627043e14340db81b9113e3c4427694771d9d00860028f3300563d8c0018e91000e00047b48105018203b426e84f51eda01f40fa8627043e06dc0dc8f47017a3c446d780212e02029c0d740c181823da40028f33001e000c7488019018a3d9430c907727c216bc23e8f111f1636ba062c0c1001e03146d79607018e18d43188f2e818f03146d79607054e3d1c0db80491ed2138403280c1000a3ccc08280031d22370478881e5011e046c0f785ef0c2e08547b091091eae1b7c9cc8f711eb60b7c3999114818b3da400c80c1000a3ccc0018e91018a18846e089271e2103160038f6900563d8cb8087ed1076138403280c1000a3ccc082809b00063a44000804501e20b2c06284911e21031604781ef03722af2060c0051e663da4082802b1ec6001c0008f6d09c607d4313807d043e06dc7a380bd1b5e0094b8084a5014f1f9c2d780c680fb00ac7b1800f000e20e43f597011b5e01f487e8f6480fb20d400c800700563d8c41c87eb2e0236bc8958f6d000a3ccc0078003232e0334276804f82fe3b3a00cc02b1ec6114422990771ec900160158f630136001c0008f69009e36bc02f81012e021f9c0028f6509e6006407888751aae081c7b68f111ec2138c8cc807785be01dc16b40198002001c04d8f69009e00147b284f32d1a3dbc00c8ecf00563d8c6d797010fd603ac7b48daf0202017c000807d1ec207f406080a7135e5eb47ab40c19ede3da40038f5b1b5a1ce43928a5480fb3dbc7b4800705e626347b8874b1b5a1cbc52a4019840a05bc8e1928702a50016003802b1ec6013c6d797010fe222a43f388850fd6040402f80051c82003c40d807d1d9e4fbc00c820500423c4404780c103f63db427a91ce818313840158f630136000444482cb01e213dc7b889ad0e260b4c7ab8b411eb60216253939880fb1384007807b000e00ac7b1804f1b5e5c043f388150fd6040402f8001141a3db431b8dc110ea3c44165808f03ee222203dc0031d22045c08c8184809f0444002c0031d2204b400780191d9e0d3c7b681ff00063a4408c8061011a00ac7b18047000e00047b4801701f606dc02784e31eca13cc83b8d5708a211f416590df0009013e22984e1141a159440f888f24a100ae00780031d22001c0e18e4103f23d947b4801701f607040df8f331e2241946d781330a7e1f9c00c8ecf09da0d3c7b6401982564fba007c003010a3904027804900fa003c7b184c708f605da007c07b036e013c0078f1100323db40fd80031d22046c0428e411ed6001c908880b102a4de47678f691c3600aa03dc07d010a3904027804900323db40078f111ed6000c7488007000202f42638e3b1ed23d8c23386230a6601ec2ca85990aba1e4c0068ecf02c241ac0dc8f3280f7000c748811b000e230445f90f3102a48449bc81b900f501f60428e41009e012400c8f6d1ed6000c74880011eca156c03e80bd094e131c7b48f63232e5c1cb20407d80323db47b58f6500063a440078f11023602147208007036e039c0e18f62809f00647b6848b009e3da203dcecf0057434c799401980320214720802b0172000c74884cb0992003c7888001226a01ec0dc8f33041225c203dcf5b010a390400c8f691ede1ce401580b900063a447b584c71ec614cc71d89dd161500ae0018e911ed602147208019098e3d8c29980471ed2119c253800f1e22046c0038001005602ec0db92111026220c2018665253900ae0018e911ed6001c02480f8803313d40018e91001e3c4408d80851c823dac003800100323d8c01580c1017e581c0db80251b5e484470c84a5101603142d7922680570214720805300323d8c0018e91001e3c4408d80851c823dac0038001017a06dc908880b00f63ccc0ef802a80f7000c7488f6b001e3c4408d81ef1c363da2015c701036e389427a8f110136000c00081e51e5e21d41048639052e3d5c0c98f6112ba15543734019810a070c720400f8006003c7b685c5041e00640db95d5036100667b48f6b010a39040078f6d09ea17149f98f6308ce000c7488533008e083c000809b01e2001c0158ecf02324844405881310a22214441964f1eca186425383fd003201eca2581d11e6618a48a7407b85960dc415082951ead00ae0078f6d041e171427a809b000204ac0da926d075653da007cf69010a39047b5848b00063a440038623009e035c0b381d11e6607d40648105043e20e441a883d223a230c45493791d9e082c095800f1ec6131c09e9085005613cc03d807c8057))))) (q (q (q (ReplayFast.packedGroup 6 0x247998001095612a47208f6300aa4b245b0879f036e077c788800b020e0082005c1f700063a4408c8f6500123ccc0028f670016205c88e8827149e065416585b11eda08244ba84fd1ee20b4c16c8f5b05723d5a005c1f700063a440028f671eca139c0048f33000e11642af8f6b20ca36bc099803f04cd00260528e410016002402f8d00801300247b48627020a00147b381f50126001c0068191106a088a006c0151ec6002c022800d1c663dc416980191eb5003600580a51c823d9400693c3026500360028f6707aa1fac8958f69020a000c74880071ef20034ad98dae808b00247b48627020a07d400390d480430b047ad4019814a390400a8f6300aa0b7c16c8f611eae4e6426784cd24fd005600580a51c8200247b48627000a3d9c003810f1a01002e0048f690c4e04140028f6709d2000c748800708a200647b2800b1ec6011c1e984a9021e14346d788a308fa21fc7a48f6a801700647b28451014a39040048f690c4e07d40028f670126000c748800108f211ec7b58daf00be002c0798014803311440528e4100123da4313810503ea00147b3800700020f540108f6300323dac2ad8f79111644ac41d88a300fe4882010c0051ece0f540048f690c4e041427480070952043c2868daf114600348958f78803311440528e4100123da4313810503ea001c000847f01a620e4451807f043d00560db8eba801b0024001855b019a15940278f6a801700fc950914323d100260028f670012137c7b44009801a3dac00484771b5e029400c8e40801300547b880591ec207cc0068f6b1eda00147b3809300063a4400080091b5e00fc07e92a100421fb416b883b1ab20214022400980063a447b680151ee2000402c8f610092002c04482d71ab2083c78881b90236084c76781f3001a3dac0038f69014a18a470d8e4100123d8c03e8f64801700347b580051ece000c7488061001601947678f651ed20294720807d1ec614cc2548082811301647b081f3001a3dac0028f670126001c4708835044602163148f68802b00540528e408043017c0424015801a3dac00a84770041005602c8f6105be07cc0068f6b000a3d9c04980031d2200546d7805f007e03f4042d0df2541005600a8f6300b23d8416f800d1ed601f47b280651ed207cc0028f670126001c00081050c523c3488288a900ff06dc0978eba80fb11ec9e1401580b23d8416f81f3001a3dac0028f670126000c74880070a6601f46d7801500c2002c767807f1c82006404184a91ed1020e0028f6707a6000c7488047000e0ff443d888110f22044246813f0b5e06dc0dc94771e2101fe2579238802b00147b38093001a3dac02c8f6103e60b7c03e8daf00063a4400a80191c8203dc2579709100100560068f6b00b23d8400a8049820a3da200ac0051ece024c0f982df00fa36bc1e980031d2214cc023800711122004963880f10fe44c441a83fd094e12bc72080491e8e581c0db82a7020648447ad8015273245f47ab407d80be11b407e90df010501660068f6b1eda00147b380031d22001c0008f69014a04143148e41012a25747b880591b5e00fc087847325425b147b187f10e6622a47ad812f126901660068f6b1ed200047b680a51c8202544ae8f710032041431480591eca00147b383d51ede1cbc9a9912b1146379202cc001012a25747b88215000a3d9c27c80f105960b947ad82790e66229c4d388d31ec61c5c1ec847b249900367b6800d00b201f40528141026501f600380031d223db403f8daf007e03f403c87f111521f9c41288150fd601f40028f67001a3d94273806501263da40528e4100aa0224767811903e205744708085041e08547888f61072e4792044cf6d00fa02947208055012a3da402c8c67001a3d940028f6709ce0f5400380031d2201fc6d7803f01fa01e43f3888508721e143f888a90fd601942b58093000235346a78213010a07bc0ad81f31e223d84095934d12ba0d647b883df0d0600e411a87d3023a047c3b38520810b02540028f6709ce0f54442843900ca024c00088e10596065c0788f5b09fa3dc44d687131eae0214287407f80fa01640dd407d800a3d9c0068f6509ce0f547b1808900fa228403f843900ca024c7b481052cea029c40081ef03e22a1a053c72d0cf60b2c389931f1ee102267b18059000a3d9c0068f6509ce000c74880070c423da408284a9021e14346d788a10fea14040a0407f800a3d9c0068f6509ce221c89588a300fa18847b481050952143203ec0051ece3da4449807c80b301fc02c80031d2201fc7b1804708a200147b3800d1eca0f5427380070c4216847b4810509521434451912b10fe3dbc40d83ff0cf619941a6928906fd01fe22880051ece00347b283d509ce01940018e91000e000423f8f691b5e3dbc082803f00f220cc06987e7110a10e42dd895d1ec207ccbd68f571ab2083c1098f111d9e06e4b594059801a016203ec79d1bd101667b180051ece3da4254810508a23d947b780591e22083c03b8b41114622848958893103637a42dd85af228d01de41980010e721cbc7ad8df91ee101667b4810500063a4400381b9002e390402c81b90236011cae24059800a3d9c25480011682549c181872d1eb63dc417382c1062900360028f67000e4df47b183d31ed2137c254800d08fa36bcb80800f8fce21e4247400d8006) (q (ReplayFast.packedGroup 6 0x2ec409286a31e2d087e129886d10b226fc4ca808f011a02441c7837905660ab418b86f905ee26ac4ce87cf283d07560ea821300362874129899512262164379821f1311075648988e504421bbc111821304e2022c0478093011a5a241b483192cbe092c99d866b144a192c3c78775047a3c7472781d5064908f63c7958f09fe00e2111c6650426023c0468091012a5a241b4965f1de6391478a93db03aa4372110c91310b228741298995011a0244379821f05660e3c1d0896c843f023404882b081f703ec8e5421daa9a1c0414d8666842728c43e5836f2e6e0db40d28a25136a01144c442118c2a11847f2402d805a00d45e890e88417561c3cb42059e0e02620efc76f0a4e148c29281df1c2213bc01c41d183a2006c6d4801b040a1bdc15386652296380c5954209939a0e2a0e8c01b054e1994b2f83692d125a2c779934106321bdc15381d1229615d477b41d184e2007436640b58bf61bfcbb084db016a0742102c1b7015609c41c986f7054e19945cd85e10632597c1b4968b0156452c2ba8d168407397492e907283f7162c2bf8b5c83f31f3c815846283ef0e9c5f540998132026c07080e31e1501661e2950b00b107d65e48ada83e71c1c1888aaf1415077e01b87010cc6077a0f7c099038d077e14c81c683a3026c12e41c78dca50cc37440298c9a1ab424c401590e2005401441c58f1233fa0e1c9f7070d07067578eff02e63d3a0dfc2c72b2506f64c0876102bd06ee03196ac83730c4c01141b5982e01145c141b19cde0f1a0d7c3f72a3a057a0d3c51f02fd069617792af078d065e1f68f38832b17c476c9673130a166c662852323a1064e2f885f32ea90646b8d938881cb0e3c3d680e4830b04940e7976c83070c6486389a317a106065c9801b172905fe2bc88d682f74f545d64179803e1144b1a40d78f9e035a0bbc5f11f5a3e6a03cc7cf00f1059e37a8e7a803309c43cb4017a97e005c00c4065a90201920b0c78107f5057e2f1853c82bb17e42d6415b8a5216320a9c5d72501050632f8c48827f07dcb5c413d8066069a065c727019504ce4e8801c825f1f44421412d8ef614da095c0e10539049e2b89092823f35ec5eb411d8de22cd208dc6f12881046612a8b66822f19843d741118bc62b9a087c6d71b5d041613f91448207482482140fd86662d7a07dc5a1003d006638180fb297e0bc4207801881f7195c17840f986ca05ba07bc409136103ce20e85f712824032073c0ef09490396379892481af1bec20d94151751034e37d8369218e5a2420d86ab049205144a689c0819b3b7c6e381751d310326b448369128208e4345407b872601ea063d2490089010e3e3841328f2010a062cbb9162903066098cf0817b54b4a8940b39b52006a053c6552c6502965218ca0812b0e8400d40898bbe180a042d1dd240a0f2a041c523260101fe791878b1e8501f60bc8e2680b71f3457d805a80f7179c37c890880b7319436d93d125f21c844ad87030caa19e402d86e927124f441d2801f034a2d9a03cc6fb0e923bba03bc5bb29ad01964fb838480b34b2c16440559b2e39c2027d183049629e2024c9971309011e10a905a808b09840004043885e46f4381900b2a620f9432c403f81660b22010d249000100664d8921300b6486a00bc4792425005610396e6801f58ac875400d989e4faa005c4071c8e5402003cfb91f8100165b48d0f1809000e6da8b091bf90006000800700063a440028f6700123ccc00581c71b5e00fc0068451002a3d8c1ec8f691ede040441980790fd243cc00b84a7095639045b092c9036e077c02a879f1e22046c09f852f085a003c1268f6d17e20062007c0151ec63da40028f67002e12ac7208055094e0024799879f1e22071c6d78101001e16c4021401980123ccc00b84a7002a3d8c005800d1ed200147b384ab1c824b241ec8055000e071c6d7845100063a4401f810100f21fa487981b70f3e3c4408d813f0a5e10b486187f111523dbc41984df001e3dac000820909f218e4078812721120b2c2b68220802f001c0e38daf001a11440018e91007e3da408080790fe222a40028f6709be3dbc0078f6b00123ccc286850f0c463db41048076802b003c7b5800d08a2000c74881c71b5e00fc0028f67000e14cc15b8f68801f00340e38daf001600147b3800708f23da47b19701082a1f9a006c1c71b5e00347b192b3051d003600583d9088e13e47b68f6929b655bc0e38daf00123ccc0028f67000e01ec00693ed23ba1a2c78885d10b623dbc23a8a7a801b002c27c8f6d038e36bc7b481011ee2137433d800300be00147b38093000e3b3c0ff800f001a3d6c39982d30fba445c7b083332baa44ea007c1c71b5e04047b880051ece024c7ab82d915aa4f92006c00b09f23db476781ff038e36bc0808f7100be002479980051ece024c00687eb2c4e0c22006c00b09f23db476781ff038e36bc080867b00063a4401f805f00123ccc0028f670126001cad983b71ec20b7c3ee872d0a0e53949cb82a71d4a3902005c0091e66002c00191f127dd002e7b280091e660004767800d001615942af8f6d1ed6474c0db8081002e3902005c0051ece3d94005800f2c9a1144072800c801f00147b383d509ce5cfa006cdaf001604cc0018e91007e00147b38f6507aa139c0038f690202003c03c400b9d9e3da425380051ece) (ReplayFast.packedGroup 6 0x9cc22086530d3a51e437e93d125f242b400683530c31050632981410f1e1bf49e89265064626a4ac7833082e7194c3c784410d2e4d44637416babaa0c6c02b81851de60e2a0b3c7cb0d5d024e04983c6825b1f3c11e410b893624ca049c19125ad0216121896480d709840434015802a34341b6806a802b245c0428d0516e628240498d0703a21b0c00d8bc70f2e0c6448988e5002a342c377937f2092342432587610f1e1dd4125810519a200742c18eb7277d04161288940802b021468381d1178e2a8c6368a09002a09440828ca7089a1bd48a58d08820b092c380840b0bee10448464015810a341c0e88bc70e02006c5b986c31a0a1e4c668858302ce329c3e792eb06d20c442a9925b13b200542d395c88127024c6858aa318da094c5e380851a0a029c32a926519a2007489c83ed1a06160c653841b217a1be458f8913072604b2049c253178e02146828b73154631b436486f305fa4dd4284943b194d0216042806b80d6303a042c0931a0e09545518c6d1412093c3628cd116e6021468586c92cbe04dc0a194a9024e33aa049cb73010a342c364891714121bbc00d965f06320064824914b026e244c3258d0911ca22b43c78e310eea329c06481bd19a102165b9805b1a0e1b0c48b801b0032244c47280850dea38c46534085a676401c684406b96e60ccc0358d0d2e6e01641308d0880d7007c5b983330036341c1298255178e021403592491a121adc55880871a1650ec02d9215194e3414a658d53017e1be48278591279a390c48c82ab13d1021e17e91632dad01ae04283330036341c3c18793003e2824a3c8ceb00d630dc8ad800123760cbc5588a491c4633440ac8ed11cce169c09d820d163d0216199801b1a0e094c5e3801f16e609846849479194e33ac0428d050aee4c9c2268d0a810b007c3c183330036341c5b982611a1251e412c8ceb04a62f1c127825514121b1402d8cd12952342c28c85710e8a0bf436496d70e1e4efc48c89110d3e213445b843105163fd40ba8ab080d7094c5e38ca70df2093c12a8a0916e61eb41c794011a0a1b1402d94a91cee342a02cc36f2e6e0082025c04b04fe0a147c0404b990a3eca009c253002500f634d8ced175d004e04091bd0d5e1efc12582c9078a47f406c80d50fa21f04009808700122774153803d009631a472e802d150637fc0b5855108fa01ac695869f0dbe0faa025d1bd0d5e47f41e2803d065a1f44009800913ba012c2ba8d2b175d012e04091bd23fa0f1401e832d21b2016497e403dacbe575486c40098f96002402583cc801300241b692870f96277401e81a5009636b41e38b8d17121a9c5c181d50075012e4ee928713320b0c3b4830b061e11940ab403d93321db41ad403b80763e8439c8fde80771cbc3988f988013022c1b691cb250e1f2c1538c891dd20184004803b034a000401e810b0096474c7f2808503fe0edc6d68f9f059e596c7ee4085807a1f2c16083c6809700f43e581bf001100f604587cb250e0db401d81a5000202146ea800919123ba403091cb13ba0a9c72a803d01ea012c187830b076e3f0404982db03fa007c82f8105036e08940518c770fe613740dd41059caa474c8438fe50e5601dc7f3847909e20ee48bc404b9baa03d401e80011b5a3e7c5c682cf0602219443187eb0fea3b2448285071fb900ee8df80098f960db46448ee9054e0f347a1830f03e2002404090671caa00ec0258ea102e635fa004d28706da1f2c1e692af1e86002464480850a8a29641308a6c810b02141878dd50f964a1c1b681a513321db44ee8c891dd22b040ba85451d420edcb79846503624a7c4948be2810b37543e5928706da069400082a71b5a3e7c59d8b6d020a05640428ee883ab483c179836b227506ce7f286811fa1024ea75894881231c0c0d18a4b0caa42b420d8208811f1dec921408d871e2842014c3930051022e04887cf011a022c10986fb0126006c04a968906d2597c3e281b3011d024e0468a1c81230244515408f8426023c5038a1525a627e2046c0911456090411089b500b602341098953209e2852048c213011a024400c93c7217a084c00d801f12f23fac4bb857112e502460498212811702440458a1d13ea1f3c1298241242a259412a80bf0d462bcc2df8e2c811702340458213136a2624b6b8a2a81170244046821301160c6450e8989145626849e393572b0d024604682131312024451593c701271e044fc40918426006c13887cf13ea1bec7f489d7286228542e189e4811b084c047808d03aa087c51587cf012227d450e801b06d2597c4e286fb012a5054111898703e60af48188e2e8123244c465886d11ca1f3c04880932682322cb4483692cbe3bcc0c890c1057e382c9b340938126084a048c9bf04260244049c01b143902466f885d30f9e084c0478093012209c41b4965f138a261c1ca837706f61ee43b187650cd616dc4ff41b3811e02442fa81b31cfe3bcc78a421f843e0904515424594962552120c21304a6007c3c9808b0e064bac06b921502320904121c05b0caa029c89c85fc84831f3c04581ab047b0e944b5421f9226087c11e89bb0443084c138801f2d12094cb2f824f044108f61098913043e09c4465886d10b2023c049808d0122007cb4482532cbe093c1108991071e0de415987650f6e1be42db89d50ca22802110c08b0f9e))) (q (ReplayFast.packedGroup 6 0x161a048c59b0391020e2fc80511d16131401b86630105010e048804284d31bf45c542678f26164c02d869a80bb209c02e42638666031c697412b8a461f442f4801f12de52dc2cd93a90256317c114812e825700dc06d812a844704ec71a85732935088670a80388393053caab8c4d09d504f600f813d0bf62d6c1258a44827b475c09e8221039104f68eb813c8443347400a8b2f003e0da40288ac70d36307c67493cf115622dca898cfe8393005468e8b2f003e01446748253158e07247498c44827b007c4fa8d3104422cbc0288ce9158e1a2409e42218dde2974694413d988a0e44782889119fd03ce16982dd050d03a67e48fc50b623c6a05ec483003d01f65ac801e80a301442cf91ca80a3014471880bd003603a409e8423002a10442fb8b65299a03cc5a985db044642f448988cb00fa1c34268848b29a633da03ecb6516a642f448888b7122a244c69385db0eee00543d58ae500fa23d467b84252a2629fa079c97b049e095432b80f2817b38c4074813d0846005402884110bee2c745638feb084e347467f857919fe02f4376870d05da08843bc8d28817b548c05e887304322b82074cf4b16b217dc208814f0aae149c28b85590ad6014409e8423002a088c92d80e90172098c68e85d5038a33fc6988d2914722f7c62285670ef222f4072426380365d8c489891b1196237c68985d511f623343164223884e006c21e413d827a053c20886ff219217dcb06912f0446201c4fb818e84471bfc22240658542019209ec6ff027908863d588f511b234748658b2e827b17dc7f58423082258341108d65027a300a110c31b1fd6108c8d8813da1822bda098c39317a9047e18c968906d24704a4f40b186320da42ba4051acbe1bfc57b8051010210442fb84d109365834242968d0912150c61040a58dfa195405240838476071a03cc5ed002900ae3778be68027005400992650056105c20487cb0caa1bf485680830dca08ec0588c4b023e0ba403c411f8dfa195408f86e481631bf432a80830dca0bac058811f84a64e1a058d2650056102437e865501061b9411d86e309424f443e090ad023e2734af587d10c39020e04187c10dfa19543e7971104c60bfa041c6fd0caa279c932802b082e10243e580798caa1bf485693d11342280c4f78d4123ee53ca015c24f0dfa01e404181310f8219548569265140a259c17f80b100b600aa098c6fd00f2195493290ad27a200cc01a8a4d213502c62508cdc80f31f0432a86fd215a4f4432b849d14260e6411d8353007259f497a813d0356356405889b68027007c0069265081219547f580150f961f0437e90ad27a200f4009844308f211ec110823b06a600e409894750d1e088c133938900f236b45c68b9909821352133c4c11bd504c636f92950262173a110d265002a003401e801308123bbc349822084c74f444d042218caa1bf485693d11342350201ec6fd23da0882009cfeb0f96098c2438013000246f43e8803c80271bf42608263090e46f40068c630d3e1c9c13184871fd646fc3e584d50f820f148f185c90dbe02040098e531671098e37e84c11fd61f2c2d3425f9fa60a0c6e540e78caa1bf40e3841b270e039c5ba40a5838e029414f938684bb1fd402e424d862259541d0829b2a7e4b5c56581d90636347a0afc3f70cde057a123d0691816419a0c1c7010132060a121c26100b102163e780848437162c09d967109720042094c3692cbe5a2437682050252196c4a68123158504a61b483a10dda086c81883a70752094c1b0965f0486563c09481490f1e0d5c12381571a564e245d791db0fa22d54124c6af1b59091e3e7831114164e943578975289a39fc8f191c90dbe169c34d85d12b920d8a121c9dd0dda086c12582432b86007c1029689007210141b483a1074e094cb2f815716aa4e246d6915d0025090e376820504965a2401c965f0632268a10dc3a1040a092c1b4965f2d12207410d824304de0d742be8123061616a2121ce39129909069c4857c8437597cb4483190cb61e3c3ba86910405041612581050ee9041e083821b0c5d08f602d8a292ac2300a110d6992df1085679d8bec841303b406e896a839b3cec0e88a5e83632c8c47a4181833e25320bac7470f7a0aba0a9c15329a63322096c5f51e5d03366bc81751296033203fcead0d6901f656f8181181a46b2021c41b1751005e00b8043003d005e00b805b00fa272ca4b407d802e083c10a81cd0481005e1b6823d06260c3412987c70e061994396801f08a21e840218017126a59e41b78167215650bcb99825502324cdc3b5876d006a0cc41108a030dc2082409685d1292e4e1c25081cd068a01fc2a2836f1ef636443c9805903624ad4369807d1c6d06c66d18dcf1b760b540d8407f86de42ac0b38a591582291c03f8059256a5cd2120c2531bb508f638187c70ea1005e00b90c4844735ec53b4221afc6525a10fd1eb0d3e13f46f5411fa62a047a109c1ab1e25082602d87a1008617f20fec6871b91012e62990088007012c00141f39fd6007a0f8c01f06d200320dfcd250df206fa0eac01912261ddc47a87ab00290066138879b18c200643bf878119f2196c4fd877d063203243ba41bf8de632fa0ddcd1303a22f3a045c08b08ad06c60458e3e82e7022c8c941418116202202ec08b100100360a081730ca61e3c34e8fcd00ba) (q (ReplayFast.packedGroup 6 0x9c432d800f024a030c6d94125803e014400e80130cb61e3c3ba85170032244c4658003003600541ce843d0b6616d4245818d191626da082c06d0029030e38780a597aa1d1c69340138026475c380810525761c9c32d878f0eea030c26c8297014a004c4c18003218204942fa89df044e07ac0f3832f2079049632d878f0eea260c626812506d25dba092c78f0cb63d62082c65b0f1e1dd406195cd0c324fda052c7752a9a10d408295cc8027196c3c787750a2e0064001801b0026029400e8f3b018602da082c43505365272061c65b0f1e1dd42958983049609445cf40b79236237c48988cb0036005421e85b309164db46898cb726d2349a052c9830cb61e3c082406d887a16ca009c983016e007a005c06d0007093c9e882550dfa007c07b801301861854122879328f2196c0e389b104a60294150801503e200f45b283ed007258a40078ba30b4e1a6c0b790bd122622b42198cdb024a000c8df800b0d92339a092c00f29ca28d4bd8813909ae002a061c6fd003e03dc4d8825328f2004c052865b038e00549e88255049e07c401e8b6507da00e4b148245001e1e4c10687d111e62e8c06186af040636b2061c01f28f21bf432d80f70026071c4d88253014a0a849e88255049e00e412281f117460834a4c87d1259e2d94b14832f1492084c10f8247024a030a10fc20d29321f4431d90e70185084e3c9820d11e600541f68253001e080e17b94e5135e4fc46b892f90ad61c3c3d58777217a244c48c88ad0fc210cc5b188f504061cf45dd420387261d1411a40c381864d241e54125846218ec2c040c3a7a25824ae786a5022a365a009c25527a21bf400f80f7049e00e44f7825303e200f44d080c3252a084c91d9479174e526432d86910b5e58a41228793024a080c2d38013065e582459084868027004c357848684071bf42604125974e04942df83310f8a0efc9678b65001e1e4c57883c1217a169c48988ad043e1b24101421f9f663e047308f931ea208dc758421394861b7c0d5972f043e084a061c253003e51e412a93d10dfa03dc1278039174e526432d89ef0d2207c401e8b6513620fb4b148245001e1e4c97c8eef0d3e1284792847b09821a6c85e8913115a030c0d587d52c120cbc5d7800104d30a0c6e840c3803a576c9c38dad1732495c19780c30469091638f8268846b2bd4585421197b246b459540bb803e095405d4203965a33f46738e35158907ee3e896072bfa0cbc35741ef8eee455c3c1957515c631d45ff41df977e29a4a2e8adc81771f4438485f31f52104c83080bb2946191406c852c8317014400f413182622ca20c1cbc11c6a298a0adce0f1a4d04d655f80718b061e6c48d88df1042244c45685e10036427c10c93cf027659c471a89c9031624bc29c84e300e207fc28e83ff0c1e233c43d406d8036344a025c01b157d003e00f806d24ca01b4025862107da105c00e8b690b06003c5b840b3974e4f4412240ab93c219a2025cb7b003e012c2cd806d049e262c0bb404b94b2006c0fd804b04e22d9485e8913115a2e0c93286fd07da1304ad5406d80362e0a025c79b122622b452c801b17062dc45b48e35041a2b4a015c5230a4a1dbc38081ef03bd006e00d806d0dea09c400c891311ca19c41f6802b2676012c6d4824b13ba02aa036c02b003636a403686ef0d76006c00c891311ca19c41f6914b00961cb4015824b01570e841b487011bbe08140c186b1042102567da801480db025401580b3005604d402580ab04e2257c1018c9b184e2bf46ef8391195a15dc09491528057006c0158019122622b4472827100da3adc0de406d826a080c0158a95026a38a402587010132006448988ad11ca09c42c583192cbe5a241258137267609cc9e08235197500ae09a8c95005609c4025879306d255fc5d7402b840604d401580191226239448a827100961ddc4af866b2676192c1d08251049609b4036896311ea005466d85e71606056c4ac8bb484db04d402582510742080c01582710032244c472866b0c964cec25b965f0f1e2a7a11acbc30029080e4ee804a83a30f840afc5a7017904d600f804b003609c43c9805123ae1c62093c5f3093631e205bc3190f1e196c3ba824b016e597c6468202816f02dc348404b8096057c37d801b0032244c47282710cca007cb2f968925d604d409b85d30e3e2f6499d8bc51646049c0288bbe82bf012c00d866503a25a2478782571de608fc064c6fb1c623fa40e3404b82be032400d80191226239413883330cca5a241b4968b1de64dfc000804b1f0d057e0648bdc81e7172400a40c981e6032400d80191226239413883330cca5a241b4968b04ae4dfc000823505ba09b442488770e3a13947ee40f38192006c13880191226246442688e506661994b448b8d06d25a2c12b92b101e6000411a826d109221dc38a40c98036006448981d10dee22b44728665053228b4b2f9689171a3c3c09b92b11a5a38c46108cbf0192057c673429983a21f4400d801912321f8413886650e8e51cc17b801f2cbe5a241b48319052a262c1e691111de6009c80d82311cae257477842958fa20da41e3968b21d20d741b29170852717e42a0814f14b50a4600c842881234f54048428f93e635d49e788fc850b361c13c42218346292c84c822084f3007c2cd897d02ed09ce332864b0cb612c4335426b8dea) (ReplayFast.packedGroup 6 0x337c5948abf00e2344a02fc01b00be094c0058003003e014437f84a704e211440078cdf1652348c55f877f28ba01c400a84c11a25017e37f91db003e014400580191226232c48a82710eee007402f80150f560194499848b00f602448d6886102a502465e78161178901ee5928161162d019600d87771a4e2f548d68b2880bf007c028801d001609c4001801b0bda29cc66f81cd1a4e2f5409890a30de60fb46ae404581de0192009c6b704c2458ca1c400b8006002c00f800f00261adc36492651fd6099c6718b2b183234b41f6805b1582345c3f196708027002c127825504a61bf49e8800329f2007c00787770026016c05d84c10d8a06fc81280150f56017c1059157122a011413081df0726021c596405f95c629b4a2e8c04808b084469640138016000c92482530caa007c007804516562b745928ae3148e09842c8904f0026021c4898919161e007459688ad109a402c33a828707da269465a8e4305563e9a022c00b04a6195400f8003001e011460a8b9714da082c2c883931226246442c88ad0fc205d460e900b014e0fb4b388c04808b002c001924904a6007c0078777008a29a455d8ac104c2082c0438913158a024433a8a94808b002c1298655000653e4007879300261a6c3ca8913115a0114130805f179e336c04396712a36346a02fc00b001e000ca7c8795123221341308287051203fc02f891b11be244443488ef122622b49248253003e11443bb909f1392138c03d808705f202440b9815504020cda048c4a72932024203dc01f08a201ec5df4091a2be028469c4045803e1144001800f0eee338c5ec8d17027614ec8af80708027000c92482530caa007c00787931a8a029c028820b12321f8400980451a5a2f6468b811d1975004e19595948017000ca7c801f08a2003c00d800b054e1c0460b8b2918e6348c55f80131a26082c2c88219213e244c48c8911123622b442688ef10d2237c4e4807b19be014465b843d2482056a03dc2190b2217841308071027659c429c892f09661d843b2815519960a1ca9a839b0671004e00d8abf09824ccc6f780148017007c0098051094e006c00584510006003c0dd8b2918e604d466f40138016000ca7c800f0036004c9249499037632dc5ea8b2302622ca46398d231afa02841308d3880eb526400d8bab04362b62005c0030036348c00d801f001638c403a80030122004c924800f0d6e0984010832f00f6354c5ea813103dd01d637d807481231bb4237807580ce08f2005c01b0006007c03a8e310fa23a148748f0f065e01ec00586fb1c02019c0c980c90ede1da49b0865880f73c24589859b261d01d6718801f0006006c3c994990fa23a14357807520360cc42f8859b112e192469591e71caa3f8c6ea8ee902fa331a03acf0f003e006c3b8831d04f23c2400580670191002e001879308de34ac09240038006047c05b807500f6002c32d90e91e1e48242fa822f0a9e088466a8ccf123e5bdc53086ea8017000c05b80750036002c00f811f200e17d48088c0908de1884228867b001e12fc0488d2718b61b249e389190fc203f4a378a710fa208bc0fd9119065e07ac0fa8935014a1c6c3d240fd80ea007c08f8091000601d400d8bf880f7000c00d800b003e047c80380b700ea003c3e88e85024e1ec45fd8f0916261e0c2cd812b261e349c19793c72232245403d80fd157d049e03a80030016047c80380b708de049c4e78124824f000c00580b7023e48248ad812702560a12093c003001602dc03a90e9023e401c007816d139e006c62d9763122221a448988ad122a526423781390f662c1c03d8127285a2be45938ad915be290498e8159030d04e600d877711ea1d7c6a98d49182e33dc6c98abe824f0e4c0c1407b80361ddc03d8bc0824b006c25f8ae50841047e03a80b70006003c00d8da1037633dc2bb810480f7326403d8b10820b047c0dd4075816e000c00d800b003e003c3c980511c620854bb189131232232c3f0812500ea1c3c9b68104824b0074245849d002a10f45a74105939e0292061c6ff088a294c0c740b78cb6260c05b839f016e0a6c32d843513064b6418d82510496087425640b78006006c005801f016e01448eb8793042a5d8c082801d1a26244c46580c3002a2d3c245838d187a33dcb1c8b288187260c06141058006006c00f80b723ae260c21e80c397ca054205bc0030036002c2a98701001e02dc2608c090186349c9e3891304961c04260801b1a4e17fc3bb8c3d2972509412880cf07de2ca2061c01b0006002c604801b1a4e32dc67b8d132972142443540b7802a000c00d800b0aa612fc0078c091a4e30f465b8cf7139e4f1ca1285d90a3e10841c88b292afe02dc2bb8d1280db196cb4c82750e52398a009c01b182d002e18c80130006030c036810500362d4c007800b023f006c65b8bd5264e349a082c003002601b414a8347023d01b606180130006401c3c7865b0eea4db424585170032244c465801b020a3acc00a90a900d904163c7865b0eea145c00c801b003a3cec05b936d0cb61e3c3ba85c72bda23dc7249075223e5c6a061c65b0f1e1dd428b80191226232c001801b003e0144061871f26da401ca31848b003a0412061c01f00a21bfc009865b0f1e1dd400c89190fc209c4001800f0036049409380c328c60eb2092c0030036004c00c89190fc2)))) (q (q (ReplayFast.packedGroup 6 0x34a207fc0030279030600180c081fb000c8fc40e780062ef206bc003158d034e00181c4818b000c06240cf800634ba066c00312d10326001867c8177000c58d40b780061b1a059c003147102ae00182ec814f000c78240a580062f4a051c003146502460018cfa8113000c678408780062ff2042c0031939020e0018cae80ff000c5bc407d80062e3a03dc003179901d60018d1880e3000c698406b80063302032c0031889017e0018cfe80a7000c68e404d800633a2025c0031835009e0018b2e8037000c5b7401980062cf2009c003183d003e0018bde8017562400a40058a460052001c00504a6006c025800b19be003c0018d232872244c4568013026e4ce467b401380362afc00780031a4650e448888690efe31cc00c8c3d0026597c9248c17036a098418b83c1083e0cf2005c00318e6006c02586210026007c005800f00a21f3c6d480268097006c00580052afe344a009c0030f26004c695804b000a002c380812d25221e4c38c404b80061e4c0098d2b000a002c00d812d1442003c013d2491a46349c65b8d13182e14247be401380060014380800b2522006c0968f3b052224444348205282a005400c800f0622513439187211a4607e43bf8395187a2afc66f921d0f323adc60b40058026009c00c801b000a12fc0058003001e348c6938c3d0df60e3ca1c87cf24b6244c948804c8027004c013c00500362f52009c00f05fa00140138003001e006c6918013182d001601380190016000c007879327a2195406b8b750916012c2fd818b0cba01fc328904d0416005448988cb049e280c03483c103ca06341168005177e339c0438c048097002c03e805f00a61e4c00580d70096009c5df80190006003c1c78be1185e01ac616405f80a6002c10680030096082c48c87e10032003c02f838f1876019408e8c2880cb002c00c838f0f26035c621405f8f26002c06b8bdd0016083400e879301ae000c025820b1236237c488886912321f84489889900322dd4245802729f206dc0078bb3179e2f645ce8b971326299c25d811b26d212f40448ab5243a263c1fc81070402028c388825c80a7002c106801d0f26035c001804b041624643f0891310b2009c00c800f00a605d440181bf1699014e02587930016035c001802729f206fc00c86cb22ad012e3c9800b01ae083400c8003001e1adc36486b50a8e2cdc7f5834b187e338468a86f90bbe1eb41c780aa804f002c3c9802701ae012a026c01b0eee2fe40d8404b804e006400587cf2d125d040694027809609c4005801b009a014cb44965f06d24aa402f957d004e4d1c51b405f84e21e4c5d740538096002c37f85fb04e21e4c9678718809b0064026865d00164f4412a824f06d240b2026c01900062dd437e86550096002c3c9804d01ce00dc1ed858f01b647f410681d0809b00645ba93d10016128c5d38954809736a4005401980160064106800b00324f44026801500961bf400f856b01062bc2026c0190016094c0d480b28097000c3c9800b0032094c9e880430522244c456800f00964f0403e8ce3177e339c17e801307423012025c137009600640018291122622b44fe404b809a575c025800a809b002c026804b833e1e4c005801904a64f44021801f001e01f44aa8cdb0216012a026c0190f26002c12993d10086003c0f285fb0bf2336c025cbbf192a4c9c673402fac0e3f3a00cc00b0006003c3c983a1003200bc695820b1232213402682f706ca43a4145817100de012c0298ebd02d61512029c32f077a058a026c019005e002c025854f2412006c00187931a560e8400790e91e1e456c0b8805f05463bcc034804d00a6033419a8c1680bf002c00c854f074243a40b8915b005e012c90480030f2634ac00792d70746014c4a68157081a1efc3e1816907660cbc0f5960702c5014e0058019005e003c00d8053029657f4aea8b530766096c082402f803200bc37d800b24b6255c6f885ef21d23c3c20d831b1596071c1c5876f0ed2074c0ec9361022a270c6f6402f8032002c6f8841b06364b5c1c583b103ae575200cc00b049a0a6c380800b036e000c00787931a5602641058919109a52cc00c803f06364bf402281811bc5006614d82a705ee0c2c160828705161c2c1d887fb1f0d002e001800b00ca006437e865504a6093c137802f07420da4b2f87d10b1e0e9c4c3402f8006002c03280190dfa1954127825307420da42c795df03ed0066032801b00be002c00c8915003e1ddc1d09689097e01c437687c30e022b9412b8909005e52f47848b13052a166c6b483a9074e04ba038c01b00160e8425f968900ca017c00c89150eee0264038846f21d23c3c5728ef3129a24240e384c1297901c600583a10036017c00c8913025201d49998f0900e101d600d8019122652f4038c01b0eee2ca40678c3c80cb002c00c891300361ddc37d806504a60e8409492eb1652276c61e406580e2019437d800b04e21e4c1b492eb0bd62eba038c6fb00be002c00f9689010a3c3c77982570cc6071a033c03502323c3a032c6fb00be002c00c8913115a007c00d805b1e1e38047f493350ba60054033823d038e2b943b78769242e015c0ea89f311fa0a3c540807480bf017c528805f003e0144253800b04e2114400780650cea006c66f8b29157e01c40dd4065803e0144253800b04e21144007801b04a6) (q (ReplayFast.packedGroup 6 0xf67c48cf880070c6c1d09123003e033c03e804d004e003c00982fd0006098406b812b0276041401e825529ca0ef41d880a9070e03f43708e7c807b0c6c1d09123065e3a3a00cc31b003100be00d8104805300cc1939099047635bcb58401b824e01f40078029004d00666b796b10715002e00586fd0031002e00c80432afa002c2fd8073033e007c0858c6e8017007c03e804300e2002c022806a801700641d0803d2afa195401f809900164994856840900363f1c0c78ba3033e05140ba879d010200bc6db404580320e840258901109602bc17e957d008a0264005825500360a1c145806f00ea03dc034805480eb02ec0674055abaa035c52485a70d360782025c0af05fa55f408d8052808700fc04c8043003101160f98018803700cc01b86630195006605f83a1015e030c02285f917de035c8088055003201d4060814f1ac201fc3ce817505fa3b741de893503d50066061804500aa02fc5f78083015e041437b8019010a0244284801b02ea1afc17e8907025a15ac0cb40198186011402a860107422fbc06b80190186011402a83a117de035c0a78d6101aa063445d80870a12012a02ac5f9017900662bc80bf010617e401f8105015e18ac46e87e1016a00640bf81a70a2e015404d81688033021c00c804b0d7e047205ac18d25e60552022c0bf007e0e8418d854f008a169c0b7869b01b241d46f3971b2b9e03740a880b481bb035c3ce8175065e070206cc0bf0d360e842a7816f0b4e05543ce817501663bfa061c0bf209a1bfc005809902ea1e740c5801f0b4e1a6c06183b51fc1020e01f80830266015206ac31b0716573c86081e2817f17d405f822f07422dfc667805f01ae004c710804c819700e415192d10dd213dc7aa40bf8bea02f601f80b582aa0c6c3a6838a80ab0554002814d0bf2055402a909917ea541a057c03f001d002e0aa800a80e7322c01f9099001601cc06e80af03ca38544f8831b070e371406580990f3a05d43c880b5028e169c34d8fe0816b00e44a883dd126d02be04c87c5015e03b464581152132002c0db837107764a0c1e083870ade1dc4371872709fa09f40ba8ee71f3a3efc790927d02420b4441640af81ba00fc24b849f09e627c41dd8387031e1dcc690883f029a057a039cc8b007e045400580990222079c70a80bd00e6036405781091b623d5401a831b070e37140ba817101c101ce84c8073017e070c19480b4817b002c05e854f1b6102f608a80990222079c645800b017a0364086810920ea371406a93dd01bd03867bd80d681ab0454785837d1c2a0794005809901aa048c06fc0d702ea3dea06ac951129a31643718695024902f604c81150a9e03c204cc9570131002e0a8800b0136035406f80e101c602f4abe8ba0801755f40a8800b02c202f40b484fd17b50456150838b07121dc4b89400b82a2015484c8e13139a00e46f5800a82230894115405582a6056c0b4403faafe4bfc01f819b05361c04a598054807f2774129810522c201ac37a80cf00a6028c03881071a5600fc4e388fe807f0a6c08a87010e76046c38782f7007e226a083c0710a12014a062c17d1fad02f60aa815102d502a60628143018a195437e8c5927a21f443e285f102961eac7aa8035004a0f6c1f380a907420c6c3c889508177098400940a981ce031437e8117006e0834a4c80bb0caa011c055858f01b649748fe8011017a15ac05440e784a60316718806b018a377c0828d2b018a1f44073814b1e5d039e067864d008e013428d8110818b01f40678d2b020a02dc99d88ed10be213c0388105001e01ac17e828702ca0984013801316fe597c1b480c925523f2a054c12701ce06b40624049801e1bcc03840478092007c36e804700990206b2f933d07625752023c01f0dba011c06b813b004d011e3e885f5045e191411787d1026e57f4040810d29be037406d85f503ca011c09b822f0bea07943e895fd01020434a6f83cd0152037410793c507420d241a08f7712a24a4c0834081826e08bc2fa81e52afe57f409a80fb01ae4fb40408e8302b234d4965838106925aba0acc137045e17d40f295fd026a467c9e2895d0bea1f4410686eb0cc6210209ac8e72afe08bc3e883cb062a04dc2fa81e5041e5394abe82e72bfa4e5c9e28b492526056409a81818ed21baa09ac13703ca083c1e594e5252605647bb93970dd619cc83c8840809301242ce813701ae04d400f886f0b363b644c296730462149c8ba8699108904d60248137003e3b640ca83bd0e9501262ce81370be21f4400f965f10de166c4e98b190092035c62889450b1208c411481811b2e34ac09a418184520ef41d982310be204dc3e8801f128a21bc20c859b130a1b148c1876f04721c1417a80f12ae21baa0becfdb0b623c7a0bbc9dd1a5505d6029860100bd020e2ea85d9010505ce228850e802b172c00a416b8b9a00520b4c5cf00290586250801482b7128c00a41598b8a00520abc1ab002905560d1801482a714a400a41518bde00520a5c5e9002902c6058965e827b1bd40d741398f9e06e209ac137160104c60718208825f166c0bb405593060152022c0db008900f601e9248825b1bbc9ec412b8d6610aa093c12b0316049a095c0270bce01aa093c0270bca0132092cdad00f9047e12981050dea01aa08ac32906a9041e0d080148007000c13141058006) (ReplayFast.packedGroup 6 0x10fc23e899907ea4e243b6831506621cb494f81dd03b605ac00187cb003e006464483951d725cdc0d2805905ae07a45c880c500c604040a088a902e50076001801b0f960e541e483c70226007c00e8315275650bc3b68167090a4aa4198401d80060074012c76d1331007600187cb072a0f1c1e483310586077499b401b80061f2c1ca83c70792044c00b941080330db4001401381f6000a008c5bd14b1003e1988e0507e246fc74d400d96e218045bd400ba396000a002c04910e9000e001801f00a23fac082800506d20e84b3780a70016380c05280cf0c9a033405581270d79002e00180050742029c1b4966f003e3fac082877901ae01444ee81291bbe0042002c01f001a5ccc3c8800f001600144ee80e7004e000c18d82510f22092c3a940058026000c00f8feb001a1e44007800b2e660064aea80050fb202543d58003003e3fac082800d019e1e44007800b00350016014800520f1006678790b51aa200a40024013803e000c0068791001e002c0538feb005e033a005c0031fd60144005815d0525003e001800d2e66007c7f580d700660524874802d02ee003c2fc817b067e40440b183c11e5d003e001801f00a23fac87489dd016e041400681772e6600cc097802d02921de406b802514921c0496c829b156e31740b1400d8006007c028865b001e260c009800d063610d4aa6829b25fa09441258039003200d47aa400d8026000c00e800d003e009e06b800300a23fac0828779016e009605380108027003c38089830006007c02885f9007e0574600814f039205ec948802b04960cac0cc83bf21ce11e41e0806d015a190a007c003003a007c7f5805101ae43a4742816d001e17e4005814f03920a4c3b5875d2da6470487384790d3e1c9c394811102c607d40f589350f4a2ba439c8b8c801f009c001801f00a252640098feb21d205b400e81050ef201f4059806b001e01c469b8c74803b007c0288db88027009c001801f00a2003c050806a8023049c02f806b004e03f40298065020e15e46de400d80061f4400f859b0be22c6405180b3009e000c5bf8027003e014403580471a66003c0508011065e389a001c04b004a007c00e800f009a01f417e80030d661afc067810528f201ac006804701ae07c400980d300be02cc73a8573116222ac45a885d10d2208c0c4828302ca0cf401383170089003600680650016009c02680d7074203f402a400d80fa012c00186b3019e007c35f810528f201ac396810700a601343bd8025001e0bf400e80430f5a0e3c072808f11ea22cc45e87e511fe1cfc00682b50026034c02f80b3013e035c34d898f0a3205fc7f685690c0a022a001c04d0ef601f4012800f003a012c00180d700be1d1c47f88ad1c6a009c00580688007016c03e804b004a003c17e872d0166000c039832f215d000e026805b003e01bc001805f01ae15cc059947904aa0094023813b0b4e009c62b8f0080e73a6407c8e72800701bc387805b002601f4012800f0096033c1308eef051a000c032838f05fa0a1c22f82ae8007012c39680250016000a037c05b002601f4012800f00960414037812b019d01be012800f00e6002c0138393020a1c3c03e804b05fa196c03a936300de01ac3ad81ca80eb0094007800b004e0e4c02f807d009a012c14682af10b6035c4578e3480e70094026877b00fa012c00782fd003a010c0538065071e196c532806f820a1c3c00e804326c6032483d405b809a1dec012800f0086597cb44813700de1c3c00681051de6095c9a0823f014e01941c7936300b601aa006c70f06d2597c00f802500961cb4006824f07421bf432a8eef04de163c175824080df0da400f802500961cb403794e500e6003412783a120a6576c7774073804a012cb44804d0ef601f4007801d1de64d04034c0a700d101be1b4807d009600948bb800e80d30234032404981d642fa00ec01d1c6201342f1806a804b01f40268253020a012c35f802500d609ac47588b30092010c06485e30f5a41ec1c880272afe014c872805e80930094024806a8073056c0ab80388093012c12981050d7e1cb402185e307ee09ac47288ff009201940838741113a0bdc04e953e8093011c024813c80b7178c486890911d222bc0de40498a32017a012c02501fe01940138391014e013402180d71122017a012c70d144202e4024805b07ea00dc01a802522a9016e04b85490a05012e03e80710096016c3e7806922a2000434d85a70d5e09a45d740698d36597c09b801d13ba01cc66d807b00fe02240348519020a5a2c037853880e70134b2f813713ba003c03e805f00d24ce4082968b00df22c447492b10162033a034c01f2cbe028c3e78703049e0464006812304ee035c2d386af175e09a4087405b80e2016c026404b809a01c4025805300b7401c06b805b020a033c326805f019a15cc4a38a5100d5012e06b807100d204ec2c285dd06d2034c013801300be002c032806f1172544c025406f8a321dec3e788ad121650b432583ed2016041482680c880d301a406b85850bba27740218027001e002c02580a700ca146c2bd406981ae0da410c80558026088c02f404b82a237c2024c3c104c9011600580648087011402186f9001d010e021806a808b047c021c04313ba011408286f7001d010e0218070808b50ec00f40438dde0414129872d0091))) (q (q (ReplayFast.packedGroup 5 0x2b0400780152cf63b8200ac011000e48f467c4011ae6e000a003c007003d00360148026800f000c00d867b04f60044005859f000e007439597a301c603b427d913b2baa47f44ae80030002004c4cc800903661dac18a8dad2002003411981dd030a005200ec00b00064cb43b4801d0046000c996876d002e167c0b38009066237c4242901b09864aa2012c0030f8e04c2011c003002e1f1c01181912469007600180170f8e13ecb4697e3004600dc0189235131a5c6c5058a42800f000433d8005003a1cb4003802d2d1a11e423e8fbb1f6e07f47de401d8cf6001439584fb000d004633d801d003609ec0028b21240a59ec0078010803b006c33d827b000a004c00e80251f86203403b4025800219fc03b8005002620347e0401d803619ec13d801d001619ecb468001000a11e423e802500563f0c33f8fc080570004015867f1e863f741db874b1b5a46947cf402b9fce3d146eb83b705061d2c01d8b8c804b085c012867f1bae3bac1418a58804b085c0098fe51f963f646ea85451fba0094953401d803619ec13d80768037000c00d82f321ae0b9400e80132e6e4004024925700562e2400181512e6e266403b876b2d1a03ca015c02b00350086001819d0041006e0019737003500b67e08259050216f48de8f948037000c002801300923efc075816f1dc207fc030801d059603bc06d87cb07920694481801b078e06dc0818dc905ce3f0c27880111436076c94f8e4b1e3203d402e813e80230014008401d80065cdc00e4025ab2e2aea00ec02d004a007400980c7007900b60128013001900ae06d90d723fa0b946d64029801a098401e40258006007407580ef002636c40028fbf05ca435c7ce80010f96322400d8ee71ba609fc2858a58803b03ac07780131b62009c0028fbf21ae00041728f9d0036374c13f8b3e8037059c00140058006004cb9b87cb072a0f2410b8019003a122c1e38113000a006c0128029004e5a340d98058805333e453588731821009ea688c14804b000c00987cb072a0f241e38113003a001400d801919125cdc0d2927d001a090c01e401b80060094001801b0f9605441ca83c90662073c00a876b1331006e00187cb072a0f2400f91cb0b3e004c92b801b004e406c3b6942e804f000c3e58395078e0b0c99b8079004e000c00983950f960f1c1e4801f23965cdc00e968d237a495c00d859f24ba396200ec003003e472c3e583950792004c00e92570036167c01383f3216a0024001402780060094198401d800600743e58395078e0b9c17081811331007600187cb072a0f24112973700325ccc00f91cb078e044c07884dd0036024c00e84f908f2) (ReplayFast.packedGroup 2 0x5cdc5c4400180065cdc001801b000a1f2c00083af040e002488c400180061f2c3578005003e002c902800719f2167c00d92fb0002004caea831b00ae003c1db801107161b840aa879d001a3dec56040118002004c0c8846524ca37fc23c80d1256a097c6e985651b1d003e00187cb049100160088007000a)) (q (ReplayFast.packedGroup 1 0x1db4010802523c65ccc09c89dd0d5e27dc0788067203645340f68207036e0dd49d5934f02a25d545c880e9001a01047a08f7b02f1000600380010006) (ReplayFast.packedGroup 0 0xc1b780190006004c00d801f000a00043e38017033a461c99692050b3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41823 : (runProg 6 (evenMask 217) (s41823,get4 s41823 0) p41823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h90 h94 h96 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41823 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R Z7813 u116 116),(R u1 Z3 1)⟩,⟨(R u7 Z725 7),Z4639,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,Z5466,Z1736,Z1736⟩,⟨Z2402,Z6884,Z2402,Z2402⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3637,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z977,(R Z4846 u76 76),Z977,Z977⟩,⟨(R (R Z1865 u104 104) u116 116),Z5705,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2623,Z7071,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z341 7),Z3828,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u32 32),(R (R Z5011 u63 63) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2036,Z5817,Z2036,Z2036⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7288 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z559,(R Z4179 u84 84),Z559,Z559⟩,⟨Z1487,(R Z5181 u84 84),Z1487,Z1487⟩,⟨Z2253,(R Z6743 u104 104),Z2253,Z2253⟩,⟨(R u57 Z3021 57),(R Z7628 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3437,(R Z7845 u104 104),(R u65 Z21 65)⟩,⟨(R Z782 u32 32),Z4704,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1757,(R (R Z5531 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2454,Z6901,Z2454,Z2454⟩⟩,⟨⟨Z267,Z3690,Z267,Z267⟩,⟨(R u117 Z1064 117),(R Z4866 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),Z5726,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2663 u116 116),(R (R Z7135 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5036,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2099 57),Z5855,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2854 117),(R Z7359 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z632,(R Z4334 u107 107),Z632,Z632⟩,⟨(R u96 Z1580 96),Z5255,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2285,Z6782,Z2285,Z2285⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7696 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z4745 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,(R (R Z5580 u63 63) u127 127),Z1794,Z1794⟩,⟨(R Z2502 u104 104),(R Z6961 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z297,Z3726,Z297,Z297⟩,⟨(R u82 Z1114 82),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1950,(R (R Z5752 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2680,Z7191,Z2680,Z2680⟩⟩,⟨⟨(R Z464 u26 26),(R Z4022 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1368,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1368,Z1368⟩,⟨Z2164,(R Z6083 u104 104),Z2164,Z2164⟩,⟨(R Z2904 u64 64),(R Z7450 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z663,(R (R Z4420 u63 63) u127 127),Z663,Z663⟩,⟨(R u96 Z1651 96),(R Z5279 u107 107),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2332,Z6832,Z2332,Z2332⟩,⟨(R u126 Z3202 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3545,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z4777 u76 76),Z926,Z926⟩,⟨Z1826,(R Z5673 u107 107),Z1826,Z1826⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7032 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3763,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z4964,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5780,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2764 117),(R Z7248 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z517,Z4102,Z517,Z517⟩,⟨Z1390,(R Z5151 u84 84),Z1390,Z1390⟩,⟨Z2200,(R Z6635 u104 104),Z2200,Z2200⟩,⟨(R u57 Z2945 57),(R Z7588 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z696,Z4582,Z696,Z696⟩,⟨(R u65 Z1698 65),Z5421,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2364 62),(R Z6858 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3335,(R Z7763 u28 28),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R Z7823 u104 104),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R (R Z4648 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,(R Z5475 u107 107),Z1741,Z1741⟩,⟨Z2423,Z6889,Z2423,Z2423⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3645,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z994 u18 18) u28 28),(R (R Z4850 u76 76) u107 107),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5709,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2635,Z7078,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z361 71),Z3833,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1208 u32 32),Z5016,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2044,(R (R Z5831 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u126 Z2815 126),(R Z7297 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2257,Z6749,Z2257,Z2257⟩,⟨(R u57 Z3034 57),(R Z7651 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3445,(R Z7851 u116 116),(R u65 Z26 65)⟩,⟨(R u96 Z794 96),Z4724,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1761,(R (R Z5541 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2472,(R Z6915 u116 116),Z2472,Z2472⟩⟩,⟨⟨Z284,Z3696,Z284,Z284⟩,⟨Z1079,(R (R Z4871 u76 76) u107 107),Z1079,Z1079⟩,⟨Z1925,Z5732,Z1925,Z1925⟩,⟨Z2668,(R Z7156 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z3878,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5046 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R (R Z5862 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2864 117),(R Z7381 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z641,Z4352,Z641,Z641⟩,⟨(R u96 Z1585 96),Z5260,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6789,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7716 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R Z4754 u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R Z5654 u107 107),Z1814,Z1814⟩,⟨(R Z2506 u104 104),(R Z6990 u116 116),(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u7 Z306 7),Z3733,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),(R Z4909 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1959,(R Z5758 u107 107),Z1959,Z1959⟩,⟨Z2684,Z7198,Z2684,Z2684⟩⟩,⟨⟨(R u90 Z476 90),(R Z4032 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1374,(R Z5133 u84 84),Z1374,Z1374⟩,⟨Z2173,(R Z6227 u116 116),Z2173,Z2173⟩,⟨(R Z2926 u116 116),Z7470,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z675,(R (R Z4509 u63 63) u127 127),Z675,Z675⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5292,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2342 u125 125),(R Z6839 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3302 126),(R Z7745 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,(R (R (R Z4783 u63 63) u76 76) u127 127),Z941,Z941⟩,⟨Z1830,Z5681,Z1830,Z1830⟩,⟨Z2581,Z7042,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z329 71),Z3780,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z4978 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7255 u28 28) u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4117 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2213,Z6713,Z2213,Z2213⟩,⟨(R u121 Z2955 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4594 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),Z5444,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2377 126),(R Z6864 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,Z7776,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,(R Z7828 u116 116),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),Z4666,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,Z5489,Z1749,Z1749⟩,⟨Z2429,Z6893,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4856 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1895 u53 53),Z5714,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2655,(R Z7097 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z366 71),Z3858,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1223 96),(R Z5023 u107 107),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2054,Z5841,Z2054,Z2054⟩,⟨Z2831,(R Z7322 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z615,Z4243,Z615,Z615⟩,⟨(R u62 Z1510 62),Z5211,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2261,Z6757,Z2261,Z2261⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7680 u104 104) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z804 96),(R (R Z4731 u63 63) u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨Z2481,Z6923,Z2481,Z2481⟩⟩,⟨⟨Z289,Z3712,Z289,Z289⟩,⟨(R Z1099 u18 18),(R (R (R Z4882 u63 63) u76 76) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z1935,(R (R Z5737 u63 63) u127 127),Z1935,Z1935⟩,⟨Z2672,(R Z7168 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z430 65),(R Z3903 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5061 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2149,(R (R Z5872 u63 63) u127 127),Z2149,Z2149⟩,⟨Z2885,Z7412,Z2885,Z2885⟩⟩,⟨⟨Z649,Z4364,Z649,Z649⟩,⟨(R u96 Z1637 96),Z5266,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2310,Z6811,Z2310,Z2310⟩,⟨(R u62 Z3182 62),Z7727,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z4761 u76 76) u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R u57 Z2516 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3753,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z4918 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u104 104),(R (R Z5767 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2691,Z7223,Z2691,Z2691⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1379,(R Z5138 u84 84),Z1379,Z1379⟩,⟨(R Z2183 u122 122),Z6419,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7484 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z680,Z4524,Z680,Z680⟩,⟨(R u1 Z1663 1),Z5300,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2347 u125 125),(R Z6844 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7751 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨Z155,Z3609,Z155,Z155⟩,⟨Z958,(R Z4820 u76 76),Z958,Z958⟩,⟨Z1835,(R (R Z5692 u63 63) u127 127),Z1835,Z1835⟩,⟨(R Z2586 u18 18),Z7050,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨(R u71 Z333 71),Z3799,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),Z5002,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z5800 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2786 62),(R Z7263 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4142 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1447,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1447,Z1447⟩,⟨Z2245,Z6724,Z2245,Z2245⟩,⟨(R u121 Z2962 121),(R Z7596 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4604 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,Z5451,Z1723,Z1723⟩,⟨(R u126 Z2386 126),Z6868,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,(R Z7792 u116 116),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R (R Z7835 u104 104) u116 116),(R u1 Z17 1)⟩,⟨Z771,Z4684,Z771,Z771⟩,⟨Z1753,(R (R Z5502 u63 63) u127 127),Z1753,Z1753⟩,⟨(R (R Z2450 u107 107) u127 127),Z6897,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3672,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4861 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1902,(R Z5719 u107 107),Z1902,Z1902⟩,⟨Z2659,(R Z7126 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z389 1),Z3862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5029,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2086 57),Z5850,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z7353 u28 28),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z626,Z4316,Z626,Z626⟩,⟨(R Z1574 u32 32),Z5229,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2268,(R Z6762 u116 116),Z2268,Z2268⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7692 u28 28) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3471,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z4739 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1788,Z5570,Z1788,Z1788⟩,⟨Z2490,Z6937,Z2490,Z2490⟩⟩,⟨⟨Z293,Z3718,Z293,Z293⟩,⟨Z1105,(R Z4887 u76 76),Z1105,Z1105⟩,⟨Z1943,Z5744,Z1943,Z1943⟩,⟨Z2676,Z7179,Z2676,Z2676⟩⟩,⟨⟨Z444,(R Z4002 u76 76),Z444,Z444⟩,⟨(R Z1363 u28 28),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2159,Z6051,Z2159,Z2159⟩,⟨Z2897,(R Z7442 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z653,Z4380,Z653,Z653⟩,⟨(R u96 Z1641 96),Z5272,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2323,(R Z6816 u116 116),Z2323,Z2323⟩,⟨(R u62 Z3192 62),(R Z7734 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z917,Z917⟩,⟨Z1822,Z5665,Z1822,Z1822⟩,⟨(R u121 Z2542 121),(R Z7017 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3759,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z4931,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,Z5772,Z1975,Z1975⟩,⟨(R u117 Z2755 117),(R Z7236 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,⟨Z1386,(R Z5145 u84 84),Z1386,Z1386⟩,⟨(R Z2188 u122 122),Z6607,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2941 57),(R Z7576 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z687,(R (R Z4552 u63 63) u127 127),Z687,Z687⟩,⟨(R u65 Z1689 65),(R (R Z5306 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2356 62),Z6849,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3322,(R (R Z7757 u28 28) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨(R Z967 u84 84),(R (R Z4840 u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1846,(R (R Z5697 u63 63) u127 127),Z1846,Z1846⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7058 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3823,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1183,Z5006,Z1183,Z1183⟩,⟨(R u71 Z2021 71),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2792 62),(R Z7281 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z551,(R Z4167 u84 84),Z551,Z551⟩,⟨Z1472,(R Z5176 u84 84),Z1472,Z1472⟩,⟨Z2249,Z6735,Z2249,Z2249⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7619,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1730,Z5457,Z1730,Z1730⟩,⟨(R u126 Z2393 126),(R (R Z6876 u104 104) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3376,(R Z7801 u116 116),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R Z7818 u104 104),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z4642,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1738,Z5468,Z1738,Z1738⟩,⟨Z2406,Z6885,Z2406,Z2406⟩⟩,⟨⟨(R Z189 u76 76),Z3641,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z980,(R Z4847 u76 76),Z980,Z980⟩,⟨(R Z1866 u104 104),(R (R Z5706 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2625,(R Z7072 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z342 7),Z3829,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,Z5013,Z1205,Z1205⟩,⟨Z2038,Z5821,Z2038,Z2038⟩,⟨(R u126 Z2809 126),(R Z7290 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z561,(R Z4180 u84 84),Z561,Z561⟩,⟨Z1490,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1490,Z1490⟩,⟨Z2254,Z6744,Z2254,Z2254⟩,⟨(R u57 Z3022 57),Z7636,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3439,(R (R Z7846 u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R Z783 u32 32),(R (R Z4706 u63 63) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1758,Z5532,Z1758,Z1758⟩,⟨Z2459,Z6902,Z2459,Z2459⟩⟩,⟨⟨Z268,Z3691,Z268,Z268⟩,⟨(R u117 Z1067 117),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z5727,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2664 u116 116),(R Z7143 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3875,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5040,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R (R Z5856 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2855 117),(R (R Z7360 u28 28) u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z635,Z4338,Z635,Z635⟩,⟨(R u96 Z1581 96),Z5256,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2289 u107 107),(R Z6783 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7698,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z4748 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,(R (R Z5585 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2503,(R Z6969 u116 116),Z2503,Z2503⟩⟩,⟨⟨Z298,Z3727,Z298,Z298⟩,⟨(R u82 Z1115 82),(R Z4901 u76 76),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1955,(R Z5754 u107 107),Z1955,Z1955⟩,⟨Z2681,(R Z7192 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R Z465 u26 26),(R Z4026 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1369,(R Z5127 u84 84),Z1369,Z1369⟩,⟨Z2166,Z6087,Z2166,Z2166⟩,⟨Z2908,(R (R Z7451 u28 28) u116 116),Z2908,Z2908⟩⟩,⟨⟨Z664,(R Z4478 u107 107),Z664,Z664⟩,⟨(R u96 Z1652 96),(R Z5283 u107 107),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2334,Z6835,Z2334,Z2334⟩,⟨(R u126 Z3207 126),(R Z7740 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3546,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z4778 u76 76),Z935,Z935⟩,⟨Z1827,(R Z5677 u107 107),Z1827,Z1827⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7037,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3775,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R Z4965 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7250 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z518,Z4110,Z518,Z518⟩,⟨Z1391,(R Z5152 u84 84),Z1391,Z1391⟩,⟨Z2206,(R Z6675 u104 104),Z2206,Z2206⟩,⟨(R u57 Z2946 57),(R Z7589 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4586 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1700 65),Z5426,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2365 62),Z6859,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3337,(R (R Z7764 u28 28) u116 116),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R Z7824 u104 104),(R u1 Z9 1)⟩,⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1743,Z1743⟩,⟨(R Z2425 u63 63),Z6890,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z194,Z3647,Z194,Z194⟩,⟨(R (R Z996 u18 18) u28 28),(R Z4852 u76 76),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨Z2637,Z7079,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z362 71),Z3835,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1210 96),Z5018,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2047,(R (R Z5836 u63 63) u127 127),Z2047,Z2047⟩,⟨(R u126 Z2816 126),Z7298,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5190 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2258,Z6751,Z2258,Z2258⟩,⟨(R u121 Z3046 121),Z7667,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z798 96),(R (R Z4727 u63 63) u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1762,Z5544,Z1762,Z1762⟩,⟨(R Z2475 u64 64),Z6919,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z286,Z3707,Z286,Z286⟩,⟨Z1090,(R (R Z4873 u76 76) u107 107),Z1090,Z1090⟩,⟨Z1928,Z5733,Z1928,Z1928⟩,⟨Z2669,(R Z7158 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z424 65),Z3879,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5050 u63 63) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u121 Z2128 121),Z5866,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2876 u127 127),(R (R Z7390 u104 104) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z644,Z4359,Z644,Z644⟩,⟨Z1590,Z5262,Z1590,Z1590⟩,⟨(R (R Z2293 u76 76) u107 107),Z6790,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7719,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z4756 u76 76) u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z1815 u107 107),Z5655,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2507,(R Z6992 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z309 7),Z3735,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z4910 u84 84),Z1129,Z1129⟩,⟨Z1960,(R Z5759 u107 107),Z1960,Z1960⟩,⟨Z2685,Z7199,Z2685,Z2685⟩⟩,⟨⟨(R u90 Z483 90),(R Z4038 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1375,(R Z5135 u84 84),Z1375,Z1375⟩,⟨Z2175,(R Z6331 u104 104),Z2175,Z2175⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7472 u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z677,(R (R Z4510 u63 63) u127 127),Z677,Z677⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5295,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2344 u125 125),(R Z6841 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R (R Z7746 u28 28) u116 116),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3579,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z4808 u76 76),Z942,Z942⟩,⟨Z1831,Z5685,Z1831,Z1831⟩,⟨(R Z2582 u18 18),(R Z7043 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨(R u71 Z330 71),Z3782,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z4997,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7256 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4119 u63 63) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u90 Z1424 90),(R (R Z5158 u84 84) u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2242,Z6714,Z2242,Z2242⟩,⟨(R u121 Z2956 121),(R Z7593 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4598 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1706,(R Z5445 u107 107),Z1706,Z1706⟩,⟨(R u126 Z2380 126),Z6865,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,(R Z7777 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,(R Z7830 u116 116),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R (R Z4670 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,Z5492,Z1750,Z1750⟩,⟨Z2431,Z6894,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u53 53),(R Z4857 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1897 u53 53),Z5715,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2656,Z7103,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),Z3859,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1228 96),(R Z5026 u107 107),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2055,(R (R Z5842 u63 63) u127 127),Z2055,Z2055⟩,⟨Z2832,(R Z7330 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z620,(R (R Z4249 u63 63) u127 127),Z620,Z620⟩,⟨(R u62 Z1520 62),Z5216,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2262,(R Z6759 u104 104),Z2262,Z2262⟩,⟨Z3071,(R Z7683 u116 116),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z806 u76 76),(R (R Z4732 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1770,(R (R Z5550 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2484,Z6924,Z2484,Z2484⟩⟩,⟨⟨Z290,Z3713,Z290,Z290⟩,⟨(R Z1101 u18 18),(R Z4883 u76 76),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1936,Z5740,Z1936,Z1936⟩,⟨Z2673,Z7173,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z431 65),(R Z3939 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5067 u84 84),Z1341,Z1341⟩,⟨Z2151,Z6029,Z2151,Z2151⟩,⟨Z2888,(R Z7413 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z650,(R (R Z4366 u63 63) u127 127),Z650,Z650⟩,⟨(R u96 Z1638 96),(R (R Z5267 u63 63) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2316,(R Z6813 u104 104),Z2316,Z2316⟩,⟨(R u62 Z3183 62),(R Z7728 u116 116),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3519,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z4762 u76 76) u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1819,(R (R Z5662 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u121 Z2535 121),(R Z6997 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3756,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u104 104),Z5768,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2692,Z7224,Z2692,Z2692⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1381,(R Z5141 u84 84),Z1381,Z1381⟩,⟨(R Z2185 u122 122),(R Z6443 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2938 57),(R Z7486 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z682,Z4528,Z682,Z682⟩,⟨(R u1 Z1666 1),Z5301,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2348,(R Z6845 u28 28),Z2348,Z2348⟩,⟨Z3317,(R (R Z7752 u28 28) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z156,Z3610,Z156,Z156⟩,⟨Z961,(R (R (R Z4825 u63 63) u76 76) u127 127),Z961,Z961⟩,⟨Z1836,Z5693,Z1836,Z1836⟩,⟨(R u82 Z2593 82),(R Z7051 u116 116),(R u82 Z2593 82),(R u82 Z2593 82)⟩⟩,⟨⟨Z334,Z3800,Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5003 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2787 62),(R Z7273 u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z547,(R Z4151 u84 84),Z547,Z547⟩,⟨Z1459,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1459,Z1459⟩,⟨Z2246,(R Z6729 u116 116),Z2246,Z2246⟩,⟨(R u121 Z2963 121),(R Z7603 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4610 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,Z5452,Z1724,Z1724⟩,⟨(R u126 Z2388 126),Z6870,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R Z7798 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R Z7838 u116 116),(R u1 Z18 1)⟩,⟨Z776,Z4688,Z776,Z776⟩,⟨Z1754,Z5506,Z1754,Z1754⟩,⟨(R Z2451 u127 127),Z6898,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3675,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),(R Z4862 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R Z5722 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2660 u116 116),(R Z7128 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3863,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5030,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2089 57),(R (R Z5851 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2850 u63 63),(R Z7354 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z628,Z4322,Z628,Z628⟩,⟨(R (R Z1577 u32 32) u63 63),Z5233,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2279,(R Z6769 u28 28),Z2279,Z2279⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7693 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z4741 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1790,(R (R Z5571 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2493,Z6938,Z2493,Z2493⟩⟩,⟨⟨Z294,Z3719,Z294,Z294⟩,⟨Z1106,(R (R (R Z4888 u63 63) u76 76) u127 127),Z1106,Z1106⟩,⟨Z1945,(R (R Z5746 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2677,Z7185,Z2677,Z2677⟩⟩,⟨⟨Z453,(R Z4006 u76 76),Z453,Z453⟩,⟨(R Z1364 u28 28),(R Z5097 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2160,Z6067,Z2160,Z2160⟩,⟨(R Z2899 u64 64),(R Z7444 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z654,Z4411,Z654,Z654⟩,⟨(R u96 Z1642 96),Z5274,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2325,(R Z6819 u28 28),Z2325,Z2325⟩,⟨(R u62 Z3193 62),(R Z7735 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3530,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z919,(R Z4772 u76 76),Z919,Z919⟩,⟨Z1823,Z5666,Z1823,Z1823⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7020 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3760,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z4935,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u104 104),(R (R Z5773 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2757 117),Z7244,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z512,(R Z4086 u107 107),Z512,Z512⟩,⟨Z1387,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1387,Z1387⟩,⟨Z2194,(R Z6611 u104 104),Z2194,Z2194⟩,⟨(R u57 Z2942 57),(R Z7578 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z689,(R Z4554 u107 107),Z689,Z689⟩,⟨(R u65 Z1692 65),Z5310,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2358 62),Z6852,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3326,(R (R Z7760 u28 28) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z164,Z3632,Z164,Z164⟩,⟨(R Z968 u84 84),(R Z4841 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1848,Z5699,Z1848,Z1848⟩,⟨Z2613,Z7059,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z3824,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1189,Z5007,Z1189,Z1189⟩,⟨(R u71 Z2022 71),(R Z5814 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7283 u104 104),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z553,(R Z4168 u84 84),Z553,Z553⟩,⟨Z1473,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1473,Z1473⟩,⟨Z2250,Z6737,Z2250,Z2250⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7624 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,Z5458,Z1732,Z1732⟩,⟨(R u126 Z2394 126),Z6878,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,(R Z7808 u104 104),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,Z7820,(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R (R Z4646 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,(R (R Z5472 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2408,Z6886,Z2408,Z2408⟩⟩,⟨⟨(R Z190 u84 84),Z3642,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z989,(R (R (R Z4848 u63 63) u76 76) u127 127),Z989,Z989⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5707 u63 63) u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2630,Z7073,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z343 7),Z3830,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1206 u32 32),Z5014,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2041,(R (R Z5822 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u126 Z2812 126),Z7294,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z564,(R Z4184 u84 84),Z564,Z564⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5184 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2255,Z6745,Z2255,Z2255⟩,⟨(R u57 Z3032 57),(R Z7648 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3441,(R (R Z7848 u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u96 Z787 96),(R (R Z4707 u63 63) u127 127),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1759,Z5535,Z1759,Z1759⟩,⟨Z2461,Z6904,Z2461,Z2461⟩⟩,⟨⟨Z269,Z3692,Z269,Z269⟩,⟨Z1070,(R (R Z4869 u76 76) u107 107),Z1070,Z1070⟩,⟨Z1919,Z5729,Z1919,Z1919⟩,⟨Z2665,(R Z7153 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z3876,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5041 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z5860,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2858,Z7367,Z2858,Z2858⟩⟩,⟨⟨Z637,Z4348,Z637,Z637⟩,⟨(R u96 Z1582 96),(R (R Z5257 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6786,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3120 u122 122),Z7712,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z4749 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,(R (R Z5586 u63 63) u127 127),Z1803,Z1803⟩,⟨(R Z2504 u104 104),(R Z6972 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u7 Z304 7),Z3729,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R (R (R Z4902 u63 63) u76 76) u127 127),Z1118,Z1118⟩,⟨Z1956,(R Z5755 u107 107),Z1956,Z1956⟩,⟨Z2682,Z7196,Z2682,Z2682⟩⟩,⟨⟨(R u90 Z472 90),(R Z4028 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1372,(R Z5128 u84 84),Z1372,Z1372⟩,⟨Z2167,Z6203,Z2167,Z2167⟩,⟨Z2913,(R Z7452 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z666,Z4486,Z666,Z666⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2336,Z6836,Z2336,Z2336⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7742 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3547,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,(R Z4781 u76 76),Z938,Z938⟩,⟨Z1828,(R Z5678 u107 107),Z1828,Z1828⟩,⟨Z2560,Z7038,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z327 71),Z3776,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z4973,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7253 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,⟨Z1392,(R Z5154 u84 84),Z1392,Z1392⟩,⟨Z2207,(R Z6679 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z7590 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4587 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5430 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2367 62),(R Z6861 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3339,(R (R Z7766 u28 28) u116 116),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,(R (R Z7825 u104 104) u116 116),(R u1 Z11 1)⟩,⟨(R u71 Z745 71),Z4662,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z5482,Z1744,Z1744⟩,⟨(R Z2426 u63 63),(R Z6891 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4853 u76 76),Z1023,Z1023⟩,⟨Z1893,Z5711,Z1893,Z1893⟩,⟨Z2651,(R Z7080 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),Z3840,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1217 96),Z5019,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2052,(R (R Z5837 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u126 Z2818 126),Z7299,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z599,Z4200,Z599,Z599⟩,⟨(R Z1499 u125 125),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2259,Z6753,Z2259,Z2259⟩,⟨(R u121 Z3048 121),(R Z7668 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3447,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z799,(R (R Z4728 u63 63) u127 127),Z799,Z799⟩,⟨Z1763,Z5546,Z1763,Z1763⟩,⟨(R Z2477 u64 64),Z6920,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z287,Z3708,Z287,Z287⟩,⟨(R Z1097 u18 18),(R (R Z4874 u76 76) u107 107),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z1929,Z5735,Z1929,Z1929⟩,⟨Z2670,(R (R Z7165 u104 104) u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5055 u63 63) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2131 u107 107),(R (R Z5867 u63 63) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2878,Z7392,Z2878,Z2878⟩⟩,⟨⟨Z646,Z4360,Z646,Z646⟩,⟨Z1591,Z5263,Z1591,Z1591⟩,⟨(R Z2294 u76 76),(R Z6791 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7723 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3512,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z897 82),(R (R Z4758 u76 76) u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1816 u107 107),Z5657,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2509 57),(R Z6993 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3737,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z4911 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1968,Z1968⟩,⟨Z2686,(R Z7200 u116 116),Z2686,Z2686⟩⟩,⟨⟨Z484,(R Z4042 u76 76),Z484,Z484⟩,⟨Z1376,(R Z5136 u84 84),Z1376,Z1376⟩,⟨Z2177,(R Z6409 u28 28),Z2177,Z2177⟩,⟨(R Z2928 u104 104),(R (R Z7481 u104 104) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z678,(R (R Z4511 u63 63) u127 127),Z678,Z678⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5296,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R Z2345 u125 125),(R Z6842 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3304 126),(R (R Z7749 u28 28) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3591,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R (R (R Z4812 u63 63) u76 76) u127 127),Z943,Z943⟩,⟨Z1833,(R (R Z5686 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2584 u18 18),(R Z7048 u104 104),(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨(R u71 Z331 71),Z3783,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5000,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z5796 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2772,Z7258,Z2772,Z2772⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4135 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 Z1427 96),(R (R Z5160 u84 84) u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2243,Z6718,Z2243,Z2243⟩,⟨(R u121 Z2957 121),(R Z7594 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z705,(R Z4600 u107 107),Z705,Z705⟩,⟨Z1712,Z5446,Z1712,Z1712⟩,⟨(R u126 Z2382 126),Z6866,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,(R Z7780 u116 116),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R Z7832 u116 116),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R (R Z4671 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R (R Z5493 u63 63) u127 127),Z1751,Z1751⟩,⟨(R (R Z2448 u107 107) u127 127),Z6895,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1899,(R (R Z5716 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2657,(R Z7105 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z386 u104 104),Z3860,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1231 u84 84),(R Z5027 u107 107),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2056,Z5844,Z2056,Z2056⟩,⟨(R (R Z2847 u53 53) u63 63),(R Z7333 u28 28),(R (R Z2847 u53 53) u63 63),(R (R Z2847 u53 53) u63 63)⟩⟩,⟨⟨Z621,(R (R Z4251 u63 63) u127 127),Z621,Z621⟩,⟨Z1553,Z5220,Z1553,Z1553⟩,⟨Z2264,Z6760,Z2264,Z2264⟩,⟨(R Z3092 u64 64),(R Z7688 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R (R Z4733 u76 76) u84 84),Z811,Z811⟩,⟨Z1773,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1773,Z1773⟩,⟨Z2486,Z6934,Z2486,Z2486⟩⟩,⟨⟨Z291,Z3715,Z291,Z291⟩,⟨(R Z1102 u18 18),(R Z4884 u76 76),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨Z2674,Z7175,Z2674,Z2674⟩⟩,⟨⟨Z436,Z3947,Z436,Z436⟩,⟨Z1358,(R Z5068 u84 84),Z1358,Z1358⟩,⟨Z2154,Z6031,Z2154,Z2154⟩,⟨Z2890,(R Z7418 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z651,(R (R Z4367 u63 63) u127 127),Z651,Z651⟩,⟨(R u96 Z1639 96),Z5270,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2318,Z6814,Z2318,Z2318⟩,⟨(R u62 Z3189 62),Z7729,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z4765 u76 76) u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1820,(R Z5663 u107 107),Z1820,Z1820⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3757,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z4926,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u104 104),Z5769,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2748 117),(R Z7225 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z499,Z4062,Z499,Z499⟩,⟨Z1384,(R Z5142 u84 84),Z1384,Z1384⟩,⟨(R Z2186 u122 122),Z6463,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2939 57),(R Z7488 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z683,Z4543,Z683,Z683⟩,⟨(R u1 Z1672 1),(R (R Z5302 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2351 62),(R (R Z6846 u28 28) u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3318,(R Z7753 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3611,Z161,Z161⟩,⟨(R Z964 u84 84),(R Z4838 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1837,Z5695,Z1837,Z1837⟩,⟨(R u82 Z2596 82),Z7055,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u7 Z335 7),Z3818,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z5004,Z1177,Z1177⟩,⟨(R u71 Z2018 71),(R Z5805 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2789 62),Z7275,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z548,(R (R Z4154 u84 84) u107 107),Z548,Z548⟩,⟨Z1461,(R Z5173 u84 84),Z1461,Z1461⟩,⟨Z2247,Z6731,Z2247,Z2247⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7613 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4614 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R (R Z5453 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2390 126),(R Z6874 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z7799,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R Z7843 u104 104),(R u65 Z19 65)⟩,⟨(R Z779 u32 32),(R (R Z4691 u63 63) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1755,(R (R Z5507 u63 63) u127 127),Z1755,Z1755⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6899 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨Z247,Z3677,Z247,Z247⟩,⟨Z1060,(R Z4863 u76 76),Z1060,Z1060⟩,⟨(R u117 Z1905 117),(R Z5723 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2661 u116 116),(R Z7133 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z395 1),Z3866,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5034,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2091 57),(R (R Z5852 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7356 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z629,Z4327,Z629,Z629⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5234 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2280,Z6772,Z2280,Z2280⟩,⟨Z3107,(R Z7694 u28 28),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3475,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z4742 u76 76) u107 107),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1791,(R (R Z5576 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2499,(R Z6944 u116 116),Z2499,Z2499⟩⟩,⟨⟨Z295,Z3722,Z295,Z295⟩,⟨(R u82 Z1108 82),(R Z4891 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1948,Z5750,Z1948,Z1948⟩,⟨Z2678,(R Z7186 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R Z461 u26 26),(R Z4012 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1365 u28 28),(R Z5100 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2161,Z6071,Z2161,Z2161⟩,⟨(R Z2900 u64 64),(R Z7446 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z655,Z4412,Z655,Z655⟩,⟨(R u96 Z1649 96),Z5275,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2326,Z6822,Z2326,Z2326⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7736 u28 28) u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z88,Z88⟩,⟨Z922,(R Z4773 u76 76),Z922,Z922⟩,⟨Z1824,Z5670,Z1824,Z1824⟩,⟨(R u121 Z2547 121),(R (R Z7029 u104 104) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3761,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z4936 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨(R u117 Z2758 117),Z7245,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z514,Z4090,Z514,Z514⟩,⟨Z1388,(R (R Z5148 u84 84) u107 107),Z1388,Z1388⟩,⟨Z2196,Z6615,Z2196,Z2196⟩,⟨(R u57 Z2943 57),Z7584,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z691,Z4570,Z691,Z691⟩,⟨(R u65 Z1694 65),(R (R Z5311 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2360 62),(R Z6854 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3328,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z165,Z3633,Z165,Z165⟩,⟨Z969,(R Z4842 u76 76),Z969,Z969⟩,⟨Z1853,Z5700,Z1853,Z1853⟩,⟨Z2619,Z7069,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z3825,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,Z5009,Z1195,Z1195⟩,⟨(R u71 Z2023 71),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7285 u104 104) u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z555,(R Z4172 u84 84),Z555,Z555⟩,⟨Z1484,(R Z5178 u84 84),Z1484,Z1484⟩,⟨Z2251,(R Z6738 u28 28),Z2251,Z2251⟩,⟨Z3018,(R (R Z7625 u104 104) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z722 7),Z4624,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z5462,Z1734,Z1734⟩,⟨Z2396,(R Z6879 u116 116),Z2396,Z2396⟩,⟨Z3380,(R (R Z7810 u104 104) u116 116),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R Z7821 u116 116),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R (R Z4647 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,(R Z5474 u107 107),Z1740,Z1740⟩,⟨(R Z2422 u63 63),Z6888,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3644,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z4849 u76 76),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5708 u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2632,(R Z7077 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z3831,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u32 32),Z5015,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2042,(R (R Z5827 u63 63) u127 127),Z2042,Z2042⟩,⟨(R u126 Z2813 126),Z7295,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5185 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2256,(R Z6746 u116 116),Z2256,Z2256⟩,⟨(R u57 Z3033 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3443,(R Z7849 u116 116),(R u65 Z25 65)⟩,⟨Z788,(R (R Z4708 u63 63) u127 127),Z788,Z788⟩,⟨Z1760,Z5539,Z1760,Z1760⟩,⟨Z2463,(R Z6907 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z270,Z3694,Z270,Z270⟩,⟨Z1076,(R (R Z4870 u76 76) u107 107),Z1076,Z1076⟩,⟨Z1924,(R (R Z5731 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2667,Z7154,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),Z3877,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5044,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R (R Z5861 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2863 117),(R Z7378 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z638,Z4350,Z638,Z638⟩,⟨(R u96 Z1584 96),Z5258,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6788 u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7713 u104 104),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),Z5653,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2505 u104 104),Z6976,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u7 Z305 7),Z3732,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u82 Z1121 82),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1957,(R Z5756 u107 107),Z1957,Z1957⟩,⟨Z2683,(R Z7197 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z473,(R Z4030 u76 76),Z473,Z473⟩,⟨Z1373,(R Z5132 u84 84),Z1373,Z1373⟩,⟨Z2171,(R Z6215 u104 104),Z2171,Z2171⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7469 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z667,Z4494,Z667,Z667⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R Z5291 u63 63) u127 127),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2339,(R Z6837 u116 116),Z2339,Z2339⟩,⟨(R u126 Z3301 126),(R (R Z7743 u28 28) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z4782 u76 76),Z940,Z940⟩,⟨Z1829,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1829,Z1829⟩,⟨Z2566,Z7040,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z328 71),Z3778,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z4977,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7254 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,⟨Z1393,(R Z5155 u84 84),Z1393,Z1393⟩,⟨Z2212,(R (R Z6683 u104 104) u116 116),Z2212,Z2212⟩,⟨(R u57 Z2948 57),(R Z7591 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4590 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1703 65),Z5443,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2368 62),Z6863,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3351,(R (R Z7768 u28 28) u116 116),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,Z7827,(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z4665,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R (R Z5487 u63 63) u127 127),Z1746,Z1746⟩,⟨(R Z2427 u63 63),Z6892,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z4854 u76 76),Z1044,Z1044⟩,⟨(R Z1894 u53 53),Z5712,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2652,Z7096,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1222 96),(R (R Z5020 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2053,Z5840,Z2053,Z2053⟩,⟨Z2825,(R Z7305 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z609,(R Z4218 u107 107),Z609,Z609⟩,⟨(R u62 Z1509 62),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2260,(R Z6754 u28 28),Z2260,Z2260⟩,⟨(R u121 Z3059 121),(R Z7671 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3449,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z800 96),(R (R Z4730 u63 63) u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1764,Z5548,Z1764,Z1764⟩,⟨(R Z2480 u64 64),(R Z6922 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z288,Z3710,Z288,Z288⟩,⟨(R Z1098 u18 18),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1931,Z5736,Z1931,Z1931⟩,⟨Z2671,Z7167,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z428 65),(R Z3895 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5056 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2136,(R (R Z5868 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2884,(R Z7393 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z647,Z4362,Z647,Z647⟩,⟨(R Z1605 u127 127),Z5265,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,⟨(R u62 Z3181 62),(R (R Z7725 u104 104) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3515,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1817 u107 107),Z5660,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2515 57),(R Z6995 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3750,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z4916 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z5761,Z1969,Z1969⟩,⟨Z2689,(R Z7217 u28 28),Z2689,Z2689⟩⟩,⟨⟨(R u90 Z485 90),(R Z4043 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1377,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1377,Z1377⟩,⟨Z2180,(R Z6411 u28 28),Z2180,Z2180⟩,⟨(R (R Z2929 u104 104) u116 116),Z7483,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z679,(R (R Z4512 u63 63) u127 127),Z679,Z679⟩,⟨Z1659,(R (R Z5297 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2346 u125 125),(R (R Z6843 u28 28) u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7750 u28 28),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3606,Z141,Z141⟩,⟨Z954,(R Z4819 u76 76),Z954,Z954⟩,⟨Z1834,Z5691,Z1834,Z1834⟩,⟨(R Z2585 u18 18),Z7049,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5001 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R Z5799 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2783 62),Z7262,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4136 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z5163 u84 84) u107 107),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2244,Z6720,Z2244,Z2244⟩,⟨(R u121 Z2961 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4602 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,Z5448,Z1720,Z1720⟩,⟨(R u126 Z2384 126),(R Z6867 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,Z7791,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R Z7834 u104 104),(R u1 Z16 1)⟩,⟨Z758,Z4676,Z758,Z758⟩,⟨Z1752,(R (R Z5498 u63 63) u127 127),Z1752,Z1752⟩,⟨(R Z2449 u107 107),(R Z6896 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3670,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z4859 u76 76) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),(R Z5718 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2658,Z7124,Z2658,Z2658⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R (R Z5846 u63 63) u127 127),Z2083,Z2083⟩,⟨(R Z2848 u53 53),(R Z7341 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z625,(R (R Z4252 u63 63) u127 127),Z625,Z625⟩,⟨Z1564,(R (R Z5221 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2267,Z6761,Z2267,Z2267⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7690 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4736 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R (R Z5565 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2487,(R Z6936 u28 28),Z2487,Z2487⟩⟩,⟨⟨Z292,Z3716,Z292,Z292⟩,⟨(R u82 Z1103 82),(R Z4886 u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1942,(R (R Z5742 u63 63) u127 127),Z1942,Z1942⟩,⟨Z2675,(R Z7178 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z440,(R Z3990 u76 76),Z440,Z440⟩,⟨(R Z1362 u28 28),(R Z5070 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2157,Z6035,Z2157,Z2157⟩,⟨Z2894,(R Z7421 u116 116),Z2894,Z2894⟩⟩,⟨⟨Z652,(R (R Z4368 u63 63) u127 127),Z652,Z652⟩,⟨(R u96 Z1640 96),Z5271,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2320,Z6815,Z2320,Z2320⟩,⟨(R u62 Z3191 62),(R Z7733 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3524,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z4766 u76 76) u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1821,Z5664,Z1821,Z1821⟩,⟨(R u121 Z2541 121),(R Z7000 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3758,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z4927,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u104 104),Z5771,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2749 117),(R Z7228 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z500,Z4068,Z500,Z500⟩,⟨Z1385,(R Z5143 u84 84),Z1385,Z1385⟩,⟨(R Z2187 u122 122),Z6603,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2940 57),(R Z7568 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z685,(R (R Z4551 u63 63) u127 127),Z685,Z685⟩,⟨(R u1 Z1674 1),Z5304,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2354 62),(R Z6847 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3319,(R (R Z7754 u28 28) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z162,Z3613,Z162,Z162⟩,⟨(R Z966 u84 84),(R Z4839 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1838,Z5696,Z1838,Z1838⟩,⟨(R u82 Z2605 82),Z7056,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u7 Z336 7),Z3820,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5005,Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2790 62),(R Z7276 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z550,(R (R Z4155 u84 84) u107 107),Z550,Z550⟩,⟨Z1471,(R Z5175 u84 84),Z1471,Z1471⟩,⟨Z2248,Z6733,Z2248,Z2248⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7616 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z5454,Z1729,Z1729⟩,⟨(R u126 Z2391 126),(R Z6875 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,Z7800,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,(R (R Z7844 u104 104) u116 116),(R u65 Z20 65)⟩,⟨Z780,Z4700,Z780,Z780⟩,⟨Z1756,(R (R Z5508 u63 63) u127 127),Z1756,Z1756⟩,⟨(R (R Z2453 u107 107) u127 127),Z6900,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z263,Z3689,Z263,Z263⟩,⟨(R u117 Z1062 117),(R Z4865 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2662 u116 116),(R Z7134 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),Z3868,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5035 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2095 57),Z5854,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2852 117),(R (R Z7357 u28 28) u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z631,Z4330,Z631,Z631⟩,⟨(R Z1579 u63 63),Z5252,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2282,Z6780,Z2282,Z2282⟩,⟨Z3116,(R (R Z7695 u28 28) u116 116),Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4744 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1792,Z5578,Z1792,Z1792⟩,⟨(R Z2501 u104 104),Z6960,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨Z296,Z3725,Z296,Z296⟩,⟨(R u82 Z1109 82),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1949,(R (R Z5751 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2679,Z7189,Z2679,Z2679⟩⟩,⟨⟨Z462,(R (R Z4014 u76 76) u107 107),Z462,Z462⟩,⟨(R Z1366 u28 28),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2162,Z6075,Z2162,Z2162⟩,⟨(R Z2902 u64 64),(R Z7449 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z657,(R (R Z4419 u63 63) u127 127),Z657,Z657⟩,⟨(R u96 Z1650 96),(R (R Z5276 u63 63) u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2330,(R Z6829 u28 28),Z2330,Z2330⟩,⟨(R u126 Z3201 126),(R Z7738 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3534,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R Z4774 u76 76),Z924,Z924⟩,⟨Z1825,(R (R Z5671 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u121 Z2548 121),Z7031,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3762,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z4960,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2761 117),(R Z7246 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z515,Z4100,Z515,Z515⟩,⟨Z1389,(R Z5150 u84 84),Z1389,Z1389⟩,⟨Z2198,Z6619,Z2198,Z2198⟩,⟨(R u57 Z2944 57),Z7585,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z693,Z4578,Z693,Z693⟩,⟨(R u65 Z1695 65),(R (R Z5312 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2362 62),Z6856,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3333,(R (R Z7762 u28 28) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z166,Z3635,Z166,Z166⟩,⟨Z976,(R Z4844 u76 76),Z976,Z976⟩,⟨Z1859,(R (R Z5701 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2620,Z7070,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z3827,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1201,Z5010,Z1201,Z1201⟩,⟨Z2035,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2035,Z2035⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7287,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z557,(R Z4177 u84 84),Z557,Z557⟩,⟨Z1485,(R Z5180 u84 84),Z1485,Z1485⟩,⟨Z2252,Z6741,Z2252,Z2252⟩,⟨(R u57 Z3020 57),Z7627,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4627,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R (R Z5463 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2401,(R Z6881 u116 116),Z2401,Z2401⟩,⟨Z3382,Z7812,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41823 ok41823)
