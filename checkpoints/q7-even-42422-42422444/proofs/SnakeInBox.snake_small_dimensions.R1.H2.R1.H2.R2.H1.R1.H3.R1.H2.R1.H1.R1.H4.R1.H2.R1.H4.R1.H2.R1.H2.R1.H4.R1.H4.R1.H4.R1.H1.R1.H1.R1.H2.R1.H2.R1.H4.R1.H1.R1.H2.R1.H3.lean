import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s29371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 126454307012636) (lf 1335331) (lf 1335331)) (node (lf 936859236700815496) (lf 8486529204579442917448) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720846534) (lf 882806692772347936) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 106507) (lf 9059893259) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 136351656640566) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 720658411603361814) (lf 14966972619) (lf 14966972619)) (lf 110620845065368920025317422)) (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (node (lf 12349374612) (lf 7084387488397454164012) (lf 12349374612) (lf 12349374612)) (node (lf 14967038151) (lf 8191237149027105013768) (lf 14967038151) (lf 14967038151)) (lf 16712130791)) (node (node (lf 1286173) (lf 1035951068658057312) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 8633977048683239768122) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 7305631310497920057364) (lf 15101321435) (lf 15101321435)) (lf 3277079))) (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 7527136358968959959068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 8486511192379956658252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605658701896) (lf 7674737344151785357360) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 95118293049477) (lf 123154362794008) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 131954281152576) (lf 7449468971) (lf 7449468971)) (node (lf 114912858317001) (lf 7231754255613330292744) (lf 114912858317001) (lf 114912858317001)) (lf 16040911055)) (node (node (lf 12013756563) (lf 963870384875814966) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 8633995055385167888428) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040009) (lf 7231790286609372577804) (lf 2040009) (lf 2040009)) (lf 1007725)) (node (node (lf 88521223348365) (lf 900805692213133336) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369576645) (lf 9150666026733141884986) (lf 15369576645) (lf 15369576645)) (node (lf 1585320401457250336) (lf 6493974572352735019030) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211553))) (node (node (node (lf 1409392645) (lf 3441003) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 8412634117704157593628) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082829) (lf 8634103164865969160278) (lf 114912724082829) (lf 114912724082829)) (lf 129207851638955)) (node (node (lf 81605370723245044590002182) (lf 918820095219302428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 128656551526476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8265082710607389065360) (lf 6493929528659879837704) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507124990128)) (node (node (lf 47832447000599) (lf 900825487650652224) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575901) (lf 8855491092258906521644) (lf 4362575901) (lf 4362575901)) (node (lf 999920078253867210) (lf 6051225687487578062860) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195139)) (node (node (lf 1319071) (lf 1116987273641295896) (lf 1319071) (lf 1319071)) (node (lf 98531217821735768159698950) (lf 9150548936441364922432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 7674638250666331865110) (lf 15369789603) (lf 15369789603)) (lf 3391789))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 102266124582956) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 9150639026026098540640) (lf 1695823) (lf 1695823)) (lf 7315497005)) (node (node (lf 1187857) (lf 13422911560) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 128657893703776) (lf 3959873587) (lf 3959873587)) (node (lf 1810643) (lf 6493992579054663139336) (lf 1810643) (lf 1810643)) (lf 2023635)) (node (node (lf 1269787) (lf 1026932874555457612) (lf 1269787) (lf 1269787)) (node (lf 175926223011872) (lf 8486466144289054965814) (lf 175926223011872) (lf 175926223011872)) (node (lf 1843421) (lf 7674737324360576057356) (lf 1843421) (lf 1843421)) (lf 3195149)) (node (node (lf 53330676293649) (lf 1117004865827602456) (lf 53330676293649) (lf 53330676293649)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062975421309026468) (lf 7305631313796454940698) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 7084324429206577840156) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 8634112164368642523208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 999900283084193824) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155211) (lf 85771235328024) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 119859250413626) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 101165808181280) (lf 16040845519) (lf 16040845519)) (lf 132507192090855)) (node (node (lf 14027202705) (lf 900814492534374444) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 7379562415175108132908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 8191246156226359771144) (lf 122609976631495) (lf 122609976631495)) (lf 2023639)) (node (node (lf 51129505521691) (lf 1117015861950873696) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235375299) (lf 8855401027962940342330) (lf 15235375299) (lf 15235375299)) (node (lf 15101321375) (lf 936849887495585812) (lf 15101321375) (lf 15101321375)) (lf 3490073))) (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 9150449837458353291292) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 8634103159368411021388) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 936857586492899398) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7527046280383705464964) (lf 128652189450264) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450159) (lf 119860189937736) (lf 1450159) (lf 1450159)) (node (lf 132505178595529) (lf 5534689829625983565832) (lf 132505178595529) (lf 132505178595529)) (lf 7584211025)) (node (node (lf 15944596496403) (lf 1035927978913873974) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064422427) (lf 8634040091381441675308) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961290) (lf 8191020978444014092300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 892989)) (node (node (lf 990879889489084556) (lf 13422362648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931077) (lf 8265042170506912530496) (lf 13758931077) (lf 13758931077)) (node (lf 15101321377) (lf 7453205264187376533526) (lf 15101321377) (lf 15101321377)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 9150548916650155622428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 9150621006130030886998) (lf 121510062301381) (lf 121510062301381)) (lf 1062978719843958954)) (node (node (lf 1433745) (lf 1008892087766876188) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 125358687682646) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609772716176) (lf 7674521149379438624776) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 958563)) (node (node (lf 118209782145171) (lf 1008916276754251848) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953510047) (lf 7379562420672666271798) (lf 12953510047) (lf 12953510047)) (node (lf 999919527894007962) (lf 7231817308207136849932) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 14966579355) (lf 1116994970222805016) (lf 14966579355) (lf 14966579355)) (node (lf 118211393151171) (lf 8486529200181396406336) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442819) (lf 936849887629803542) (lf 15772442819) (lf 15772442819)) (lf 3244337))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 8633913990596238000266) (lf 117659287601196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449747535) (lf 8855491123045232099428) (lf 7449747535) (lf 7449747535)) (lf 15906726061)) (node (node (lf 5435957261) (lf 14630871130) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 128658162139236) (lf 1466515) (lf 1466515)) (node (lf 14161584277) (lf 7305658325498614562824) (lf 14161584277) (lf 14161584277)) (lf 1728691)) (node (node (lf 85232590957989897410068490) (lf 1035945571099918422) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526433) (lf 9150611981338590085174) (lf 12953526433) (lf 12953526433)) (node (lf 1810589) (lf 7674521155976508391444) (lf 1810589) (lf 1810589)) (lf 3211535)) (node (node (lf 106113677910173) (lf 1117018059967332376) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436416069) (lf 8486466154184659615816) (lf 5436416069) (lf 5436416069)) (node (lf 7449927719) (lf 6494019610548032061466) (lf 7449927719) (lf 7449927719)) (lf 3473729)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 9150639012831959007304) (lf 120410416455883) (lf 120410416455883)) (node (lf 6913040457) (lf 7674737337554715590692) (lf 6913040457) (lf 6913040457))) (node (node (lf 1155085) (lf 100064886702104) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 136351925076026) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 5460866824533992112136) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058063)) (node (node (lf 1812111379) (lf 1008900883859898412) (lf 1812111379) (lf 1812111379)) (node (lf 12282388647) (lf 7896107278036934131756) (lf 12282388647) (lf 12282388647)) (node (lf 9076798001593970114710) (lf 5534689831825006821388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577650871)) (node (node (lf 85837127663781805736280084) (lf 1080989264223535204) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681079912863791333380) (lf 9150593969139103825978) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070927) (lf 7674737328758622568468) (lf 14967070927) (lf 14967070927)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 8265042150715703230492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 8855473095452583051340) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 8191291226307494019142) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 385041) (lf 10470121500) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 128656283091016) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 6493920521460625080328) (lf 132506252353741) (lf 132506252353741)) (lf 7584194609)) (node (node (lf 1220755) (lf 864793392365174842) (lf 1220755) (lf 1220755)) (node (lf 94905178115550791936065562) (lf 9150566939844758159404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 6272568601973985820684) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1933532)) (node (node (lf 2214846491) (lf 15435874328) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 6493992586751244533782) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 8412724189696705167388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 9150593986731289870426) (lf 130306155323533) (lf 130306155323533)) (lf 7315742821)) (node (node (lf 1695883) (lf 1116978478823964700) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 123159932829786) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794259) (lf 6125039683181291503624) (lf 1794259) (lf 1794259)) (lf 974931)) (node (node (lf 963870386419851398) (lf 1035937874518523976) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1532087) (lf 8043681236124437119030) (lf 1532087) (lf 1532087)) (node (lf 6241869853) (lf 7231844329804901122060) (lf 6241869853) (lf 6241869853)) (lf 3383707)) (node (node (lf 1318945) (lf 918844280247222296) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 9150666030031676768320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778560549) (lf 7674728322658879438870) (lf 6778560549) (lf 6778560549)) (lf 3424567))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 131952938975276) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 9150639029324633423974) (lf 6375989319) (lf 6375989319)) (lf 15906676941)) (node (node (lf 3288604689) (lf 15301959780) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 131956831289446) (lf 12550824083) (lf 12550824083)) (node (lf 14832672917) (lf 7305703361494888349704) (lf 14832672917) (lf 14832672917)) (lf 2023543)) (node (node (lf 120409073885339) (lf 1008926172627337306) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 8855301948771138011194) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 828747003763834900) (lf 53332690034719) (lf 53332690034719)) (lf 3326223)) (node (node (lf 123708011454621) (lf 94568469331996) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912455614661) (lf 8265123239698251857992) (lf 114912455614661) (lf 114912455614661)) (node (lf 65427854647335) (lf 7305793443383040573466) (lf 65427854647335) (lf 65427854647335)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 8264979100320919928860) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 8265123241897275113548) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121098341) (lf 909828291207708714) (lf 8121098341) (lf 8121098341))) (node (node (lf 81000834017446539126980612) (lf 112159514787864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 6051162634893771505672) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16040943847)) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 16577388695) (lf 8633977040986658373676) (lf 16577388695) (lf 16577388695)) (node (lf 15101255881) (lf 6124985642184786214924) (lf 15101255881) (lf 15101255881)) (lf 16712122552)) (node (node (lf 88521223397525) (lf 1117021359777448042) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311491) (lf 9150611983537613340730) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 6272586621870053474326) (lf 1843297) (lf 1843297)) (lf 3440925))) (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 8855337961075482624028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939107644646129676) (lf 9150666036628746534988) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130307900137643)) (node (node (lf 385031) (lf 837755301926486044) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 119860458373196) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 7674512142180183867400) (lf 123709085524113) (lf 123709085524113)) (lf 132507192107185)) (node (node (lf 1220741) (lf 1008908580441292858) (lf 1220741) (lf 1220741)) (node (lf 4362575931) (lf 8855464070661142249516) (lf 4362575931) (lf 4362575931)) (node (lf 122610245066955) (lf 7305586270103599759372) (lf 122610245066955) (lf 122610245066955)) (lf 1958111)) (node (node (lf 6375596059) (lf 864785690750451736) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 9150503900445091135552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 6494019608349008805910) (lf 7181492323) (lf 7181492323)) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 8855464061865049227292) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707800064226900869260) (lf 9150612001129799385178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194637)) (node (node (lf 1433759) (lf 12483387450) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 131956025983066) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 7305631303900850290696) (lf 14430134467) (lf 14430134467)) (lf 811091)) (node (node (lf 18143619768329) (lf 1117002666804314123) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499295) (lf 8633977046484216512566) (lf 1499295) (lf 1499295)) (node (lf 15101305051) (lf 882806691430170636) (lf 15101305051) (lf 15101305051)) (lf 3260681)) (node (node (lf 53328528777241) (lf 1026930672914726936) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489704943750) (lf 8412634141893413404744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497435301) (lf 7674755344256643710998) (lf 130307497435301) (lf 130307497435301)) (lf 3440955))) (node (node (node (lf 900799099506311300) (lf 3473789) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 123157516910646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 666609718919331852) (lf 14027448519) (lf 14027448519)) (lf 1957999)) (node (node (lf 10805715085) (lf 15704612970) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 136355548954736) (lf 12416491669) (lf 12416491669)) (node (lf 52232641372183) (lf 999900281473581064) (lf 52232641372183) (lf 52232641372183)) (lf 7986798679)) (node (node (lf 8043492070650799079562) (lf 1080983766665396314) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 8043681238323460374586) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 6272613642368306118676) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277077)) (node (node (lf 1008911880453079196) (lf 112160655638556) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512009) (lf 8412724213885960978504) (lf 13490512009) (lf 13490512009)) (node (lf 135805726941383) (lf 7305676353091263610912) (lf 135805726941383) (lf 135805726941383)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 131951865233436) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8634103157169387765832) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846502) (lf 891813892027105312) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 221195) (lf 1105931) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 105565599039546) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 720658412006014998) (lf 16040714443) (lf 16040714443)) (lf 13503521126143666798638)) (node (node (lf 14026940553) (lf 16644137080) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 7379535393577343860780) (lf 1499191) (lf 1499191)) (node (lf 14967038103) (lf 8781532959386884407304) (lf 14967038103) (lf 14967038103)) (lf 16712130775)) (node (node (lf 18143888236565) (lf 1035951068926492768) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 8855337977568157040698) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195679) (lf 8191075026037589147668) (lf 123710025195679) (lf 123710025195679)) (lf 3293463))) (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 1315106069256880132) (lf 8043645193033766928412) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478226456714) (lf 8855446073854818779212) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1621357445350457416) (lf 891820490707484740) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 112711552966797) (lf 125353386082328) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 7305541231908302716936) (lf 123709085573325) (lf 123709085573325)) (lf 16040911023)) (node (node (lf 14161240211) (lf 981884783653765174) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 8855355984270085161004) (lf 16711688377) (lf 16711688377)) (node (lf 136354475983048) (lf 7305577262904345001996) (lf 136354475983048) (lf 136354475983048)) (lf 1007709)) (node (node (lf 121506840682645) (lf 1053928081825431576) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490495621) (lf 7527172407557188288576) (lf 13490495621) (lf 13490495621)) (node (lf 1585320401323032608) (lf 828750302432985110) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244321))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 8855355975473992138780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 8855464093750886432854) (lf 130305886871749) (lf 130305886871749)) (lf 1071986469458690250)) (node (node (lf 1187979) (lf 963856091224653852) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 131955086458956) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855378520966094717072) (lf 828744803935240200) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1085498367919390896)) (node (node (lf 84022336846697872777953286) (lf 918844284475113544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009373) (lf 9150638997438796218412) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867162) (lf 6272586616372495335436) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227907)) (node (node (lf 14966595743) (lf 900819985864507416) (lf 14966595743) (lf 14966595743)) (node (lf 127007083520195) (lf 8265123235300205346880) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772475619) (lf 882806692101259286) (lf 15772475619) (lf 15772475619)) (lf 3457325))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 105564659515436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 9150666047623862812768) (lf 5436465227) (lf 5436465227)) (lf 16175177963)) (node (node (lf 1140957193) (lf 13691347020) (lf 1140957193) (lf 1140957193)) (node (lf 1499315) (lf 131956428636256) (lf 1499315) (lf 1499315)) (node (lf 1728709) (lf 7305649318299359805448) (lf 1728709) (lf 1728709)) (lf 2023603)) (node (node (lf 50031738724379) (lf 1053954472319729740) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187618913386528) (lf 8855401025763917086774) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305037) (lf 6493929535256949604372) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 87045020344130017658339344) (lf 1117010363385823256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5436416071) (lf 8043744296414825070664) (lf 5436416071) (lf 5436416071)) (node (lf 129757741613220) (lf 7453205266386399789082) (lf 129757741613220) (lf 129757741613220)) (lf 3375425)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 7379472334386467536924) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 8855473093253559795784) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 7305793446681575456800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 1105944) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 125356808634426) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 101166881873968) (lf 1712209) (lf 1712209)) (lf 16175194347)) (node (node (lf 7674638256168252833928) (lf 900814492802809900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 8855301941074556616748) (lf 12416639143) (lf 12416639143)) (node (lf 118211661586583) (lf 8781541966586139164680) (lf 118211661586583) (lf 118211661586583)) (lf 2023607)) (node (node (lf 15944730714125) (lf 1035953267681312868) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 8265123232001670463546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 7305793440084505690132) (lf 122610245099727) (lf 122610245099727)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 7527172387765978988572) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 8855464088253328293964) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 936859785516154954) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980976582794) (lf 131950455947288) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 123158724870216) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 5682263782215928414216) (lf 132506252353743) (lf 132506252353743)) (lf 7584210993)) (node (node (lf 10182728842672787832836) (lf 1053942377691824182) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 8855401020266358947884) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 8781316788803793485836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 761917)) (node (node (lf 990878240020267148) (lf 13690830872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 8412616123096857378880) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305041) (lf 8191075027137100775446) (lf 15101305041) (lf 15101305041)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 8265123215508996046876) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 8855491115348650704982) (lf 130306155323589) (lf 130306155323589)) (lf 1071985919098699946)) (node (node (lf 1695889) (lf 1026906486276390940) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 126458199326806) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 8191029983444245594120) (lf 1728595) (lf 1728595)) (lf 958547)) (node (node (lf 819742003734659206) (lf 1008916277022687304) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581239) (lf 9150449851752004452406) (lf 1581239) (lf 1581239)) (node (lf 1810525) (lf 7305604284502109274124) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 1302679) (lf 900825483422728216) (lf 1302679) (lf 1302679)) (node (lf 127007486173379) (lf 9150611986836148224064) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772442787) (lf 999900282413105174) (lf 15772442787) (lf 15772442787)) (lf 3309873))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 8633913991695749628042) (lf 123156845821996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 9150639028225121796196) (lf 5302214727) (lf 5302214727)) (lf 16175177957)) (node (node (lf 2214731785) (lf 15033491552) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 131956697071716) (lf 12282388643) (lf 12282388643)) (node (lf 1810629) (lf 6494019600652427411464) (lf 1810629) (lf 1810629)) (lf 135255098540210)) (node (node (lf 120407194837147) (lf 1080981567373705302) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953460897) (lf 9150620988537844842550) (lf 12953460897) (lf 12953460897)) (node (lf 14832738461) (lf 8191029990041315360788) (lf 14832738461) (lf 14832738461)) (lf 3244303)) (node (node (lf 123705863954589) (lf 1117019159478976536) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 8634040106774604464200) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 828755800259641370) (lf 6912794663) (lf 6912794663)) (lf 3506497)))) (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 7084387479601361141788) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 9150666034429723279432) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121098343) (lf 936849888703545382) (lf 8121098343) (lf 8121098343))) (node (node (lf 42334217805837) (lf 102263909990424) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 109964048269376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 5534653800828964536328) (lf 62127843418185) (lf 62127843418185)) (lf 132507192058031)) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 1812127763) (lf 1812127763)) (node (lf 12282388631) (lf 8043681230626878980140) (lf 12282388631) (lf 12282388631)) (node (lf 1843415) (lf 5682263784414951669772) (lf 1843415) (lf 1843415)) (lf 2039929)) (node (node (lf 85837127663781805736280076) (lf 1080990363735162982) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490495683) (lf 8486529196882861523002) (lf 13490495683) (lf 13490495683)) (node (lf 14967070879) (lf 8191246162823429537812) (lf 14967070879) (lf 14967070879)) (lf 3326235))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8412616103305648078876) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 9150621000632472748108) (lf 59928820162573) (lf 59928820162573)) (lf 109412288167125515646877738)) (node (node (lf 647185) (lf 774704907143184412) (lf 647185) (lf 647185)) (node (lf 1433767) (lf 131954818023496) (lf 1433767) (lf 1433767)) (node (lf 123709085556881) (lf 828743704423596040) (lf 123709085556881) (lf 123709085556881)) (lf 7583965233)) (node (node (lf 10537312389) (lf 900822189384204346) (lf 10537312389) (lf 10537312389)) (node (lf 12550824107) (lf 9150593961442522431532) (lf 12550824107) (lf 12550824107)) (node (lf 122610379350219) (lf 6493929530858903093260) (lf 122610379350219) (lf 122610379350219)) (lf 16577847519)) (node (node (lf 2214846487) (lf 15704342552) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 9150485886046581620800) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859683) (lf 7305649325995941199894) (lf 1859683) (lf 1859683)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8855446047466539712540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 8486529214475047567450) (lf 130305886822541) (lf 130305886822541)) (lf 7315742797)) (node (node (lf 1302663) (lf 11543863340) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 125358956118106) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 6493974564656153624584) (lf 1728707) (lf 1728707)) (lf 974899)) (node (node (lf 7896026205551422750854) (lf 1053952273296474184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1532079) (lf 8265042165009354391606) (lf 1532079) (lf 1532079)) (node (lf 6510321741) (lf 7305631306099873546252) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 35736342749209) (lf 963880277192015896) (lf 35736342749209) (lf 35736342749209)) (node (lf 8486430125394151096454) (lf 7896125307828606435400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 7674737329858134196246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522871))) (node (node (node (lf 9740205138888510980100) (lf 3391869) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 136350985551916) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 9150666050922397696102) (lf 7449731143) (lf 7449731143)) (lf 15906676909)) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (node (lf 12416606373) (lf 136354877866086) (lf 12416606373) (lf 12416606373)) (node (lf 120960373522580) (lf 882806691161735176) (lf 120960373522580) (lf 120960373522580)) (lf 8121147495)) (node (node (lf 120409073901723) (lf 1026940571136852058) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 9150449853951027707962) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 7231817312605183361044) (lf 53332690001951) (lf 53332690001951)) (lf 3178773)) (node (node (lf 123708011454609) (lf 102265050841116) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512069) (lf 8412697192288196706376) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526599) (lf 7674737332057157451802) (lf 131407143526599) (lf 131407143526599)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8855274910680699322396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 8486484170782192386124) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584129097) (lf 936849888971980842) (lf 7584129097) (lf 7584129097))) (node (node (lf 95118293082253) (lf 117656804573208) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 6272523563778688778248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 131407411994831)) (node (node (lf 10403111059) (lf 864791193073483830) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 8855337969871575646252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950551) (lf 6272559594774731063308) (lf 16711950551) (lf 16711950551)) (lf 1007723)) (node (node (lf 88521223397517) (lf 10469212184) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369543875) (lf 8634112156672061128762) (lf 15369543875) (lf 15369543875)) (node (lf 53332689952801) (lf 828747003898052630) (lf 53332689952801) (lf 53332689952801)) (lf 3473693))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 9150485866255372320796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 8855419057754612645974) (lf 114912724082885) (lf 114912724082885)) (lf 131407411962059)) (node (node (lf 385055) (lf 864776899690758172) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 123158993305676) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 8191020976244990836744) (lf 132505178546321) (lf 132505178546321)) (lf 132507191877809)) (node (node (lf 1237015) (lf 1026922978950807610) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 9150611975841031946284) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 7453160222693544607756) (lf 122610245066907) (lf 122610245066907)) (lf 16510730462)) (node (node (lf 6375596055) (lf 900814488306286616) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 8412679173491640680512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 7305676347593705472022) (lf 15504023779) (lf 15504023779)) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 9150611967044938924060) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 8634112174264247173210) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194605)) (node (node (lf 1695903) (lf 12886007872) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 136354072559706) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 7674566185375712411656) (lf 14430134419) (lf 14430134419)) (lf 679987)) (node (node (lf 18143619751945) (lf 1117002668079775816) (lf 18143619751945) (lf 18143619751945)) (node (lf 864793395251757214) (lf 8855337975369133785142) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1810651) (lf 909828289194442764) (lf 1810651) (lf 1810651)) (lf 3293449)) (node (node (lf 53330676293661) (lf 1053952271081603096) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 8486421118188385828936) (lf 1646665) (lf 1646665)) (node (lf 129757741859012) (lf 6272613645666841002010) (lf 129757741859012) (lf 129757741859012)) (lf 3473723))) (node (node (node (lf 900799099506311300) (lf 3506557) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238057828838834188) (lf 125356540198966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966989007) (lf 675616917771436044) (lf 14966989007) (lf 14966989007)) (lf 62129856929895)) (node (node (lf 11879456909) (lf 16107044871) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 7379517379178834346028) (lf 12349489316) (lf 12349489316)) (node (lf 12618104422856248672278) (lf 7305793433487435923464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7986798647)) (node (node (lf 8043618172539944263818) (lf 1117012563684425818) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 8265042167208377647162) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393488019486) (lf 6493974571253223391252) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162391)) (node (node (lf 8265006124671624773776) (lf 119857237147676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14027399365) (lf 8634085142770878251080) (lf 14027399365) (lf 14027399365)) (node (lf 135805726941351) (lf 7453250305681208459296) (lf 135805726941351) (lf 135805726941351)) (lf 3293511))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 136349911810076) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 8855464086054305038408) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071983720075411622) (lf 909828290536620064) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 352267) (lf 123154362793995) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 109963645616186) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 792721503199559712) (lf 14966972615) (lf 14966972615)) (lf 13503521126143398363182)) (node (node (lf 11879587985) (lf 819749699509993516) (lf 11879587985) (lf 11879587985)) (node (lf 1396180759362289702) (lf 8855274919476792344620) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16577650887) (lf 7453376393276635529224) (lf 16577650887) (lf 16577650887)) (lf 16712130743)) (node (node (lf 18143888236557) (lf 1053965467436007520) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 9150485882748046737466) (lf 15235342531) (lf 15235342531)) (node (lf 15101321431) (lf 7674611227969055965204) (lf 15101321431) (lf 15101321431)) (lf 3326231))) (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 8633941003393546321948) (lf 11611185315) (lf 11611185315)) (node (lf 8634058123378647646346) (lf 9150593979034708475980) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1621361844068073544) (lf 909834889216999492) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 6346382602072256233604) (lf 125353654517784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 112163608428616) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 7453115184498247565320) (lf 132505178595533) (lf 132505178595533)) (lf 8855513644349823500462)) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 9150503889449974857772) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (lf 1007677)) (node (node (lf 720662262378037388) (lf 1116978477548142616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571875973) (lf 7896107289032050409536) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025212113) (lf 7231844335302459260950) (lf 123710025212113) (lf 123710025212113)) (lf 3277089))) (node (node (node (lf 4630683653) (lf 3506539) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 9150503880653881835548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 9150611998930776129622) (lf 112713566560397) (lf 112713566560397)) (lf 1071986469458690218)) (node (node (lf 1187975) (lf 981870490002604060) (lf 1187975) (lf 1187975)) (node (lf 11216124835161333678096) (lf 136353133035596) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906966672) (lf 7231799291609604079624) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507124760752)) (node (node (lf 84023517438318590189256710) (lf 963880280480464968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953542839) (lf 9150666019036560490540) (lf 12953542839) (lf 12953542839)) (node (lf 999920078253801626) (lf 6493947545257412608012) (lf 999920078253801626) (lf 999920078253801626)) (lf 3252619)) (node (node (lf 10671579287) (lf 1116992771199516696) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 9150566950839874437184) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007363) (lf 891813891356016662) (lf 15504007363) (lf 15504007363)) (lf 3178801))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 109962706092076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 8855473108646722584676) (lf 5436465223) (lf 5436465223)) (lf 15906726117)) (node (node (lf 2214731789) (lf 14362402902) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 136354475212896) (lf 1532083) (lf 1532083)) (node (lf 1728661) (lf 828753600028393480) (lf 1728661) (lf 1728661)) (lf 1859795)) (node (node (lf 85231410240267290920763402) (lf 1117004867103031372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 9150548930943806783542) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101304989) (lf 828744804740546580) (lf 15101304989) (lf 15101304989)) (lf 3260685)) (node (node (lf 87046200935750735069642768) (lf 1117012562409111576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453641) (lf 8265105225299742343240) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 6272631660065350516762) (lf 1892455) (lf 1892455)) (lf 3408193)))) (node (node (node (node (lf 548875) (lf 3293521) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 9150359765465805717532) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 9150620998433449492552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584145509) (lf 7674728328156437577760) (lf 7584145509) (lf 7584145509))) (node (node (lf 1400971) (lf 1138712) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 126456320278586) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 114361558278224) (lf 53331750412361) (lf 53331750412361)) (lf 132507192090799)) (node (node (lf 1204243) (lf 963864887586111532) (lf 1204243) (lf 1204243)) (node (lf 12416639127) (lf 9150449846254446313516) (lf 12416639127) (lf 12416639127)) (node (lf 135804653068487) (lf 7674755336560062316552) (lf 135804653068487) (lf 135804653068487)) (lf 16577781975)) (node (node (lf 51129237069845) (lf 1035953267949748324) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613893) (lf 8634058113476532584506) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 7453367392674450538516) (lf 14967070935) (lf 14967070935)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 7896107269240841109532) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921869) (lf 9150611993433217990732) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 7674737355146901635140) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7527046286980775231620) (lf 136348502523928) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 125357748158536) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579145) (lf 5903624711100845686792) (lf 132505178579145) (lf 132505178579145)) (lf 62129856716849)) (node (node (lf 10537312403) (lf 1080963973643681803) (lf 10537312403) (lf 10537312403)) (node (lf 11585104750433446281258) (lf 9150548925446248644652) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 104576584825608357357895706) (lf 5903633720499123699724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14020074998952721350716)) (node (node (lf 990879889489035404) (lf 15033171992) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543813) (lf 8486403099391829803072) (lf 15369543813) (lf 15369543813)) (node (lf 15101304993) (lf 8781370837496880168982) (lf 15101304993) (lf 15101304993)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 58826892337187) (lf 8412697168098940895260) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724033677) (lf 9150666042126304673878) (lf 114912724033677) (lf 114912724033677)) (lf 1941613)) (node (node (lf 1302667) (lf 1053928084040663068) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 131955757547606) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 5903651732698609958920) (lf 6107619411) (lf 6107619411)) (lf 1007735)) (node (node (lf 963857191810515078) (lf 1026930675263766600) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581231) (lf 7527172402059630149686) (lf 1581231) (lf 1581231)) (node (lf 6510321755) (lf 6272613637970259607564) (lf 6510321755) (lf 6510321755)) (lf 3514795)) (node (node (lf 14966579351) (lf 1053947873035026456) (lf 14966579351) (lf 14966579351)) (node (lf 127008023044291) (lf 9150620994035402981440) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 7305793441184017317910) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359031))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9150666049822886068324) (lf 6375989323) (lf 6375989323)) (lf 16175177933)) (node (node (lf 3288473609) (lf 15033524320) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 136354743648356) (lf 12282388627) (lf 12282388627)) (node (lf 1810581) (lf 7305676339897124077576) (lf 1810581) (lf 1810581)) (lf 991349)) (node (node (lf 102814874558611) (lf 1080981567642140758) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288670369) (lf 9150666024534118629430) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826911) (lf 5903651739295679725588) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 106113677893777) (lf 1117021358502264856) (lf 106113677893777) (lf 106113677893777)) (node (lf 4899512329) (lf 8855401035659521736776) (lf 4899512329) (lf 4899512329)) (node (lf 56631493189671) (lf 7453277323980437848090) (lf 56631493189671) (lf 56631493189671)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 7379535384781250838556) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 8855401037858544992332) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584145481) (lf 7674737338654227218470) (lf 7584145481) (lf 7584145481))) (node (node (lf 80999653353768227677749252) (lf 109960223064088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 112163071557696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 5682227753418909384712) (lf 62128917192781) (lf 62128917192781)) (lf 16175194319)) (node (node (lf 10134659219) (lf 1053936880133685292) (lf 10134659219) (lf 10134659219)) (node (lf 12282290327) (lf 8412616112101741101100) (lf 12282290327) (lf 12282290327)) (node (lf 1761481) (lf 5903624713299868942348) (lf 1761481) (lf 1761481)) (lf 206716307161204)) (node (node (lf 85837127663780156267462668) (lf 1117019160485757030) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907571876035) (lf 8634103149472806371386) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967038159) (lf 7674755343157132083220) (lf 14967038159) (lf 14967038159)) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 8486403079600620503068) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 8855491109851092566092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 131407546245323)) (node (node (lf 253963) (lf 819740903148535836) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 7231790284410349322248) (lf 132505178579089) (lf 132505178579089)) (lf 13577312605488510795824)) (node (node (lf 10537312389) (lf 918836587893719098) (lf 10537312389) (lf 10537312389)) (node (lf 12550758555) (lf 8486529189186280128556) (lf 12550758555) (lf 12550758555)) (node (lf 122610379350171) (lf 828744804203675660) (lf 122610379350171) (lf 122610379350171)) (lf 2023663)) (node (node (lf 6375612447) (lf 16107044888) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 8043699256020504772672) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913040483) (lf 7305658333195195957270) (lf 6913040483) (lf 6913040483)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 9150593952646429409308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 8634103167064992415834) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315742765)) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 126458467762266) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 828750301493461000) (lf 1728659) (lf 1728659)) (lf 1007715)) (node (node (lf 18143619768341) (lf 1117002666804314119) (lf 18143619768341) (lf 18143619768341)) (node (lf 1532063) (lf 8412616117599299239990) (lf 1532063) (lf 1532063)) (node (lf 6510321693) (lf 7453205258689818394636) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 53330676293663) (lf 981894675969933336) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486466154191170060422) (lf 8043699260418551283784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497681061) (lf 8191246163922941165590) (lf 130307497681061) (lf 130307497681061)) (lf 3359035))) (node (node (node (lf 9740205143287027277830) (lf 3416479) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926403964941) (lf 105565330604086) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 9150666053121420951658) (lf 7449862223) (lf 7449862223)) (lf 15906480301)) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 12416606357) (lf 131957099724906) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 891813890416492552) (lf 1761367) (lf 1761367)) (lf 8121147479)) (node (node (lf 120409073868947) (lf 1035947770391609434) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 7527172404258653405242) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938767) (lf 7305604288900155785236) (lf 52232909938767) (lf 52232909938767)) (lf 3195157)) (node (node (lf 864779649745649808) (lf 105563585773596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14027399367) (lf 8634058121173113978952) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526567) (lf 7674584212968361459744) (lf 131407143526567) (lf 131407143526567)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 9150422815860589019164) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 9150566957436944203852) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121000009) (lf 7674737340853250474026) (lf 8121000009) (lf 8121000009))) (node (node (lf 112710479126669) (lf 119855827861528) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 6493884492663606050824) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16040943823)) (node (node (lf 12013723795) (lf 900819990092513334) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 9150485875051465343020) (lf 12953526455) (lf 12953526455)) (node (lf 1843401) (lf 6493920523659648335884) (lf 1843401) (lf 1843401)) (lf 1007707)) (node (node (lf 121506840682651) (lf 774704900767711256) (lf 121506840682651) (lf 121506840682651)) (node (lf 13758963909) (lf 8855491099955487916090) (lf 13758963909) (lf 13758963909)) (node (lf 1585320401457348688) (lf 7305604289999667413014) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8043699236229295472668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 9150593984532266614870) (lf 121510062301387) (lf 121510062301387)) (lf 131407411962027)) (node (node (lf 647199) (lf 900805696441352220) (lf 647199) (lf 647199)) (node (lf 62125695672337) (lf 125358016593996) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 5903633718300100444168) (lf 132506252353681) (lf 132506252353681)) (lf 132507057660081)) (node (node (lf 30238650343447) (lf 1053944576715079738) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 8634112148975479734316) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 7674521151578461880332) (lf 122610245001371) (lf 122610245001371)) (lf 3162371)) (node (node (lf 10805829787) (lf 981879282806915096) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821732469624815622) (lf 8634040102376557953088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772459235) (lf 7674611229068567592982) (lf 15772459235) (lf 15772459235)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 9150666010240467468316) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 8855491117547673960538) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315693645)) (node (node (lf 1695919) (lf 12886040640) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880016) (lf 125359358771296) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698569923) (lf 8191075019440519381000) (lf 14698569923) (lf 14698569923)) (lf 111830139851395718072385586)) (node (node (lf 1261025489527685140) (lf 981896878281670732) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1581121) (lf 9150485880549023481910) (lf 1581121) (lf 1581121)) (node (lf 14832853197) (lf 936849886958714892) (lf 14832853197) (lf 14832853197)) (lf 3326217)) (node (node (lf 35736342700049) (lf 1080973869248479256) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120453701) (lf 8633995070778330677320) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757741858980) (lf 828750302701420570) (lf 129757741858980) (lf 129757741858980)) (lf 3506491))) (node (node (node (lf 109960357789828) (lf 3539325) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292645) (lf 126456051843126) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 720652914045222924) (lf 16040730831) (lf 16040730831)) (lf 61030076833871)) (node (node (lf 14026940557) (lf 16107233392) (lf 14026940557) (lf 14026940557)) (node (lf 12349489300) (lf 8855256905078282829868) (lf 12349489300) (lf 12349489300)) (node (lf 14430134471) (lf 7453367386077380771848) (lf 14430134471) (lf 14430134471)) (lf 7986667575)) (node (node (lf 8043618171440365453450) (lf 1026943869403299936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 8412616119798322495546) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 828750302298767380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211543)) (node (node (lf 1008911880453079184) (lf 123155772080156) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495625) (lf 8855446071655795523656) (lf 13490495625) (lf 13490495625)) (node (lf 131407143297191) (lf 7674611234566125731872) (lf 131407143297191) (lf 131407143297191)) (lf 3342663))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 6862963500321660567580) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 9150611991234194735176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 936849888300892192) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 614411) (lf 85770966892568) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 117660227125306) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 101165808132128) (lf 16040714439) (lf 16040714439)) (lf 13503516619794991923246)) (node (node (lf 14027071633) (lf 837764098019508268) (lf 14027071633) (lf 14027071633)) (node (lf 1396180759362289686) (lf 9150422824656682041388) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14430036119) (lf 7674737322161552801800) (lf 14430036119) (lf 14430036119)) (lf 2023655)) (node (node (lf 33537319477275) (lf 1080987064931844192) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161633475) (lf 9150503897146556252218) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 7674638249566820237332) (lf 15101321423) (lf 15101321423)) (lf 3424537))) (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 8855301932278463594524) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 8486529206778466173004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 936856486981271620) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 126452897726488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 117661166649416) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 7674476113383164837896) (lf 123709085573321) (lf 123709085573321)) (lf 1974385)) (node (node (lf 1220629) (lf 1008906381418037302) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 8412679162496524402732) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 7674512144379207122956) (lf 52232909840411) (lf 52232909840411)) (lf 893021)) (node (node (lf 990879889489084564) (lf 12885426200) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369609413) (lf 8043681241621995257920) (lf 15369609413) (lf 15369609413)) (node (lf 15101321425) (lf 7305631311597431685142) (lf 15101321425) (lf 15101321425)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3539307) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 8855401011470265925660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 8855473100950141190230) (lf 130305886871693) (lf 130305886871693)) (lf 1071986469458493610)) (node (node (lf 1302673) (lf 1008892087498440732) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333661712) (lf 123159664394326) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8855446076609906933904) (lf 7305586267904576503816) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132506990543024)) (node (node (lf 84023517546408279781031942) (lf 981894679258415176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581243) (lf 7379535399074901999670) (lf 1581243) (lf 1581243)) (node (lf 990912328639266970) (lf 828747003226963980) (lf 990912328639266970) (lf 990912328639266970)) (lf 3318163)) (node (node (lf 1302683) (lf 900822184887795736) (lf 1302683) (lf 1302683)) (node (lf 127008023060679) (lf 9150593972437638709312) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007331) (lf 909828289865531414) (lf 15504007331) (lf 15504007331)) (lf 3211569))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 8633913991695816810634) (lf 112161729380396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6376005711) (lf 9150621013826612281444) (lf 6376005711) (lf 6376005711)) (lf 15906726093)) (node (node (lf 3288473613) (lf 14630838362) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 126459138850916) (lf 1466531) (lf 1466531)) (node (lf 14832787605) (lf 7231871349203642138632) (lf 14832787605) (lf 14832787605)) (lf 1859763)) (node (node (lf 85232590831888008332066826) (lf 981902375839809622) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526449) (lf 9150566945342316298294) (lf 12953526449) (lf 12953526449)) (node (lf 1810637) (lf 7305586274501646270484) (lf 1810637) (lf 1810637)) (lf 3162383)) (node (node (lf 87046201075363972919787536) (lf 1117015860944044056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4899528713) (lf 8412679177889687191624) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 6493992588950267789338) (lf 7449927751) (lf 7449927751)) (lf 3440961)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 7379517370382741323804) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 8855491107652069310536) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121016421) (lf 7674737335355692335136) (lf 8121016421) (lf 8121016421))) (node (node (lf 1663115) (lf 94567328481304) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 131953878499386) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434569) (lf 114361558327376) (lf 62127843434569) (lf 62127843434569)) (lf 16175194343)) (node (node (lf 1543675923) (lf 981879286095626284) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 7527172396562072010796) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 8191291192222633558024) (lf 122609976533143) (lf 122609976533143)) (lf 16577781943)) (node (node (lf 18143888187405) (lf 1053967666459263076) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 9150566947541339553850) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099679) (lf 7674728321559367811092) (lf 122610245099679) (lf 122610245099679)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 8043681221830785957916) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 8634112166567665778764) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609002) (lf 8191246189211708604484) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 253969) (lf 10470088732) (lf 253969) (lf 253969)) (node (lf 1433771) (lf 126457259802696) (lf 1433771) (lf 1433771)) (node (lf 114912724066449) (lf 6124985639985762959368) (lf 114912724066449) (lf 114912724066449)) (lf 7584194641)) (node (node (lf 10537312403) (lf 1116992772206690358) (lf 10537312403) (lf 10537312403)) (node (lf 11585104750433446281242) (lf 8412697176895033917484) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 104576584816600607743361050) (lf 6051207673089068548108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1941725)) (node (node (lf 1302559) (lf 15301640216) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 8633977051981774651456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101206689) (lf 6272631657866327261206) (lf 15101206689) (lf 15101206689)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 9150566931048665137180) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301325) (lf 8486511200076538052698) (lf 121510062301325) (lf 121510062301325)) (lf 7584194667)) (node (node (lf 1433739) (lf 1080949681804935196) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 136353804124246) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761491) (lf 7305604282303086018568) (lf 1761491) (lf 1761491)) (lf 974947)) (node (node (lf 963870385950048390) (lf 1026930675532202056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581215) (lf 7896107283534492270646) (lf 1581215) (lf 1581215)) (node (lf 6241869901) (lf 828750301761896460) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 1826975) (lf 1116998268757737496) (lf 1826975) (lf 1826975)) (node (lf 127008023109831) (lf 9150639008433912496192) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 7453367393773962166294) (lf 1876069) (lf 1876069)) (lf 3408183))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 126455380754476) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 8855491124144743727206) (lf 7449731147) (lf 7449731147)) (lf 16175177901)) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 128658296356966) (lf 12550824099) (lf 12550824099)) (node (lf 1613973) (lf 7231916385199915925512) (lf 1613973) (lf 1613973)) (lf 958565)) (node (node (lf 120407060603027) (lf 1117010364392734806) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115221553312) (lf 7379562422871689527354) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690034775) (lf 6272586620770541846548) (lf 53332690034775) (lf 53332690034775)) (lf 3293455)) (node (node (lf 123705863938193) (lf 1117024657037197336) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416009) (lf 9150548940839411433544) (lf 5436416009) (lf 5436416009)) (node (lf 61029808136231) (lf 936849887898239002) (lf 61029808136231) (lf 61029808136231)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 8043618171436002656284) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 9150548943038434689100) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121016393) (lf 7305703380186586021930) (lf 8121016393) (lf 8121016393))) (node (node (lf 81000833945388945089052676) (lf 112159246352408) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 5903588682303826657288) (lf 62128917192777) (lf 62128917192777)) (lf 16175194287)) (node (node (lf 10403094675) (lf 1080958477897957420) (lf 10403094675) (lf 10403094675)) (node (lf 16577388711) (lf 8486403088396713525292) (lf 16577388711) (lf 16577388711)) (node (lf 2040023) (lf 6051198665889813790732) (lf 2040023) (lf 2040023)) (lf 16712130745)) (node (node (lf 85837127663781805736230924) (lf 1080992562758418538) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758931139) (lf 8855464078357723643962) (lf 13758931139) (lf 13758931139)) (node (lf 8265145767599913156766) (lf 5903651740395191353366) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391773))) (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 8633977032190565351452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114947084) (lf 9150639015030982262860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 131407546245291)) (node (node (lf 385035) (lf 819740903416971292) (lf 385035) (lf 385035)) (node (lf 1958063) (lf 117661435084876) (lf 1958063) (lf 1958063)) (node (lf 132506252353737) (lf 7305577260705321746440) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107217)) (node (node (lf 1286293) (lf 981886982677020730) (lf 1286293) (lf 1286293)) (node (lf 102816283967642) (lf 8634103141776224976940) (lf 102816283967642) (lf 102816283967642)) (node (lf 121510733373595) (lf 7231799293808627335180) (lf 121510733373595) (lf 121510733373595)) (lf 2023647)) (node (node (lf 2080595991) (lf 16643981336) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 8265060184905422045248) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181475939) (lf 7674593214670058078230) (lf 7181475939) (lf 7181475939)) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 8486529180390187106332) (lf 102816082665643) (lf 102816082665643)) (node (lf 8117504253868195217548) (lf 8855464095949909688410) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584194661)) (node (node (lf 1695879) (lf 12214951990) (lf 1695879) (lf 1695879)) (node (lf 1080969475564880044) (lf 128657491050586) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698602707) (lf 7231844327605877866504) (lf 14698602707) (lf 14698602707)) (lf 1007667)) (node (node (lf 13745439023113) (lf 1117002667811340360) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499311) (lf 8486403093894271664182) (lf 1499311) (lf 1499311)) (node (lf 6241755165) (lf 7453250294686092181516) (lf 6241755165) (lf 6241755165)) (lf 3227913)) (node (node (lf 35736342732825) (lf 1008916274136809496) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486466157489772093574) (lf 8265060189303468556360) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 125909316706469) (lf 8781541974282720559126) (lf 125909316706469) (lf 125909316706469)) (lf 3391803))) (node (node (node (lf 79174032212100) (lf 3441021) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 109963377180726) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 666609718516678668) (lf 14027448523) (lf 14027448523)) (lf 8855504637150434525356)) (node (node (lf 9731940489) (lf 15436177510) (lf 9731940489) (lf 9731940489)) (node (lf 12013838485) (lf 136355146301546) (lf 12013838485) (lf 12013838485)) (node (lf 52232641470535) (lf 936849886690279432) (lf 52232641470535) (lf 52232641470535)) (lf 8121147447)) (node (node (lf 6862900449933387776138) (lf 1053962168901124186) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 7896107285733515526202) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 6125039689778361270292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227925)) (node (node (lf 1008894837821505680) (lf 109961632350236) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912455614601) (lf 9150566955237920948296) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 7305658338692754096160) (lf 127008828350631) (lf 127008828350631)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 1315075282931302404) (lf 7379562406379015110684) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8043708269824413548682) (lf 8412724216084984234060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121098313) (lf 936849889374634032) (lf 8121098313) (lf 8121098313))) (node (node (lf 112711552868493) (lf 119856096296984) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 828739306377019400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16040943791)) (node (node (lf 14161207443) (lf 918834388870463542) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 8412634126500250615852) (lf 16711622839) (lf 16711622839)) (node (lf 2040033) (lf 828743704692031500) (lf 2040033) (lf 2040033)) (lf 1007675)) (node (node (lf 86322065875085) (lf 864776894657298456) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 9150639005135377612858) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348640) (lf 6125039690877872898070) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 8265060165114212745244) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323595) (lf 8486529212276024311894) (lf 130306155323595) (lf 130306155323595)) (lf 131407411765419)) (node (node (lf 647215) (lf 900805696709787676) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 126457528238156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8855446076609906966728) (lf 6124994647185017716744) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507124990160)) (node (node (lf 47830836387863) (lf 1116994971498381370) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 8855473077860397006892) (lf 4362575917) (lf 4362575917)) (node (lf 120410684874907) (lf 5903651734897633214476) (lf 120410684874907) (lf 120410684874907)) (lf 3187075)) (node (node (lf 10805829783) (lf 1080958476085461016) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 8855401031261475225664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789635) (lf 7305703369191469744150) (lf 15369789635) (lf 15369789635)) (lf 3375405))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 129204361715875) (lf 100067101294636) (lf 129204361715875) (lf 129204361715875)) (node (lf 8707854109071898083468) (lf 9150612004428334268512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315693613)) (node (node (lf 7600842271574581133446) (lf 13422878792) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564863632) (lf 126458870415456) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698569875) (lf 6272631650169745866760) (lf 14698569875) (lf 14698569875)) (lf 2023651)) (node (node (lf 1261025489527685128) (lf 1008918476045942860) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175926223011888) (lf 9150503894947532996662) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832853149) (lf 7305793435686459179020) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 53330676293657) (lf 1117002666804314136) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899528773) (lf 8855355999663247949896) (lf 4899528773) (lf 4899528773)) (node (lf 125909249589412) (lf 7231844337501482516506) (lf 125909249589412) (lf 125909249589412)) (lf 3522875))) (node (node (node (lf 109960827576454) (lf 3383707) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390292621) (lf 131953610063926) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 720652914447876108) (lf 13893198023) (lf 13893198023)) (lf 13503521126143666995246)) (node (node (lf 10805715081) (lf 16107266160) (lf 10805715081) (lf 10805715081)) (node (lf 11946721428) (lf 9150404810258172526636) (lf 11946721428) (lf 11946721428)) (node (lf 14430134423) (lf 7674728314962298044424) (lf 14430134423) (lf 14430134423)) (lf 2040055)) (node (node (lf 8043618172539877081226) (lf 1026943869671735392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 8486403096093294919738) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 7231844334202947633172) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)) (node (node (lf 1008911880453062800) (lf 125354795368476) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027399305) (lf 9150593976835685220424) (lf 14027399305) (lf 14027399305)) (node (lf 135805189808295) (lf 7305703374689027883040) (lf 135805189808295) (lf 135805189808295)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p29371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c271ac06b1c693dae15b8f129ed306fc771c0691dc53d9e2e480349d9f00ec07687751d9d3d960768ece9ec701a40df814a9ec3012407b8e729ebf16b439843d980da0f62400c7e1100101de02680769ebb12b422a478b90da1e2a7adc08b03923d4a7acc1bf01bd3d5e10482308edb019c026807a81831db40604e75809a39d27aac10908f2037a7a9c1090f5711ec06f40998f5602623bcc84d0ef13d46356849a9e9f10145544f4d8fe61d4a7a5c78d0fe93bd677a80c09da70a7c76948578aae215a7a4c1091e8d1ffe3fa886f0ffd3d1e04682a501bd108e04784228ecf017c060876710da1d4c03980051dad3d1616880de9def030477b8144884f023c2134f4380d60a9c06f4f418b9e08c23ddc7570f753cde076846b1e6d3cf6231805f06ee3cf279fc05f1e7b0f941dd4f3b81da11c42f58f368ed703043b5875700e51dc63b880c09e73017c0ac81449e6f0f9c3a2c05f0e893cd63b380c09daf3b5c11c4f33826e13ca798c05f007a01ba797c7570f913cb60ac80eb05361eca77dc05f007e0fb40384ee18b36127a3d9c05f1df620843d98237001e00147704efb80be1d6c3c18efa9deb3bd411d4f2b84da0b52794c11505f91ef641087bc9e4f01a40e6850302991ff63f087fc8f571eac06047698ed20302792c2ab0d7d1dd63ba812a9e473c741b24f2181f60b52776c2091dd93c7e2a684cd0ade14aa760c06b1d81094604282508faf21d43eb4f09811203ec1428f089e3b218c3f347478e8e203a78dc2a704813b1e396886110ea21ca760c2a71d8d1326264859e902f21d440b47d58faa21fc760486390ca218a3b7c76f01812e563078b949e330d7c3a8c7510fa93c5e1b78ecb81f23b2a78ac02f003608c417f47758eea21bc3aa4f1388fa037a3a4c0f70e913c4603481cb061a052a3dbc86d0f6d1ebe42e87ae8eaf21743ab4ecf80c63b3a787c15903c53c3603080c11dee051a785c87f0fa91f1e08385af03f91ee63dc87c7058101e602580789d9f00ec037476190de1d82729cecf0581215e36e872d1ca6215a784c05301493c060428063040e3c0412987ad1e0f21bc3dc4ef59dea1eba782c1f106dd3bc60318f008f571d9c436875e8e93022402480a48e8f03043a487708e7f1eac3d9873f0e8e1d4c3fd8ef08fef1dac060474581821d9c3b5873f0e8a1d4c3fb8ef19de201ca781c85d0fed3c0610382389dff0ddc27c83c09dfb2bd41278a8e9df701bc001814285870b0c06047c790de1f1a77cc08f08ee037a779cef301811dfe42e877e9def1dfc77ac85d0ed53bce3b68e8502850b0e3b782c30f971d1c3e54ef1800e0eea765c08903423b2a3bdc86d0ef53bbe030803d01d60564766c06f01823b343a94eed856601ac18582408f2321343c84eeb86160bea76ecedd0f553ba60db81429dcf21b43d5478d90de1e323f9c86d0fe505ee045817a9dcb031c16a4ee3822a052a3c0c781109a1ec2770c14300de3b7e3bd8edd90da1d4a3d0c1e302561e8476dc86f0ee93b560468ed49db31d1c3d94ed78f6603043a3876e9dab0abc133417f811605fa769c207046d05fe08d817e9da30afc767c0c10f8a3b3643687669d9701440524ec980d60acc763c209048101f6033807c90a70c7c38c474b8e96214a3e9c08b02fd1d3e3a787d29d8b084c10a86ea9d8715540ec859e9d831f8c1b04ebf813a117a75ec16303213a9675287d49d771d342d04eb985c60bf23a6c82b0e9a1fac1b04eb79cfe00d23a8c7510fc53ad63f187cd90fe1f3238ac6ed0e293ace2ae87309d630504183485990b21b72757c4b50d85205640a887f0f293ab609086ea9d57041c1b747898e9a1e22754c81d105a1f72753c87f10293a9643f885e9d4714ac36e881910ca2162408c87f10213a8674f86ea85970b4c16580de9d3f00bc01885cc9d3b15ac04e81ef03513a6e10c82b104c93a6637e814109f53a5e15782629d2b0ab41324e938ace19c41d3845490531674264c86310ca20a225fc4bf01961322748c20d04160cda747c337011a082c15782649ccf143c284812480ef019c080807698730e047334c33811e11fc1c08426984f309c61c860d0c3230ca61ccc390c1e30c2613cc2d1856184c6134e8d85821eac43687c49d17032c06d81f69d1301b41e9870d07a101e603380ff00f13a1e3fc8e85909a1e02741c2e505f53a0606880d7006939fe106820f0dd539f6036847f07a139ee24480de9cf3158c22d4e778386165a73ac0ff1ce7019c03b4e7181fe019c1fe807883ff158c22f41f983fe031c0fc4e6f8cea1cc2736c47b098d39ae033810100f539a63f9886d100d399e047847f083d398e047837b1cc5399623c806d07e20de41e94e63887611dc20f4e6188f20fdc1e84e5f89b2136c3748e5b05f53976396835f10e621d43f24e5b845e08a401a4e598cea395e2b587309cab153c38e84050ca614a439688151ca721fc43846378c6e0ac41334e518422098a3e1c71d0a9e198413c872d0f86215443c4e4f8cea39362b187309c971c742a784050a5d39262fe8e349c8f15342954e458dda1bd438a4e43824605e2720c6e50dc2181c30082b5048138fe3768e3d8dee1c5250dce3d06720d0450d4e3d944e0cf45b84e3b89a6135401a4e398caa2bd271bc71f05c20ce41964e3584220ab41244e338a9a1c742b784cd0a51) (ReplayFast.packedGroup 6 0x1954438883f0c61415e3888510a0ab216c4218632a0a70e9c2f0505184ba0cda827c5bd0c8541362ae84170a81412e2af9044a0931e7443b5047904e1672822c1710a85410e2e0803490131fc44045041826a13ca81fc5c10b7e00d281ec4d10a8140ee2ac87309e8b0b247a246978d2e1a5406f81eb097a16c278ec69701bd07be78e836083d707bc0f580dea07304dc17f5037856e1a9281ac6650e6140ce32687308f2b3c2c3ca503184ba1912817c48b205b0b3c363502b8f321e7c43190298e5a1b3438a50278d161afa812c8031035408e4318840a043076c0c9501f9e3e206480ec8630e29406e2db8632a033018c3fd8f031db21fdc0058238a02f022407c80dea02b15742a3501386f20fcc1e841ff8846109c1bd81fea0230ddc1f3900f87763d367a680729c8712140de85091c8614ec0f78596a01b070c08387aaa017018427c886d1d0e051a804c03f01da0fb403950078b86190a802c5650359400e01f83e1077640067a680709fff15642b181790036029a7fec049014d3fee08d8f628b17162c26b85409ff3071408d81769fef19d422e4e438a76390a7fac6a90bce1a027f9c12105ca05da7f8c1c50295066608b81bd033205da7f7c23105ce0bf27d1c3790a1e3e8a7d2c6651f493fb60bb817b024615027f5c26f040a1ee277fc0551dfd3fa626384c30cea3f9e2d587309fcb172c7b34fe38be617e43754fe18b9a1baa7efc6b905b53f7604481aa9fb715a43984fd987fe01fa7ebc38507061baa76ecedd04713f5640f857a9fa711e41e94fd187ea0f427e7c6950e753f362b781e49f970b8c17d4fc980d2072c06f4fc786ce0b527e2c1cd02953f0e33386489f83199c72b4fbf8d3a1cea7dec01b1ce53eee2de85da9f73198c7dbc68b0c8d3ed622787309eb301a47ac4fb38a4a05a27d8c1cf06b53ebe2b387309f5b19b43984f538552073c7a94fab8cda395a73dc1cf1cf53dae0e580691ed53ea611c801307753e9e14d85e90d561a0273dc2b71cf53e962de86489f4712141e84fa188f20f427cfc2f30dd53e7614587309f3701140954f998a020f427cbc033075d3e4e41687710ea61ff47c94f959cfe08c27c9c0731f23001c1dc4e8d853617a43558e8d04713e3e27c81469f1b1f7c36e4f8b9ef60d6a7c4c50302a13e1e1bc83d89f0b0b9419b4f83864e0d6a7c0c36f06b53dfe3ab80729dd33ba40a54f7d86b61c247bdc2b70e753de61b983ba9eef1c2439d4f7583963b8a7b9c7ed0e593dc615b8f6f890e037a7aac4ad0d8d1ee614c87b904a50fde1fb876c9e7f199c3984ee9823a0bf23b2c6711cad1d7e15b80de83c71dec7744165822606c43b1875f0eca1dfc3c587a5028605940f183031e770c9c1ae835a9e7303f422680a89e6f1eec0374f358e5a3cb63f6836086fb0dfc1be86ea9e03014c1458eff88a602a277ac06f1dbe3ba2777c7091dc3161439d4ed781fe012c7394e4790ee20ac2ce487f820e130204cc1591dd10206040809890fb018c76b487b80c63bd243cc0871e6d21d614d8f3a8e7f019439f487383663bba437c4671dc121b62368efe90cb01b47aa485d83663ce242cc1b31e5921562328f3e90a30a7c780407380be01ca037c05f00dd01c602f807080eb017c03a46318e3618c2319c71b0c6518be38d862e8c5b1c6c31645318e3a14c2296c71d0a5914a638e85288ba71bbc2e941658106059211bc063046d094e042825282cf020c0b34169810605a21dec06507790eee03283ba812b020404a4409810e10221dcc06507710f0603283c0877f01941df423d80c608f211cc063047108ee031823a828f01840a3414580c205120a1c0610285101e04384068817021c20540978102025a12ac08504a91036043840c865b1c7c196452f8e3a14ba295c71d0a55213e38e8e4686631c7c198432f8e3e0cba426c86510b1204e43288128fa321943e8478790ca1e1a419c8651065212643a88728f8321d43e0479790ea1e5a00ac85d002920e642e88388f5321743d4477790ba1dda416c86d1e691cf6436873c8fdf21b442447ed8fde1fb23efc7ef0fbd1e7e3f7879e905720b4415481d905a2072402c82d10091e76416879c90872154421480390aa200a41ac855106920fe43f883e8fc31f84428483d8fc220f2411c7e11045203e3f0880e90432084427483b904220ea40fc84d103d1e9642687a48e8321bc3a047f190de1fc23d3c86f0f4d1cb643e872c90ef21ec396487390e61cb2438c8710e59216e43c872c8e8721dc39646dd90b61b7200ac74300291d063a080148e7b1cf400a4f6d855e1a2c1a3826a9da7018c7694ee9822601847744f1b80d63c6a78fc71d1e3d3a6e0468e9a9d2b023474a4e97811a3a5a730c06d1cc1107e047841e815b022405640a9811202a2724c06b1c91090603582408843023c2104425811e1092124c06b049109160358244848701ac121424780d6091a135c08d04d5098e046826284cb02341324267811a099a728c08d1ca109a604682688c6f023431b43d380da0f4a0a5c06902950546034815082a701a40a9407f80ce01fa053c089014d029604480a481570224055414f80d2053a0a6c069029901ee033807a9c87022c7214179811605e20bbc08b02ed05f6045817c87ab01b41ea43d780da0f5a1e8c06d07a139f61c08e7c9cd701347354e71809e)) (q (ReplayFast.packedGroup 6 0x224488488cf05c20cec376871f0c9a259c2a8816313271cb43ef832e92cf224488182e112e2440c2898307113e05044b348cfa2062324462856120e6235c047808d119e23044c988cb1f4a38644664993a21a0cec376871f0a9e21c441f86191bce183c4c988cc919f440433890f3119d38f63318fb69c33093c2028e18932319ac3984891920a224471e8990a21b023c046910c9c7b440c19d86ed0e3e023c0469109118a153471e88611092443632a865f119a3e9446549618cc225824c8d109116d224646b89912206248c0b181810b320334061808b221e2242763c8611c7d264648286ed0aaa0cec38f89910cbe3b1a4c8c6f70aaa0cec376871f0e86023c044864d0cc2196c32a89611322159c1d3845c932326447db898e9327023c04689930cc619242e188f69327023c04689930b861a643254d719afa35c40c28d1e921b0cf48864905920a235c8739103121e24342b485611166058c888490da206243c045888f220e22cc0b18d9b0282243428991119166223c06680c301162444887c1f703b2377246bc3231206235c80e88d2a21b1bdc38f910b8dda1d0a880c66d2219244e047808d0cba194c4898fa5122943ee3768ec6a03b40746f2d0ef1bc943d62ab855112b943be044808d0ce643d280ecd9711fd379630c88f09b2f022404682cf2201235e46b88d89af30224045910a9adf156487d4d4188de1a14410876e91af0224046808b2212235c6a088b12206159c47488e302c6024c6a14d4186ce35026b6c8f10c1e23da6a2c72d0f3e06526a0c24f11ae0c8c481802b04da023c00c808d1ade35146b68d409adf4424127872f04da023c046808b1af2365c32386490e721b942a491110ace35ba6cbc54b06761c7c376892b21de1bdc2ae89630cc21d0e80e87429af3023c00c808d005608c47d2855b21dd235e1b488d69adb08c47d288f891af439c88488d71ada22c40b1910311d135be460816312b935b613680c3011e0064046802b011635bc1278d791a8a350411882f91f4a39cc45488cd130a07646cb8d6d02ae33326bcc26d019e030c16c87310cc623e26b7c089011a022c6a18d991ade379413b83671bd135be046808b1bb60be46bc8d6f02aa22226a2c089011609cc1378d44a21b023c04484b108b5235e191890322121cc446b910d116235e412788f904da033c061808f003202340158fa50cc6199c11882d9221e238a886c3231206442439888d7221a43ec46289772227093c6bc510da2121cc413680cf0186023c00c808d00563e94331866704620b6487d911112b943ee047808b0b0215126bcc08d21f644340c2818b1af1443687d8089011a346c0c18d4c91af235c88182f905c244341b388e3222323a4458910f811202340458163012635046a2826f1a85443633386ed116223a447c855121e143be87788cca21715940f881a8a21315a4883c0890116441a763cec71c79441e09b81aa92c3023c04686550cbe2582882c4050a51440e047808b0ab6440a758c6fd1d61379e2db824f080a18ca6a0c089011a022c6a08de504e2379a881c4d10a8d44063378290a1ff195412783310c5e43f642187daa1f70224046808b1a86376c0c78d6ea1f3210c31750f78522033c06182dca02311ac80850f5845a0a4a879c619119543c638f833b21b925864b18fa512c143be0b189769f6f023c0468fb6932f1b9c17f4917922e265c32d8914922f193c32a8916a1db186447f43078dee0c1a3e7c7d70f9d0c1e18387150e9e21aa875ce6b06dd1cf6103873ca1d3131c22d50e7805203340a550e5819e030c16c50e3855a084412150e1854e435286fc0550151437632a824f10e23c2c1964217842e086437550db8dd6086419b50d9902e209c2cf50d7810a0a643b750d58412090a3ffc46b06ee0f043ff840ca1a7042426250d188de0ddc2f783c08227044c77b50cf8842109c2ae9070a19b021c236882c843f080c10f50cb838e0cd40bb50c9820a431e0e080dea18b158c2218730a18704140e180dea183121c1eb50bf854a42fa7a0c26d1e8142fe13e90bd8416098a850c1c1214142ee71d90869817187430c8c0aa173184c30b860f180942de19f8360a08b135c82250b58b6e174a859d09b01be022c19b50b1885a10ac69050a7a14e0c92857c54f215b1bb471f833f1d8d42ae19f82bb1cb9400680083b8a153192c333841ea14f070428d81fca14b121c39d50a3820e03e46934f4d88ca0f947a683be870b14041c2873b0be60f4a770c36906061b8c1728ee09fd718ac7f54ee183820d6c77080c903f94286154835aa13f0aa416a509d905621da84dc08d055e037a84ccc331872199c32250978566090284ac10f0226344a849c1210fa542463a08754a11f1f941b04ef780c23bda3ddc7bb04a14236138908b840e0942844c05b00693b861ad82b71dc1421e2e290858e1e1baa841c299040a09bc129508188e6179c1dd507f81ba032c121801d00f541f635682c4a0f7071408d8152a0f312141eb506988fe41a283bc1c7066a0abc1ad42df866a3a5a144c28901f602a216bc2df01920b5a83ac56b014606b2839c5610e6141c626b8542a0df045c0bb506d86460dba835c6630e6141a61c083d2a0cf19ac363506581fa02a2831c6e70bc141862a6859ea0bf1344279505d845a0bfa82dc2e505fd41661d384f28c63) (ReplayFast.packedGroup 6 0x187489c516b8b7617728b4c5eb11e5262e30b861d1315459e1ef8cfea2c7458c6f083db07ce0fb403684ef1c5a45968a09142a2c70f9c6f083db01ae03140368d91098245041f6913b1b15458630e88a28c1323cc302c6090dbe18128afc0d3018a07f28aec1b31a2138066e181591c01388e1f683e71c453786036806707c637848a4c3ef19e937861f791489a97352c6f0818b1aa5352e0c781831a95456e03680691b4e455e0ab8d80a0b3133c2b39058a2a31c34896514980da0f8c03380d3018a452466c836903f9452639f806d07c6019c0348cc709220fa467d84ef196e05544568897227b18741d388a2a01f19d4051845e9e67009c00b866d0cd60eba6d6c707227933362b48f32995b035c0138940822706dc0894cab8ab61cc264ac949195a32440c28caa9293252464b818b199925260c78183192925063368663084124a627587308e7f145c39f491b80da019c1f18cf4905f01b403383e3196d1cfe44591570e7e20bc0a0852122a120be8ab89288e7f246c8ab80d3229e03140fe882f128203bc036806b00d236ac6d38d9f08ca17ac39f8cdd129208e266ec013000a403a4a4c2a30e7236b248dd15701a6453c06281fd00d2019c48d8cbd128314844a0491ba2ae222c48d8141125314844a2491b81a6453c06281fd00ce246c66e86ff00ce01b466c806b19a217ac4a491491251246e8a7888b2292246a8abd14f1116455c417515980da01a403383e3198d455e06980c503fa44fc1f7806d00ce0f8c66c51558cd6176a8a9c2cf06dd45468a4891c9acb01a40338d6486431c141908718a29f0c8c491514d8ce61cc28a5cf310ea608d441651498e0a0c7c897500386e6400a79fc5671e7d35963c08d65196601a40338d7d82aa330a6b2c0690f02019c66a47818f0205640ad8d648f0335f40ab8da2847b08f43c08146a28f33240aa8cb8a28b055c6e4514389da1cc2704c1591c11450606b80c5098e19b42604ccb80d2019c6658cdd02aa32ea89fc8eb03be236a492c32303f9246e49281df1235252639c86089283252444a81df128135a60ac815b1ad138361f68e0ca27b01b4035868f0c1120be4918521064620ba89dc4490e6144e689688a2905f034c06281fd00da019c44588eb11be236c0ef85a1105e1fb489c8cdb07ce383a89cc8eb11b6222c0ef80c501ae131c260866d1cae22bc1a08360a26f157c3984dc580da01a40338dc519ea05647015135914e22541d9889aa267222c472814111a944c6339822d20c60bea897c06b00d20b8c18d512d80da01ac895c5bb0c0d44a63ac87f907ca0ee40038070a24f18fc3208600a21b0a6c43e50ff8e7e08e275aceb506c143c610190dd854608e27bfc4990da33dfc405404980921b42625ce8107a5311e24383d29877170c3254c1581b6032c0fe4bbf86f6107a29dc53b0fa52e267628240948f149c0b4496d80c206ec3b7419b81f2066c052485187121baa369c53d1871162e08f850b02a510462ae84110b151b4607b807a857b021c315820710fa08e442887b5057a1f8434046cf8352401408b87d283ff144c0ff4531890618ec1c4842083ff1bcc37a86f70de22d8c4b5896d188e07fc61d85590b021cec1a5835706b20d4433c86a10d322efc5c480df18960ce4298872709a21b4c36785430a820584201832f21fa18b2298c5590dea1b4c36686ed21ba2cac298864d0ca2194c6218c150966027c1d3845e8a631b4c36686cf0e5a21c43ef883f065e18b40b084030a8907fe37986f5188e1bdc5b186d30da21b343769127177e0d5c1ac835117120ce40ff856d0b0e1ce429885c3148e43c4326872d10e21f7c753832d0a52092c201864aa1e3170c36986d1200e1914201824b0a523aa41964a478a96153c79f8c148a6325b44b580df1712149462585311caa305433a8b2b21e21544523809d1d3a44343e941ff92da25ac378873b0cf21a8434c80df03fe153c2a88c15148e12cc73cc1eb223107fe62586d30d9a1b3c86e8b2b1cf2305433a81fe9cf31b3436784050ca6216c421862c8a63312c72a8c15096644a419787dd103a14ac29885510806291c04e8e789037210c40d41ff8966312c292912921fe2cac04f81ff1cf144a60b081631d3a291a893c34b16c53a8e2a8871d05c2058c75151258a56205640a8192a2471a3c890c7070e75447e267911d8e221baa88dc04b00f944662b285b0a22f135c2a090690a21445639781a9034e014405451118b76176a887c2e902620bfa886c1eb025e4012880c67b0b7218b2879c67501460a427dbc395074a00d276ec0550159379613a8d9711ae379476e871911fe23dc4814edd84ea365c47f8de51dba23de30988f69dbb1bfc4814de58e0e09d46cb88ff04ea379446b87191205391e76e807284eb09d446c4e198e3638f449e4deb8dda15543a149278bba1b9c17d427584ea249c4814de78ca6379a69bc6a50e75259e4b38d3d085634da4b3c42d085e3742495c7010e31249e46b89238dfe1c62482c4951c8d233e16c836e916f1ba417e4891a13a167a13ac8d7120a22448848275116e233c493491f8ac64402467d1030ac2248c0b18089011a022c6f58d47049e024c4958f3f123d09d646b89051122442488188cf12ce09d44c9d07312e109d63768089011a022c2a8816305c20cec38f8deb1a8e09d44c94967920a))) (q (q (ReplayFast.packedGroup 6 0x354069806d00d2357c6e68df102ca18e215ec0d7018a0f6c8a08fb5098103a607483db010316ac04040e9808a010c0ad8127200a221c0698181004601b4021804501d2352c0bc8559031e0f6c398844b07da357a074c181018a005c053856307b60202022c06d00ce010c1ed806919ea331c08780e90c1233640aa81b3028a1dfc3d180450882341c2d5848f01ca0af2247c5ab0b32019c0368069198e06cc0aa81e5031e0af2220c59900ce01b40348cc70366043c0aa81450efe1e8c06980c5002e03cc0f28181031e060c6518ccf014e02947ff8e6e808b019c0368069198e010c67a80e90c1233640d9810f02aa05143bf87a30f061f2c3be83db008a341c079848d03ca06040c78441194512362cd8de0888303cc033806d00d2331c0d9810f02aa05143c187cb1d0a01ac67480c500ba005c052826d088233b4455827f092e123c678888505360302220c0f300ce01b40348cc70366043c0aa81450efe1e8c3be8f0700d633a40698023010a0a7c1038ef704a2123419381e502ee060c667404580ce01b466c80d7018a130426386a7114e110402080451946113467d444188521d84033806d00d2331c087806b19d2017431c8ca3089a33ec22088ab1a0a33b41ba87409157031400b80a504da01ac036806719d209fc678829b01e20b0231cc18f0c71229e2148edb0ec2019c0368069198e33640aa810f0302229c651844d1f3633ea3a0c085040e1d02453c0410c73039404b4609930e16b61b4915e81d3019c03688a71a0e18240218069198e043c67a83db004e005c455814102aa04fc66c85ad0b52342439880e90cea19cc1d7898a81d3119c035806d00ce33a406a80c501d218e414d82a319e20da47ef8d0a8c732494035806d00ce33a406a805d004a03043fb87910f5e3b4c676826304ca0c9c31c8d05148e0cd4667492581aa01b40338025010a021c6768d050c720992074c0d5018a01b4033801701d203d46518cf1015219b41b682da915718242b0851f00ce01b44538d0707b61cc44928897092622ac7998cad19f610ac6824925915a19b430f88aa914f1824033806d00d2331c02185af19b20554453851f1159229e30b861f114e36b4455482f8bb61d1e37284f28c13019c036804319ea13d4033806d00d2331c1ed80d3018a148c39f86091a0e1d1c4928cd88e8f05542cd88a08c13035c06284c122823eba021c3db00da019c4be87471b16010c71791410c12450c65b460987b6450406b80c5098e01ac034806708e20f7c65a8ce7198a20bc0dd84f919ae45bc67786bb0c12340a8b7c5eb053603c480c83c1001a004c886516d8a46459e2b384cf09e525a6036806712d138be3a38d8b131701b4033896ba2a2262c67d40439b161d1c0368067008625ac67d8cd90b5e262e1f48d0692d7019c1ef8cd70b5e45424b4c98919e9010e7178d8b0e8e25f403680670ac225a467d806d00ce0f6c1f48d0700860af6651808193161cc2021c06700da0fa468381b507b60394021873101aa01b4033802501021af4331866f0d6e32b467882651a16341414d8ced08ea17a415e408181ae0354062806d00ce017401284c3085219d4333843f04ca3414676846d053e020413882d919e125a63a38d8b0ac225f40e88e2f0b3215b4036806b0e6216c428f85131faa17ac27c896912de181430f86b712d5262e06b80c508a2262c261516380d2019c66283dd199145461f191669fab01a40338ef187be3312717cd8b0e8e01b4035806719d20f7c6734d8b87da362a716c5af2281362e1f3874700da362c6c8c3ef1c59362e036874707ce362c0348dcd07b636448a0888b02b220bc7054d9180da1d1c1f380691b9a16bc70581591115228e30b861f0c3a229c45588a3195319ac888482f9c5e1cc23a3c97d1b221d1c1f3806707b613bc06b80c500d232a441784f9197213044c3c51311c91d1e27787468ff33f543fc47478e8e36441ed83e700ce454465c474787c6364224ec747093925ae4c3851312d5364603680671de213bc6c883ef196d088e10182229de30f6c8b185ab1de1458e1ed9162a2cb1c24288516381ae0314260915188923bc622587309c5f034c06281a303ed364e076829b105a3bdc3a9800300dd343627c88e4997713e44b5861f12dd32be103887c932b0a7c778444b81ae03142258f330985262e00b9065130319bc398497d92fa26040368067131626542d38d0907be13bc68049959302262c6578994994f34342178ca6995f019c1f183df09de33fa4cac98b130201b40338d0707d213bc67d498b87da26044be898b0b4e13bc03683ef07ce38b24c5c06d07ce13bc717498987be33ca4bec9950e7e26241ed85230c2e25f24c0c06d00ce262c65b898107de36424c0c98b132a01b46c983db01ae03142d3873f1312131c30b8dad1301262e1f391651316146c39f498b80ce262c65d497d8c3a26048a8897c9317019c8b18067131632ba8b2c06719760f6c8b2873f0a45459603391638b4e32be4178cb8932b019c2cc8de122c61cfc8b28cb913170f6c06b80c50982131c291905900ce01ac657806d196e36b42f5898b132945962cc91631bc20f6c036806722da4594683516da2c637848b646098cf201b403585e70c1145b61ed806709de13b48b391410e61340e1ef8d02a273208434246f1915a1c5430b86f1114e) (ReplayFast.packedGroup 6 0x3bc7bf46cf8aca1b3a1c2c50507093426376902a9a0f03bc8944d0581ea41f2681c0ef1e9934060dd900a99f711cc7fa4775867a1dd2040c6690101291e0dc8a46843f00f410f4c0b8c1e302a67ac2a9219133c63368f5490df03cc437486d80ca21b231cc0410c7133be2b5900e99d3194485a4ce78c9e4402672c55f2089337608d8ff099af1994827453b839214ea489c6611225333e38f8e18999318f474d4cc5855a3942661c423084213441bd84f2997717bc4c44cb78db214ba65ac1710a861ba419b4cad890a1404809459d892a1672651c1f12231327e104824099270a9c1234c67a0461c52615c5bd0cca17725c9d0a90c89262e1b490a69313337487f49878b1a41c24bec6190c262e4a4b4c96912fa196432b8c2892fb25a4634865d186925a632786530ca230aa451c61b1145249630d86150c3e319a48dcab50c262aba463c10105b922b619b827d1d1d22ae55688a38c3e2bb2450c60d0c361864606489b980e42e4600453b824614ea07bc0f71ff9225e1058230910f13442a14885839241ba3bac5511d791bc6375837d0b5b171c01a457586f23e82226c2111d290e4602383e90ba20e42225c11b1e21112633385c9082a190a220c2d50cde0b721efc10503ea07f416a82dd02cb15944c0408184ba0a3a022c07f00fa032c00f83d0808717bc86e401780d2019c00b804507b6010c1f38cbd08820f7a021c04507ce07442258017008a010c09383db01ae03140348067089a324c0c7844909820204664816509d606b2224c043002e01a4033844d1926063c0e8844b008a049c1ed857502ca33248a0873108923bc22bac56b03591136033801700d2011422683e319911136033806907b61134778444b808a0f9c2ba8017008a3f9c1ed844b1fa915d60348067002e15d41efd15919910206034916307c20f946e840278ace13ca00bc57500860114013801702aa0f6c03391510882221200bc027008a010c1ed83df0102049c06980c500ce008c00b84cf09e615a42b3855b03ee221c0bc80a712910206040852287bf009c02280670b5a22b428d91511136169c27c83df1a0116b601388a28ac719c472640278eea158c0228043112e009c0ab83db0de2019c4948f330896336c2d685130b5232ec68746f18a3e145c686873e804f0114013851f118d0206040873e804f22b444b877507b601b403484e3004e228429186f110d220ac49285a0912f010c09383db02aa22ac2cc891b0a4622b444b905922c1225e455804302aa246c3788869105616641ed84e30a461dd40368069112e154c2ce89258ada459248dc8ab0b32010c0aa8045118f1cfc27c8517113522ae02181551142147c0218155114222b4013d13d008a0f6c0138017075e144c89a87072259229e101910c913b42742d1488587be335a440c30320ed1eee3f086848f53212c342477f8fde1a123a0c3650b46182641587ea8ac7010c09386091aca019c02283db00d21d0466183e107ca370c2b191448e83010c30481570e8225a23bed14f0a451d0603386090086055c1ed81271aca1d042b1c0d7018a158a3bac3e30089182603385750c121d0648d8cf68c13011403386090aea2622304c0670aea01ac672804507b6035c0628609098e36b48b446098e8210a402180670aea0f6c2268c9f008201a4661810f0b5e335430481b30c7213d43b1877f02891d061ed80d7018a1304289860980ce01a42ba8cc3008a226c27c85a719f1113622580d7018a113483984c08aeb0f9c022408189f2226a02ec4f902890116036804500ba388c022806d00ba02041ed80d7018a0fbc7148563889616bc89d84c080bb0f6c02180450102110402e42bd84ee0af43b187a9043d0af613b809481d30da482d835a80bb03a406a80d3018a01b4035805d057a055c087888106d2457c0fa85a903020fbc70a8e211c620a6c0768f6503761d4c3d9877b0f1620b418181450aea0d6c0b3889d02e237ca15ec06d00d20af2247c2bb067e0d92220c0d701a6031471685af03ee395c26040e981d20db41ed806d1c5a1104246c3ed1b21110606a80c5004e005c79982db0cea19cc1d740e986da3d7c8af4081808a010c03680e91c0611046ff848f091a01b41ed80d7018a0fbc707808109811236036848c891f01b401d8d5301c6158c2478763012a09b406a80c51f8d123e0368d5301c6049c8ad803b091d158e0368d53024e456c01d81811a96008c0698177064e0354062806d06ce432c6fc8f2b00d601b46fb8207053e038c79b8250891f1d5c0374441808601b4074806b1bee049c022915b01a6008c7b2829b0ea61edc2208181091e354c6a590cb02ee37e4193908c891f010c02280e900da11040c080c5002e029c246c3ef07da383c2268e0a888301b40348da7021e049c8ad806b1d9e37da15ec3ef1ba503a622082bd01d20114021806900da374c087815b01d600ec3ba806e857b03a4022804302b603ac06980c500da01ac01180170302063c0c184411c2a35846f980a502ee09b419382bd1e1209fc7088e1d1e62080c14f87ba857b008c0698177064e01b40358e151c420af47b287530f6e432c8458e1c88830fbc02242bd80da008c14d829f2196385a0b2c48d118d03a6022804302b603ac01d83db01ae034c062806d004603a4260914108520af4398856b0aba11240bc8d4b07da)) (q (ReplayFast.packedGroup 6 0x2eec593854d10622cba593caad092e20c45978e2d164d20c641887e5102e2b2478f8ad297772eec2a6861b15512eee30d86ef17762aa438e90aa98531c7438d8c5c977b1c7438d8c549777186c5324b23871e395c33690ff0a422a845918a9c965303fc0d64b238c362a4a55bc85b0b6e43e24d5c38f0ad626aa27dd05509f526f62408596894312847104837903618b23f1c06d1edd0e3e1a390ff0fc60e3c4d98ad2871f1f8c1c789b315ad0e3e3f190ff05ca148458f871b0b6e2c8c55b89b30aa61bbc554838f092204dc17f821d0ba620dc41a882b10b626f42d14b2393662a6255cc13722312ade55c89b38ab626ae09b882582e244623f1d0ff0a4215343f188251852300c2b481370a2e124488c917d1881209637790ff0a421f8c2a6871d163e2b0441289b3067e2ac424889aa9367153458c8569026e145c248911922fa2ca24d5cffd136520962a68baf092215a409b8517223245f45de47e38a9a148487f8b1f135610144128b230ad204dc28b911902c23a9c3f18831164e2c542488e2c906342dc0ef89ae904b26ac87f85210a9a0b9458f85b7152a2adc19f8569026e145c17f9119043a05847538831104a174c1c789bb231a2c4255bc6ef080a1c744388d5320363a9a54ac5b705ca15a409b82ff223208740b08ea71062174c1c78a92935743fc58f8517157a153438e86ef13562a5455b916f14cd2c8e2a68bab0922145c5918bbaa31f016c7dac37d075d2c7e58f8fb4a31b077c2b7859e902713342b788131e3d462e3638077080146267eb83d89d4f3a9c41f86d8a2eb0b941919174a30f0ad45c4500f8e361954807501f8dea407a8c2c0db0981460e32a8a66a303136472d49bd867e077c4de517f89b23bc28bec1611c5945ee2408422a2f31364375517788ee108a8bace8f05f545ce18f8eb8a2e33a9c295516f867e15bc0ef88909cab0cfc72a5169826608bc17f5165a28a01540d55163899a15bc74c46d9880a392c29686d90ada18b433c8fde874b0e942ef51618412181a8afc4810841456e34a84a90d7d45662dd85de9e570f1c79551518cd6178a414c8290e2945160d381ab01f202a2842c5bb210933962c68ce4a1d3022404780c301a243a244ac0171129450e30f89b4a2830f44302513d896a116a894c1071d7d43fe87f856905ca04dc17f85d90e6143fe2b491290eca43fa716cf1f0ade38b289dc423226b12042418fdea2530b9409b82fd068e44961a88324a1ff0b9409b82fd09e63f7417f832309a613541178e5b018a457c87f5119a15244060e081a6a1ff02a40d650dd899e3bc2864c0cb0b2d0bc617782f100693f760458fdca17307f40d450b581ba032c16c4e2f9866108c7178510a153069c0d580f903f940a643590289d533aa422e50a781ba165a482c553120942761bd8420968b0bbc2e086ea964715bc7168e3296432c8432986550c9e2c8a5a0cb410caa193c5a24b439686194c32a8b2496872d0c3308c36a11b17042dd8c4aa11708fc83ec6070c06386624383d0986b19c470c47498e9210025a0cc750cb62d0a378c7070de12c865908c350cc22d02409c81910263a62590c6590cb62c8282ac813103131a663486190c3e300a634cc690c3a303a59bd0550cb6195c59b505598d2197c5a04d09829614420c8cd090321413e0a08d2ca0931c3c823c5c70dd5411607d80a4a087410c628855114a9410e2a68555149d211e19b82af04c921163368fae900b20145db854f178520162a6855317691e7e30e8a928873211c422879f100a0d0c21c50418e1a1baa21cc093087206541c6812709e529465288a450aa62952528c5570aaa3092520ca510aa615545204c1f8aae27f2528cc1f0aae2942815c55b09a2016c02b84f29bc319bc6f044418d7e110436250238cbe2122810c56502f20cda75fc56b1d7d3e6e7cd8422a03705841258336a01f0cfc43b500b89f234a27ffc83b0ff537ae32a8dea8757178c2ee83ab20853c9679286c69ffb077c44e4ff58e1e0c6a29fc53f0dd53fc625686be9fbf1bfc39d4fd580a602b265ac55f196921461c38850963f194458f4f9b81ba032c7cd4fc782120b527dacfb50cbe19745904fb5966e19846144b1f8caa194c58f4f9b85aa3d327bfc053014d3dce0ed8f349ebf1e7c3f681db06820cdc0b0902106c6024415c82909eab194c3288c2c9e9b11dc24186c29e6f137c0ba85429e6711dc2104e118ca63842795c70d0c013c8e1c0847f08413bc638486ea9d9f185c5734ebd8ade2242183c141060d3aa6213847708bd268e0ed89a29d37186430d8c109d2b159c1d490409ca3076c6f84957802e255a718cea9066138be06d814a8e871bd43a146098c120d92716c817208d388e081807a9c4312bc06f4e1d89b200d265bcf230e291b2e328901a8d9332dc36486cb0c66206c2974cb790e237447538cb699cf1c1c3054c678de6319c6734e19873e444270bc1c5023605e270ac107098d065e82481969c2316e46e84e0f82120b72705c03505e2380e26d86ea9bff136c0a490569bf339cc2004df7859a0a526f9cf7306c5210642688410c6537c60f78e3e9bc30b3c36147df8fbe0cc26e8c71b20a937360ed889c9b23193c63648bd802e22f26c5c6ef1aa5358610882ad04d5357e0de81fa9aa71c6c32885b720a9343e63a865718d534362a891249a17) (ReplayFast.packedGroup 6 0x2c52923d10b248b1bdc37a8b4ea487031c06d84c2a13b11dc84e52418cde19b458e809317c148fe00d9238a47b00c400d86670cca0eba91dc2e1065d358e0e48176998307340a84cb19ac63304658523980620eba91bc1551a3d48d614c82c49fb3040c7ec42ad84220ab41205233993e0134918c0c91ce546f608d91bca45f11fc1c083d8a45b3d5c878c2e3063a015c17e483d8bd243c43da883d0c4548ae80c83bb24530034009887ca3ff19948ff52278cde0a3a912c4172029488e2ac85810a85045608a814e848f0ad41235221839605424c3c55b130d41862b79060a43f1a3c300521d88c6126a90dc555112148663718718a2bf1b942a185470712457a90bc7090e76163490ac481083d1b6617186d8a4270c7475c5211867a2122907c31d1f95483602d91b4a33316348cc4ab78dde2ada44ec71f03b20cf444e4ac18cb22b02905c64f0ca62b0a904c65d186d481e0de81769ea303d47a8476b80be1daa902d1b91d2d0e4621583908f57040c03381cf0f55480e235837707713e8e1f88fa2a403099c13182190c853e3e0dd8f8e9ac7056c0ac8d62a3ff16f432251fd8d161b02704c68b0c89221e2ad88869b5703b40394d838eb201c26b5c5c32061332e0348ccb1b56360c0ac8d6a9b57055c0ad8daa9b971b8439b904a99f3372c7048cf8904b157c412459d8aa616728fdc3a122a947e603580690dce1b7c18d5091a12201ca8fbc4f900210c161708304a3eb19bc16786c0a3e71bac27282fea3e31c3c89750318cd240c28e4c48b080144461d091109a0b0a7468251c18abe47028bcc663239143fe05190fe9ffb19447fe50558abe41525dbc567176d414e3389052a1b3157c86c514b8ce645e285dc03321750af607182bc9de7018c8a54d41810e3502318c0611de5116638d863088af11643978456a0030fac01f80709a0f1ec43ac806f000a08e2008c1591a0e0f94742885d0022000c80041138106044a8f7c4b10d121082811c6ef2045478e2ac91e2a3db181430185c507a13dee37f8f7aa3d719346a951e98cd62b828f3c1071e253c7634a8f1ca3cb0d3c1a680dea3c716042d84df7813637da8f0c04f00f9477e3228cc50c1542e6045808921714776044808f08b9476e045808f0a8d47668ca8e02a3af16fc1cd85da9983056c0aa8cc0a3ab1e343aa51d38bf61baa8e8c1f12009473e3878606a2fb0eb48be51cd8aa61d0a8e3c4d109aa1f4a8bcc5c1044e17726bec1bd0fa533563889178907f08bc41f41a9835a06a409691c699670b8c8434279849e09e23c0c78119aa35f465951cb8736134c27951c98d1219128e3c08b0069471633084910aa6227285cc0c3019a42e28dac08f2369470e06180cf05a94706096816f035543660b790d8a28342cc8a051bb81ba46ea8dfc2a504c546160639184a37b07140a650f985d243e2772c0d91dc946ee06582d4a3730b9417e51b7838e1f4a8dac37b006946ce157826aa3630e1c20f51af8636072c0a65181a23a380c8c051ad8566090a8d5c4f902254476171911c9fa73f4c62386c4a1b7157c26f816f21b646a68af8546a1b7157c86d8543084205bc74051a782d6150a7a6cf4d0845465e36391970d8120fe72d919b107d469638791950dd520fe09682fc8c5f20fc31751a386f2466a8d0c11f0dd545261f191489c071c44701468d8c921a34131519f8bba1b9c2df85c105fe46760968034a3370b9c1748034a2fb0e6c8be519585d6465279cc0551e71466626b90daa32f11f4260519585da00d28c9c47b0981464600b88dea31b0ad41214d9380c6364a8bec13722e1446688c90a8a2eb0c0417f82e3064945c688782ff05ce00d28b7c3391be1449609b8300a233070c0d350ff8ad63fda87cc7d30349436e2af85408d9f07ac06f809b0d9d436626f8542a16f137421050b38e1a180a5a4cba5169205044e5505582e2151a812c6b70e75406e1bc83d4a01f12ac25e90b29ffb16dc3164f5d868e3d72639c61118e53dbe30e861915653d76172813705fa0e3c28f91249d4f0c9417d4e338b0a448a717c581209538b633b87309c4345c44384d538aca1cc2259c5650d2e1cea251c4b30946037a40dc81b1c951d0e376874298bb04dc54a438f85ca0e3a62ad17b1c5d3106165836e97871acc7294bbb8e1a1bac2d6c5c50b592ede336839d1eb92cde8248034965f0e5c2794b2b899e13cc28a8b2780b60ebc019823095fb05046d1438f868e0e3a295c4cd0a550e3e1c78137224a0bf23e0c7c10fc9136626c85c520812b8634791230d823d4c35f4ad181ea1ab414e8e529573183c56f452b8dfa05042954a95864a0bf2295c56f0a5526ce1928e8290a7100c365452b89f614aa21ad02508691b6618f8afc871f1b641c790ff15b91b6636c838f15c120161e386048db30d1c2b489b310a605841c78ab9100a29ac32886ef0db22aec2a78ad08db30cfc38d900f10b620744218abb0db22b42402c651178620145db852115292ae67d6852115c6186c55549b38ad22ae2429c17122ea26ca382c70510a52c8e2a690d91c652bf609b82fc937f125444e49ab966e193c32a8651167120c686d8846871f0d1c4d58521071e395c336864d0ad60d4487f81370a2e44640b08b23106230a456c854d137e1bbc57549bf95b22c9c59589bf10262bf2593c33f10ee207478f8acc9063)))) (q (q (q (ReplayFast.packedGroup 6 0x11ec36148dd8e36237247cc24f156d23de6a38d7091e3141427e86ea91db14242868ec491d303ac787427391d209cc1378d3291d334bc1388db091c3157c8d348dd8e3a1c7c5c648d9a162363a469c8d31b2a10bc69348d3886210ac69246d181de1b4446448cd803e0f4a465c5871f9d2326215921c918b0a8c3b348c1836e3a143c887a5028a3f340b34741868215543a048bb8682373245cc1c7066d22ce0e4853502f522c607e844f232522a645488b103be07644fa48b19536075c4fe48a9935a269c0ed899a914b04840bb489986820ce450a46098cba2c3a2cfc1df0c12167a447c33f0682282a42dc04f00f51e76080807e8e7f198c71e868b24b23f7c35f856d0b4e1cfa25bc66b0b761a3c38384b70c01116626790408643154c4df41a38dca1b8490f4195892a168a010d273064e065442d80210642440c22c89790c3e184c4a38975074245620cad2730346065442d85cf21de1e7243bc33b049e0aec6a8479d8112022c0d288b111a6444c4c14195832a1e7222cc85b21de008410e84588f3b04dc4584195824e1c7442d929900420c843768551067a058c877891710ee1e740ca888d111e024c471488fa1de234a446c67112c1216e01090ed11e100868849103004106a671f8ea51c6d00860d180210352223c44c8cdf111a2294469885b118a22e446588c1119a093c19d84051b1522966cb88dc90b7229466f8ccf06421bb447b885b1086234c47188a912e624ec44f898e915323a447c8de711b122360d4888f1132337c47188b10346023c04588e911f22364446816303ae10146f1489f849e238244cc08d22f223fa447c66b253206a40d1808f011a337c877889f111e222445c88c1119a22cc12784051bf6224c46481df11760d2c64e48938cd641ca447ccdf0346023c045889314ce24544478907080a058c6f181d920e62442449ccdf0346023c044889911da024c4548893127a10146aa81d920e624e2454c1a30112022c0b1824f1a7e22a40ec907312fd23b649a824f12c5226666f808d0116238449a889902c6376c0ec907312bd23860478089011a022c0498d571a8610140b1893c913f337c044808d113e23144ae890f012624dc6a681d9132506a60478089035219b42b3845a914b337c1a08343067a24c480e890683530c8425688a5128e18740d48972914b12b44708321123e23b42458cdf03460084376808f011a022c30b861d0352232c4c6893b114a45e444e816303b2263c6f186291bb506a6336896080430084044802d003200ac2a5910312e206a4462854f0a9a230448f88c89297153c2a68943123e252a4b8c5550aa243d448f8970930723e494c88f092ff0c840468985253245e44bf860f130525862b383a723b9244e2a6910a91ff35b419048f792c2244c53341a38346033406181fd03ea159488347c3867237ca0d1cc9d241e00ac80e80190462327490981a3203a483c10e8cdf2206264422c41a3819a030c0d1856103ed116694c83210dda23a447c88ff11b2234c12788f70c3e0cec4708c3511c610143e1854f0d56116280ed01d064143b68768320906f101432988370a513fc63368ff09877033c066835a896f0344016868f1dde1afc25b83d08f7f023c0468c3a8c5f1b8c373860084f309e4127862f0f7d42ae32d90aa891b0f9c246432192061c14190927399be2362190c321019e03347c14d758112022c0d280cd018607f42b28fdc99c3034406691030a3e145c2cb4321864232724bbc555067a1c7c0ed8df2926f24dc1278976993b337c6f24c9b9a9635d264ccc9b19c232641378c9c99c309c41398ce09b9b15546e64f85819e033413a835a9e97345c2e88d208883033c061844099d73c0c1dd4cdf811a022c7c2486d90da3d2c5234c9b9936337c13b8ceaa08f1c1c2e19272875719c41d550158ce2176a3a3c567074e1d1c8294d638e36194c2ab884897171c1c8234a198062137480a8d630a81285e50c8b8b0aaa285a50cc5510a9a286294cc08d011e3e9294bc25d01024a56149929381f6029a113c5c1044e414a948c71b0c9e442a7bbc58d1eed4a3e39786bea51b01dc1b7528b9b2e09d2944c75300dd4a1e105920ca50b16547e751e789761b1a349c69323cd4a0e12e826104614966331868b0d7e496436052818d32191293fc1cf0b2d49f638f83391cb949ee1598ec90482084c17d52798a0239f293bc3870a72109a442d015110a150213cc33b04f149d610b8264a4e31bac3058ec524e149ce34c86009f2f00747cb527185660c44120526f80a202b2936cf1b1d820b9c17d516b8ce608b48b5526b8ce617728ecd1d9006949a638386990c05499e28e83aea4c303b407880f519b548d607686b324693cbe7978f30a4b33d4c7ef4639831e010407280950cc218e2832c05320c9441626691048a7f14fc19b51798b8645e26a3d26124b2351a932c6710bc5498e2b484f28d131a248035261831e351a92fc29b24bb17ac9154cbb88e632ea78cc2b104d5377e23c83d69aa33c6471b4d499a92062c0c18d509a9335240c78dde9aeb35d4691525b803e01ea6bacd81030a35d26a3cd4f0306351a92cc18b1bb9495e92a8aed15f218345795255a4aa2bac3098ae6a4ab183c30c8af0a4a700f40385251805a0eba927c21704c549362408bbea497085c74b4f2f9e5e0afa924c65b0cae) (ReplayFast.packedGroup 6 0x8861508d2b0532347411084628c4318842f282468c4302c46ab8d1d1d82188468b4d578532340a4bfc0211aae25fc68d4d5785320a8468e8d2b021211f47a14d03855a346a4c9c1051eb120f668b8f4b1079011e07f8fd900fe39d469383f91a2e348c023899295370f6c1f683d306f2348211ec0210bd617a46918f711a550026004800b047915fe69580dd019211a4239847508de349c6918d291a4a0f341e38a9b0b8645e45c9857f098d2a6e2c68c3291db06cc5684221810a17f4691806501c2032c06380c901860884648810301fe34cc6938d151a3a1194359829904de394c0da8a9b1a510886102821d0bfa348c2f280e1019600f41f3807320221d4c3aa875b1a4a1edc47687a70f96347414c826f2106088416086271e961acc1bd8d2708761082476c1091a4e23b423284691a4617f469548ed820a34540848d2701c2031c01e85e5010a23b46918d0309ea355c1508d2b0bea17ec18a8d111b9b13e441c4315862a054c08e91a09aaf017c439882d1a2206c4689831520f523b60828d150212349c07080cb007a017c04285fd1a560a841f78873105a2adc68881b51aae179410e87530eb63b9c41d88ed1a3217f469583ef0d52188c8098f4a91db081414f823888c7040464881051a2a042469380c91b9a34644768463048523b60808c910212349c0828d151b9a34640648ddb1a4623b41214ddb820a34540808c9102b206cc042805f0212349c07083e5002213e49298d290ea620b4150891491db040464881091a4e041468a8dcd1a32084c10a8033019623c41ec446388c611942338d251a4634a4476922e9b9b021414f893710e536c60ac8d95829634426c7c29904de3cbc79d82508ba313d427c85d09b1706ec0dc81b51a22344c7fd8d149ae31fcc4bc8e491c6a348c2f283e7077d35b615c848b03a20fe40854d578a1e34a26aac3f51a4d351e68f8eed1a2d350e313826a9a7f003c11c4d3380ce040406f4d0587ca169c6934cfb85360a7c68e8f491a35333e49b90a2995f0e047304b8d86fa4222568cd1f061e344254dc1af036606c46888d130a06046c0a649858d5a2452404c3dd1a42013c1ed807c8feb03fc8518c91137e00f455b4621807a40422e8c1531a2114d6104821305fd0f7e00e8033042a084c1fc88f107a2032c03d41c388e214d469440f58ad2417a023c373137e1194010862107be174468e80f50d6626142f58d19056a011c1dc81c30906349446488090721070e07f80671eb2037c68881c32015011e2e8804706e61fd43f883911a4a1ff43ae87fb107626fc55b8c910c420f7c2418d1d0d662a6c3114ab781de01ca54dc5e71a5617ac68c82b500d61ff43ae80212012324407f90c6930b26141dd43df9a3e1884155836d03820f7a310ce711a420dcc4df8d2b03aa179c84086a91a3a1fec03b883b1e9618843898d1f06da45d2533c0f50d66127a4dfc3e507ba32444c9ce711a41263e13782c0931b0c3c68f49859ffe188a4c1cc9f1a2d25d61ed83e312e925fe15689798616347a4bace7d1a4525ce19980cb055e09f445682db0c4e1a74353867f1a5525c60428cae92c7346c83b8d128f53040c3d483db0ed91ea635582a308e617bc3d485ef08e63c0c3d783bb12c3004c021495f81ea0a8c1f28cba92bb348421d909c8f5703c40da82668a6b11ac2328d251a4e023c3d54319887634820bfc17f1a3626543da87e10d02189c3158d250a7a30ca0bfc485039e019c157909b066a03fc29d8d1503663444287817f1ff241ec29a83190136493a299c0af0bd226543da87e11276189c3158d250a6630ca49ec6ab0bd2008414d80630402002c0098005040e346c157826504d609b419a82c11a261f247818757210201cc6918c91127a34a423a81b9127124f603682af090a073c3d5909b1a4e03fc2348ad10362345249dc6ab0bd20a6c33f42678d5617a414d8939010a020c0058d1b1a263a3411c8335055e09b43da82670fc2189c34049398536018c43e876f1ca60804103882104da346c34082df1d2e189c1998846918b17a43bf88c48a6706bc05e844b09160fdc8518d15036206d449c43f788fe01b435585e90536426c68d8207132a3a343da8ee704de1f843a98d170d02189c791843b1a4240241fb8c90889702f469381d51a46112c29949399a5214f46894533870211fc3558c39084e10a4313849b1f4e2084406444b9a4e0754691838100da17a405e81af00420a6c2258d13036e06e46888d290a1e14e4299922f029a054400d8303234a08ec2e187b522be203c2148f50889714f469481bb1a22112c68f493788d224d623389319a5620e639c8d288eff00040058e468ae7021c231876683ab1dfc68285e707c60a74356846503aa15cc1dd41d58d5a0a742f383e308ca07541df8573a2721fea0eac6ad053a179c23287a906e634840098007001a1ab414e80f50efe0b0419f826d0bce0f8c232806518ee31e43ab87af107201cc11c8623192234642e7865f009e3d5c68b826f1a3611343138cfb0fc21fbc3b888071ea2127c2a981d50ae622423bfc5e7053a1ab4232877f0f89247e0e58f88922f06bc48b8d151ec6046c0a88d130372140c69449178362337468949158e7234aa488c0210d521aac6938d1d05522192487c5ef06e611cc1e0409b813606b2483c66d222923fe06f8f1d1f9e)) (q (ReplayFast.packedGroup 6 0x3c230847508d211cc2108d291a4e348c2508e671f4108d64c682348aef17dc2ff86ea85db103414bc3271a8502c60588d2b08e6179404183e7122e1d1211ac02f0481005600a8297005e09044bc80148177051c7439202816f0f944048c90816317d48e9401581620a5c08680310036008c014802f001e3464151829b053e34ac68e8d1b0fe2349c00a8cf51a66345464880b7064e0bc419a8d13017609944568f451a2e1ce4352803d1a521cd42cd8235023e137c688842702b2349479891d5148d08d62f280bf01621bac7f18d2307ca40446858d25085214c205dcd19054634ac41c8d19053e346c1518d2b0c7e349431380b7066a344c193829b1a3a00a400a802319ea34543f88d27017e02ec086859b0a4e291c3c9880110461034205857706ee42c405cc4f52026348a05bcd19053634740078029052e00546998c91004633d468a80df0fe2349c14f8d1b054634ac05f80b1006200bc1358e970c7a0b341ad82ed1c061ce43de86991a52047c2318d1123ee348a00acd19054634ac2418d25090e348c1bb84891a52008c3f88d27053e346c14d8d1d017e02ec05c80b7052e0434017869d04ca09ac13e8327066a345c68982030a4e291c3c78793002a208c01e85791922166c11a47f1854634ac007847d19f51ef639a863d0dd51ec639d86df0c851eb640f857c8f173f7c19246bb861a245a2c5c5e9054608e43da87e11bb50ffe387823f0c0500962e38679006600bc00780251a22054c2c583cf0e1a0f1c7629140804b11a407985c70bca19e4019806107fe009468c82a7042217fc5c48d1b010a0a84354876f105a208440386810c4e18ac692847f2132108426b842912ea126a012c3ff01e608040158025001e0a8c35d8085010e346c69282a5041611fc68b8d3301be32440828d150472056477387531e611aee151806108d203cc100800f0ede1ef44108d1f05520d9c1ad83270d0a1a9c16b826d04b6094468d43ff805600940dd81b31a5234542428cf487ef11a4239846f1a4e348c692808f10c90e461f7807086e7348c2f38d2306e611941ed83bb1e06202c354886e839b023c0078481239206be1548d328313121c00782ab004234ca078c29b01e206cc10182390f5a1ec476c87f1103e0624694846712da166c4b880871a36349431f8e7d186613d429285768313121c2809279195a0f446928d2106e20e420c3c2b700ce003c080836700420b7434a80de81330aac789405d810a09bc7294011801e0a5c14e8d331a39003e008805d001e0fbc693405d801e349c02e846707fd017604c80119922004469183f900b9026635d81c11a2a003c69380f3013237cc68c81af18ee31e40e787671a520a6c2cd81cb038e07346888d13212a01d43ac875d0f4a230440781e70312061c43786af1cb903ce07780f31e1d08d60238d14813317940088d23013232441fc80111a46036c063925b07a502662f280111a4606bc06d80990f160f4c83483791a4a3484043803f0ed502666f98d19046a07341fb80988f17004469181af07e6348401f876b0d77020c74640118022072c6884011802213e41ffc1cf1a5100460078d270382345407984651be6346403181af018e004464881c71a26020c1ff86bb0fee3c0c1df83db00fd1aee1ff800f1a4e070468a81cf1a52166c2328df31a3206bc14d8d1d0d760f6c3fc83be8d77003c69381c11a2a119407980110f3a32421ffcdf30bd63462007c00f19220ffc0078c9100bb031c03f400f801e03ac723400f801e348c1f381cd00ba0fde76f8074801f003c0e6c1c1039634540ac8d10801f0fd40e68d25010e37cc68c81cf1a52003c0d780db01a603341fb8d2b0d763bec798806f1a42345c01b800520260de4732870d09fa17942f986eb10fa4434178829f1a3a42fc68d46bb9be6346403181af01b6031c3a987590ef61e2c86687a5053e0a6c68e81c10396071c04c86bb1a2a344468984c7212a149c2cc816903ce0ce46a841cd87ea0732261c2a3118907361c08df31a32073c06d80d920d239f474485e5039a348401f83ed00e61d4c77389951a36130c61990cf09ae05cc797c21704d5130e2e1863f0c05003e06d80c71cc234ac0e78d2908e211b46918d250702003c1ed83ed20d2348421d918523de130a007ce611a5602cc0e78d2908e2348c007875308da3494039803f07ea34840e6ce7d0876144c8c2400f9dce1e2c3bd80bf1be6346479785e5132a08e468d8201001e073468881c1039e3454694885d08da13d469283f51cf907360d780db01b207140e68d131a5211b469283810c7e3cee1358427064e3eca797c77b0382072c0e381cf1a2a344484a8d2910ba11b427a922f1a493c7607880ed1e1f34540238c9080bb06bc0e581c7039e344484a805d1a5102660e081cb038e345404c8d109be725e46f94ea592f20902746c1c71a2539c62b084f29cc311cc23a846908de348c6948d271a4a0fd493c4e47838234526fdc4f9077d37ce06c85350481026604c8d128a670c0c12043f780be0a8c2f4887d105a0014944423d80da008406f909b052e0acc1548d1b1a3234740428207047a08e4076910d0f6a14cc3f083ef1f4e349c31583f71a49376e15184610d092e4e29c8b9324ed355e1088d1b0412345c27a8033005600941508d2b044239ec69484f91a4617f4231c48707b1) (ReplayFast.packedGroup 6 0x6c08e811f1a4e044c7118c90822708d468e811f1a4e00c408e83d109b613d41e980631a22043400785011a5206ec0a38e850226056468a90a30b5e131c2608fab03ed044e78e85e500c6344400a8d071a3215dc2fe81211a56344c23a8112846b047c6938031023a0f4c1e880230052003c11a810910ca02647a3857e823f00c408e83d1023e08ee2808d28823f03cc018811d07a617941e884db09ea018c6888015021a06ec2338f0d010600246898d19024215da08ec11f1d0a1d641fc8c910476346408e8d1d07e64024690411d805e003c11a82a7023908ee1fc8c91023e3a143ac87831db20f6c00a823b052e34740598234852f0f6c00a8143828601ca11dcdab0287001411b411f80c63444018800f028602f40dd81b3036e34a468a8d13008e04840918c91023e346428083d904763f8c851823d847a34aa11dc2351a3a005401883d90bca3f8c11d8d2b0f6a1ab43dd411f8566047a0a1c3db00c6344400a810d0062008c0148147028613d41fc83d9192217940ac901307ea345468f8d211a4e33d401f80f3126e347414b86b31a321dac2fe830b0d8a24b214bc77f10f508d615480631a22005408680230052003c06f88651a6603840828d27192234540ac81b3028618c474280010eb20e4208fc0290046003c06f80631a2200bc0dd81b3036e34a468a8d131c8604842bb8242823b0fdc69585fd048502c67308d2a80c7018c058811b856e34aa058c06301620aa468e40b180c6037408f811d006200bc11a8d190162348c2bb83d902920912058c2351a323c7414b8c911a3e046c689811d023e0054017830f0162091214bc06301923ef211ac23500c6005414b8d2908ea17a478e897106570abc68d43299e3a17bc4538d1703aa1ea469342979e3a0054018801b005e0a5c234847308de17dc6938d231a4a17942878fa11f4632bc1ed8d2119221aac804883d0eb61f2c41d82c11e82188a14bc235052d0bb61ed8766852f3c74133423580c60374064811b1a2600540118029015e02f40dc81b11a52345473d8047056634ac6488d1902ce348c1f38cba82cf003c11e40638236344c01880230052003c11a8d1902ce037c07082ed1a560a5c69283291a46018c68a81071326347419581b91a52143c1e883db08950cae0148023001e059c06f80631a2a428c1768d2b13263474356846901c208d468c811b1a26020c195893880c70a5c69282ed1a5608d403185f70af203062e1926880c7046c68981b106560a5c69282ed1a5600a4011800f02ce037c07082351a32018c0418015021a00c401780c10ede1e4441089710d0e346c3138f3a86570bb469582350bd23462194c2971a4a0bb469580290046003c0b380df01c208d468c80630236344c041811f002a00c42f78473080e34540d8876f0652208439986270d0d0a5e1768d2b0052008c007816701be038411a8d1900c6046c6898083002a0434017846f0656348c2f784071a2a06c4060876f065225c43c888211a52346c52382970d0d101e070804721460dd64df8cbb19210cae1768d2b08de00a4011800f02ce037c07082351a32018c08d8d13023e047400a803106560f641e885e50e0e0f6c37585c31222350434281b1109634543d78993047224f468e432b85da34ac23780290046003c0b380df01c208d468c80630236344c041811d002a13d47338d290372149c3d680c08653020c43d8303123d0bb60148023001e059c06f80e1046a3464031811b1a26020c08f811d002a0434018802f0e6a1ce43758d2903720bb4692846d219a149c060876f0ee21f143c8881f1db22004523857d064e13d4194826b1a3625c476985e506061a941ad86a706ba0b2c1628d1c8653189c2e1840d08c60ddc69142ed8c761cca0b3c2351a32102c1768d1b0236344c08f81671a46121423f84871a5215246928d2b0372149c315837515ad059e3408d27046a346420582ed1a36081c23080630236344c0418015021a31dc63c84091a5612242418d291a4a06e429380b706ee03043fb877110fa1e4478188010bda17c45238167240610342038329065613dc31488568813081c230811b1a26005400d80430bde1ed44b887fd03721024694837709023492340c40b05da346c23080cb046a346408d8d13002a00a423c8f6b08f6348c6958d290bde06e44b8440b846a046c08f80f30bfe349c23d84770a92344c0798d2708ee349423d8d290a4e11e469586051a3203cc69384791a4617bc56a42ed85da1aec68f42ed88c208d468c80630236344c0418015003603043b787f70ee21e4476c8f0310020bb4695840b08fe11dc6918d270bde2584204c46101960eec42a84088817046c6898083002a118411a8d1900c603043c8877110020bb469587f71e06032c086801b005e34941ba826b064e291c694848508f6348c69385ef06ee3cf41dd840999220f6c03d43759a4a34ac2308083002a018c3b888010fee3c0c3b788210c4e335c1ba85271a52121423d8d231a4e17bc1bb86810776124c204437588c200c400d840d08160ddc1ba84291a4634841f983ae85db1184086802f090e12242418d231a5234942938a4706ee0bb2399c427084215742a1463d8c761ccc37545ff804600a400780e101e6037c23e8d268bef047408d847508e611bc6948d231a4a399c9174579823a046c01880230052))) (q (q (ReplayFast.packedGroup 6 0x1860898d19030e0c0c0578d23001234a411d81131a32004c68980631a22018400a802f12e221f468d8203066a0b7c83b8d17217e09b41ae8ed11a3908ee2f78914830f00246948915022634640578d23002a17bc43d811d815e348c0898d190bde19e40048d290026344c0188085010e23d468d8d25090214f4213864119cd04360118029001e038407980df08f6349a004c02f0012346415985330012346415980631a2206ec0578d2309f2004c689812302420054086802f1f1e1e143fe811d1e1a0214043800d1a3634941e083350bca35841248641062e1baa08ec02f023a05b62f282428013061c11d8d1d015e348c0b68d2b0bde0aa40318d11037613e400a810d023a00247864187847634740b6856d0606347c1b3878a82db08ec68e80631a2206ec0578d2309f2004c6898015021a003c15585ff028a3c340c383031a2a0dac082835b02da07d20a2c0131a2600c40178085010e346c0a28d24830f08ec68e82ab0bfe018c68881bb015e348c27c8015021a3bdc0ac9237030e324211ec5ef008508ee78e80631a2206ec0578d2309f200540e1c5eb00850516241863f04d605d42134043a03248a41e040138086004c69580631a22020c0578d23002a008c014800f055617fc0a280df1a6604140848c911a2a349c0ac8465235620e20a2c0131a56018c68881b7010602bc6918061002a1184241848908fa1dc46928d291a4e1ff40a24043802634ac0318d11036e020c0578d2300c2005468e8f1d03861dc43fe80430906122423e8d251a52349c0a2c37709f202dc1dc40439a3a3c740318d11036e0054041806103861dc441187691e0e051468f83030086004c69587391a5208ec68d81131a32081c0578d2300c6344427c80131a5606dc00a8031001e15f42bd85250a4e3494213841f0c4e18d412a832706b60da468a87310b3610f4693423b815e348c0318d11002634ac68e87391a5213e478e81b7002a020c03081c30ee2208c018857d0a4a149c692863f084d070e0098d2b015e348c0b4c4711071051668e8043022634640578d2300c634440118029001e051423084650386037c8518c9110b234520a2cd1d1e3a004c69580631a2206dc04180af1a4600540868dcd1e19010e08d8013822634640318d11036e02bc69180150bde11cc12280af1a46044c68c85ef00c6344408680230052003c0a2801301c203cc78e80df1a4e347423d84771a3e34a469283671f0621b2009c0af1a4611cc0898d190bde018c68881b70106018400a876f0ee23b643fe823b02d2347419480431922004c00283c102823b320b4c0631a22044c68c8d1f015e348c23981b7002a020c03087710ffa1dbc41087690f1a05142f7810d0062003c1b3835b064e1a1434381690d4e189c29288c719220b7470780cb1a4e109c79e8d24847702bc691847300c634440db80150106044c68c85ef10f505160578d2308e6044c68c85ef00c634440db8083002a0c0c43d811d815e348c0318d11021a008c014800f01c203cc06f8d2708f611dc6948d011a49044e01780b185663a92057c23b192204742f281130606018c6888015006208f468c8d1f016202bc0dd81b3036e04f46948d151a2612141b490771a36081c11c8ee70ea601d41ed8f98816308f468c80310052008c00d80631a22044c00a811d0bca02c411d8c91048a0c0c0078d1f028a34741b3835b05e2219469380f300c225c468d90771a26049404184db10fa1d9c3b7820307b6208468b897307a105160318d111a3e08ec64880b1023a179400a810d00623c7414b848705da0da468a81591a0e3a140a284f507a20f6c3bf876685db047414b85f30bf2121c00a8f1d0162179411d8c9112e2346c0898245060600c400d8023005200bc007835b20ee382c68983d101060bb214bcf1d0162099c695424585520abc68e8d1b1e3a25c211ec113060600bc84b423b87f2006c03e40b1803602c464880b387f201f2058c46100c634440118029001e02c40ac8e611a2a34ac15b8ccf01bd02c611d80b3017a118408e85e500c6344400a810d006201d41ed83d109ea05147428d071a3217f4058423b847624dc693423b8062118408680bd00c634443a9877b028a13d47e8411f804600a47a9411d806204741e9811f1aa908d673d823c823f00c408e83d9023e08ea0a3c03f01e61b4424d8d2508521b4a08fc0f3006204741e980631a2206ec233811f07f2324208fc031023a0f4c1ed83d909ea018c6888015021a047c0a28ef71d0a00046c1411f806204741e983db07b2136c089830300c6344400a800f02b20fcc68f8d151a4200fc0a38d19023e34ac3b583691dc20adc042835b024a0cd468d4147805e091208ec1130606018c6888015021a00c400d802f01ba032c230848508fe11e424382491a5234946938d2b1a3206ec04380f31a3e047477b811f07aa01ec4c58c9102b2345208fc3db07f2130c648411d88f2349c07980631a22018423084851a5206ec00a847f1a4a021c4168753022600c427a814107aa0fcc1fc8d2120023242089c0631a22018400a810d0062044c230848508fe11e42438d291a4a349c69581bb010e03cc3b88f0d101e13d408e83d507b60fcc69086a91191047608984851a52018c6888461037611e469380f3002a11fc692808700c21dbc41084871a56179435486848227) (ReplayFast.packedGroup 6 0x32441f3803d08c20024007901100e634943a984810fe634a41df8dfb15a21742027c0111a560034648800f0546004c7a38d1b00c626547738753009e348c2398046809f00346488a9b001a3244039803f1a420de41f983d280270a8c010800d1922003c06e84610026011c6918865090a11fc6938d291a4a1aa41f785730b1606e41038d131a360cd485f82031a2d011e1f3898880270034031401180420034648800f00260aac69380df01e6121c2418d231a4a3cf43fd8ed90d42404401e8d1721c234644ca8d1b0d3a42fc19a83331159003607885e5001a00440bf8d1c802302c400680f10bca02cc69180111a560084033800f08ca0f8c08d82b501be120c05b8d2510160ddc675400d81e2004469581891a3217ec2fa81011a3a040c69380b31a460f8c23285e5001e0034688814314ce202c78183bf09ea0c52006c1891a32040468e81031a4e02cc69183e308ca038407885e500ca011c68a8067001206cc0d88a671016201c78183bb02260efc00683771a4220b4692804f1aae46d20d8c0111a56040c69380471a2a166c41c41898166348c0818d2707c611940808d1d01c203c42f280471a2a0a6c0d8824481e302cc69180471a2a03c468c85eb0312038408081031a3a349c122829b08ca0f8c0d8c14322ba48aa0c4c0b31a4603c468c85eb002234ac01080471a2a019c00781890236347400982ab0476349c06f8d2508ca0f8c24483771a520eec734886e823702cc0088d2b0042019c007811b01be11f40578d268237004408d41898166348c0788d190bd605fc68e86b3016105fe0598d23002234ac01080471a2a019c0078013055608ec69380df1a4a03cc23283e309120ddc69483bb0b363c0c40584992162013c73940f1802234ac0238d15056a091c871918d21aa23b468d801d1a2e39cc04280b31a460194070810102063474693829904de11945e140b3802234ac07880b31a320f7c8c640b3802234ac0c48d1d02fe040c69386b30166345c0238d15036220343e5880b0f5e03c40648f1d090e003c14d8203131e0b1416082371a360d7413683031ada33241ad83d707a60ccc8bf41b181e2004469581891a3a05fc0818d270d663c7424381af07f20f4a0d7c3790702348469283e9119103c60d78d1b002234ac0c48d1d0bfa34642fc85e502fe040c6938021008e345400482551a2235b468f81b101e2345a0d8c067009a082c01a82f31fad06be0088d2b031234742fe8d19053617940bf81031a4e1acc78e89950f5e1f244c78d1701670134059417f802234ac243802100ce003c3af40118022179c69185e91a3217940bf80c907be090a0bfc0110bca179c69185e91a320fe403d907f1199004600880b19fb2349a008c0111a46075468e879d0022348c0ea8d1d07c61aa407980471a2a0ff4690811306e63c0c694880b039a232469240118cf2004423c8d270d5202c468e80471a2a121469484791a4e166c0bf8af115be4a3c2d8417f88fe349423c8d2701960f14735885b1e96115c8589159157902c6008847f1a4a021c0238d15090a34a40da84791a4e166c35480f308c2032c33c82b9053a1b1457888fb078a127442d90b08023004468c8535016100460088d2908ea00840238d15001e1eac0d78d1c8023008400880471a2a003c14b80bd0362344c488817e852f0a5c68e8f1d1cc2099a14bc021001e06ba12ac0091e22347a122c29b08ca0f8c2f58a6710163c0c3d78fa88477120c1558d328287011c68a80090b363c9c694411388ca0f747bc40b7808e345423284891a5220242cd8a66815f348c68c829b01e611840ea8d2b090612246928d29016e4974004800f036a06ec68a8d11008e02bc64892030ff61ff476c875d0226050a02ecd2b091234a403280f308c208241088d171a360a6411d86b300b908ee0a28d8a830f34743598f1d090e11fc6958d25048608241088d171fd6346a0a2c1bb15a1047e65683ef0a023484917803f1a4a047468e86b30da104764bc8c9282270c0c0a5410d8b7a1782075d0cb1a2502be004800f013313d40a64063992201860758d151e3a34740798d27001e347c1b687c680870a9c75240298cd20a52011c3f11a4200fc01083db08f201b400780df10ca12840708d1d1e4601cc31387530fde24ea00ac7391a5211c4691846d1a4a3454648815907ea12fc21d8d2107da26a2009c1090131002601880af1a46004c689812102460024230847308e211ac6958d291a4a14f431e84268013005469580091071005608e80091a52008c0098d13005234747ad8d27015e348c0898d190bde043403080631a22005402181b31a2a011c1ba4029815e348c0898d190bde0024694811d021a01840318d11002a008c014804303663454023900d1922257c693411d80c2044c68c80af1a46047415b8d2b0bde0aa41578d1d1a3607544ca8d270f6a1ff4868890f1a4a398c690411d8236004c68980091a5214f4692852500c2044c68c80af1a4617bc3ff862b065501860048d2900c203cc78e8d27023e3472030c0af1a46018c68884f5022634640048d290026344c011802900c206cc68a80470b521ce46488d2b023a4034693895f1a3a430c1b58c14823b16a406480dd1cee0d340b78d5e80c3044c68c80af1a46018415482af056e347468d8d2b010a081c2f7910c80c301840a2811d1a55)) (q (ReplayFast.packedGroup 6 0x38402f80091dce002c4168065036e08dc7698d130402346c86582df033a0a0c398400b810a020c0058d1b1a26220411b400184aa344400380e1001a324402f8c7718f2017468e80b706ba00043a987590eb602e43d287cb1a2a0afc16281b311d2079c32d882d0aaa0d0c0418d448003001c070800d192201bc05a8001016502e61b48d1e816f017468e82551a22001c0068c91013202cc0dd81b31a52345485180b50ea61d74773880f016e348c4af8914816f001c12a8d110366345485181bb1a5206dc68980cb018a030c0068c910012390c05b80b91a4226140a340b980b60de401a82011cfe08e428685e51f0d02de00382551a2206cc68a90a3037634a40068c9107d632b469040b5800e095468881b31a2a428c0dd8d2901c20034648900100ea34844df8cad1a4502ce02e8d1d04aa344400380e101960034648805f105a1fdc7668d930ea61ebc00284f500ea08e41ed83b30bca0f5c691409984aa344400380e1001a32440428083016a346c68988810f65017612a8d11000e03840068c91020a34540d987b31a3e0c0c1b3803f010a020c4b1403f84aa344400381051a2a06cc0848d2701c2032c0068c9100be20b47668753000600fc03a8ef71a420f9405c404f8412001c064824080270034648803f000e03840068c910012003c058806f2146004a023c2091719004600380e10385001e0038d230022011c242804f1a51011e0038d23001a3244008805d1a22011c00781b71a26022c03681bb046a34a202ec05d0012003c0a6405d8022011c0038d2300da0034648800f00ba34440db81bb1a2634a4045823480bb001c2838d22802302646938047000e348c036801100ba346414d800d19223c7400780b71a3602cc690803f07d602ec3b540b3816e346c02380071a4601b4008805d1a320a6c0068c911e3a017c007837901661fdc05dc0871a4a11fc84d40b3816e346c0038d2300da003c84d80b30132349c02380071a46004402e8d191e3a121c23f8d2b1a4a1ab404380bb07aa179449c40bb8022017468c829b1e3a0034648805f008e001c691847f1a4a021c3b887e10132349c2438d2b0d5a394c13680dd016e346c341862709fa141493a40b78132349c02380071a46004402e8d19053600346488f1d00be02144b890d70fee17944108757016234841bc80b320d2311c6928d2b0c561ab434140b3801a324404c8d270eae02c4690800707e6348a058c03f07d62ada04cc099000e348c0368479001e00843af40af8366345204ccd2b000e348c23c8047001a059c6484047800e348c036800f1cc234ac0238d2908ce11b46938d25056e3be2023ce611229001e004800f008e02f40578099000d01961818009001e04f46ca4047801a32440088f1d00ba346414d85eb008d018e004800f09ea04fc0314007815e01a4032846b08e234940038d2880cb004402e8d1905363c740e1400780ca349c23d800d1922003c77c800707b60f8468283190981001e008805d1a320a6c0068c911e3a32ec69582b10bd6346c4ca87b51dce1ff43a983bd000e36aa057c01100ba346414d800d19223c7405785e5016234ac0b48046816302bc2f2800d1922004402e8d191a220194693829b1e3a003c65d8473047a005c4b884f91a3634a423d909a815f3444008805d1a320a6c0068c911e3a017c0578d2b0bde11cc11e88f510fa21ec416800502824a22057c01100ba34640068c910bd623d443a883880cb0ec4008805d1a320a6c0068c911e3a003c4af80af07ca119469580651a36023415880df00d23444058888300be20b43fb876b1f261d4c3d7800500ea050411b406580ba34640068c910022257c69583b1015e0adc03280b11a223f240458d13037220e2058c1bb1071019602e8d19040e0214232800d19220f94008829b1e3a017c004800f105a1fdc7c987530f5e13d403a82370282018e0a68d1080bb0acc035800f00ba349c77c8d2500ca018c691406580ba349c035800f08f20192031c05d1a4e01ac00780631a5211ec032c02101bd018e02e8d2700d600440068c91001e008406f847d1a56179c14e8879009f013c68f405d80d6004415c800d1922003c01083ef01be018c0c38d2303aa34ac02e8489090609246948d250606051456884f90176480c00187fd0eba0092031c00d19220fbc00886b309160ae40318d230bfa0f143628ab280c71794230800d19220fbc00886b31e3a003c0ea8d2b0912120c34d8d291a4a3cf43fd8f030f96202c533886f0b3234540fe835d246a0b1c68d826d0899018614c898e8023004468e404f8d7606ec6884037855a3b04149402587ca2ada009cdb11a29004600885e500ca0044010800f0bd217ac6958d2305561f8a008c01111e6347c008806d00d6181406a873906ce448c16e4011802234ac010800f004a346400982a901bd009602780111a5600840068c91001e3d0c23080251a4618bc01b8d2708ee11ec4bf8d251a5202c47608d1700c2018a058c00d1922021c1f3814500c21d1201bc00d19220f9c010800901e6018c68b8ec104121c3c5c68d21022600fc3fe875d156d009623082a700420024007886507960f3c1e28d27016200dc740823f004902c60068c91054e008400788651a4e0fbc35480f3156e1d6c3ae883b101e189424f87130b32148a027c04f00cb047468c4063801a) (ReplayFast.packedGroup 6 0x7245048339140d072619f833b1425070e1a1833d160d06ee03691a2837305dc0be81c90a8106de67f842d19f906d64b38dce812302441398daf04ee36e20d8cfd707a106be1598fb0815703e4055419d8e3e48420cbc45f0aba109c22b418996f6077c5b7418788ee107a0bfc05700a606aa0b6c1c103f605a6064835a8233046470e41678cd21cc20acc2e319662cda0a3c66f1955051681f822d0051050e08b8178827b03e402880a6823f0bf46e4811d85d2053a08dcfd707a9044e116803f8e5e00fc83182fe82173e7c38c40f389be137472d40f19c6e1d441b140eb81d6183430a8aac81d72abc30d8ae6817f184457540038006249405f861d0c2e319205fc925017e31b2074c58311c102fe2e7892518e502f6019826304d20ac422440bb882e3ee205cc66f120d02de017801b046102d6026807c81671c7c19e910a816340fc2ef40af8cd2097414940998cda3932031c13300c5021e337902c810b265c2ef40758752009a037c5bb07490196878920e80c708ac82d40618ade2c8a02ecdc91b12055c67b404f839226f2023cc7d18fe065a021c54f0ca6101421a9104807f0e6c1d684f122e100a633985e0804b0fec9314015806a172c1308014804704e4815905a802b105c7e14013845604e417f4011806a38ec1cb9262801f03148948107241a116a006c0fd0149002e32d867b0b7209e2004c2b7218d001e07d80530152395c7844005854e3b0490982d48007226c60588a11825000600483030016346412a8d110002001c0018ec11a2e0884681400380120c0c0058d1904aa34440068c91000a34540ac8001017e001c0708d1d02160a7414c80031a56346c6918e350c4217942fd8d252006449c4ae40098016346412a8d11001a32440028d1502b2000400380e10012003c0098d1d0532000c68d8d2304220f9c03a80110ea6078c68940138016346400082551a22001c0098d1b0442345c10480428027002c68c82551a22003464880051a2a056400380e10012003c10880111a263bd401e8d171dda09f49024011866a432c16f87d30abe026a005cd1f00220954688800d1922001468a8159000e03840058d171e621d543d38001053634741b382d704da087a008c2551a22003464880051a2a056400380e10016345c798875d101e00041518d2b018a1fc469386a707de21bc41c400b80020a6c68e8367053e346c1518d2b000e032413e820b05ae1a2c13240058002001c0828d1d0532346c14e8d2b0536346405f82551a22003464880031a4600143a98dcd1ae1001600381051a3a000c6918001053634643fa8d468007000414c8d1b053a34ac14d8d1912f23922000c0070002333c000800d004a001c085800b1a4a34540028d2304aa34440648c910022346400187530ef63b9c00984bb0972008c00a8d2a802739f483484f50bca34fc42e400b88de11b449840039a2a004468c82551a2200346488159004a001c085800b0002001469180e100de004c1fa80031a4239942ba85e509ea341c742885c8023002c00380c913060954688800d192205640128d1d0016001c07080c9001e3cc43a987b70052004468d40298eb61f2c3a987ef004a34740058001000a348c00380e11c6a39242f28d2b0d560b04136844d0c4e19fa012c001000e0324007810907ee24d4693400b80020c0c4bc8d19126e09546888007001a324469390a30212345442c8d1c800b11cc23889308003000468c82551a22001c064800d1922003c00281591a3e34541858eed01d1001612a8d11001602bc00580b50eb61f2c3a987f304aa34440dd8d29036e344c0008d19000a00fc68e8007214600941888317009e348c0238d1700ba346c108833505be00a46b0405d800e03844c28060808f001c85180c9018a030c0048209008e34840b68112809f001c85182551a2206ec69481b71a260034648811f1c8615da012c007001602d43a987b704aa34440db8d1300023464002803f1a3a0384064800d1922002400780251a3600446a34025a19607b483b4011840a363a005c0011a32001412a8d11000e03840068c9100be3b34001803d0c62345c181804e800b00240078085010e020c68d8d251a26084419a82df1ac21f4c33485370e61000612a8d11000e0384064800d1922002400780011a2e080c00287530eb21edc77387a5046e0c0c68f800b00ba34746c78d1b00220d741b48d15036623a44398181010603aa008c00d1922003c0008d170406001c07080c9000a1d4c77382370606002c3db805d1a3a363c68d823904aa344404c90771de606dc689400b84aa34440008d17040600143a98ee7046e347c00380e1001a324402f815900ca34544168369001500160008d17001a324401e82551a22001c070806f00e6056468a83ef2145000612a8d11000e03140068c91001200040ac8d15214602cc3a980b11a4200143da87af1db21ff40088085010e346c9438d2480230034648800704aa34440ac8d15214602c469080e100be1fdc4b680631a5232b469183e51f220092002c00704aa34440068c910002056468a90a301661d4c0588d2100b6001440381051a3a038411c82370bca01940a080111a46099c35981af07e6311c6954005801a32440588d21000e031406180090402001401a802506f2348a059c00d1922095468880011a3e056468a8369000e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c48e80690a2625140a08dc309de0dc21c3c06900ce0e1c2778cf31c0222521c3c06900ce1e0444a437181aa034c8dc835a862f32f41f08da686131c2c89742c189a20e7401342bf8dea1bdc49042b586760cf450642b1956a2bb43088af285331b9c37186e90c0e461c317428580b63fba140c33b067a282a129c6430c920ac49274251855e0f2a121c087039108ce1198308841b19c41d38567105d079635f86c11f8e032406e84c11e49072e6348c6b1d3631d20e4c1c91ede22ac57541c995f2228c55a41c587224a0a0d2c539090246c2095c04d041204ac9198e730192435417b80c300ce0dd40988034825708240d2804d0255069677681a4837f186455041b59c7613ca0d9ccd523b10696104804d00ce0bf41718241019e0ad431783c32335063e375818d89be137401a418b870e32ca0c1c967036a34ec2188dd882ab01dc73a836e82772be453982bb154504ae91882428243196424a86b50cf23f7c2b6859c823f153c2dc867b106d043e06d841e81f3154c60f40ed976228e40ed8bfc81cf169c25f40e3862e16c2053c3f3148615546114097838e3fca038c0c701b6131a02fca050c1e280202ecbd90aae28ca020c41b0491001617e82e9000a3ae401bc1cb0295001602f91b91b123724087807103a2001404480f9006e387c75c830105fa014c04b8f7f04da0a0408f8e1b1bde3d8467b805d01da00ec14c8c8d191e3b2470982071eca1d4c3aa875b0f6e3b6c3e5825104a604ac16082bf067a193c0c68f34806f001402f8f09060100161808d891aba01040388dc9021e017c8dc800504da0bf417492071bde062c01b8e1f01ce029a01bc0712372001475c8287006e0482002c0712372038c70f8105000a04860e0836b05520d6c171870b0635038e8dc80e301cb082c74b40e39aba3624038805f2372386c071818b1bde481c09082fc81c709c40738d890082372408780a7812a1d8c3bb812b1cea017204bc05f00a604ec05240719b123724703815500be46e418082fd0dd21b8c0388d5d0112014c09d80a7023e37bc0c1899a80e306cc0aa810f191a323c020818f01ca04ac3d0877706ba1d8c3d18095012e18e40f2826d0392154c21e8e5c80bf46e402f82fd05d204447b0805f1c0e362467b815b05fa0ba418091b9022201c40714111834a06b42af91b681c746e475c83011d92384c02f8e071b1233dc0ad803b05fa0ba40c0813b037e387c7b287551db604ac08781111b9237bc0e2907b1f8a3df202fc0e300bd01c609d81bf00e20dba0dfc053050a3fbc0548671000d04ee8dc80c9018e03ec07c8eb91f01047e45283bd01a615741dc919a80bf33dc08f8eb919ba017a08fcd8919ee00ec1808eb9030246e46e4805d021e01c409587790eb23b247098f652142387a038c2fd05d23ae40f4814b00e23722071ce75060101c618080711cea33da038cd89021e0c0475c8181007604ac3bc875906d6387c7b28ec91c25017e17e82e91d7236240df8eb92372439c0348d891bde0444041803b00be0bf41748301041a0604095877300e2038407180ed1aba387c0298285000a42fc01a8e131c360dc439e40719b1200ec0c08def022204ac3bc87591d72439c09d82fd060201c42258e2707c238a4283811e8897016c0dd844587ce38a221ec10f01ce010409587770ec60254138924b1c3506fe0ad814b037e381a21dc109098d10e637186e70c05087e2668163043d10d60be817b1c2e048c01880db07a61442197d08f0fae205c19786db109d10a63ea923a881b1c241bc83c107a5102e07f876c88130064928440783823e2a1fec6e70dca052409243f78f3e2a721fac5551ee50fce2a9855714a50fc64528ea102ed0fae2c689870e120f960e38f8a87bf48fc27943dd8a6215021edd1170a063fe483843d789ae16347bb89870e1206847fc8511222e1a6479143cf8d163dda1e5c6e30dd23cba1e0c59521490efe37386e30dd2085c6b08f190c0506e60dc8546877b04840be40438ade125402142458b860912131c10704c50a767e0829c817f185405f43bb864635d21dcc41314310c9e0178326876719d475943b18b4a22c21d4c567165d0e961679226873f198c70441a18ab640f209ec1a102790e463328fba87031c2494243778cc61a221bac02d21750dce330843886c71c7436443358aca1a5a195c6630d190ca63769028864f006c86d43199b5a2b8218bc55920410c562df908c85d70bac82443118c3a3b3a187c379070613ca027c53d009d0bb602b8eb685bf01541bd8445075d0b760d79122858f0b1c0ec81df14490b1e4d189cc858b183c60442b78db60cba159c1db0e810aae2b38e6e832b154c0ca42a78cde3f6a14ece59071d0a5e169866b23cd09e62648e4484ef16447e742738cda32aa135c2e11d61099e2a881631c41098e23e800884c313448158f9484ab164c12a81c70a89092606f85910d3a092412ac72f0f6109262a285411fda1b941a3835120ee192a123c58f11c1091634c90070c9619a4662423d8b86171c1354091812209cc698423b820a07f211cd21905f508de0b1833d03ae1dd43ca923a846b139c39842218282320210fc405103618b2108c2e32301081638f87c2821b199408642038b1a135c82642018d721cc20fdc4d1082e221427941e78e0e161c0f1c6a10e7507561cf9264839b) (ReplayFast.packedGroup 6 0x2d5a1e5d1230589088e2b6912304450ede32f865116310e1e258866d204d0dde2e191de86e3005490d856d03a3183c0e8436ba29e0722184c66725010a4e33a80a305250bc65ad861916b906960d28bb083230abc9008191249508067dc8201073d099e347826685b7183c5ed42c783a6077435f42bd85c21bdc426429b8c1e2aba133c7070b860ddc61c819124e1088e3078bac83bb005c3858f530e75069630c8bb2833f2df45c186191709064637091b1034a3efa0b9c33b06722c220adc6590cba3012040c5590b021b9436f85410c76034a00ac223057a088c040815b0e3600540cf819118221bfc0b94191833e1c6c4ed822301021c8c36b87210e4a0ca43a781910e161c245ac8eb117d5067e38d8c030e36276c11184d10ab60204279838d03ba056c36687210daa416c10e85d3106a219c38a8c110a3e145c8b98355104a0a6c5f58b5902a207e40cf40158446156c81a815b04461344881855b010213cc00a837b034216042c685230dfe099a00ac017075e48940ba8014857f183c58b42bd8046056a0c8c15b02e7005c268855b09e6440c10691cb075a2d1417880350dd605d48af40818446056c01182230102147c09b851702b60d5437f910309a20b94375813103ba07e40ad871b029a0a8c4ed8beb0536320c0a0835116b10206093822309a207740ad81731c5e488c0b080810e461c6c390872503210206111855b20d602020b9c1730a450a8e00b8fe485370b1c5fd426785ca0df20c8cbaf182228dc4ed81d7032105ce111815b0046005c4c381730ab6163479b8709220613441728bbb222e0d44771408183ba2a4c133815b05ca088c14d80810b860a7e26886ea8103005c14d808104ce056c66f82e5044649542de8c2b045208bc0c7429b8102099c111870724aa04863328caa8103020437f8ab481032ad455982671352005c111815b036e337c1728aa502420ae415d8a6501024144115822502ea3d9c0c7412182b60d4453b86d70e4a0d7c3f387e90fd61f443a5882b1d620484553851b155509fe34c8d6a81a7160439d406380c6034a133c71b1561088e38e8aa88403172490a41dd868e056a0e9c66323f907468918b7e836f199c759419f8282320a0adc71f150903d63a685a281a7005c65a904b04b60632062c699224101ce6be81ac80d30d042a88e2080cf005c099919c807b06dc6504017802e00f41918923007b24044458067024e00f4475806911aa38fc434878900e644cc0ae81d9026e22ba033c067002e0d9c033888b002e0dac6b2406d845a19cc4934067a32200f448080670916005c036831d11aa1bdc71f886910560fec475851501a615542a680c481a7239447589011116168c41481d90ade031645788e7026e03d2036c03d00ce0fec06240679202464403383a111de183c4798dad0c3223f2033d19100da019c20040c5802e034c06283bd027f07dc1b740d786e20bfa06ac13720721ba49314095930208c2041c33d04cd01ae835838e80d30d2c00b40398ab6417a00bc88b232214748c88515002e236c47581df01a603140fe8039070e464406b8137004a239403484d100d5005e46d88eb03be034c06281fd00720f2c1c38073026e23947228869105601a427c80170b4101a6036806722ae336200bc3cb11d6236c0ef807311ca391443587ed007204fc06980c503fa01a400b806708ca13e413c872b06ca498492f40738a2a4642035c59709f2332a034c039070e236c06980c500d6019c01e88eb03fa077c6688157026e35da01ec51d232100e646d80392322077c1844039879600f4379871510d21e24035806900ce00e465f806d1b6a005c06980c51b3e05740fe87c7007616646db8ab701de11941f9403d85b623ca01cc2db11e601b40348067007217ac6634039a322236c20d81df11d6074c0ee81d1057e01b4034815b007201cc01e80831ace0be46d940838a320edc4724073802e01cc3aa87a707960afc03680690c1e17ac6b382f9044636ca01cc8eb0796236c379871510d61fb41c38181002e01b40348083007203540cf80950bd634e204ac0730eaa1d8415e8095067e0d7a0cfc06d00d217ac6d940d5857e0e1c17c900480730afc034803d0072000417c8d2e810723ac1c385650bd60e1c15f801701aa031403680691ace0be40cf8db31b3a00f4041876b05360a7c1518dbf1b76375c100827e88370f2c379871510d21e2400b80d3018a01b4034815d02be00ec2f58da703fa1f1c2d485991ba637540778467156e0fce3ae880f0c26127a1e5c9010a4246421c3d1910a2a236c8c8851d0a42222c472913f120222bc0f7ce45068207ba1b8c6e909e50b6e00b82db11bd0c2628e88ea85b70b6c290890085b736b4383912d05b623f210fc5b5043d0b6e30c88ee852b028c33a8294857f0afc445427f84fe0b6a15fc37101a6031415f851d03f90afe1b8892311b601a40338d651b8a145428e813711d6077c6d182bf12de050427c892f19f21cdc89742bf80d223ac0ef8da31b8a0e1c18482bf0e2a21a44158921116a13e476143878282230c1a08df086e3248c46d801712ae0dc41c683bd117a22541a081d7070e37c448e43bd826e22dc9314387802e47e41c3833f121247c47e5822d12a2183c4a64387802e01b403583610fce218c8e787150de625421b8c309070e034c06281fd112a)) (q (ReplayFast.packedGroup 6 0x21243f288a906c1162666181b88b0f073c853835a8a7728c42a98a2a8933110c00a8bb317fe0fd451d444989e6035c26a84d30456089401a43db8b1a0f6a076cdf10c3203b2221c89909322dba21fc5b124863e2a218c44907a2411a20bc4170c9e300a217c29905f910b691f85828857147c0fc44298196036c0fa415b82b6130c5ec409b9e5e0a42008c011068e04dc04d40a18a76161a04dc01101361bfc0508323116e10a2050c137014107a60f4842f085a10ac6ac442f9c4a10c46ad403d807a329c2158431194907a66ae8e2b085e389a050c09b002215a405084d109aa07a48db81a683d3004404d80a109c60da41de40a18ad21cc493180a1035a0154144906c8143498c91f85691fba07b405081ab03d235f42c8854483d31bfc7ef8545226a1a7435085871d3e3ab2050c1ed0e623c041b483008137004404d81370141078e2c091e3087e0682050c5690e62199c7ee80a10b12498c291845308861c240d581ad233207b40f48d7d21261bac74f85450e1216540f145898ad21cc405084d109aa01cc229916c80e701cc0d540a18ad207c48e881a708a61144279853b1945026e2b487310136028433b81370a4615a439884cf24c648f48b291b7233218d47bb4587834246da145c569051502862b487310cd2026c23480a10e12148a234c1370ad2148c145d1991eee120c66140a1826e15a405081ab035a06f46be90930b42443a050d109002204dc90985690e6219a4050828b05fe03540dd829915662ad45528ab109ba319c557409b8022026c23441eb83e247449318f3921be328c8f180c9018e032c0f544698ad21cc433b813723a211a437086e324c640e47cb8055046111a66bc834d08d2161c2c0858888d31cec234869d0ba116262c481ea813700446bc81f10ad21cc409b91d1034e026c145910f01aa0b7c2a291b70b0e0682008cab300223f6c2f8829d0be619dc1a98351026e416c64f80c101d517ce00881c90dfe0b9409b85a120b517c628f81c888cf00546038b1517ce2fcc5ec833f0dea153c885416f89a238ba008c1c90dfe15a409b86d90a2e1cc4326851f0bca1bbc2f5856d223214ec214801108ce2a12008c01500222ec45d18905175100460b080150bde00440b78553120a22440ef89dc8853442409b8e591d2a0ea47ca853282df2d344e881df0851004609b8161221200545c18b77138e2d1c482881316ea2de474a83a902de004473f85328bdf2dec4eb8b5317ca17b691d87cf04d517ae37f85cf1f1517965be8bab17f217945aa8be713b217a60ef8eb504d5172e5be85cb180517965be83391755172e6028bab16aa21dc58a44658e4e195c2618b83182611945ad417382e62dbc19f8b028b5b04dc2e541eb8ad21cc47ee85ad03d6471c0d345d18b3207ac06f80fd2009173e0e391008b5b15a427985a9200a069c229805524721f4a2d2d109026e15a42c385810b1216941ab81eb0a4e45d40d380b7236d16962b48731026e0d6c06485a50b5a172e3748a948b5b15a427985a91dfe40122d2c1370ad20c948ba82fd1f3a424c0d545a1a21204dc2b48e59045608947da80168b3b05e40a180b720b5166e1c085448afb1bfc1a9868b1c7a013c7ef83550b2e032c8dd857c836b2fe45f38a3317e60d040ed874d20c1005e00b81b4831f005c0c7418d802e06320d9c01703650bb600b82ec84c7005c1314113802e044a058c017016103ce00b80f2828b005c0a24119802e04622ccc0171cf1163e00b85ac8b17005c5dd403f802e00fa0acc01702b1160e00b8b8c8aff005c9064009802e0022008c017002115f600b88fe8af7005c8d24579802e40fa2bac01723d115ce00b86928a8b005c8f24541802e467a29ec017107d084600b82108a73005c8cd4537802e45f2251c017094514d600b900e8a67005c8b84531802e4652293c0170d9d149600b8c408a37005c37843ab802e0eaa28cc0171f6d0dd600b83748a1f005c7a2450d802e405a0f5c01703d50cd600b83348597005c16544fd802e396a27cc0171cbd037e00b80de806b005c01a44f7802e38ea278c0171c810976345825d09e1013e345903104ba1b9c36f8fb9066e013c39d44f58cde0c62278c2010e7512ce00b85811b960d5425944df8aca05948358f5c88db005423644dd9e9e2ac2264c325237109e62b782788987197432b8bde882f194432b8c0e84ab223c50f8343161109260e3817709be0fc205dc581244642dc2a24041802e19b43458e3d082e02ec02084c304aa09647a28eaf0491130e336868b082e02ec157920089431a2c8fa449f8676442a24ec55f20d5126e00b85811ade328c25e84ab23c9126619c833d143d010600b80dd0196036c02044898cbe182223cc68b0e761b8436f870b0a8641dc1cf44778cba19445ee43db8e120f6a23ac0170e160d6425940818d16034c04086e10e160e7c83b922288e70aec4bb447192460722237c30d244111b60eb8f3488d73fb42a24469802e036c9218e7888cf0ce4549446597620ce400a8e3f10c221ac6f887d720461fb40768e3716360d7c12582b921e507462c081d088b716d422d4461802e30ec570445b85c21bec7c6923a889b082c1cf444b8dce0b9c74b839e887b183c18c8a34856f15444388f0b02c6448c2b682b700d1106e00a912307e62c5c604867911f10fce891873b0e16) (ReplayFast.packedGroup 6 0x3b4519805d01de2fcc26885812446448c0d081611802100c2dc83730c6503be20284cd02c638c429740ed8ac2260404c849b03e204dc0f581a709aa46da035c2a700d5013e326801120e63ebc65580ed0912013c23b40ed802219346558faf20e62f643308653162a300c027c04f0e120972035c56900d500ee01d89a88107448c2b6808281d3058c80f40ab82e60a9c221403b956a00ec07481810022057c54980ef007603a400881d7068202ac076870902ba04a433786510cba32ac7d7825d17b903b61a082490c9a32ac7d780ec815703a41a081d701de1bb401d8011002a2fe405582b904462c540e98c030caa3cd2111c34105ca1bb400880150cde32ac7d78bf317b209e45f384cf1de2074c2d98c030ca610143968dd104963d7a077cab501d2060401d801101de057e422853a81df1bb40748181088600ec0088015155a03bc0af8b091752197c0ec82231121057e0eb815d82520edc244856720d504a637680151e6903be55686ed01d20604221803b002200544c0856701de2ea45d181d90cba088c90d40ef802226042b3855b155a1bb40748181088600ec00a81d701da03bc23b8f3481df0e04384868b1c7a1cec0e7850f03a503b60eb82490cba2f5c5e9827917a902ae0088cb70b3e1bcc2b69123180100ee07480110076155c20b80e9007600442ab818101320174076858122460b6a040c853034100ee19a85130ac203a40c0801113020954040809920e641ac24482b712b225545d98b1d17de2f849208c1103ae16dc05584d1244616040118161237a448c1a881a1015a064c6068b5d080639f43cc879b02820dcc3c388031a7218cc0af815d086e0ed4126803b01de04a484840ab98222f845f7818117ee1334202838702c20d44055814116b90e1e40a852e81570b9442392210066109469d80ab1b510ade28985611302060412a80990912119483582491746024c15b84d12446008c1a891bd015a2d241928d34856f0d445d78ba7174610145a4860f175a448c660832522f6371a124c6ef08d9020619a82b701d22e14078851317de060412a8011070e020426892230b0217b48918b5d0e1609221c3c0e9170a03c42898bef163a060412a801117ee13341c38c1108d2105e04c8be0870f144c5f78bf7099a2e143778011002a0e1c20b82670e16303422d8b5c856f144c074818104aa0cd421882b7002111a640d8de688cf1f7c36e42b78dde005442488611c8a183c5d28b7717d20adc383868f01a62f8a232c499162110c62618010866b144c07480151756301c5f383410dea442c0b2c561206503a60088165066a03a42188a3b146614ec336843c886303a41f9c42b00210cd6881894b128d03a60b289f70022152c4c085130e5604dc884906b013210c47ae83350b5a03a4279916502c20fcc5c285ed17dd0fce3958e3f10c21f5c91d8b750a9e07460e88b7881d303a45ae4335a2121192074c099221216b45a6854f16a2183c0748581066a0fca218c5130e4e00445d58c0717ce3914233885f096616043e68b7d08ea09ac5aa441b8ada106a0b2c165002227dc215c569026e41ac4c08731071e19b42348523099e13cc91f8303a36e45920b2c4310606144c2b08011002a26040b28a3b14660954505924508e10596008856113020c0c09b906b0b5a059404c9263076e45940b084df0a260c0c0b9852b0bda10aa295c015248e2fba261c489070e0eda24cc0150e862c7220bc68b0cc602041c3873b0323064410041658022059428991eb082d10c600885611302144c00a8431147628cc516825514161bd4238c65f221510c600885611302144c884906b01322c7c26f8173086211962d28474886300549238b5c885700545c2874316ed105e00a8bab180e2f9c58a86f5067e442a1b5ce990db63ac218fc1630a5500461b5801083c70d2c5aa41cb83c60d2c0e541e386960c1c2ab854b0e6217c45a6834709a2488c2c081a103c643140cc8026860f0d2c50740f182c2058c0788bf68443133c2c5419f8d621abc15940ed8aa2155c5ea4011952603b40e483070a3e1bbc00a80110682067c1fa8bfc833f0d0400a819f1555004600889f682b71c1c2c786ea81db03b40088c051466105c215822102b60aac92442218a3e2fe44ec81d70a2e2f9c1a0801507ea321c1aa831f02a208845aa441781da10c45fc8c07002228cc602801500060d9420b827f24910d962aa81db0dda0d0419488bb0fda1acc1b24431980e00445198341180a00542b0851317ce276437a81d7196e0aec58a8e6f02b6017488540ed81da11c2183c64d1f5e130a0cfc1db0aaa067a178c9d717ca2d4c0eb8afc833f195c3778f3481db03b418f81c881e3134491140ed802203b428b851f0bca2a4c221819f0dde110c00a80f10b42072c0c481a587ea2aaa0cfc65717062fb45fe89dd0bd22d6a0c4ca31134217a451640f1888600544e3819f03123cd2076c011088603c40768c07175628cc5fc8e5116a903b622186ef08ca0bc40d280ed0931072e507855516a5067e50a855516f503c62e885670022110c2898e6f0006067c0f384310b96072c17881a505c20c1c30c89df14762c740eb824f057603c2218c69908610c1e6098bed060e27722f8ca0f0aa22d422e8c01102b6072428b851f0bca14ec37784430b422a4a29dc53b0aae15545eb45a1802a))) (q (q (ReplayFast.packedGroup 6 0x5620afc0b30e2607244ff8151172e0cf438f85550e861454621415193fe02ac545871f06960182059c71301660722070c531036502ce1a58add0302038438986ed05c6057c0a88c270166184c4be86591792295c2398b3481672e5c52c8b3918ca198437980b28303152c52085550a9a0e740fd8a4c82bf030482386990b86091466283c308fe15dc5c980c482a3159c28a839d03f605443098bc914ae314c61f815d83b609e20a8ca5902532e5c62180e918ad038601082e3002649540609047047e13dc2bb40ab8c9e2ba204dc0610e362ba2030c365153900ee12780ee802300448a7803a809f13b417e4041842e09a2008c011008200ec030851f00d6156c4c082550dfe0b940118261108a013c17f81f9015a049c532809b0dde2a4c00a8aab07ea27da04dc53b175628cc5fc8bd90107076c023c093008d018601d851700c2010401d86ff00220b941aa815f00d616740418e8f1062139482d40838cc615f2030c03b0a2e00440208981009e158415380610dde27dc549801506820692030c1b51755010601d87051526004401d86ff010609dc1f5809b155a057c0948a851f1615b405580610cda395c020815d01c1026e37f868f05ba47b2030c01100761bfc0af8083025206040308aad09120fac542815104ee156c26886ef0156005404d81f901c20fc42a3915f19861bac17a83f505e106067c5868b0cc60d6c06482a923261b0a04dca850ab604dc8548161030217ba041c03b02be2ab400880830a2e00ea041c0ab150a020c04d8569026e161c2f5418194ee26a42f48aa682e71a2c331819082bf147c01d409b93ee026c55440838b0e448a030c011007601840a3808282bb1bbc00a8aab11522ac42aa8651112104a62c981c7110d03c68918ce10631038650f8189141d020e02e82a70cde26042b38a85010613b48b940838dde02ac00a846113ee020c23b80e1174e0fd45f840e193ee145c04dc1630dde005453b8aa7155e133422d40838d163f7c0e7835b055e0802030c09b18062eac00882a71466020c5fc81db007619bc4a7831916fa1bfc422898119562f645f9913b02c610140fc80611bc62f9c45984348137004401d866f0d163f7c2b68bab054e28cc055808317f2076c5be8cab17e6058c1974083802201762b08980807701741a3803a80bb0044422805c810315bc2668ea280bb01740418b1d013628ec5f0809301022ffc2aa8b850676301c01d80110696277c0f18b5d03b22fdc0b1881303262fbc3cd81d11086379c608409b81020fca041c05d01022ffc603803b0022051c153834b208621145ae80150dde2e145fb8a3b17c219740418c0d067a058c1a7923b02f61f6c3ee8843103a026a041c2670105026e4ad8bf71e3e2fbc2cd80e117c21974167866f04da25544ac835d0d4e16d42508c111e9a10147fe86331bda14b4150867d0ae20b0a040c05d170a301c01d80110ac20d2c4c08b5d163a0b840948a3b01e20cec2898bef0ac202648358be11822155c12780ef06622fdc3ed85811086020202ec03b068e017404d864d02ba3ebc244415d802200ec02e809b059e21140e98476813700ec1a5805d02ba026c0af817303020044422853b033a24340e541e38ab60f5c29141cb867a0604422853b002a2d4c5a88afb1386156c811906b104e3b0c307841a833b1bb45bd8b03138e0d0c0ec837082e70044376814713022de45a8854b033a3b1a0afc09b02ba004400a815f108a10ac37b853b142a28bc0a382812215026e01d834b0135057e01d801108560c1a041c981059e19bc041409b802205cc0ae805d0856057c140809b02e605740e58551121907463458709099e1cec925820083971bdc008842b002a244c518409b8dda00545078b531386076490d856d0c1e448c5ab40838e0e1a3c89180831bc20d3426583b10135057e008803b251605740b9815f03961bdc4c0854b0165072e008866f02ba10ac21e805c82bf00444c0854b007610ac3768a0f16a6270c0af889c82e700ec1a58b4702ba2dec2a683f3142a1bdc01d8011002a271c0ec8e3f221621a41a1882b1606168c0afc66f205d057602e812902ba004401d856113020a04289834b013241ac0af817303960b840f581e317c62f4c5f584d10b02488c2ab824f03a1078e1708561130205cc111824f03c60b844ea8eb10f9e0cb2111c56120d62fd42c083ca83d728dc517824f03c713442c0922303420584201833121fa1b2a0e5c561060e072c5a68b5916a2093c2688581244607460d0816108060dcc36541739626160489182be82bf26041a592450502057c0b981d1145a2f4c5f581630aa2379c234840509960dca0e8c2e10dda005426681d102c6020c16285b7049e119a0e8c015145628dc20285b7049e21020b9c307169e2d345ac816582c61334234415f8dda00545058b11161e2c6457d8163099a392c2db82bd10310576094803b00ba285400885610a262ddc1a5809920d6271c5a38b751702155c0e881410dea1334202860f16fe448c2b684fb0a5104a600880ed007501765be805d02ca2fe4393864d0e5200ec00881e319563ebc4ec842b17e62f6471f8a3302c6218443481d90f2e20ac2d18433032501765be803b0022078c37b805d17f210ac5198555016501765be81e305c200442b08513013241ac4c08be717b2300c58a824f0676) (ReplayFast.packedGroup 6 0x2b0c5388a8f0aa60cec87d440387360b9c09443ff81da187c30e8aea81db073407643f78ace44f21f9c48d12d50b768a4844519ed053607e8f7e81db0b7430e86ed004203b41ff870706321a3c8918e330cda034c2b6814d07ed03b61f983ff068e03b21ffc3f30e2610aa1f9c61d14da06d457489ff0caa1bdc38d8343221615442ab8ad304e62af21f5c3eb06720cfc58243eb96160cec5b843e78ce23aca1eec4db09f90f5e501834314e10f2e38f871b17390ede1db8c0f0caa2c6a1dbc64f0cb62c621dac3430682298a16ec0210ae900ee170803a85b70cf419d89f085031c6c85641cd804213d20dac00714f5017e0108299079a14e2003c05f0e16001c0da8665039a0e441d082db05e106d602f81b507420a04339822d0bc50a0602f8007036a0e641d0870b00420ec416e81e506960d44197832905c608a411784f70a3a1bac2df812909e6498c2a588a905010b7602f81b50762008416e43b187420cd21ccc3a1004219ac2ba80e122a2475c23181e3231506d60da805f00420e6417882dd85c608a411782dc85b716ec01091d70bb641f411f82da873306d4003870b00be1c4c010866b23ae0b8c114822f025213dc37585d706e7005c1b8c5610a4506d602f8007036a0bc4335910f056d0af62eb82bc865b1b942c083dd01a50c461cc901483cb0c44309832c83bb16ec895837920f9065e4fa8a8302c62a62070c0210d7e0774360400780be0dc4003851505e1001e02f870b06e2133c28980210cd607341ac838106ae475c0cb8e7f01c2001c1a58515045a08441e981e50e7237fa070c3ad0bae03820cbc66b0e160dc42899151056e0e841d3840d0292092427589810696065a1b8c4cf0b764472194c33f06722982188c37306210a06796832884370c2c10d41978e720792030c0610c26482c57a406186e231bc3298c30800f008414080610d8e001c0cb42db87360b6a1c3c3a720290dd638d8af486e7193c32d8b3c86e3193c32c8c2e86bb0d7430f8a651562093c542435d9dfa29c21a4d14313510d1608b8e8e865f0cbc55043358042177c042829b8b7e0a6a197c613153d0cb671c8a70862331bc32a8b3e860f032406e84c485e30bc4389891b15650bc630f861715e10bae19d8a62825704ac2ef42dd89ee42120dac5bb0e1e00848ac83ad0736422c0da42db8b760eb40da42c7a1a63aac26242c580360eb415b815fa3ae00842ed86e50dbe057a161c71b1092358c8c142bf99360f9c1f18949197104be0979262857b138c37542b99efe0a4215bc0210bc617741d68578854302d48f085e2842313f42df8210853717040944263a3ea098c0434281896a129406f427f8c2e2b7a11acf390359073601086630d160b1a0a6cac9157a2ba45698a6d099a395202fc35100bd0186010827e80bf053402f851d0395017e0e6834b029a0184345805f135e2b740e58a8b153a2b9c574871f03be0ce43798cb7057233c4140405f8dda183c55c8a8d13622a7c577871f03be0ce4328805f046a3cd202fc1cb0cda33c415c8e5700bd0a0655e85530ca6442a13fc66f0a1e1b1a0e6c14d039614740a681cb0696018437681cd0d8a0ae47f886bf0c9a0a0456e8abd0aa609fa140c6ed0c1e08d4546927d153d09fe545927d1539017e38986ed0c1e2ae402f8a8d12ee2a7a0e6c14d0396018401081e2832307340c8833d06862c0213cc033003e08c2133c60f0cba2afa12ec24d159229043a1424d8c1e2ae411191cd157d09262678510848f221c24081fa846b183c55c8553157d088e3078aca8403135c12341cb86220a6c1888aac829b072c1a4814c83f713442ad81818372045c2a3414d80c2072c0fd82010302018438781cb03f60534100c02123ea15cc18e915283f701840e5808703f60606387802105c60c749078065016e48b42c7831b0c06473c0c08fe283f701840e5870f010e0536171831d241e48b40a6831a83df13dc37541eb83da069a0e5c0610396008409c81310b1e0b8c347837507fe04a20f1c35906ae06920e5c2e30e1e01840f1868f0396180a0f1c2e30e1e018438980210dca171c18c872f0cde45d427980b70b05074611a86ea83970c2c17e41bf89ca1baa0dac4f70af504ae0958400834b12a425d80de833f13bc200419da36e3fb40968f14832b007c1ba414d85c60c34794814c83273e5c2c14129827204a20c8c3410399062639786c083031b9428591ce82bf0bb427941518d220f1430240618e260184059c51503910186059871300c2495a04dd22f0801018638981c900c2186404d8ae3159a26d40a8834b037d05460ec81ee8137018430c8a03159a0d2c030861915c626d40108aa11c8a077c434882b20c22b6409b809a825304c401a406180c202ce38980ab8a3a0722030cadd00c22baa04dc4d105d6498c1d1839d072600d42bd85c3064d0026243800880c3018438981c924aa026c1a58a9c8137026c28a8ac8813726bc0ef82e300423914434886b10561fb40ca9061091e2af45698a6d0146470481c822b044a04a2030cadd15d627fc059925500c20c7454e88a9033e2a741a085550652026c3f6848f02a10186059834501562a740ed81f919120182055d2550cb602ac0a8c27f14d904a60c6815881672b744ff92550e260724059802102a20b8c0af89ab12d214540098567073a04a422484d10262)) (q (ReplayFast.packedGroup 6 0x4dc1c18add0a9a154c56982c115790ede215838300c204bc30c8add0aaa27fa1c1c12f0dee018430c929115d104be00a8007025e0d261d091590b7600840378229076e13dc1ff42978e0e063a097c0610c262bbc38d8015017204bc2158adf0dee008488583a10aaa084c1c3412f8c9e2bbc61a829680c302e400a80070a2a04bc1a480610ad202e400a8021026e0e0c4b489ab073a11221c1c0150172018421581370a2a2b341fd8ae30e36442c8e6854d15860e7401c8ad88693008403080150742084e09b80d524c608bc10941e58b02079c89086a30b31075609184fd014f00cc1c184f080c3106c05c801507420cd4114822f004213dc28e80a7000e1454097806122161c6c1fd40a78a96029c338834880c302e400a843700c2079411681d4886f30d48b58b20883702e4501841b0857147400a441b817209741fd871b0dee2b8c2aa910b12d20aac4d543ff8e0e1baa1dbc021076d01be117806e87f702e457a43b785320f0c29c43879406184c50042db8a9a28fa14bc64f158109760038a7e849b129c25c8544846711ec23e873a844740dc777412f8dea1bdc5b140b9802a001c3898021004a02e42b48137079611241fd8087064902e601282330cde005400387130042456c42290731956088c04386c7025e106c28a824d086e097419c842b017226ca111c0250cde00548ad8021097615140038233002a00943378515058a122c398854b108a32ac839812f083609341ff8437044609741a088290ade27ea05cc2e50171099e37486e3171210e2126c267157a194c5744233839a0092097c0070e2604ba0cec0210a8904be192806c8173143c13e88b8804b08cc00a851d052e0e3c09783b7004a106c19480b9163e145412640b98cda12b41ce8cf11e4a3afc16a4025802a147414b838f004204dc1e580251fb60d3c3368569019612a434a86c506da02e40d691c721be498a012cfdb069e15a409b85150cda04bc1c78021198600942cb854503d6424c0ce4025804213441c381a1004a10c2126c22307fe09348e68abc85970e042cd80c703da149214bc0150a3a001c3898297059619ac8fd83a10dca1b9c8a88325009e0d22165c2970466106c1658015076a2c7c0038713064a07e44548c8908790a5e00a851d002a0a5c16d422384462b2216dc01504660ed41a38b1f076e10ac16d8015087b145412e44378e3a1c6c5de860f18b50a5e335915b00420a5c2a24201840216347c543b78e3e1c6c5ca83b6870f0b4c2a242c58de60e1a097c66b004215a48fd83a1058a1b940978578886b1b9c17382e9086714648aa44318e721b12215ca8b0c1e2a321dac66d095a14542b3839d176e117c917874885970ed4165441b953a183c54f4349869213ca20bc3b5059627d2206c097038e41bc17e43ff95722b721e5c137077a0bf41bac3a3072614e2196c20109ae436468442f185f60c0409985388587019c29c82fc81f303e455d855513f108ce01085750466001c389832505850b2e19f89f08587005400380210e0e1a3c93d84390c0a180c17d82fd0786171c05b8057006909fe34786028467001c00a80210d1e0d3c0a8c34d034a1b141b382cb24f605420b7d16109e1017e1e28596802b017c178805f02de0cb40b7827f00be0ffc1c780111322157c2a582c303fe1bb41198aa5156200545328a8509ba093c19d8e10802b1bdc00a8b17093e2dfa161c56b132200420b7c3cb04fe05bc29d805f07fe27dc1198ab10dee29941a182c282df0dd40b7427f80be0ffc13f816f0ad226421ffc021039608b41ebd14b24d61b9c2df812920b909fe13f83cb8ac226440b743b78e3e1c6c5cd43878dea1bdc5b0428194de2afc5778a7d153e198414043758ace19b41d3820d22a20d26098815e84ff185c02f827f14de0d0c500427f86921bdc02f827e8693185c02f834886bb153c2a98c4e85871bb438a82c310c109fe30b827f15de29bc500871b1bd50d260038a7c865b15944c881ca81db156407642b985720a3a0b7c05f039503b636f832c80bf03b402f916b002103be06e824080bf03b400387130042004402f80ef0ad204dc0b791cb064a14f2109c22909ed05be010853722b1017e077856901da001c00885bb026e472c02f8707069a41f41208213041240e202fc1370b76001c267805f24c503be0768011070e05bc07680ef06ba0d2437b83b7002a442a1aeca65068627da02fc3ad00be11621a4c0ed0467001c53b40ef804215d407741ff83fe2c3c3298b1883ff19543308bdc82df27dc2ab8aa481df0044076c0ed22d60ffa076c1ff01de0d24076861f000e0ffc119838714fe2c840b78c29158629c455090af15b108ce076861f01de0ffc1c38b21000e29fc1ba8ac314e2280c5508557215907fe1e580ef868e10341a480070c3e03b40ff856101de07c471685bb0a2604dc53f8a7106ba2a3c4da8acd2396069c170833b0282058419887070fb241f43e8823281df03b420683490ac2187c00383ff0b7629fc57a8ac306ba2a3c1eb8a0305c2155c38381e70a262b340778ad90176025c14f440d81da187c30e8aeb070f16ec1c3434987fe45ac1a443cb81da187c0038a7f06ba2a840d48a8e86930f2c1c783ff0b760e1c076861f0dda0dd45718349158629c41eb8a0303b247121e5c0ed0c3e0f2c1ff85bb070e2c840038a7f15c6) (ReplayFast.packedGroup 6 0x1cc41cd8676859b337c13a428d851a1df42b084ad09ca147c001826305ee0b341f48078859b000c3be8561055216ec1ff42a98e6219dc22b8e7d04d501e600a8078851b000c3be85af06de0a1e08482a905b1098e7848f1682b3410c4e08b3115fe2c1c5998b2d063e283209ec1e916bd04768818cdf090501ee114839b04c5017602d84ef1fdd000e02e811d00f604f42b0914d0472000a09ec2390a4501ee02e830105f60b9c741920f0efa393c1df807b06de04f4146407b8dce1b8c1668f1b20fa00b403d405d850e01741438159045a147c0014107859e19bc8a981c108e23a2c0fb850d020e0a447b686c2850f248c291404f8dc6013a131c53908c106fe09882f703dd05660ac826322a50566143822b044a08b421381bf0cea102491f83af09ee05641bc84ef085d06fe8398225037d109e143822d084e1cbc1b781c1094e0dbc2d784a4895b22dc27944a7845608940fb80c308ca112427b82f70dd61c042914427a0e60a1c213822d094b0fa400841bf8a4641b438084711d1607042868291037e46ca213c42720da148a143c287125641cc291445d8ace1172250ce7d1c32192a24fcc2b0391126e25f83f289331914323808f05450e9634c91fe84730c8c11c411d874a047417d448f9c3243041bc8ca8891b1cbc18c441988321522131cd9704c5122635e8fe6890f015c73f86eb05da16fc118448392a6250c499890b117e227c4a34471819203640fb4439897e11c4128426b87e6004203dc26b087101e648d8c1280970c04025807900f604041b7440b881643aa23fc5af06dd016602c805b060111d618e8cdf11ad05be37286e102dd099e277847283ab453c291856104ce11d40ea447b8cee411422b44778ac241e41b485b0866b0be4279830f0dc21b941ea83d120fa037464f41d58042072419a8229045e075223ac5610e6213bc0e4839b075a176423943eda23602d48f080d684cf148c13385af06de042415482d900da0722133c46d05ba099c1f4c3ed07de0fa46794267a0360de41e88e1901ba13bc17e8eb904cd0f5e277839707ad11ce18e853320b6235a238c0c301a2131a236d11b016a0c02235c6711f5d11a606e80cb1d16233a0dfccdf05ca46e423281be88cf1b9c1c544658dce17142e3846182520bf222fd07921823f7a21ec141159d10ee21d8e1506dd109e7458e1487db33dc1f68e26844f089c3a340a189aa02821aec35d1836153461043a78aa6153c2ab8a4a844f22341d385670ce2472c7548053002e089c05280cb01fa109c7494421887a2ed42a88a2081a70d64385855906a21604069846b0906108405d803102ed116e38580d2879713441e5837b0a8d11162a8854f147d097612e8038840333941004443811243da100c709040110f62ab854f144510de2eb8ef0852f16ec14b442b8622063482a8dcb031e0e2401a441ba396035c1d6853287f7076c8b743f7844a14ca0a2c3a70071044e08990ef045a051482e91cb075a14e2177c2ef04b60fae19b88b902850946128838389fa0e0a1ebc06105f90f2e26891a9110d0f0e1a0833f133905560aa82fc87830cbc14243b98b7611621c7c1d7071d0ede898840305f50cbe1de910907360cba1d5c39b0a710a168928137050a0ef21d4c56713010e5687786730bba1b9c8b485408537414c446829b0e8d0b6e16d8a3c871f289c0ef8a52828b443c0a280290dce004a1c2d0ef07ad0cce199838480c31ba403041e59ade07921c3c66d07ed0ac619c85e88397072c158438384a20eaa175c2eb04274424109436ba2120f2a199c70907810c9e25b8574862715741dc431180620c9a128c5bf062104761998250813b0c4c08e400f813a003a1b2c55511390d263349296822743bc0894145a1de0512197c53d05e10ca64cf834313710bae8848536836b1c3437381b50a7104ae37482f50255091e0fd842101b641bc12340978dd2025c91141ef8e0e07ba160c0131f690a061d18393221e0dd429984e90a3509ae350854484bb0e7429141ef8b1e07ba0eac2f9002d06d61e6860a82ab1ba4095c3a900c1018e268858107ca488a030c2e7025201d429c4015802a018c03080b98ce608b41d085e280c3018405c8015025607541a1833b070e0554547851d071d055605c81b5025601840ea833b0c260d1c546412b802a147400a8063036a02e40378c350b7600841d09111066a1cbc11484f7002e04a417c83c3071604ac20c82c702aa10020eaca710c2629ba0dac063000e1c4c192806d0172018420b80070e260c940318015004206d41f582e5136646e474791690a7a04b40b8857903aa0cbc19f8a7083ab0c441ca81d4836b1c4c003801500c2105c19280630e56008430981b505ca26cc8dc8e8f22d214f409681710af20e54188828103ab07541e1812b071506d619482eb150504be2ca854480c710ac05c806304ba06d4031c0610172008409789b515c638fc42f87cd10220b04566916315b209ac547834900c6280a1a4c341068e2a82097c0610e521c94010861915ba26bc71f885f0f9a20441608ac922c62b4c1358a8b025e27fc031c38f00c615b41b5426b9c7e217c3e6826a8583145400a412f8c320d941a38a9c825716ec8bb84230256120c3024061858200540308613025e001c1a48a7c858304bc03081b58c3206d2097c42b025e018430c8015076e)))) (q (q (q (ReplayFast.packedGroup 6 0xdc18082fd05d20a6402c811321ca07da02cc2fd097e00441f48059081206ea01bc079000a012402784bf027204c401b82f704420ee420484a4806f04e49498079097e012417d82e7006e07b409483af11c6023c0f4403785f604e4024926d00da439401b40ef897e0b7201bc53905d200dc077400580f20014745836e800b013c25f8079027e0c04083822d00220444002410780f20bf41748301059a07040fb827907a6041a0fbc4fd23ae1cbc8e541c180f20bf41748301009212fc14c83cd00ca13f4252413f80f204fc0e082f705ce04c402784bf00f204a40f98379027a12920f9c13109de04f411c41ed879a0a620e0c04f097e01e417d81c1045a090a09fc0c3019a04fa0e0c07905f604c402484cf059a1c242434107964e08e2027c0790092013c058c7030e31013e1a5804e80cb01640dd404f809e0b4c02482cf059a166a027c07906de070402481f70186133c027920f242601941718711223e39fc09884ed08ca15e415185cd130209e2027c0790092013c27584ef132226045958300809f012403c836f03821c2405884cf03ee030c745887f03da1404199873b22463bc462382e7020e013c8338278809f013c0e541ed899e064e218851081633da47744079816201e43b28323016201e42b58fad039103f611683948163064c07e8475009202c407e82eb00f1064e03c821301fb0c8c0e4807901fa15a491f80490a2604dc035898120d6459414591b681fb01e402484cf199900c662a8031084901e61b3807881630bcc2eb80ac80f301e405882f90092416419180790092072423a866d03da1b1a056cef122fe0f7203cc0490a260da402484cf01620bcc07e8437016203f405684bf03e6012417983b9099e0be419184f30e5e176c19983f300f102b618e80b100920bcc07e822d045e02b41dc84cf03e60be4191866b23ae3f4c1438ef119ba175c00a826681fb07cc05882f905e601240c982a9044a08ac07e83af06fe45fa07ec4cf09e61cbc07e82390a0a23c47eb85cc81fb465c36386c101fa3db414842a9899e02dc593827916561cbc7888287047214144788e7f0b990a1e3608fd30e721c241244193809202c417984750e1a064c05882f905e60124267845908ea0a1c0dac4bf036a0042143c48d09e5099e55a81851409064e91f8192830b326c64a83e11a92000413381851ae507ce05882f30092133c0f985bd1de109c614381570002361c1388d84850f34f46de82711b8109ae46988d91b19099e6bf83e11b0107ce058804905e607cc19181ca847312fc13541f38b8611620f8c513009107b625a859a836b0ccc1f940b1816211d40da803f807e106a0dac32303960c8c0e4804901620c7417f82e7212e1b9c0b3c68f216504460888491092e2b0a088cae309262aea077c6e3036a0f3439c824881630c8c09c910f0092133c27782f508ea162c09e81ca809302c400180b5223601f403f804920b6006c0f681108163453c00180b10a4607c46bc85651e0a04dc1de81ad00b2354c1eb82888163000c0778765000611d4077812b2072148c09b856923a20c746a9845308a202c2077c003026e148c2b4847501de084c20d85d91aa503be00181370ad2148c0f881a723a211d418e80ef05be173c0b38f9d164d059e09b85232072416c8498581034103be09b856901aa112483280b1866a09aa017c4852241000e0018323005e0dc41f6402f805e059c275899102ce03bc01781f3010e02c20f9c16709d6000c191852301de00bc2588981164d03be0b3800308ea0c8c18e877d0ac213bc17f841b05ce072c14c837901dd059e017800308ea059c17c877d0ac213cc2698991047200420b3c00308ea00bc0278011005e000c191852308ea07cc0b3823984ce0fcc21383d106da12142d84167800600bc0f983230a4611d411c816704cf12ac25e85448473443c06b803302720bd423a81ee83e7000c191837083ab21141d740b1908a2c9a027c0b1009d03ee4db843d150102c633585c10bc1013e33585e10dce16fc07d402f809e0754058802f0006013c019801d04cd00be0ea804f005e02c61148010805f000c017801d08ea02c4008404f80060c8c02781c881df1b9c371829920fa03bc809404f8006013c23a83ad073604a423985d91251013e001832308ea013c887813d0391059e001847707e504f60428139016103ee09482fe80bb0c8c0e4404f800611d419182f906e608bc0e4400388da000c027830100ba01ee276906a80bb013c0018239093d013e02e80030cc641cc8358523009e1c6202ec34b01f6016c02e82cd00f604f40e4405d81f6017409ec7190dc613bc17e40fb80060e440e480030722147c38c8f3f097e1b8c36f82fd027213b40b3889704f21284135405d845a0722001c05d060213bc001400988ae04f2001c77d00ba1584001920f059a03ec1b781f30b5e0a1c4c880110d8a00241f942878efa017417d80fb06de16bc00183011d961b9c2b082a881f71df42b08003050e03ec4c884a481f7000c3be805d05f60a1c3738561069a0b6407d82a98bbe0aa2143c489050d0a360c18a45170e2c9460e824f02c6366202ec003051a1df42b083bf132201721dfc28d0efa0efc4498010884f0fcc70c86c4877f0efc1f443ff83d230da1dfc48908fd0a36001877d051a016c2b084ef24260bf4166853907ae) (ReplayFast.packedGroup 6 0x1e0447b888880e309e4038802482cb0bf4192800505fe1474146831f108a0c8c012415982ca2cca012c1bb004a013c0ac8065059e0c740b2cc3d172231446308a5502ca3092191c229045e13dc16c81f6863f495c17e832524420bfc18f8229045e13dc09281f6863f0d3c0bd431d95b62b3c5408a05063e2a42146c2ff05fa0c9418b8f3f063a0a340ef431d863a495a0ddca510376290218ec2fd064a00141d08390862f0d3485e4017845208bc00b83a10a4501c60ef80710dbe1132180d1cb04f10bc62028e0484a7094c514833d16e502ee0f3870701750a2e5dc828b13c10b7e88180390502148a0d7c707035e180a12ec4d104ba440c5c5812885bb07b406042678b1e47ca05dc5810ab20f9405d41079a1e19446c8407d80fa2c32057c19104ce041c057838e85b311bc0c18124850f3dec35242418d1609020ccc5810ab206642a186e1050d055658f8191185a31ac5cc8a5b18b205540b1840506c505560aa8c6a859f30b46358b9914b62da462c8b3b00763112166c6490c861a7c85e41fb848e21440fd408383f2020a143c5590b020a1a165c99911a224fc48c8965113e25ea143c287087d03b60768d6f031d0b0e791832c856b133c28a83de820f041c79a42b38ba633a42da8c70855335a48a3411f93de27844f589e313ca279c4f684cd0ade047a071c53501c5070e0fc8b0d14522d2c0e18bb8851f075c5248a551d7a293a041c083139d070e5e080b10126413a03ecaff03862cca023c07d14a207e40ab81d7008d0a3636f839e82af28445248a1d05622952000c001192e055c696428b984a2e1c5af82b1182d02f605e8b0d14522d2c5dc8bc116e610845e2803b179d0a1e2d48406810729444e089e1134a020c4f3423783f2294405e8236850b1c7c38d8b9e84cf279c1fa89a484cb27244f789c1138a273c43b89ec838307045e542238446161406d8f7c84a70d0419c8a1c846f08dc58640afa15602bc79a4251892a0aca124cc5f18b231144f4881316d1090e5d089ef17a22db462682b118c508de5148bb90162011a0e3cb0d160e270457f8a0d046e2cc20e0c1c118bd060e0e3817a821f3a5c157835b0066043a057c183138101461a48051015d09067d8873a847332c46bd8cd302ae3682119c39b025108660b390dc83e71ba4371825306f6025c20f924d01b63e2a038c6630d1601c40ef86c30dbe46fc1cf407183be061c0384049809204a20f8c5971a6d07b60d780c4830313442ad8137030107a62ad851507b5066683781992486478a0b9c68b0e120f3c0b941df8d1605ce0b9873a83af077c0eb8a5483872c1c4e082b1165907064f48b6917320ac462241019eaa482205ec0bd02022c320a1c3eb0432036642380d90285040605e81008163273c0588a2881b3036413288b88377183c1ae418383ae283208ec37501ad00f6135803d02ae060a083c11d020d064e8608ddf0d7d059e1d683aa82ab2e641278b3a82973f5c7409188825f04bc039413f862e3692097c0a9018e1f4a08ec33b067e2dca083cb0706722c32081c6e908cd04061a08a0c81df4a5414740718dbe01c205ec343067e28a2058c1d903ae2f1a03ec07d148902b62aa8c1880fb2e1c5af8c1d046e2ee200ec2e50a7202f400e407987860ca2038c6630656190a032c9ed134a278c4f289c913d227840b289c080bb1514119840f08ad012e2a2840d0b221062024c41d03f500fe38e871f171d0076373801d0a71007e14681e90282305a00ec4151f850016002804900960c7405a807f223601f406480c70202040c17f801d0036007c120814b0dd21b8c373803f0196059c1e98192807f012c00280b5223611d401f805c80970014205804b000b0d2c0028079009201c405880ad045a19cc89890ef09f20c0417d82f11bee0de437180648163365c16540ad80f2012405881c8813f0bc4112822b058501c6038800500f20cba038c00500f20a12032cf75025e1442002c1f10009016626781311cfe121c4468230800b0d2c002404f856a070c50e4005800a01e402485671f5a0164027807120d203bc04f82fd00ca459a04fc04900e241a42b38fad027204c4128809f07a6312c1128468813f159c1cb8279079202b47fb809f1fd103be2b3804f00920c0417d829b0272019403083c9087602b622a84570cea199c23d8f1680e30f34038404f99be013c13a407188ca018422c4059800a01e464e8155000a3274098825100f200142b38fad00b2004417b8131009202b4038814b07ae1c2426784870dd60bb41248675071239b404f845c815b0f5c1f940598092133c03c8e8306020bec14d910f1bca004409c86e705ce00d41eb83f30716103c21d404f8cea43a2002c049000a484c907804f05c61c447eb84cf02620084176404f809e12fc002920f0092484c01b81310022084411692990239001603c80490162001201bc4ef07e5001602784bf00f2001418091b905fa379417481f7002200dc03283e8806f01e400291b91bca0c0402782fd05d207dc0778010800b013c0028079009204e4098803700da43942bc805905ee100c09e405980da439405682fa806f013c03c84bf006e0b9417382f71bca004409481f306f20fa201bc04f000a04e4098803700f2012417d8059020e089462587091fad041e85a827907a5016602784ef047100de03c8005009e)) (q (ReplayFast.packedGroup 6 0x2e004800b22461a3c7c281cf0066054400240338066002c0049123007e0c946608126807f002c00491230b02060c019832524422a445028adb01f6058c6cd400b8066002c004804900d2001413a803f00c201ea034c049001600cc132806395ca2a045488acf05622a8a024c2cf0066002c00487071daa018c0c1801d85ae29cc57b8a91140a04ec56d824f02c637a2005c009003a0b74383869900161efc2e18048806700cc00a40618e0e098465582df030219dc09c84130a72097201fc06f074244448ac872f002e08a40df4033801200cc38385c30d321efc005803f0093001439d834f0092165c025c3c509020914673404980920a7a01fc2dd001100ce00a801d8b861a6406282cf035d002e3328cd706ee444473e40098012000c0058033130219bc839855b04922b9400e8a90806700240019256804b2bb457c89b70dde00ca005c00b0029000e8778113017208b40018325076d007e00f8004803b00940258a8080170024005801d0ab600ee4c09256803b0024005866920e60074124803b0dde00fc0048a9115ca01845b28b6716962844266856f02c601a432e865716be0ea45b6406195ca0094025c04b15b5013e0ed80b080971bbc5798acf140a16d4040401d8012002c00e803b0cd241cc136804b0c1e29f2025c2c50c4e2ae40258a89142e2a0c543815d13e5012e025871510be21ac3e687ed009e0ce40d4916f060a0d7c30c820703c21ee2027c197203e2a5a025ca9907f627ea00ec009001619a4839801c807700146f292570d16007e1a6834f034a378200ecad313fe2a2c56480e915b9002e05c822d00060c9400f82fa8013002402782750076002c79f801c804b00945b286f916d5009637d86fd18910076371884500c204ac0ab83130192031c03e400b80120b9c012801d04d2002c038804f04ea001437486e305d209842ad8cab06ea053c06b867705ea49bc123804b05a629cc07d809080930b9c37182610ab6012408e407d88d207c201dc00b0076026492b4071803a0052027c00b009e01764229256809f002c00486e30076007458f804f00ba09dc00a82e90dd2156c0dc8cc305ea020a02ec10f009f002c92b403b8012025c012c03b003b0024005844b24ad002e00482e905ce1b8c005800504ea10d428c8071045e13f41a6834f004a158c1f3801d03e2032c052805c804b026c057807d00e23f54004800b04ea02740028435050a013c5908024815f0b3c005409b802a01f6004800b04ea0ba400282e70a320e42038c00905d2002c00282e704ea146437385de80672b945628a91140a12541b24025860226da005c0090016009417b822f0066011e0a2822680674a6400e40258ce21b9c2ee400b8012009410e8033002a002c33582e90dce1b8c65591fb05963e6c27e81670206123c83c873a801700540054033804a002417482e70dce1994166857f0bb5009601280091856005437380330cd617840b39103059500ce374803b0ab6476c0b3803905ea02ba012c00905d2025c01282f70066005416584fd0ac2472a012c009012e00ec373866503e6043200fd29902ce0432004c009108a009402382fb000a09d40668057001204c403e827903320c5c118820f073e091c0384009804a011c17d8275000a0664066846902be0024235839d04f2055c1ec84af080100260668025008e0bec0af819908d20014163800904f20f640cf400981b6011c0cc802508d20b1c06682fb02be0c5c08a813104c6015c13a800504520e8427b8487017a0c84004809b03010026211811f07fe007c004415f9dae4a320abc4690a89036e92b8047004a0bec18b80cd0262015c13a82290af213dc3758015017b1cd48ff407d845207d2023c0470332009406680bd02ee036c0e0807d0cbe2114041412783f222a407d8da2810701f40fc81150322049c937828b0106070c0ab81d70126353a06dc0cd004a066402380bd2206156c09c8131002a1a2c331847900920a8c1cf85230b26097c0d286be817b495c057c2d7220604c405e8015050a2d04121807d015e0c4c1c140af824e49bc11b8a51015e0aec64540bda20601241148c2a808f057c0cc80cd108a0644093926f01b6005405e81c71686011c041415fa4ae03340cc8523074204c427682730ce2057c14d42738332148c1d08391007506660cc81d98a3a072a0ccc2cf0ac6033401981990cd640ec01d4199807614740cc40338cca41ca012c0cd063e0bf41928323004a09cc18e832924de0be408a8247006609a407d8af7158a2b945398a91140a26dc0488093049e07641b68d4c8653009400a831d8cc632aa012c845004909261248c591732058c52d407b863a26da012c07b00490c76821831d15c90c8e18f925686430d3c837431f819a0be419283b100090c0607d8af9158a2b945398a050126076463d832085fb0b3c192403b802a013c01d42cf8a3a0012146caf915e6185455a400b80162be20fac579086505de3358caa82cb1a2c0e986bf0212427a087c19101b6005401dc03b14e5036e331868b03be1b7c1cf810f0c8500ee56d8a050aa22b6c57b8a05159e2a04548803b1589002e57b8af314e62a4409d800a819b0bf4066816505fe0c94002855b09a200e4655830107420e7405b81b924ae41ac4a083cb01b605da066c08b0032022406180cd21ce37940fa8e73064a) (ReplayFast.packedGroup 6 0xc171802305fe082c115808d09ee008c00182e305fe1c2c3758259047a09f482e81d324ad008e001835101ca0026001921322e9000e001813700c1000e004870900060b9401184d70b1a0d1c021833702ea0b9466f832519ba3a0c8dc85111fae0bb2011c00305ca010c1a3802280870184028804300fb13b44c0404380060184028825b068e0c94741822d008501860018061237101ee2848ce680a30024384800305ca337c0288347066e0c9474191b907d6045c268848680a30024384800300a201861a3832480a30b9466f8e832372015c1058119112e1bac24385bd0689008e1f584c88013000c1a3800305ca337c00480231d4e05c42af8dcb066e3a440bf818f031a38bc82a8641053a10aa011c0230012156c4c08061044a01f400183252372010e03d92568047008c03e8003001226cc130870700b9008e001800906aa01f403080b702a609e4021801505ca008c1308325112e0d4c39b8cab034219dc4a0842901c6049a021c07d0012000c172804320a219a40ba81b700a208ac040405180a2416a021c0830cc6010a041c00300861a2c1a981d305aa042435f404380fa010c030408180060b9466f92830546192424c87350a7d01f600182e519be0024030822d00fa3a3c0ba84fd20f60054040855b23960be4093408180fa0054030822f0006337c00482e504520a5c81d866b0a3a0a3203ec121001101b65628af9140a2a8c572813b04a1010e76480c124ad0026004813700d900c691780428013000c018800900da0bbc03dc2e519be004c09881ee80db1324001402f9c3200ba030c9b30005013e07b814d07e5010e2318646806713340ed856f1a1a058419b824b04f61f041b0403180060b9466f83251d0646e41f58031006608b412b828304fa1b1c1aa81a5039500ce00183251d060b948dc83eb0416015c44b80d90cd61a2c66b81c51cc61afa018c003064a3a0c004822d24ad002600183251d0646e417283eb00ae225c10580d90416015c66f82330389000e019803100861044101858d0e12000c7d5832d0012001439d83c7206d010e0188033076601b400180311f5600cc0218009000a09d41f3804f00c101b600180311f5600cc1f3925680c739fc7f04043806206dc019403b82fe4512018c0330006010c031806d0086018c00180330abe0c44018803b0009017e112822b05e6063a01dd10900bd00c601d804300c600c202fc13708920e8c1c983f7006900ee02180630066000c6b7803b03ca02ec12680048077017c00180330abe00ec0214063800600cc334913680bf000c019855f229a010e01980030086017c2c680c500d9017e021805f0066000c1e082fd0e0e04dc13082de80bf000c0218707003d013e12681e48087010c02f8063000600cc2af87310c9a09d40028a81152229cc57682e10676013c57b824f026e00e41c6916506ea058481c8331043a1f6441982b2809f010c0018033093a495a021c063000609d4027804280db1c248cc858d0585018e02780030066017c100806280bf000c019855f002a41ac92b8665226d013e01980030b02013c03e8004809f000c19283c0806701ec0018009009e017c07e806d054e00ca036c0030012017c07e800524ae021c25d84a90339017e0018009009e09d409b85690086017c039806d018e1f4c0f5406d8152437c036407d9af20934651407b8006002472b8e590eca15ac002813706d60e7402f84f300e6111c0508369034d00ce00281370a2a44242b48fdb06d600cc33b844905023e741b481ac80670314019927e80e345148b2806d80a6035202fc0b7221d013e167800880931c1c8908f2b0c02073c02f4043800a04dc17585690a2a005a01fcaf9158a2b9456d8acf00862bda00fc2eb065e084c17982bc8013000c1928009054e0f02004c003003e0022018c01500c5007e19283c1026e44242b48c5d013e0c3c14c4009a4ae000c192832e80070024001801f0b1a448c0f4402984a62dcc50e83f51721007e001801f00122114001851303f20c9426787090012060c014801511ba00c41298ae5007e01b457681010092013a037c2172365013e5b98b87143a2e3c5cf81db05e100fe00a8ae504a623741928183168600fc024ca0503f2013c6ee8c8702c60fd45e2403f802a2a42014c70903be0904345803f130100260048003003f145400240098006007c0048a1b0052012400a8285020e29740388bd0805301bc00f8029000501be004801f000601bc5e88049002901be0048a1b003e000c0378049002a0a140838a5d00e331b437783f50a26318a037c0090006007c037801515f101be2dd87090d3207b466b806f0c15002600480b3000501262e1869903da42ca014c5bb20a6416417b8458801301c4481801f0b76000c0048049045a08640144071803e0b7400a406f879a1a6490b401f803e01a692b804b845a0e1200fc01f002a2be4001801f04460054024c2d714e62b945488a0502762a8c32d855503b608140b68c84803f000c28a81cb001716f494c82190721002628980038012002c00191230d1e26040e7803f06b64a2c00f403f8cde032416482af05720a4422786c2800701240058003001200fc08380690ab6012c737802480c7018c4db4069809201ec025c00b000602aa024c00b0012005401fc5c30cd21a6432282ad018100ce34c85c30095))) (q (q (ReplayFast.packedGroup 6 0x89427b86eb0b86001c09b856908920e340048015007d002e00180070e160b8c0058023a072007c130400b8006001c171870b026e15a481c801f016e00a2004c00306a2000c38582e30012393c00b822b044a03b400480070032079c001835706b244242934009805a00640f3800306ae0d64003800b001202dc011808b0fa6128c0f240238aca05fc74e82310056037a004c003000e354c00c82e305f60bfc0968133004635bc2c780088047000c003835905c60bfc0968019005a002c0f38357236e3a7401080de80171c2c011800a8033000c1a8803700ba006201bc0190eca001a00cc019026e001a00cc007002e00dc0168019054e02da00cc0070ad200b40018007002e00dc3858981003100de016925680631f4c854402d800e000c385801e805300ec0398053025d008e05b8565026e00661308073236e01c200bc0070006002e171903880131c2c22d818f0c6e086a003c00306a2000c0048017001608fc00382e309b2006200bc009005a000a004c00700060b8c00580090046448c00b82f90a063fd200bc009002e001c00580230d1e201489180030b1a0d2c719822b044a0b8c26c8029018621148c984408047001c0048017045a02ca00bc009000e000c005870b0046448c34780170dca16ec7ca805700b61b94279872f01c1008e00480070016000c38582e3223e0ee426785131f2a04e4011401780f64472004c003000e002c171911f0b8e136400c80088017002c003800305c6447c10a91ac8017001c001870b05c6005c005803105f20c6c0a484cf00fa00da018c007006214540e54031802e04c4018800b80d2002a01bc021090d002e00b800700061c2c171804300ae0be418d840d0a0613fc0a48507110e3e5424385130a2a016400580368087495c00b8043000e000c171911f03d2144c09881390a2a0a6c2bc8315006f446c2418439006d010e92b800b000d00a601a80430365005e003800305c6447c0f480171d72417417f8043005226044228381223e144c267851509d602d40088333061a0fcc82b84c10e720b440c440298006001c171911f05fe083c289870b0a2a00a48b385670cea43a42c1404387fa0d640bd402985fe41742898515016a0b040da4017800e133c0f4800305c6447c385801706b205ec1fe8009041e00a4118827900c601d40b940298702144c001921320b2145410880c3238613048334017800e144c26781e900060b8c88f8009041e005c118802380ea013402d85150369005e003851300060b8c88f85d50bae16f482c8515054212fc0c1833307fa0fcc24181f6800f000c1a880070006005c01482f900ae0d5c38582e3026221148d7802321aa08241ac81fb2246065474085970ac20c9c04a4029802e211400182e31dd6000c00b8029000e1c2c09c813104fe00842c7402980061c2c003801705c6008c024802903f6483c0238042809304e44c0866f01de139c037404391ba2c7c00a8a5100ca05540ac86ef0322010c5514047826200c633582b68053001c00182e30e16005c4659073231200a428e911a8053000c385866b09de147400883f30b4e4092011c139026238f400ec6630546074200cc0210251005e0018007027204c417184e500322e2c00b4019a4ae000c171870b000e13943758139026200842bc400780060d440034017804207ba003c01909c2138c00380210891001e00c86e5000e005c29184d1006213540be80032426008c0148309003900c634780488053005c0288002802f000c00b82e320ba0064270851d1302072200bc003002e1c2c00c800703ce0b8c28e81b10346072200bc00700460e940238023000e0e940019213064e00c2003c0090032000c38582e300c2148c26984e109c61354003822b044a11244c0814b1d02022404780c31fee13146fc40078032018426a84e309c2134426985230012000c90982e3002e01b400383b524ad001e46e819102fa148c0fc870b1faa109458f925706ae43548d7835908de06ec0108007034a01940aa86ef02b22b140218029007a09ac5148bcd0bce0fe46a5406d80460064372800900c2138403680178042005a030c06103b101b61cf925680c3224c01180190012000c171905d0ac601b4069818324260182036d29923fe0e447d2869d01e62efa018c0d3006100a63778a5111ba00a40218bc114522f345dc8bcf043e2f12021c3f5051d00c60c1801d800e0072016c30b1d71009606390c8803301b429180230006484c38582e3001239fc040803909e6009c3978eb90032004c016908700621a8c7f1868f004a0a4403b8e0f080100c689082d906b23a042cb402d80061c2c73f852300860b8c3758023242600c474f85cd029600b4012829100ee10040f18082806317240188025052201dc20081871f72020e1838e0e804b3d840a684008033000c04084f30e5e009c38580091cfe01b402182e30dd6484c11880190106170c18c8b1f0049020e001870b04f20b8c031816524ad0206001870b001239fc036852300860b8c37584eb073a0e8c11889810102170c4b48025800e0092040c04324ad01b602180030e160b8c738837d001239fc02d82310556499a030c0150039010e00180430a460e64001870b05c61bac2de804720ba0146909800700d9010e00182e30e161bac00485d71ce1008e001835100060b8c17f820b2366) (ReplayFast.packedGroup 5 0x5c38b802d001a416c00e8845247e461439f800b00610076006905b005a00141928717002e005401c884500334614018400d805a377c2458005064a1c5c00b81f90036005417a8115027204c427684ef09ca007437588451302105c45480f9027e00dc0a1803b034215b40068018807721447994037a30a0014837915f006300947c5402d800a0c9438b801703f2006c00a8001005a416c01883f309d6138c4c0803b0cda04ac36386bf1e4a1bac77282d51e420e1c31d83f1006d00ee01883f320b600140fc923f1dba1cfc0058183006f0afc4ff80338c222802018c3d503261cbc187402d85ea13bc08d83f2804b00948c9402b818e05a2011c2f3044a1c5c72c842c8013446c7b0807f0012416c17f80c701fe157c87c401b8002004200ac001002202fc0758af0802722a40888e0d19b500360168ebb14f2050456340099ec22ca403f4001800a0c94015802300360e4400082f924ca4544073801500250006002832500360e44015802308de021417980010b4e16ac7ef899108fa004a000c085045a08a4117848b0dfe001400f820d007207dc27b800d001204940b0800100f2006645489ad01ea269a000c00903f2105c4548001003203d453a8a9910262a5a00cc01913f900b653a8141152d00ae88d80b523c20212011c005064a117c00d83f30a3e001419286ff003e008c17c81310279008e002804b04aa0e44192846f041a00e404281ff22760874117822905e607dc7ea84f7024a05840c1802313ae272c4e989d113aa26ec4d080930065008e01e8b4d17ae2f544098bd28037001419286ff02ce13bc15e82fe803329ac0498aba802f001428f8324802b11f47ef4013850e3f7a007caad030a27fa005c55b09a209dc2c44009874e002c00480ac80170e9c16d40098a9a1112003c569003604d4039400380060d440048003000e002c2b5800f069642e2007c00700163eac00c80030e160b8c1a58013001e04b4099815b002a04b4171822500ce160c0c590fe802b0a5414982a51c1e13a4677400f8016001c00980a30cea000c1a5856b00121c2c8ba9075035608940de81fd0192003c082812321e63f0479740138006001c171870b0046001c09b80030696001c005856b001245d401680b706b200c2005c0090006001c00580130abe260400a80130016001c09b800306960064003870b1d7245d402f822b0b1e170c1884013801600640e6800b0012000c0038013002b0d2c04690b90e5e110a009c0150006001c171801900161c2c09b8569003e004c15a8220802b002c00480190006005489183590b2e034427a4015800e442400580170032000c171870b0456)) (q (ReplayFast.packedGroup 4 0x2400283250002003400786e50b7613cc39780270a3e02d400880f10935003e17987010216002c0b78c9f01ba06c2006c005064a00240008701001e004c042839b075a0774271800d0a65003e007800080270014192800900021c0417f86e90dce0a640098379202641f406e8b8880271ba428f800501ae009c0088015097e07e400940158e5e03c2007c04505320bfa006c0cf1711002e37580a720f9002601082f905ea001419280010e02443c09c82668003008400283250002005400482f900163eac1538569164e02dc01c851f00d600a2005c00905f20bcc0028325002a00040058717023621141aa918f0e7e004400680050a3e07e442280b507e6013c0128fdf0d6e1cc4270810b1d3e05e40c28033001d00360a382608017002417c82f3002a000400283250e2e002c02d837d03a9002e08d80b5000a211401c851f002200641f94009800a0c9400a80010036002c7d5800901aa04dc1538569221e4594398906b2036138c82d87170a3e053c020830302d609dc006887f046900368b2801700aa0a240cd801d0472003401582a91bfa09bc6fa402b87de0f8c676826f19c5005e0d6823b002e00764d88611135d005e0068c9907de09c2006ca6b14d2297c53182b114c1002e002800b223601fc82d802a8017001419280150002) (q (ReplayFast.packedGroup 2 0x14192800d07760004005905b000d002e1dd870105e6003c02d802304623d5c107800a801f498c372800e800f40e406a910f05ce0a641bc8cad006a39f40d08055000d0036002832500021c04006800f0dca16ec2e2801100b60ebc1558f94802300141928001001a003c2e282f30e02004401781b08023) (ReplayFast.packedGroup 1 0x500061c1437f851700010016290800280031c64002832500021c04006801f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29371 : (runProg 6 (evenMask 217) (s29371,get4 s29371 0) p29371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h95 h106 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z4916 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1867 u116 116),Z5693,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2660 u116 116),(R Z7445 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3895 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5100 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6173,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2848⟩,⟨⟨(R u71 Z366 71),(R (R Z4182 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5222,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 Z2220 108),Z6860,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u121 Z3046 121)⟩,⟨⟨Z652,Z4654,Z652,Z652⟩,⟨(R u65 Z1698 65),Z5528,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2430 127),Z7075,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),Z4980,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1920,Z5733,Z1920,Z1920⟩,⟨(R u52 Z2687 52),Z7713,(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨Z290,(R Z4022 u76 76),Z290,Z290⟩,⟨(R u7 Z1145 7),(R (R Z5124 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2057,Z6723,Z2057,Z2057⟩,(R u127 Z2868 127)⟩,⟨⟨(R u65 Z430 65),Z4334,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,Z5264,Z1427,Z1427⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6893,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R u62 Z3181 62)⟩,⟨⟨Z689,(R Z4739 u76 76),Z689,Z689⟩,⟨(R u106 Z1752 106),Z5584,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7191,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z5006,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1954,Z5803,Z1954,Z1954⟩,Z2764⟩,⟨⟨(R u7 Z317 7),Z4080,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R (R Z5144 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2078,Z6753,Z2078,Z2078⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z503,Z4422,Z503,Z503⟩,⟨(R u62 Z1516 62),Z5307,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2342 u125 125),Z6918,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3319⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4782 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1791,Z5623,Z1791,Z1791⟩,⟨(R u121 Z2542 121),Z7243,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,(R (R Z5059 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1977,Z5848,Z1977,Z1977⟩,(R u62 Z2792 62)⟩,⟨⟨Z334,(R (R Z4144 u20 20) u84 84),Z334,Z334⟩,⟨(R u57 Z1248 57),(R (R Z5174 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6795,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u121 Z2956 121)⟩,⟨⟨Z599,Z4532,Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5476,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z7017,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3373⟩,⟨⟨Z778,(R Z4857 u76 76),Z778,Z778⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨(R Z2611 u122 122),Z7300,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4924,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z5698,Z1894,Z1894⟩,⟨(R Z2664 u116 116),(R Z7450 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3976 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R (R Z5107 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z6311 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2852⟩,⟨⟨(R u71 Z370 71),Z4206,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),Z5235,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,Z6866,Z2226,Z2226⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z656,Z4666,Z656,Z656⟩,⟨(R u65 Z1704 65),Z5556,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2437 127),(R Z7132 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z899 90),Z4989,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1924,Z5739,Z1924,Z1924⟩,⟨Z2729,(R Z7749 u28 28),Z2729,Z2729⟩⟩,⟨⟨Z296,(R Z4036 u76 76),Z296,Z296⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5130 u20 20) u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2062,Z6731,Z2062,Z2062⟩,(R u52 Z2884 52)⟩,⟨⟨Z441,Z4350,Z441,Z441⟩,⟨Z1455,Z5281,Z1455,Z1455⟩,⟨Z2316,Z6898,Z2316,Z2316⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u106 Z1756 106),Z5591,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u108 Z2487 108),Z7196,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5027,Z969,Z969⟩,⟨Z1961,Z5809,Z1961,Z1961⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z321 71),Z4096,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,(R (R Z5159 u20 20) u84 84),Z1212,Z1212⟩,⟨Z2082,Z6759,Z2082,Z2082⟩,(R u57 Z2935 57)⟩,⟨⟨Z535,Z4486,Z535,Z535⟩,⟨(R u95 Z1585 95),Z5431,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R Z2347 u125 125),Z6924,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3328⟩,⟨⟨(R u71 Z746 71),(R Z4824 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1802,Z5638,Z1802,Z1802⟩,⟨(R u121 Z2550 121),(R Z7252 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1074,(R (R Z5064 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u7 Z1987 7),Z5857,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z4160 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5179 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u106 Z2171 106),Z6811,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z2963 121)⟩,⟨⟨Z625,Z4602,Z625,Z625⟩,⟨(R u95 Z1638 95),Z5497,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z7048,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3384⟩,⟨⟨Z787,(R Z4892 u76 76),Z787,Z787⟩,⟨(R u52 Z1830 52),Z5675,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2620 52),Z7332,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z5703,Z1899,Z1899⟩,⟨(R u52 Z2669 52),Z7547,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z247,(R Z3992 u76 76),Z247,Z247⟩,⟨(R Z1126 u94 94),(R (R Z5113 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,Z6713,Z2041,Z2041⟩,Z2857⟩,⟨⟨(R u1 Z392 1),Z4228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1378 95),Z5249,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2241,Z6884,Z2241,Z2241⟩,(R u121 Z3060 121)⟩,⟨⟨Z675,Z4684,Z675,Z675⟩,⟨Z1735,Z5570,Z1735,Z1735⟩,⟨(R u127 Z2441 127),Z7153,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),Z4995,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z5744,Z1937,Z1937⟩,⟨Z2743,Z7824,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4052 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z5134 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z6737,Z2070,Z2070⟩,(R u52 Z2891 52)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4372,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1472,Z5290,Z1472,Z1472⟩,⟨Z2321,Z6905,Z2321,Z2321⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z5595,Z1765,Z1765⟩,⟨(R Z2504 u128 128),Z7204,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z5036,Z1044,Z1044⟩,⟨Z1966,Z5821,Z1966,Z1966⟩,(R u62 Z2777 62)⟩,⟨⟨(R u71 Z326 71),Z4116,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,(R (R Z5165 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6780,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z544 u76 76),Z4494,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5446,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u62 Z2358 62),Z6938,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3341⟩,⟨⟨Z758,(R Z4838 u76 76),Z758,Z758⟩,⟨Z1813,Z5650,Z1813,Z1813⟩,⟨(R u52 Z2576 52),Z7267,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3575⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,⟨Z1079,(R (R Z5070 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5864,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z4168 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R (R Z5184 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2180 106),Z6832,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3018⟩,⟨⟨Z635,Z4624,Z635,Z635⟩,⟨Z1659,Z5518,Z1659,Z1659⟩,⟨Z2405,(R Z7058 u28 28),Z2405,Z2405⟩,Z3390⟩,⟨⟨Z800,(R (R Z4904 u20 20) u84 84),Z800,Z800⟩,⟨Z1845,Z5680,Z1845,Z1845⟩,⟨Z2633,Z7370,Z2633,Z2633⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z4972,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z5725,Z1908,Z1908⟩,⟨(R u52 Z2677 52),(R Z7646 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z270,(R Z4008 u76 76),Z270,Z270⟩,⟨(R u7 Z1132 7),(R (R Z5119 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6717,Z2052,Z2052⟩,(R u127 Z2862 127)⟩,⟨⟨(R u65 Z422 65),Z4248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1386 95),Z5254,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u108 Z2273 108),Z6888,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z679,Z4716,Z679,Z679⟩,⟨Z1744,Z5575,Z1744,Z1744⟩,⟨Z2454,Z7176,Z2454,Z2454⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4999,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1949,Z5750,Z1949,Z1949⟩,Z2755⟩,⟨⟨(R u7 Z312 7),Z4068,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1182,(R (R Z5140 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2074,Z6743,Z2074,Z2074⟩,Z2908⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4396,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u62 Z1504 62),Z5300,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2332,Z6910,Z2332,Z2332⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u7 Z720 7),(R Z4771 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,Z5606,Z1787,Z1787⟩,⟨(R u57 Z2518 57),Z7227,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,Z5044,Z1053,Z1053⟩,⟨Z1973,Z5826,Z1973,Z1973⟩,(R u62 Z2786 62)⟩,⟨⟨(R u71 Z330 71),(R (R Z4136 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),(R (R Z5169 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2123 121),Z6786,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z551,Z4507,Z551,Z551⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5450,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u126 Z2377 126),(R Z6993 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3355⟩,⟨⟨Z771,(R Z4843 u76 76),Z771,Z771⟩,⟨Z1817,Z5657,Z1817,Z1817⟩,⟨Z2605,Z7278,Z2605,Z2605⟩,Z3593⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3877,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1098,(R (R Z5095 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u71 Z2010 71),Z6031,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2825⟩,⟨⟨(R u71 Z362 71),(R (R Z4176 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1328 90),(R (R Z5190 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2207,(R Z6845 u28 28),Z2207,Z2207⟩,(R u57 Z3032 57)⟩,⟨⟨Z647,Z4640,Z647,Z647⟩,⟨(R u65 Z1689 65),Z5524,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2425 u63 63),Z7070,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3417⟩,⟨⟨(R Z807 u76 76),(R (R Z4910 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u108 Z1853 108),Z5687,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2656,Z7427,Z2656,Z2656⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4918 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨(R Z2661 u116 116),(R Z7446 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3903 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R Z5102 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z6175,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z367 71),(R (R Z4184 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,Z5223,Z1341,Z1341⟩,⟨(R u108 Z2222 108),Z6862,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u121 Z3047 121)⟩,⟨⟨Z653,Z4656,Z653,Z653⟩,⟨(R u65 Z1700 65),Z5529,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2431,Z7079,Z2431,Z2431⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4983,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1921,Z5735,Z1921,Z1921⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7741 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z293,(R Z4026 u76 76),Z293,Z293⟩,⟨(R u7 Z1148 7),(R (R Z5125 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z6724,Z2058,Z2058⟩,(R u127 Z2869 127)⟩,⟨⟨(R u65 Z431 65),Z4340,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1433 90),Z5265,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6894,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,(R u62 Z3182 62)⟩,⟨⟨Z691,(R Z4747 u76 76),Z691,Z691⟩,⟨(R u106 Z1753 106),Z5587,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7192 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z5009,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,Z5804,Z1956,Z1956⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z318 71),Z4086,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,(R (R Z5145 u20 20) u84 84),Z1206,Z1206⟩,⟨Z2079,(R Z6754 u28 28),Z2079,Z2079⟩,(R Z2928 u128 128)⟩,⟨⟨Z514,Z4472,Z514,Z514⟩,⟨(R u62 Z1520 62),Z5308,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2344 u125 125),Z6920,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3321⟩,⟨⟨(R u71 Z740 71),(R Z4801 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1794,Z5625,Z1794,Z1794⟩,⟨(R u121 Z2544 121),(R Z7249 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R (R Z5060 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z5850,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z4148 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5175 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6799,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u121 Z2957 121)⟩,⟨⟨Z609,Z4540,Z609,Z609⟩,⟨(R (R Z1630 u31 31) u64 64),Z5478,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u126 Z2388 126),Z7042,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3375⟩,⟨⟨Z779,(R Z4874 u76 76),Z779,Z779⟩,⟨(R u52 Z1824 52),Z5672,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7301,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4925,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z5699,Z1895,Z1895⟩,⟨Z2665,Z7461,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R Z5109 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2030,(R Z6493 u28 28),Z2030,Z2030⟩,(R u127 Z2853 127)⟩,⟨⟨Z386,Z4208,Z386,Z386⟩,⟨(R u95 Z1372 95),Z5244,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2230,Z6868,Z2230,Z2230⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z657,Z4674,Z657,Z657⟩,⟨Z1706,Z5559,Z1706,Z1706⟩,⟨Z2438,Z7145,Z2438,Z2438⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z907 90),Z4991,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1925,Z5740,Z1925,Z1925⟩,⟨Z2735,(R Z7754 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z297,(R Z4038 u76 76),Z297,Z297⟩,⟨(R u71 Z1165 71),(R (R Z5131 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,Z6732,Z2064,Z2064⟩,(R u52 Z2885 52)⟩,⟨⟨(R Z461 u26 26),Z4356,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1464,Z5282,Z1464,Z1464⟩,⟨Z2318,Z6900,Z2318,Z2318⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1757,Z5592,Z1757,Z1757⟩,⟨(R u108 Z2491 108),Z7199,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5029,Z1023,Z1023⟩,⟨Z1962,Z5811,Z1962,Z1962⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z322 71),Z4100,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1217,(R (R Z5160 u20 20) u84 84),Z1217,Z1217⟩,⟨Z2083,Z6761,Z2083,Z2083⟩,(R u57 Z2936 57)⟩,⟨⟨(R Z540 u76 76),Z4488,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5441,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2348,Z6925,Z2348,Z2348⟩,Z3335⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4826 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1803,Z5641,Z1803,Z1803⟩,⟨(R u121 Z2551 121),(R Z7254 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,(R (R Z5066 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u7 Z1990 7),Z5858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z4162 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z5180 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6818,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z629,Z4610,Z629,Z629⟩,⟨(R u95 Z1640 95),Z5501,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u126 Z2394 126),Z7050,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3385⟩,⟨⟨Z788,(R Z4896 u76 76),Z788,Z788⟩,⟨Z1831,Z5676,Z1831,Z1831⟩,⟨(R u52 Z2623 52),(R Z7333 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4966,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z5705,Z1902,Z1902⟩,⟨(R u52 Z2671 52),(R Z7592 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z267,(R Z3996 u76 76),Z267,Z267⟩,⟨(R Z1127 u94 94),(R (R Z5115 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2042,Z6714,Z2042,Z2042⟩,Z2858⟩,⟨⟨(R u1 Z398 1),Z4232,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1379 95),Z5250,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6885,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3071⟩,⟨⟨Z676,Z4700,Z676,Z676⟩,⟨(R u106 Z1740 106),Z5572,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u127 Z2443 127),Z7155,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z4996,Z917,Z917⟩,⟨Z1940,Z5745,Z1940,Z1940⟩,Z2744⟩,⟨⟨(R u7 Z306 7),Z4056,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5135 u20 20) u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2071,(R Z6738 u28 28),Z2071,Z2071⟩,(R u52 Z2897 52)⟩,⟨⟨(R u90 Z483 90),Z4376,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u95 Z1484 95),Z5296,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2323,Z6906,Z2323,Z2323⟩,(R u127 Z3254 127)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z5596,Z1773,Z1773⟩,⟨Z2507,Z7208,Z2507,Z2507⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z5039,Z1046,Z1046⟩,⟨Z1969,Z5823,Z1969,Z1969⟩,(R u62 Z2780 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z4124 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,(R (R Z5166 u20 20) u84 84),Z1228,Z1228⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6782,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2941 57)⟩,⟨⟨Z545,Z4500,Z545,Z545⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5447,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u62 Z2362 62),Z6939,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3351⟩,⟨⟨Z764,(R Z4840 u76 76),Z764,Z764⟩,⟨Z1814,Z5654,Z1814,Z1814⟩,⟨Z2585,Z7273,Z2585,Z2585⟩,Z3579⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3874,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,(R (R Z5071 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z4170 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1316 90),(R (R Z5185 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6840 u28 28),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨Z641,Z4628,Z641,Z641⟩,⟨(R u1 Z1663 1),Z5519,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,Z7060,Z2408,Z2408⟩,Z3412⟩,⟨⟨Z804,(R (R Z4907 u20 20) u84 84),Z804,Z804⟩,⟨(R u108 Z1846 108),Z5681,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2651,Z7378,Z2651,Z2651⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z4976,Z859,Z859⟩,⟨Z1911,Z5727,Z1911,Z1911⟩,⟨(R u52 Z2678 52),(R Z7647 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z287,(R Z4014 u76 76),Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z6719,Z2053,Z2053⟩,Z2863⟩,⟨⟨(R u65 Z424 65),Z4318,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z5255,Z1391,Z1391⟩,⟨(R u108 Z2274 108),Z6889,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z680,(R (R (R Z4733 u20 20) u76 76) u84 84),Z680,Z680⟩,⟨(R u106 Z1746 106),Z5577,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2463,(R Z7178 u28 28),Z2463,Z2463⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z5000,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,Z5793,Z1951,Z1951⟩,Z2757⟩,⟨⟨(R u7 Z314 7),Z4072,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,(R (R Z5141 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2075,Z6745,Z2075,Z2075⟩,Z2914⟩,⟨⟨Z493,Z4400,Z493,Z493⟩,⟨(R u62 Z1509 62),Z5301,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2334,Z6911,Z2334,Z2334⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z723 7),(R Z4772 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z5619,Z1788,Z1788⟩,⟨(R u121 Z2535 121),Z7231,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5045,Z1054,Z1054⟩,⟨Z1974,Z5828,Z1974,Z1974⟩,(R u62 Z2787 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z4138 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,(R (R Z5170 u20 20) u84 84),Z1232,Z1232⟩,⟨(R u121 Z2125 121),Z6788,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z557,Z4508,Z557,Z557⟩,⟨(R u95 Z1600 95),Z5451,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6995 u28 28),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3357⟩,⟨⟨Z774,(R Z4845 u76 76),Z774,Z774⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R (R Z2607 u116 116) u122 122),Z7295,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3594⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3878,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1101,(R (R Z5096 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u71 Z2012 71),Z6033,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2826⟩,⟨⟨(R u71 Z363 71),(R (R Z4177 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5210,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2212 u44 44),Z6856,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u57 Z3033 57)⟩,⟨⟨Z649,Z4644,Z649,Z649⟩,⟨(R u65 Z1692 65),Z5525,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u63 63),Z7071,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3422⟩,⟨⟨Z808,(R (R Z4913 u20 20) u84 84),Z808,Z808⟩,⟨(R u108 Z1855 108),Z5689,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2657,Z7428,Z2657,Z2657⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z4919 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z5695,Z1879,Z1879⟩,⟨(R Z2662 u116 116),(R Z7447 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3947,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5103 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6305,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z368 71),Z4196,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5232,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 Z2223 108),Z6863,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u121 Z3048 121)⟩,⟨⟨Z654,Z4660,Z654,Z654⟩,⟨(R u65 Z1701 65),Z5530,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2433 127),Z7113,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z895 90),Z4987,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1922,Z5736,Z1922,Z1922⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z7742 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z294,(R Z4028 u76 76),Z294,Z294⟩,⟨(R u71 Z1158 71),(R (R Z5127 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,Z6725,Z2059,Z2059⟩,Z2874⟩,⟨⟨Z436,Z4342,Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),Z5266,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z699 u94 94),(R Z4749 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1754,Z5589,Z1754,Z1754⟩,⟨Z2482,Z7194,Z2482,Z2482⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3808,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),Z5010,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z319 71),Z4092,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u20 20),(R (R Z5146 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2080,Z6756,Z2080,Z2080⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z515,Z4478,Z515,Z515⟩,⟨(R u95 Z1580 95),Z5310,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2345 u125 125),Z6921,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3322⟩,⟨⟨(R u71 Z742 71),(R Z4811 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,Z5630,Z1797,Z1797⟩,⟨(R u121 Z2547 121),(R Z7250 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,(R (R Z5061 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z5854,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4154 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5176 u20 20) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6808 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u121 Z2961 121)⟩,⟨⟨Z620,Z4548,Z620,Z620⟩,⟨(R (R Z1632 u28 28) u64 64),Z5479,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),(R Z7043 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3376⟩,⟨⟨Z780,(R Z4881 u76 76),Z780,Z780⟩,⟨Z1825,Z5673,Z1825,Z1825⟩,⟨Z2613,Z7308,Z2613,Z2613⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨(R u52 Z2667 52),Z7463,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5110 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2035,(R Z6549 u28 28),Z2035,Z2035⟩,Z2855⟩,⟨⟨Z387,Z4220,Z387,Z387⟩,⟨(R u95 Z1373 95),Z5245,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2232,Z6869,Z2232,Z2232⟩,(R u121 Z3058 121)⟩,⟨⟨Z659,Z4676,Z659,Z659⟩,⟨Z1712,Z5562,Z1712,Z1712⟩,⟨(R u127 Z2439 127),Z7146,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z908 90),Z4993,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1928,Z5741,Z1928,Z1928⟩,⟨Z2740,Z7798,Z2740,Z2740⟩⟩,⟨⟨Z298,(R Z4042 u76 76),Z298,Z298⟩,⟨(R u71 Z1167 71),(R (R Z5132 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2068,Z6733,Z2068,Z2068⟩,Z2888⟩,⟨⟨(R u90 Z472 90),Z4359,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1469 u31 31),Z5283,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2319,Z6902,Z2319,Z2319⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u106 Z1758 106),Z5593,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u108 Z2493 108),Z7201,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,Z5030,Z1030,Z1030⟩,⟨Z1963,Z5814,Z1963,Z1963⟩,Z2772⟩,⟨⟨(R u71 Z324 71),Z4108,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R Z5162 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u57 Z2095 57),Z6764,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2938 57)⟩,⟨⟨(R Z541 u76 76),Z4490,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5443,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u62 Z2351 62),Z6934,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3337⟩,⟨⟨(R u71 Z749 71),(R Z4834 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1805,Z5645,Z1805,Z1805⟩,⟨Z2556,Z7265,Z2556,Z2556⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R Z5067 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5860,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z4164 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R Z5181 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6822,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z631,Z4612,Z631,Z631⟩,⟨Z1649,Z5506,Z1649,Z1649⟩,⟨Z2401,Z7053,Z2401,Z2401⟩,Z3386⟩,⟨⟨Z798,(R Z4899 u76 76),Z798,Z798⟩,⟨(R u52 Z1834 52),Z5677,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2629,Z7347,Z2629,Z2629⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z4967,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z5722,Z1903,Z1903⟩,⟨(R u52 Z2672 52),Z7613,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z268,(R Z4002 u76 76),Z268,Z268⟩,⟨(R Z1128 u94 94),(R (R Z5116 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,Z6715,Z2044,Z2044⟩,(R u127 Z2859 127)⟩,⟨⟨(R u65 Z415 65),Z4240,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1384 95),Z5252,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6886,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z677,Z4702,Z677,Z677⟩,⟨Z1741,Z5573,Z1741,Z1741⟩,⟨(R u127 Z2444 127),Z7158,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z4997,Z935,Z935⟩,⟨Z1945,Z5747,Z1945,Z1945⟩,Z2748⟩,⟨⟨(R u7 Z308 7),Z4062,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z6740,Z2072,Z2072⟩,(R Z2902 u64 64)⟩,⟨⟨(R u106 Z484 106),Z4380,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u95 Z1487 95),Z5298,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2325,(R Z6907 u28 28),Z2325,Z2325⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,Z5600,Z1779,Z1779⟩,⟨(R u57 Z2509 57),Z7220,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z5040,Z1049,Z1049⟩,⟨Z1971,Z5824,Z1971,Z1971⟩,(R u62 Z2781 62)⟩,⟨⟨(R u71 Z328 71),(R (R Z4130 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R (R Z5167 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6783 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2942 57)⟩,⟨⟨Z547,Z4505,Z547,Z547⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5448,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u62 Z2364 62),Z6940,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3352⟩,⟨⟨Z768,(R Z4841 u76 76),Z768,Z768⟩,⟨Z1815,Z5655,Z1815,Z1815⟩,⟨Z2593,Z7275,Z2593,Z2593⟩,Z3589⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3875,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1086,(R (R Z5089 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u7 Z1997 7),Z5869,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z4171 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1317 90),(R (R Z5187 u20 20) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,(R Z6841 u28 28),Z2189,Z2189⟩,(R u57 Z3021 57)⟩,⟨⟨Z644,Z4632,Z644,Z644⟩,⟨(R u1 Z1666 1),Z5521,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2412,Z7061,Z2412,Z2412⟩,Z3413⟩,⟨⟨(R Z805 u76 76),(R (R Z4908 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u108 Z1849 108),Z5683,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2652,Z7406,Z2652,Z2652⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z4977,Z864,Z864⟩,⟨Z1914,Z5730,Z1914,Z1914⟩,⟨(R u52 Z2680 52),Z7668,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z288,(R Z4018 u76 76),Z288,Z288⟩,⟨(R u7 Z1139 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,Z6720,Z2054,Z2054⟩,(R u127 Z2865 127)⟩,⟨⟨(R u65 Z427 65),Z4322,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1421 90),Z5256,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6890,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z682,(R Z4734 u76 76),Z682,Z682⟩,⟨(R u106 Z1749 106),Z5581,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7181,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5004,Z943,Z943⟩,⟨Z1952,Z5800,Z1952,Z1952⟩,Z2758⟩,⟨⟨(R u7 Z315 7),Z4074,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1198,(R (R Z5142 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2076,Z6749,Z2076,Z2076⟩,Z2920⟩,⟨⟨Z499,Z4408,Z499,Z499⟩,⟨(R u62 Z1510 62),Z5303,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2336,Z6912,Z2336,Z2336⟩,Z3317⟩,⟨⟨(R u71 Z733 71),(R Z4776 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1789,Z5621,Z1789,Z1789⟩,⟨(R u121 Z2538 121),Z7233,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1058,Z5054,Z1058,Z1058⟩,⟨Z1975,Z5832,Z1975,Z1975⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z4140 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),(R (R Z5172 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2126 121),Z6790,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4524,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨(R u126 Z2382 126),(R Z6996 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3359⟩,⟨⟨Z775,(R Z4846 u76 76),Z775,Z775⟩,⟨Z1819,Z5659,Z1819,Z1819⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7297 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3879,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1103,(R (R Z5097 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z6041,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2837⟩,⟨⟨(R u71 Z364 71),(R (R Z4178 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5219,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2217 108),Z6857,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u57 Z3034 57)⟩,⟨⟨Z650,Z4650,Z650,Z650⟩,⟨(R u65 Z1694 65),Z5526,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u63 63),(R Z7072 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3424⟩,⟨⟨(R Z809 u76 76),(R (R Z4914 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u108 Z1859 108),Z5690,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2658,Z7429,Z2658,Z2658⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4923,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5696,Z1893,Z1893⟩,⟨(R Z2663 u116 116),(R Z7448 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R (R Z5106 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z6309 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z369 71),Z4200,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5233,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u108 Z2224 108),Z6864,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z655,Z4662,Z655,Z655⟩,⟨(R u65 Z1703 65),Z5540,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2435 127),Z7123,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z4988,Z897,Z897⟩,⟨Z1923,Z5738,Z1923,Z1923⟩,⟨Z2719,(R Z7743 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z295,(R Z4030 u76 76),Z295,Z295⟩,⟨(R u71 Z1161 71),(R (R Z5129 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,Z6726,Z2061,Z2061⟩,Z2878⟩,⟨⟨Z440,Z4344,Z440,Z440⟩,⟨Z1447,Z5279,Z1447,Z1447⟩,⟨Z2310,Z6896,Z2310,Z2310⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4755 u20 20) u76 76) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u106 Z1755 106),Z5590,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u108 Z2485 108),Z7195,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3809,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),Z5026,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1960,Z5808,Z1960,Z1960⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z320 71),Z4094,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1208 u20 20),(R (R Z5158 u20 20) u84 84),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2081,Z6757,Z2081,Z2081⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z519,Z4484,Z519,Z519⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5419,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R Z2346 u125 125),(R Z6922 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3326⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4814 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1799,Z5636,Z1799,Z1799⟩,⟨(R u121 Z2548 121),(R Z7251 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1073,(R (R Z5062 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u7 Z1986 7),Z5855,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4158 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5178 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u106 Z2169 106),Z6810,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z2962 121)⟩,⟨⟨Z621,Z4592,Z621,Z621⟩,⟨(R u95 Z1637 95),Z5486,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z7046,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3382⟩,⟨⟨Z783,(R Z4887 u76 76),Z783,Z783⟩,⟨(R u52 Z1828 52),Z5674,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2619 52),Z7309,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4954,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,Z5702,Z1898,Z1898⟩,⟨(R u52 Z2668 52),Z7469,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5112 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2036,(R Z6551 u28 28),Z2036,Z2036⟩,(R u127 Z2856 127)⟩,⟨⟨(R u1 Z389 1),Z4224,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5247,Z1375,Z1375⟩,⟨Z2233,Z6875,Z2233,Z2233⟩,(R u121 Z3059 121)⟩,⟨⟨Z663,Z4680,Z663,Z663⟩,⟨Z1724,Z5564,Z1724,Z1724⟩,⟨Z2440,Z7147,Z2440,Z2440⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z910 90),Z4994,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,Z5743,Z1931,Z1931⟩,⟨Z2741,Z7800,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4050 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5133 u20 20) u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2069,Z6735,Z2069,Z2069⟩,(R u52 Z2890 52)⟩,⟨⟨(R u106 Z473 106),Z4362,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1470 u31 31),Z5286,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2320,Z6903,Z2320,Z2320⟩,(R u126 Z3207 126)⟩,⟨⟨Z705,(R (R (R Z4762 u20 20) u76 76) u84 84),Z705,Z705⟩,⟨Z1761,Z5594,Z1761,Z1761⟩,⟨(R u108 Z2498 108),Z7203,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z5034,Z1032,Z1032⟩,⟨Z1965,Z5818,Z1965,Z1965⟩,(R u62 Z2774 62)⟩,⟨⟨(R u71 Z325 71),Z4112,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,(R (R Z5163 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6772,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z543 u76 76),Z4492,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5445,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u62 Z2356 62),(R Z6936 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3339⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4836 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1808,Z5648,Z1808,Z1808⟩,⟨Z2560,Z7266,Z2560,Z2560⟩,Z3574⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1077,(R (R Z5068 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5863,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z4166 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R Z5183 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6831,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z632,Z4614,Z632,Z632⟩,⟨(R (R Z1658 u94 94) u128 128),Z5509,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2402,Z7056,Z2402,Z2402⟩,Z3388⟩,⟨⟨Z799,(R Z4901 u76 76),Z799,Z799⟩,⟨(R u52 Z1837 52),Z5678,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2632,(R Z7357 u28 28),Z2632,Z2632⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4971,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z5723,Z1905,Z1905⟩,⟨(R u52 Z2674 52),Z7636,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z269,(R Z4006 u76 76),Z269,Z269⟩,⟨Z1129,(R (R Z5118 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2047,Z6716,Z2047,Z2047⟩,(R u127 Z2860 127)⟩,⟨⟨(R u65 Z418 65),Z4244,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1385 95),Z5253,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6887,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u108 Z3107 108)⟩,⟨⟨Z678,Z4712,Z678,Z678⟩,⟨(R u106 Z1743 106),Z5574,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2449,Z7173,Z2449,Z2449⟩,Z3452⟩⟩,⟨⟨⟨Z35,Z3782,Z35,Z35⟩,⟨(R Z938 u20 20),Z4998,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1948,Z5748,Z1948,Z1948⟩,Z2749⟩,⟨⟨(R u7 Z309 7),Z4064,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5139 u20 20) u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2073,Z6741,Z2073,Z2073⟩,Z2907⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4392,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5299,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2330,Z6909,Z2330,Z2330⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,Z5601,Z1782,Z1782⟩,⟨(R u57 Z2512 57),Z7222,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5042,Z1051,Z1051⟩,⟨Z1972,Z5825,Z1972,Z1972⟩,(R u62 Z2783 62)⟩,⟨⟨(R u71 Z329 71),(R (R Z4132 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1230 u84 84),(R (R Z5168 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2121 121),Z6785,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2944 57)⟩,⟨⟨Z548,Z4506,Z548,Z548⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5449,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u62 Z2368 62),Z6976,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3353⟩,⟨⟨Z770,(R Z4842 u76 76),Z770,Z770⟩,⟨Z1816,Z5656,Z1816,Z1816⟩,⟨Z2596,Z7277,Z2596,Z2596⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3876,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,(R (R Z5090 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z6029,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2821⟩,⟨⟨(R u71 Z361 71),(R (R Z4172 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1322 90),(R (R Z5188 u20 20) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2200,(R Z6843 u28 28),Z2200,Z2200⟩,(R u57 Z3022 57)⟩,⟨⟨Z646,Z4636,Z646,Z646⟩,⟨(R u1 Z1672 1),Z5523,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,Z7069,Z2423,Z2423⟩,Z3415⟩,⟨⟨(R Z806 u76 76),(R (R Z4909 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1851,Z5685,Z1851,Z1851⟩,⟨Z2655,Z7416,Z2655,Z2655⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4979,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1919,Z5732,Z1919,Z1919⟩,⟨(R u52 Z2683 52),(R Z7692 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z289,(R Z4020 u76 76),Z289,Z289⟩,⟨(R u7 Z1141 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,(R Z6721 u28 28),Z2055,Z2055⟩,(R u127 Z2866 127)⟩,⟨⟨(R u65 Z428 65),Z4328,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),Z5262,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6891 u28 28),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z683,(R Z4738 u76 76),Z683,Z683⟩,⟨Z1750,Z5582,Z1750,Z1750⟩,⟨(R (R Z2477 u44 44) u64 64),Z7189,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5005,Z958,Z958⟩,⟨Z1953,Z5802,Z1953,Z1953⟩,Z2761⟩,⟨⟨(R u7 Z316 7),Z4076,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R (R Z5143 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2077,Z6751,Z2077,Z2077⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z500,Z4416,Z500,Z500⟩,⟨(R u62 Z1515 62),Z5304,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2339,Z6917,Z2339,Z2339⟩,Z3318⟩,⟨⟨(R u71 Z736 71),(R Z4781 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,Z5622,Z1790,Z1790⟩,⟨(R u121 Z2541 121),Z7241,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1062,(R (R Z5058 u20 20) u84 84),Z1062,Z1062⟩,⟨Z1976,Z5841,Z1976,Z1976⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z333 71),(R (R Z4142 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1234 u84 84),(R (R Z5173 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4528,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5462,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2384 126),Z7009,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3372⟩,⟨⟨Z777,(R Z4847 u76 76),Z777,Z777⟩,⟨(R u52 Z1821 52),Z5660,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7299,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3881,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1105,(R (R Z5099 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6043,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2847 u63 63)⟩,⟨⟨(R u71 Z365 71),(R (R Z4180 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5220,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 Z2219 108),Z6858,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z651,Z4652,Z651,Z651⟩,⟨(R u65 Z1695 65),Z5527,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,Z7074,Z2428,Z2428⟩,Z3425⟩,⟨⟨(R Z810 u76 76),(R (R Z4915 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u108 Z1862 108),Z5691,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2659,Z7437,Z2659,Z2659⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29371 ok29371)
