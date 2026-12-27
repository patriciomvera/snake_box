import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s23865 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033524320) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 8855392013067104190508) (lf 7046766631) (lf 7046766631)) (node (lf 1080987069898670284) (lf 8855401037858544992332) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7986798647) (lf 8191327260602071187536) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 8264916049926136627228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 123159866687700) (lf 9371981937213971415130) (lf 123159866687700) (lf 123159866687700)) (lf 3227961)) (node (node (lf 12147925125) (lf 7822230227550390878248) (lf 12147925125) (lf 12147925125)) (node (lf 69823216705591) (lf 963870383869182006) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976446263456) (lf 134700912214048) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3219847)) (node (node (lf 1318945) (lf 1008898682219397160) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442438) (lf 8265105220901695832128) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 827437) (lf 7674539165976971395084) (lf 827437) (lf 827437)) (lf 864790093561856052))) (node (node (node (lf 1335443) (lf 116557561495636) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 1035922479141126188) (lf 11745468587) (lf 11745468587)) (node (lf 14430134467) (lf 9372026965513663807564) (lf 14430134467) (lf 14430134467)) (lf 1720444884563509310)) (node (node (lf 1187975) (lf 7527109337371195686940) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 9371909858729212428340) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 1144040757645852772) (lf 15101305051) (lf 15101305051)) (lf 3342663)) (node (node (lf 10805764233) (lf 8855256902879259574312) (lf 10805764233) (lf 10805764233)) (node (lf 1144019321196298414) (lf 112162668904506) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273252903) (lf 1103486373450989606) (lf 57731273252903) (lf 57731273252903)) (lf 864776899690758172)) (node (node (lf 2886000675) (lf 810742497637990444) (lf 2886000675) (lf 2886000675)) (node (lf 5436448843) (lf 105561170149440) (lf 5436448843) (lf 5436448843)) (node (lf 16040911055) (lf 8560226080294565445652) (lf 16040911055) (lf 16040911055)) (lf 864791193073483830))) (node (node (node (lf 10000375941) (lf 1144034161180262490) (lf 10000375941) (lf 10000375941)) (node (lf 11611226252) (lf 8486322028001467220020) (lf 11611226252) (lf 11611226252)) (node (lf 9003002017000365523092) (lf 1144030862041186388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765)) (node (node (lf 5436088337) (lf 8855355975473992138780) (lf 5436088337) (lf 5436088337)) (node (lf 8120623157) (lf 1080962874669400116) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701911) (lf 1103490769484300296) (lf 69825498701911) (lf 69825498701911)) (lf 3359067)) (node (node (lf 120407060603027) (lf 9371810772940340330536) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 9371900854828492554298) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 1103509464806129726) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 954855489039663144)) (node (node (lf 88253503491431971867082756) (lf 102266124582956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 990904631520952460) (lf 14227898452) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124957392) (lf 7969903251635556663322) (lf 132507124957392) (lf 132507124957392)) (lf 1144014370239397942))) (node (node (node (lf 1188959098322862084) (lf 139647037456504) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040452263) (lf 8486367063997741006900) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 117655798054998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407)) (node (node (lf 12013723795) (lf 9372026939125384740892) (lf 12013723795) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 864791192066850870) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1144037465621446862) (lf 1103472078591655956) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3309935)) (node (node (lf 88521223397525) (lf 8855355982071061905448) (lf 88521223397525) (lf 88521223397525)) (node (lf 954875284410613892) (lf 12885884992) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638249640) (lf 5903651732698609958920) (lf 15638249640) (lf 15638249640)) (lf 954857688331354156)) (node (node (lf 88859811120685952419553286) (lf 117659287601196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972619) (lf 15033204832) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 8560289140584953397286) (lf 2023603) (lf 2023603)) (lf 105562445217856)))) (node (node (node (node (lf 548899) (lf 15436177510) (lf 548899) (lf 548899)) (node (lf 7046766601) (lf 8265105209906579554348) (lf 7046766601) (lf 7046766601)) (node (lf 1080987069898670224) (lf 1008918473428697164) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781975) (lf 8781695132953935151192) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479126669) (lf 6715425576528734748700) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557187605) (lf 9371864822732938641460) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275482) (lf 1035951066443448416) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391803)) (node (node (lf 117108525670533) (lf 8855247895680004816936) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117051) (lf 1008906380142968886) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892579) (lf 1103496268653133856) (lf 1892579) (lf 1892579)) (lf 3408255)) (node (node (lf 12953329821) (lf 1144006672785375272) (lf 12953329821) (lf 12953329821)) (node (lf 12175256454401242972170) (lf 963875881427320896) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 13503521126143398363182) (lf 7453340366678639755276) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 954862086377865268))) (node (node (node (lf 1089541) (lf 1144030862913814612) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 8855473077860397006892) (lf 11745452195) (lf 11745452195)) (node (lf 8043744303020015894674) (lf 963886875201421396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204243271870)) (node (node (lf 1695883) (lf 8855301932278463594524) (lf 1695883) (lf 1695883)) (node (lf 100617327796375) (lf 981883682867068980) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 1080990362460094566) (lf 15101305045) (lf 15101305045)) (lf 3293515)) (node (node (lf 14563942549) (lf 837761896379007016) (lf 14563942549) (lf 14563942549)) (node (lf 35738356162593) (lf 123157785346106) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 1103503965637296166) (lf 128108608643271) (lf 128108608643271)) (lf 85771235917852)) (node (node (lf 15235063971) (lf 6863008545114027376684) (lf 15235063971) (lf 15235063971)) (node (lf 5167996941) (lf 1080969471739166784) (lf 5167996941) (lf 5167996941)) (node (lf 140203773452495) (lf 8560262110191096102934) (lf 140203773452495) (lf 140203773452495)) (lf 918834388870463542))) (node (node (node (lf 13221666949) (lf 123154631426144) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 102266661453876) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 9372026969911710318676) (lf 48934106488855) (lf 48934106488855)) (lf 3326223)) (node (node (lf 14026940557) (lf 8043744272225569259548) (lf 14026940557) (lf 14026940557)) (node (lf 4362510377) (lf 102266795671606) (lf 4362510377) (lf 4362510377)) (node (lf 123710025195735) (lf 1103509461182251016) (lf 123710025195735) (lf 123710025195735)) (lf 3539291)) (node (node (lf 981870491076804746) (lf 119858042454056) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624729795) (lf 102262635266106) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1103500669115629636) (lf 1908841) (lf 1908841)) (lf 1008898684836642856)) (node (node (lf 99517413531813) (lf 837764096744439852) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449747535) (lf 119861129461846) (lf 7449747535) (lf 7449747535)) (node (lf 16175136976) (lf 8560289133987883630618) (lf 16175136976) (lf 16175136976)) (lf 963872583899070522))) (node (node (node (lf 756683911430455428) (lf 6715371533333206204444) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91882494582086001678942224) (lf 112162266251316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 9371981935014948159574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)) (node (node (lf 1220629) (lf 7527046293573482151976) (lf 1220629) (lf 1220629)) (node (lf 104466155454618) (lf 119858981978166) (lf 104466155454618) (lf 104466155454618)) (node (lf 1585320401457315920) (lf 1103496267847827476) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424627)) (node (node (lf 88521223348365) (lf 8265096200508301541416) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 918839883811356736) (lf 1630279) (lf 1630279)) (node (lf 16040878251) (lf 7969687068957837836296) (lf 16040878251) (lf 16040878251)) (lf 94567060504620)) (node (node (lf 127005875314855) (lf 126455380754476) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040845519) (lf 15435874404) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 999917870841004080) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 105562445381696)))) (node (node (node (node (lf 1335429) (lf 17046757502) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 963864886311043116) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107603027) (lf 1035940071327170636) (lf 6107603027) (lf 6107603027)) (lf 8121032793)) (node (node (lf 112711552835717) (lf 7896017197248293535772) (lf 112711552835717) (lf 112711552835717)) (node (lf 134152566751396) (lf 8855392017465150701620) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510733373595) (lf 8855473106447699329120) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 12282159251) (lf 7084369471799921393704) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309487) (lf 1035927977907241014) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859747) (lf 134701180649508) (lf 1859747) (lf 1859747)) (lf 100064886702087)) (node (node (lf 12953329809) (lf 6715425585324827770924) (lf 12953329809) (lf 12953329809)) (node (lf 120410282221763) (lf 8855419045659984740416) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194319) (lf 5903651739295679725588) (lf 16175194319) (lf 16175194319)) (lf 1008905281906409524))) (node (node (node (lf 4630585349) (lf 117656804687958) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7084369478396991160372) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 9371909876321398472788) (lf 48933972254741) (lf 48933972254741)) (lf 3350935)) (node (node (lf 927837190414745734) (lf 116558702215196) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 855784546461073558) (lf 1008905280631341108) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803997) (lf 1103458883646619656) (lf 14832803997) (lf 14832803997)) (lf 3391829)) (node (node (lf 972865490509791368) (lf 7527136365566029725736) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581246) (lf 139650460008506) (lf 1581246) (lf 1581246)) (node (lf 128108608413863) (lf 134703328297008) (lf 128108608413863) (lf 128108608413863)) (lf 810740300963545128)) (node (node (lf 12013887651) (lf 7822239236948668891180) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 119860458373196) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211025) (lf 8191075029336124031002) (lf 7584211025) (lf 7584211025)) (lf 1008906381418037302))) (node (node (node (lf 188423) (lf 131950455947364) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 837768494790950964) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 981902374564741206) (lf 122610110881991) (lf 122610110881991)) (lf 3293463)) (node (node (lf 936836693155217544) (lf 1008892085149630492) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1405158271735988264) (lf 7527136373262611120182) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 140202833862863) (lf 1103473177566429196) (lf 140202833862863) (lf 140202833862863)) (lf 3440993)) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 112163071557696) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 1103492972668338246) (lf 66528037642343) (lf 66528037642343)) (lf 92368037412904)) (node (node (lf 810742502202319010) (lf 7896071249239915102252) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 6375989319) (lf 131955757547606) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 8560226089090658467876) (lf 679987) (lf 679987)) (lf 12886007872))) (node (node (node (lf 614411) (lf 756690506016423964) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1008926170010091610) (lf 66526963769431) (lf 66526963769431)) (lf 3309873)) (node (node (lf 10537312403) (lf 8264916056523206393896) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244535) (lf 12214796342) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212113) (lf 1103469879971020826) (lf 123710025212113) (lf 123710025212113)) (lf 3375481)) (node (node (lf 990879889489084564) (lf 8043744278822639026216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504854511622) (lf 7896161332227578953792) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15973761194) (lf 972852292208689160) (lf 15973761194) (lf 15973761194)) (lf 94567060668460)) (node (node (lf 8486285992611741450374) (lf 7822338316140471222316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396716465226540220432) (lf 131956831289446) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523817079) (lf 1071984262045827120) (lf 8523817079) (lf 8523817079)) (lf 13691347020)))) (node (node (node (node (lf 1597575) (lf 963886877550231636) (lf 1597575) (lf 1597575)) (node (lf 127554691580040) (lf 981879284820557868) (lf 127554691580040) (lf 127554691580040)) (node (lf 14698586323) (lf 8855473095452583051340) (lf 14698586323) (lf 14698586323)) (lf 2089087)) (node (node (lf 7527046280383705464964) (lf 7084369465202851627036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 8265105214304626065460) (lf 1499191) (lf 1499191)) (node (lf 999920078253867162) (lf 9372026976508780085344) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162439)) (node (node (lf 963870385950048390) (lf 7896026211044618059816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864796144299327662) (lf 105565599039546) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778560549) (lf 1103500666968145956) (lf 6778560549) (lf 6778560549)) (lf 774704900767711243)) (node (node (lf 1008911880453062800) (lf 7527082324569524437036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14698537163) (lf 1008911877701107776) (lf 14698537163) (lf 14698537163)) (node (lf 132507192058031) (lf 8560009907512451268628) (lf 132507192058031) (lf 132507192058031)) (lf 98965107179572))) (node (node (node (lf 4630683653) (lf 1144031962157006934) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 7896026217641687826484) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 8855446078252865290324) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227913)) (node (node (lf 2214731785) (lf 131951865233436) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220062870) (lf 98964100382772) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690034775) (lf 1103475376321282056) (lf 53332690034775) (lf 53332690034775)) (lf 3359063)) (node (node (lf 118757994430600) (lf 8265006128515753967656) (lf 118757994430600) (lf 118757994430600)) (node (lf 1597507) (lf 8265060181606887161914) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 134706147213360) (lf 131407143297191) (lf 131407143297191)) (lf 837761898996252712)) (node (node (lf 29140078370853) (lf 819749696892747820) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301325) (lf 131955086458956) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161873) (lf 972862187813339162) (lf 7584161873) (lf 7584161873)) (lf 1080963975456096310))) (node (node (node (lf 1237127) (lf 139647305891940) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 7896071253637961613364) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068487) (lf 8855446079352376918102) (lf 135804653068487) (lf 135804653068487)) (lf 3490077)) (node (node (lf 10134659219) (lf 1144000075715608604) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 8265006136212335362102) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699579599) (lf 1103500665357533196) (lf 140202699579599) (lf 140202699579599)) (lf 3457381)) (node (node (lf 18143888187405) (lf 7896125290236420390952) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512599404548) (lf 123158187999296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500738601) (lf 1103512764146368586) (lf 66527500738601) (lf 66527500738601)) (lf 837764098019508268)) (node (node (lf 810742502202318980) (lf 864785694508711980) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14027448519) (lf 14630551642) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 972868784883105830) (lf 2007251) (lf 2007251)) (lf 954868683447631936))) (node (node (node (lf 1663115) (lf 6862963500321660567580) (lf 1663115) (lf 1663115)) (node (lf 12148170915) (lf 12080578612) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509781) (lf 1035947767908565082) (lf 123709622509781) (lf 123709622509781)) (lf 3473717)) (node (node (lf 117110136283283) (lf 6715425583125804515368) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956087) (lf 7896161326730020814902) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 1103512760925143066) (lf 123709622460577) (lf 123709622460577)) (lf 3473785)) (node (node (lf 4228128799) (lf 963862687287787560) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 8855392024062220468288) (lf 127008023044291) (lf 127008023044291)) (node (lf 925797) (lf 8560262102494514708488) (lf 925797) (lf 925797)) (lf 819754097288069172)) (node (node (lf 26940786663461) (lf 8855355984270085161004) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353741) (lf 17046683768) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800679) (lf 8191327254005001420868) (lf 8523800679) (lf 8523800679)) (lf 14362435670))))) (node (node (node (node (node (lf 286725) (lf 1106020) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 954857687056285740) (lf 26940786647049) (lf 26940786647049)) (node (lf 1008921229322190992) (lf 963882478497087564) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783975) (lf 8560262142076933308496) (lf 17114783975) (lf 17114783975))) (node (node (lf 81000834017453136398098442) (lf 774704904525938716) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550824099) (lf 918833286741590068) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1080983765390327898) (lf 1794139) (lf 1794139)) (lf 3277113)) (node (node (lf 14295408773) (lf 7896017203845363302440) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705583) (lf 8855419040162426601526) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013430876934635680) (lf 1103489671583268896) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3416479)) (node (node (lf 53330676293661) (lf 1008898683561574440) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 963875880085143616) (lf 1663051) (lf 1663051)) (node (lf 630829) (lf 7969687071156861091852) (lf 630829) (lf 630829)) (lf 864790093830291508))) (node (node (node (lf 1597587) (lf 116557293224020) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 1080958476085919788) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134419) (lf 1144026463994839116) (lf 14430134419) (lf 14430134419)) (lf 1720444884026638398)) (node (node (lf 1433745) (lf 105563585773596) (lf 1433745) (lf 1433745)) (node (lf 93696104730988573316399126) (lf 8265123228703135580212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853205) (lf 131949449314404) (lf 14832853205) (lf 14832853205)) (lf 3162443)) (node (node (lf 14563942551) (lf 819747499211669544) (lf 14563942551) (lf 14563942551)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1103489671985922086) (lf 61029808136231) (lf 61029808136231)) (lf 10470121500)) (node (node (lf 11208532131) (lf 8855247897879028072492) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1144019866924908608) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 8560262109091584475156) (lf 16040911023) (lf 16040911023)) (lf 864791193341919286))) (node (node (node (lf 11074117765) (lf 1144034161448697946) (lf 11074117765) (lf 11074117765)) (node (lf 95119165653132) (lf 8855256909476329340980) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002018649834291348) (lf 8855473099850629562452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195149)) (node (node (lf 5436219409) (lf 918820093944234012) (lf 5436219409) (lf 5436219409)) (node (lf 4362526761) (lf 9372026952319524274228) (lf 4362526761) (lf 4362526761)) (node (lf 69825498701855) (lf 1103492968507588616) (lf 69825498701855) (lf 69825498701855)) (lf 3391835)) (node (node (lf 120409073885339) (lf 112161460944936) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 981886980059775034) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 1103490773510832196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 954855489308098600)) (node (node (lf 95119098552483) (lf 8264979109117012951084) (lf 95119098552483) (lf 95119098552483)) (node (lf 990906280989720716) (lf 131955623329876) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175186152) (lf 8191327230915257237530) (lf 16175186152) (lf 16175186152)) (lf 864793392365174842))) (node (node (node (lf 1188972292462395396) (lf 139647305891960) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16040583343) (lf 8855301945472603127860) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571222) (lf 1144031961552814166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559)) (node (node (lf 12013756563) (lf 6641602578033813061672) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 112162400469046) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144036915530088654) (lf 134700106907668) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3482023)) (node (node (lf 88521223397517) (lf 918826691014000680) (lf 88521223397517) (lf 88521223397517)) (node (lf 112163408068740) (lf 139650862661696) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957033582760) (lf 6272586614173472079880) (lf 131957033582760) (lf 131957033582760)) (lf 963864887317676076)) (node (node (lf 100616656707747) (lf 119858310889516) (lf 100616656707747) (lf 100616656707747)) (node (lf 16040714443) (lf 131956428636256) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 8560262121186212380714) (lf 1859795) (lf 1859795)) (lf 1035933476740448320)))) (node (node (node (node (lf 1106053) (lf 16107266160) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 963864884968865836) (lf 92919941079177) (lf 92919941079177)) (node (lf 1080987069898653840) (lf 8855446073854818779212) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16577781943)) (node (node (lf 112711552868493) (lf 7084360458003596869660) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557072917) (lf 7896161325630509187124) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 1080987063388242016) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440955)) (node (node (lf 7822230220957683957892) (lf 810740299956912168) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691372719) (lf 1080963973644058678) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 1103509462792863776) (lf 15504007363) (lf 15504007363)) (lf 3441023)) (node (node (lf 15100813469) (lf 1035920281325846568) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455107) (lf 9371909865326282195008) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584177088541343790) (lf 7969849200743446724620) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 963869285364187188))) (node (node (node (lf 872488965) (lf 981902375571374166) (lf 872488965) (lf 872488965)) (node (lf 12550791339) (lf 1035922480349102124) (lf 12550791339) (lf 12550791339)) (node (lf 48933972369477) (lf 8486466160781729382484) (lf 48933972369477) (lf 48933972369477)) (lf 140204243140798)) (node (node (lf 1433735) (lf 864776898415689756) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 9371927873127721943092) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 9372026979807314968678) (lf 15101305037) (lf 15101305037)) (lf 3178833)) (node (node (lf 14563844233) (lf 8855274917277769089064) (lf 14563844233) (lf 14563844233)) (node (lf 4362477601) (lf 12483067962) (lf 4362477601) (lf 4362477601)) (node (lf 128108608643239) (lf 1103509463195516966) (lf 128108608643239) (lf 128108608643239)) (lf 1035913685262712860)) (node (node (lf 11476983971) (lf 7084369473998944649260) (lf 11476983971) (lf 11476983971)) (node (lf 5436448837) (lf 1144019866925072448) (lf 5436448837) (lf 5436448837)) (node (lf 9372026984762097385646) (lf 7010483408616565243930) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 954863185889493046))) (node (node (node (lf 13221798021) (lf 1144037459715145824) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 7527109350565335220276) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 981902373222563926) (lf 47834326425623) (lf 47834326425623)) (lf 3195157)) (node (node (lf 10805715081) (lf 8265105201110486532124) (lf 10805715081) (lf 10805715081)) (node (lf 8120705077) (lf 8855274924974350483510) (lf 8120705077) (lf 8120705077)) (node (lf 140202833862875) (lf 1103512759717183496) (lf 140202833862875) (lf 140202833862875)) (lf 3318163)) (node (node (lf 981886983818403978) (lf 123156577386536) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14161600707) (lf 1035930176930496570) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 1103503967650562116) (lf 62129454243941) (lf 62129454243941)) (lf 92368037249064)) (node (node (lf 95119098552453) (lf 105564659515436) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302214727) (lf 123159664394326) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 972865486348222496) (lf 974931) (lf 974931)) (lf 102263910334522))) (node (node (node (lf 1138699) (lf 7084306414808068325404) (lf 1138699) (lf 1138699)) (node (lf 91882494649641645491159056) (lf 116560312827956) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1777753) (lf 1080981566367072342) (lf 1777753) (lf 1777753)) (lf 3178801)) (node (node (lf 46731190509573) (lf 7822194198753371848744) (lf 46731190509573) (lf 46731190509573)) (node (lf 104466155389082) (lf 123157516910646) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457315872) (lf 1103509461987557396) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506547)) (node (node (lf 121506840682645) (lf 954855486690852904) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 8855355995265201438784) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040681643) (lf 747672308155727880) (lf 16040681643) (lf 16040681643)) (lf 94567328940076)) (node (node (lf 127005875298467) (lf 131952938975276) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 16107044964) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 1044953867785797680) (lf 2007253) (lf 2007253)) (lf 1144019867529101376)))) (node (node (node (node (lf 1597573) (lf 17046790270) (lf 1597573) (lf 1597573)) (node (lf 92919873962120) (lf 8265123224305089069100) (lf 92919873962120) (lf 92919873962120)) (node (lf 6107619411) (lf 1080976068271964236) (lf 6107619411) (lf 6107619411)) (lf 1693419988264484952)) (node (node (lf 112711552966797) (lf 810733701544968220) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152566751380) (lf 954862085102796852) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610245066955) (lf 1035951067651424352) (lf 122610245066955) (lf 122610245066955)) (lf 3522881)) (node (node (lf 14429642899) (lf 100066832859176) (lf 14429642899) (lf 14429642899)) (node (lf 140200551866551) (lf 1080963974181027894) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047258211) (lf 1103489671851704356) (lf 7047258211) (lf 7047258211)) (lf 105562444922887)) (node (node (lf 15100813457) (lf 6862999537914772619308) (lf 15100813457) (lf 15100813457)) (node (lf 13758980291) (lf 981890279936835648) (lf 13758980291) (lf 13758980291)) (node (lf 16175194287) (lf 7010456383720266088468) (lf 16175194287) (lf 16175194287)) (lf 98965375451188))) (node (node (node (lf 1409392645) (lf 117657073123414) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522516036) (lf 8265123246295321624660) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3514795)) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 9371954894725486215220) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832738461) (lf 1103469878763061256) (lf 14832738461) (lf 14832738461)) (lf 3424597)) (node (node (lf 118757994446996) (lf 7822284270745919422504) (lf 118757994446996) (lf 118757994446996)) (node (lf 12953567392) (lf 7822338323837052616762) (lf 12953567392) (lf 12953567392)) (node (lf 131407143526567) (lf 134703462531120) (lf 131407143526567) (lf 131407143526567)) (lf 810740301231980584)) (node (node (lf 15235113123) (lf 7896026213243641315372) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 123158993305676) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 7969741122048971030554) (lf 62129856913489) (lf 62129856913489)) (lf 100064618643510))) (node (node (node (lf 319495) (lf 131950724382820) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 105565196386356) (lf 4228243499) (lf 4228243499)) (node (lf 135804653084887) (lf 9371927891819419615318) (lf 135804653084887) (lf 135804653084887)) (lf 3375389)) (node (node (lf 1543675923) (lf 1035913683048103964) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058061565992) (lf 7822284278442500816950) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 122610245099727) (lf 1103489670241091596) (lf 122610245099727) (lf 122610245099727)) (lf 3490145)) (node (node (lf 18143888236565) (lf 11275272232) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 116561118134336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 1103509465343000646) (lf 66527500754985) (lf 66527500754985)) (lf 92368305848360)) (node (node (lf 774711505958748292) (lf 8265006130714777223212) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7449731143) (lf 14362280022) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 8191327236412815376420) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12886040640))) (node (node (node (lf 1155211) (lf 756690507358601244) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 12080414772) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 8486511200076538052698) (lf 66526963769429) (lf 66526963769429)) (lf 3375413)) (node (node (lf 12147925139) (lf 774711501595705384) (lf 12147925139) (lf 12147925139)) (node (lf 35738356244527) (lf 139650191573046) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025179345) (lf 1103473178505953306) (lf 123710025179345) (lf 123710025179345)) (lf 3408249)) (node (node (lf 990879889489084556) (lf 8265105207707556298792) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 8043735284817523802176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973564586) (lf 1044909887320358920) (lf 15973564586) (lf 15973564586)) (lf 94567329103916)) (node (node (lf 8486322021408760414342) (lf 7896125292435443646508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123709085573325) (lf 15436021862) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 8560172060188781084734) (lf 8121147495) (lf 8121147495)) (lf 14228185172)))) (node (node (node (node (lf 1204363) (lf 963886877818667092) (lf 1204363) (lf 1204363)) (node (lf 127554691563656) (lf 1008900881242652716) (lf 127554691563656) (lf 127554691563656)) (node (lf 14295916739) (lf 1035940072535146572) (lf 14295916739) (lf 14295916739)) (lf 69826438225983)) (node (node (lf 385055) (lf 100066027552796) (lf 385055) (lf 385055)) (node (lf 4228309031) (lf 8486466143189543338036) (lf 4228309031) (lf 4228309031)) (node (lf 999920078253801626) (lf 1144037459111116896) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211591)) (node (node (lf 10805764245) (lf 8043600163634562908200) (lf 10805764245) (lf 10805764245)) (node (lf 1144019871287689398) (lf 7896071256936496496698) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 13134550210374361710628) (lf 1103509463061299236) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 810733704162213916)) (node (node (lf 1335331) (lf 7822230229749414133804) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 9371954901322555981888) (lf 14698504387) (lf 14698504387)) (node (lf 140203907735759) (lf 7969759133148945661972) (lf 140203907735759) (lf 140203907735759)) (lf 98965375615028))) (node (node (node (lf 9463472261) (lf 119856096378970) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 8043600170231632674868) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 1035944469373681748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260681)) (node (node (lf 3288473609) (lf 10469965852) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 1144013269855141940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034767) (lf 134699301601288) (lf 53332690034767) (lf 53332690034767)) (lf 3424599)) (node (node (lf 1269787) (lf 864783494143279144) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 918836585276473402) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1103489673596534846) (lf 135805189808295) (lf 135805189808295)) (lf 864783496492089384)) (node (node (lf 55528357437477) (lf 8855256905078282829868) (lf 55528357437477) (lf 55528357437477)) (node (lf 990906280989769924) (lf 13691191372) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7583965233) (lf 7453340374375221149722) (lf 7583965233) (lf 7583965233)) (lf 100064618807350))) (node (node (node (lf 1368199) (lf 1080990363735162982) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 8043645206227906461748) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 1008923972329013334) (lf 122609976533143) (lf 122609976533143)) (lf 3522845)) (node (node (lf 10403094675) (lf 8855473069064303984668) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 864791190724673590) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708973774) (lf 1103509461450686476) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457383)) (node (node (lf 1279039888305635348) (lf 8043699242826365239336) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747289283) (lf 12885721152) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642281) (lf 1103509466014089296) (lf 66528037642281) (lf 66528037642281)) (lf 864785695783780396)) (node (node (lf 1368103) (lf 9371810775139363586092) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 131956025983066) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 1044926379994775590) (lf 2007219) (lf 2007219)) (lf 963875882433953856))) (node (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 139650057355316) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 1080983764853358682) (lf 14564384981) (lf 14564384981)) (lf 3506485)) (node (node (lf 10537312389) (lf 7084360464600666636328) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956063) (lf 8855392018564662329398) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 1103472079396962336) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506553)) (node (node (lf 2080595991) (lf 9371909852132142661672) (lf 2080595991) (lf 2080595991)) (node (lf 127008023109831) (lf 954868682172563520) (lf 127008023109831) (lf 127008023109831)) (node (lf 925773) (lf 7010429357724455305228) (lf 925773) (lf 925773)) (lf 819754091852234763)) (node (node (lf 3288670247) (lf 918828890037256236) (lf 3288670247) (lf 3288670247)) (node (lf 123709085556881) (lf 954875277900152908) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800663) (lf 8560262135479863541828) (lf 8523800663) (lf 8523800663)) (lf 14630838362))))) (node (node (node (node (node (lf 548869) (lf 1138788) (lf 548869) (lf 548869)) (node (lf 3288670217) (lf 9371900847131911159852) (lf 3288670217) (lf 3288670217)) (node (lf 1080978823360118928) (lf 9371909871923351961676) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114783959) (lf 8781623070961850581072) (lf 17114783959) (lf 17114783959))) (node (node (lf 112709673787525) (lf 8855211860285916020764) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550824083) (lf 8855355988668131672116) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 9372026973210245202010) (lf 52232909905947) (lf 52232909905947)) (lf 3309881)) (node (node (lf 14295670933) (lf 8264952085320225423400) (lf 14295670933) (lf 14295670933)) (node (lf 106115691405495) (lf 981884782378696758) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859683) (lf 1103490771094913056) (lf 1859683) (lf 1859683)) (lf 3359103)) (node (node (lf 10625612834976808796176) (lf 1080956277062664232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99739700883462732043010058) (lf 8486466149786613104704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7010483400919983849484) (lf 1957999) (lf 1957999)) (lf 12080701492))) (node (node (node (lf 1597603) (lf 116557561659476) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 94566053871660) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 8043744303011894837332) (lf 14698569923) (lf 14698569923)) (lf 140203773386943)) (node (node (lf 1695889) (lf 7527136358968959959068) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 981883681524891700) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853197) (lf 1144046255204073572) (lf 14832853197) (lf 14832853197)) (lf 3195211)) (node (node (lf 14563860617) (lf 7084387486198430908456) (lf 14563860617) (lf 14563860617)) (node (lf 4362592305) (lf 117660227125306) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798886) (lf 1103490771497566246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 963856091224653852)) (node (node (lf 11476967587) (lf 810742498980167724) (lf 11476967587) (lf 11476967587)) (node (lf 5167996997) (lf 1035933475465379904) (lf 5167996997) (lf 5167996997)) (node (lf 17114718415) (lf 8191102048734865047574) (lf 17114718415) (lf 17114718415)) (lf 12214919222))) (node (node (node (lf 13221601413) (lf 123154631262304) (lf 13221601413) (lf 13221601413)) (node (lf 11611177100) (lf 819754096281436212) (lf 11611177100) (lf 11611177100)) (node (lf 1761367) (lf 1035944470581657684) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 9731940489) (lf 954848889621086236) (lf 9731940489) (lf 9731940489)) (node (lf 8120705079) (lf 1144013269855305780) (lf 8120705079) (lf 8120705079)) (node (lf 69825364451415) (lf 1103496267042521096) (lf 69825364451415) (lf 69825364451415)) (lf 3440987)) (node (node (lf 120409073868947) (lf 116559507521576) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 1035930175722520634) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266164902) (lf 1103492972534120516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 963862688294420520)) (node (node (lf 99517145063587) (lf 837764095402262572) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436465227) (lf 14228062292) (lf 5436465227) (lf 5436465227)) (node (lf 16175186128) (lf 8560262112390119358490) (lf 16175186128) (lf 16175186128)) (lf 12483387450))) (node (node (node (lf 11342520453) (lf 6346436651858344083484) (lf 11342520453) (lf 11342520453)) (node (lf 91880723694654925561987088) (lf 864790092555223092) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076770979996205891734) (lf 8855473100950141190230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260711)) (node (node (lf 14161240211) (lf 6715389554328785485864) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 116560447045686) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1103486372243030036) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 86322065875085) (lf 9371864816135868874792) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 7822338327135587500096) (lf 116561454579844) (lf 116561454579844)) (node (lf 16108036264) (lf 693629112627183624) (lf 16108036264) (lf 16108036264)) (lf 981879286095626284)) (node (node (lf 100617059377319) (lf 123156845821996) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966972615) (lf 15033368672) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 972881979022753840) (lf 1859763) (lf 1859763)) (lf 1080969473014235200)))) (node (node (node (node (lf 1138821) (lf 1106040) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 8486466138791496826924) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728595) (lf 1008918474770874444) (lf 1728595) (lf 1728595)) (lf 16577650871)) (node (node (lf 95118293049477) (lf 98966515908636) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387137825643986964) (lf 8265096207105371308084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350219) (lf 123153356193888) (lf 122610379350219) (lf 122610379350219)) (lf 3506491)) (node (node (lf 1237015) (lf 9371756729744811786280) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 100063612010550) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007331) (lf 1103512761327796256) (lf 15504007331) (lf 15504007331)) (lf 3506559)) (node (node (lf 106113677893777) (lf 1080956277599633448) (lf 106113677893777) (lf 106113677893777)) (node (lf 120410416455883) (lf 981890278594658368) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194343) (lf 8191327223218675843084) (lf 16175194343) (lf 16175194343)) (lf 963869285632622644))) (node (node (node (lf 1409359877) (lf 1008923973335646294) (lf 1409359877) (lf 1409359877)) (node (lf 12550758563) (lf 1144008871808794668) (lf 12550758563) (lf 12550758563)) (node (lf 48933972369429) (lf 8855401042256591503444) (lf 48933972369429) (lf 48933972369429)) (lf 140203706269886)) (node (node (lf 1695879) (lf 9371810766343270563868) (lf 1695879) (lf 1695879)) (node (lf 135802505322647) (lf 1008905279289163828) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 1144040757646000230) (lf 15101304989) (lf 15101304989)) (lf 3342673)) (node (node (lf 14563942537) (lf 837761897721184296) (lf 14563942537) (lf 14563942537)) (node (lf 1441187619047604256) (lf 131953878499386) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777095) (lf 1103489672254357546) (lf 131407277777095) (lf 131407277777095)) (lf 85771236081692)) (node (node (lf 12013854883) (lf 100067101294636) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 116561923440716) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 7453205266386399789082) (lf 1974385) (lf 1974385)) (lf 963870384875814966))) (node (node (node (lf 7231862348606289805445) (lf 1144037459983581280) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228259887) (lf 837768493448773684) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 8486484176279750525014) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391)) (node (node (lf 14026940553) (lf 8486466129995403804700) (lf 14026940553) (lf 14026940553)) (node (lf 8120606761) (lf 837769594302578742) (lf 8120606761) (lf 8120606761)) (node (lf 123710025162959) (lf 1103466580496564236) (lf 123710025162959) (lf 123710025162959)) (lf 3375457)) (node (node (lf 8043618171440365453450) (lf 11275108392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235342531) (lf 1080966173204283450) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 1103509465208782916) (lf 66527500755045) (lf 66527500755045)) (lf 92368305684520)) (node (node (lf 99517145063557) (lf 7527136367765052981292) (lf 99517145063557) (lf 99517145063557)) (node (lf 6375989323) (lf 14362116182) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 7453340377673756033056) (lf 974899) (lf 974899)) (lf 102263910498362))) (node (node (node (lf 106507) (lf 92369446043676) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 9372026971011221946454) (lf 53332287348821) (lf 53332287348821)) (lf 3211569)) (node (node (lf 46732801187861) (lf 7895981175048344272936) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816283967642) (lf 12214632502) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457250336) (lf 1103472078725873686) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539315)) (node (node (lf 121506572181645) (lf 954855488033030184) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 918839885153534016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15235375275) (lf 7969741112153366380552) (lf 15235375275) (lf 15235375275)) (lf 1080958477629521964)) (node (node (lf 127005875364007) (lf 11543707692) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192781) (lf 983140) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 1071975465952673840) (lf 2007221) (lf 2007221)) (lf 1144019867797536832)))) (node (node (node (node (lf 1138823) (lf 112159514984524) (lf 1138823) (lf 1138823)) (node (lf 127554691580068) (lf 981879283478380588) (lf 127554691580068) (lf 127554691580068)) (node (lf 5839151123) (lf 112158239916108) (lf 5839151123) (lf 5839151123)) (lf 2007261)) (node (node (lf 6346382602072256233604) (lf 8855247889082935050268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098977826827436180) (lf 9371900851529957670964) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245001371) (lf 9371981940512506298464) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 14429905047) (lf 7527091329569755938856) (lf 14429905047) (lf 14429905047)) (node (lf 140200551866543) (lf 9372026953419035902006) (lf 140200551866543) (lf 140200551866543)) (node (lf 6778806341) (lf 1103490771363348516) (lf 6778806341) (lf 6778806341)) (lf 756690508365234204)) (node (node (lf 15101075617) (lf 7084360466799689891884) (lf 15101075617) (lf 15101075617)) (node (lf 14698520779) (lf 1008911876358930496) (lf 14698520779) (lf 14698520779)) (node (lf 140203907735783) (lf 7969687075554907602964) (lf 140203907735783) (lf 140203907735783)) (lf 1035926879670681652))) (node (node (node (lf 2483134469) (lf 117656804851798) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 7527091336166825705524) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522515988) (lf 9371927890719907987540) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178761)) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161174) (lf 1035926877187637300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8265136760400524181660) (lf 1103472077786349576) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490133)) (node (node (lf 118757323341960) (lf 7896071247040891846696) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953567392) (lf 7896125300132025040954) (lf 12953567392) (lf 12953567392)) (node (lf 127008828350631) (lf 134703730999344) (lf 127008828350631) (lf 127008828350631)) (lf 819747500218302504)) (node (node (lf 8338730055520019054755) (lf 8043600165833586163756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301381) (lf 13691027532) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913457) (lf 7010528444612839030810) (lf 62129856913457) (lf 62129856913457)) (lf 100064887078966))) (node (node (node (lf 581639) (lf 9060679780) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 7527136372163099492404) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 1008923970986836054) (lf 122610110881943) (lf 122610110881943)) (lf 3391773)) (node (node (lf 1812111379) (lf 1080949679992897564) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732654632) (lf 7896071254737473241142) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 140202699612375) (lf 1103490769752735756) (lf 140202699612375) (lf 140202699612375)) (lf 3514795)) (node (node (lf 18143888236557) (lf 139649252048936) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1103512763877933126) (lf 66528037642341) (lf 66528037642341)) (lf 1144006673389568040)) (node (node (lf 810740302977712260) (lf 864785693166534700) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7449862223) (lf 139652339056726) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8560262117887677497380) (lf 2023669) (lf 2023669)) (lf 918839886428602432))) (node (node (node (lf 1269899) (lf 6641602571436743295004) (lf 1269899) (lf 1269899)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (node (lf 1549304248486510676) (lf 8855446081551400173658) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3391797)) (node (node (lf 14295408787) (lf 774711502937882664) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244511) (lf 918834386253217846) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025113761) (lf 1103490770692259866) (lf 123710025113761) (lf 123710025113761)) (lf 3424633)) (node (node (lf 990878240020267148) (lf 963862685945610280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118211393151171) (lf 8265096213702441074752) (lf 118211393151171) (lf 118211393151171)) (node (lf 15168258218) (lf 8191246156226359771144) (lf 15168258218) (lf 15168258218)) (lf 1144008872681259052)) (node (node (lf 8486322024707295297670) (lf 8043699245025388494892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132505178595533) (lf 16107110512) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147479) (lf 7969903271426765963326) (lf 8121147479) (lf 8121147479)) (lf 14228217940)))) (node (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 9371981929517390020684) (lf 14295916691) (lf 14295916691)) (lf 1720444884563640414)) (node (node (lf 81605370723245044590002182) (lf 8855256896282189807644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228309015) (lf 8855401024664405458996) (lf 4228309015) (lf 4228309015)) (node (lf 990912328639266970) (lf 1080990361923141732) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260743)) (node (node (lf 10134659209) (lf 8264961092519480180776) (lf 10134659209) (lf 10134659209)) (node (lf 1144019871287689390) (lf 8043645209526441345082) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1892455) (lf 1103512761596231716) (lf 1892455) (lf 1892455)) (lf 819740903148535836)) (node (node (lf 2617548835) (lf 8043591158634331406380) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 1035933474257403968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735727) (lf 7453340371076686266388) (lf 140203907735727) (lf 140203907735727)) (lf 1144013270459334708))) (node (node (node (lf 11074084997) (lf 1080983766665396314) (lf 11074084997) (lf 11074084997)) (node (lf 95119165653132) (lf 8264961099116549947444) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002018649834406036) (lf 1080980466318475348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293449)) (node (node (lf 5435957257) (lf 139648446742556) (lf 5435957257) (lf 5435957257)) (node (lf 4362526773) (lf 1035926878395613236) (lf 4362526773) (lf 4362526773)) (node (lf 69825498701915) (lf 1103486371437723656) (lf 69825498701915) (lf 69825498701915)) (lf 3490135)) (node (node (lf 50031738724379) (lf 8855301938875533361192) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 8855355991966666555450) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 1103490773108179006) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 11275395112)) (node (node (lf 55528894308389) (lf 819749698234925100) (lf 55528894308389) (lf 55528894308389)) (node (lf 936861435992506508) (lf 117661971955796) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 7969849208440028119066) (lf 62129454063665) (lf 62129454063665)) (lf 100064887242806))) (node (node (node (lf 1630343) (lf 126453166309478) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 8265006135112823734324) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068439) (lf 1035945568885309526) (lf 135804653068439) (lf 135804653068439)) (lf 3178785)) (node (node (lf 14161191059) (lf 1035913684256079900) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814563866) (lf 8486367065097252634678) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1144037465621479638) (lf 1103512759985618956) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162479)) (node (node (lf 1279039888305635340) (lf 8265060171711282511912) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289221) (lf 126456722931776) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404841) (lf 1103509466550960216) (lf 132506789404841) (lf 132506789404841)) (lf 11543863340)) (node (node (lf 88858040197222780681601030) (lf 112161729380396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 14630715482) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 8191327237512327004198) (lf 2023651) (lf 2023651)) (lf 981890281211904064))) (node (node (node (lf 24740957921293) (lf 7527046286976412385308) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550856883) (lf 7896125296833490157620) (lf 12550856883) (lf 12550856883)) (node (lf 15101272279) (lf 119854821310554) (lf 15101272279) (lf 15101272279)) (lf 3522869)) (node (node (lf 12147990677) (lf 98967321215016) (lf 12147990677) (lf 12147990677)) (node (lf 34638576148527) (lf 954863184614424630) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714764448) (lf 1103473178908606496) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539321)) (node (node (lf 6375596059) (lf 981877084455125032) (lf 6375596059) (lf 6375596059)) (node (lf 963883583311200390) (lf 9371900858127027437632) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 925741) (lf 5903651734897633214476) (lf 925741) (lf 925741)) (lf 819754097556504628)) (node (node (lf 26940786663433) (lf 9371864818334892130348) (lf 26940786663433) (lf 26940786663433)) (node (lf 132505178579089) (lf 8855392030659290234956) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800631) (lf 8191327255104513048646) (lf 8523800631) (lf 8523800631)) (lf 14630871130))))) (node (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 8043744281021662281772) (lf 7046832169) (lf 7046832169)) (node (lf 8855446076609906966672) (lf 9371927886321861476428) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114783927) (lf 8560289168072744091736) (lf 17114783927) (lf 17114783927))) (node (node (lf 95118293082253) (lf 774704905868115996) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 918833288083767348) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 1144034160576233562) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359035)) (node (node (lf 99516339626117) (lf 810740298614734888) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691405487) (lf 8855446061760190873654) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913040483) (lf 1103492970118201376) (lf 6913040483) (lf 6913040483)) (lf 3383707)) (node (node (lf 10805813393) (lf 92367030616104) (lf 10805813393) (lf 10805813393)) (node (lf 12175202411205714526218) (lf 8855401031261475225664) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826572574823) (lf 7969759128750899150860) (lf 69826572574823) (lf 69826572574823)) (lf 12080734260))) (node (node (node (lf 7158066364012550996100) (lf 1144030862645379156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1144008871808630828) (lf 12550774955) (lf 12550774955)) (node (lf 14698569875) (lf 8265105231896812109908) (lf 14698569875) (lf 14698569875)) (lf 140204243271902)) (node (node (lf 1433739) (lf 7896071240443822080028) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 8855419039062914973748) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 139646433427556) (lf 14832853149) (lf 14832853149)) (lf 3244363)) (node (node (lf 10805747849) (lf 102265856147496) (lf 10805747849) (lf 10805747849)) (node (lf 4362592289) (lf 119859250413626) (lf 4362592289) (lf 4362592289)) (node (lf 108203214755541699262988326) (lf 1103492970520854566) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 963856091493089308)) (node (node (lf 12013838499) (lf 9371756731943835041836) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 9371981922920320254016) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 8191327228716233981974) (lf 17114718383) (lf 17114718383)) (lf 12214951990))) (node (node (node (lf 11074183301) (lf 123154362990688) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 7084387492795500675124) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 1080980466855444564) (lf 52232775721031) (lf 52232775721031)) (lf 3162383)) (node (node (lf 10805715085) (lf 9371900838335818137628) (lf 10805715085) (lf 10805715085)) (node (lf 8120623145) (lf 7084387493895012302902) (lf 8120623145) (lf 8120623145)) (node (lf 69825364451359) (lf 1103500665089097736) (lf 69825364451359) (lf 69825364451359)) (lf 3490139)) (node (node (lf 837755303000948874) (lf 117659019165736) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235326147) (lf 1080966172667314234) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 1103496271069052996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 981877086803935272)) (node (node (lf 99517413499043) (lf 8855274919476792344620) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436465223) (lf 139652204838996) (lf 5436465223) (lf 5436465223)) (node (lf 132507124957392) (lf 8781623041275036631066) (lf 132507124957392) (lf 132507124957392)) (lf 954865384912748602))) (node (node (node (lf 11342585993) (lf 6641584557038233780252) (lf 11342585993) (lf 11342585993)) (node (lf 91882494649641645491191848) (lf 9371810779537410097204) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798002144061472918) (lf 1035945570093285462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 94569274638376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104466155454634) (lf 117659958689846) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690018337) (lf 1103492969312894996) (lf 53332690018337) (lf 53332690018337)) (lf 3391859)) (node (node (lf 121506572230805) (lf 7896161319033439420456) (lf 121506572230805) (lf 121506572230805)) (node (lf 116561924366468) (lf 7896125303430559924288) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040878283) (lf 7010456377123196321800) (lf 16040878283) (lf 16040878283)) (lf 1008900883859898412)) (node (node (lf 127005338443943) (lf 11543543852) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040714439) (lf 139653010145376) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 972891874627551280) (lf 1728691) (lf 1728691)) (lf 105562176946240)))) (node (node (node (node (lf 1204357) (lf 1138808) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 8855401020266358947884) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839167571) (lf 9371954907919625748556) (lf 5839167571) (lf 5839167571)) (lf 1144050110474928310)) (node (node (lf 112710479093893) (lf 7527082315773431414812) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 954862083760619572) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350171) (lf 1144037459110953056) (lf 122610379350171) (lf 122610379350171)) (lf 3522875)) (node (node (lf 10256632915856606773254) (lf 6863008542915004121128) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117039) (lf 8855473083357955145782) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859779) (lf 1103473179177041956) (lf 1859779) (lf 1859779)) (lf 3539327)) (node (node (lf 123708011454621) (lf 1144006672785539112) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893214411) (lf 8486484164185122619456) (lf 13893214411) (lf 13893214411)) (node (lf 17114734831) (lf 8560262104693537964044) (lf 17114734831) (lf 17114734831)) (lf 981883684142137396))) (node (node (node (lf 2483101701) (lf 1008923973604081750) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 6863008549512073887796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 963886876543598676) (lf 46734814781461) (lf 46734814781461)) (lf 3318163)) (node (node (lf 1695919) (lf 112160655638556) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 8855446060660679245876) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 1144046255204139120) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 87970997764232) (lf 105564391079976) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953567392) (lf 12483231802) (lf 12953567392) (lf 12953567392)) (node (lf 131407277777063) (lf 1103509463463952426) (lf 131407277777063) (lf 131407277777063)) (lf 1144000076319801372)) (node (node (lf 15235080355) (lf 7527091331768779194412) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301387) (lf 117661435084876) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211049) (lf 7969714100451206758426) (lf 7584211049) (lf 7584211049)) (lf 981884783653765174))) (node (node (node (lf 73735) (lf 126453166162020) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 8855274923874838855732) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 8855419057754612645974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277079)) (node (node (lf 14027071633) (lf 963856090218020892) (lf 14027071633) (lf 14027071633)) (node (lf 8120705065) (lf 105565330604086) (lf 8120705065) (lf 8120705065)) (node (lf 140202833862871) (lf 1103469879031496716) (lf 140202833862871) (lf 140202833862871)) (lf 3408225)) (node (node (lf 981886983751221386) (lf 126455112319016) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161633475) (lf 9372026955618059157562) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 1103512763743715396) (lf 57731273498665) (lf 57731273498665)) (lf 1035920282600914984)) (node (node (lf 99517413499013) (lf 7822284272944942678060) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731147) (lf 126458199326806) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7969849211738563002400) (lf 811091) (lf 811091)) (lf 1144016568994218042))) (node (node (node (lf 221195) (lf 7527028272577902870556) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 1144031961552978006) (lf 66526426882133) (lf 66526426882133)) (lf 3244337)) (node (node (lf 10182981046450943836164) (lf 8043555127638289121320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 1103509462121775126) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3252619)) (node (node (lf 720662262378037388) (lf 9371900844932887904296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504384708614) (lf 9371864829330008408128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15973761226) (lf 8560036922513145774088) (lf 15973761226) (lf 15973761226)) (lf 1080958477897957420)) (node (node (lf 6715398561535624495238) (lf 139649520484396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12396644407632502292496) (lf 17046683748) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 1044957166320730160) (lf 2023543) (lf 2023543)) (lf 13691314252)))) (node (node (node (node (lf 1204359) (lf 112159515148364) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 8855419034664868462636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 1144026463994675276) (lf 14430150867) (lf 14430150867)) (lf 1999068)) (node (node (lf 7526974222789667537028) (lf 810733702887145500) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152566636692) (lf 8043744285419708792884) (lf 134152566636692) (lf 134152566636692)) (node (lf 999920078253867210) (lf 1080987063925211232) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227973)) (node (node (lf 118209782145171) (lf 7822239234749645635624) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200551833775) (lf 1144014369366933558) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047258181) (lf 1103492970386636836) (lf 7047258181) (lf 7047258181)) (lf 774704900767711239)) (node (node (lf 123708011454609) (lf 98967589650476) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893198019) (lf 8855446067257749012544) (lf 13893198019) (lf 13893198019)) (node (lf 132507192058063) (lf 7010483405318030360596) (lf 132507192058063) (lf 132507192058063)) (lf 1080962875944468532))) (node (node (node (lf 2483200005) (lf 117657073287254) (lf 2483200005) (lf 2483200005)) (node (lf 3020251149) (lf 7822239241346715402292) (lf 3020251149) (lf 3020251149)) (node (lf 1531270608053633044) (lf 1008922871475208276) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211529)) (node (node (lf 3288473613) (lf 10469802012) (lf 3288473613) (lf 3288473613)) (node (lf 1107986125593821334) (lf 1080962874132430900) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 1103473177297993736) (lf 1826911) (lf 1826911)) (lf 3539285)) (node (node (lf 118757994446984) (lf 8043645199630836695080) (lf 118757994446984) (lf 118757994446984)) (node (lf 1581216) (lf 8043699252721969889338) (lf 1581216) (lf 1581216)) (node (lf 135805726941351) (lf 134705744511024) (lf 135805726941351) (lf 135805726941351)) (lf 819747500486737960)) (node (node (lf 1351717) (lf 8264961094718503436332) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 126457528238156) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 7969759136447480545306) (lf 62129856716849) (lf 62129856716849)) (lf 1080963975187660854))) (node (node (node (lf 1122439) (lf 9329115236) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 7822284277342989189172) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415255) (lf 8486511197877514797142) (lf 135804250415255) (lf 135804250415255)) (lf 3440925)) (node (node (lf 1812127763) (lf 85769960849436) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 8043645207327418089526) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612367) (lf 1103492968776024076) (lf 140202699612367) (lf 140202699612367)) (lf 3391845)) (node (node (lf 15944730714125) (lf 7822338313941447966760) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 119859653066816) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 1103509465611436106) (lf 62129454227497) (lf 62129454227497)) (lf 819749699509993516)) (node (node (lf 810742502000967812) (lf 8855301941074556616748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027448523) (lf 123159932829786) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 8560289139485441769508) (lf 2007267) (lf 2007267)) (lf 954868683179196480))) (node (node (node (lf 1400971) (lf 6715389547731715719196) (lf 1400971) (lf 1400971)) (node (lf 12550840499) (lf 131953475846196) (lf 12550840499) (lf 12550840499)) (node (lf 1549304248956297302) (lf 1008926171352268890) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3424565)) (node (node (lf 99516339626131) (lf 9371720700947792756776) (lf 99516339626131) (lf 99516339626131)) (node (lf 69823350956091) (lf 918834387595395126) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890896033) (lf 1103509462390210586) (lf 123709890896033) (lf 123709890896033)) (lf 3449251)) (node (node (lf 990879889489035404) (lf 8486466136592473571368) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127007486173379) (lf 954868680830386240) (lf 127007486173379) (lf 127007486173379)) (node (lf 130857051963562) (lf 8191327221019652587528) (lf 130857051963562) (lf 130857051963562)) (lf 819754091852234759)) (node (node (lf 1384489) (lf 918828888695078956) (lf 1384489) (lf 1384489)) (node (lf 132506252353743) (lf 139654083887216) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 8560262132181328658494) (lf 8121147447) (lf 8121147447)) (lf 14362402902)))) (node (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 1008900882584829996) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698602707) (lf 1080976068808933452) (lf 14698602707) (lf 14698602707)) (lf 1720444884563640382)) (node (node (lf 1187979) (lf 819740902141902876) (lf 1187979) (lf 1187979)) (node (lf 3691307031) (lf 963869284357554228) (lf 3691307031) (lf 3691307031)) (node (lf 999919527894007962) (lf 126451891093604) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293511)) (node (node (lf 14563860629) (lf 819747497869492264) (lf 14563860629) (lf 14563860629)) (node (lf 1144019871287656622) (lf 864793391090106426) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 61029942616135) (lf 134701314867238) (lf 61029942616135) (lf 61029942616135)) (lf 819740903416971292)) (node (node (lf 2885984291) (lf 8264952087519248678956) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1080969471202197568) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 8560172037099036901396) (lf 17114718439) (lf 17114718439)) (lf 837769595577647158))) (node (node (node (lf 13221568645) (lf 119856096542810) (lf 13221568645) (lf 13221568645)) (node (lf 11611226276) (lf 819754094939258932) (lf 11611226276) (lf 11611226276)) (node (lf 9002984002601856041108) (lf 116556286427220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326217)) (node (node (lf 3288604689) (lf 918820092602056732) (lf 3288604689) (lf 3288604689)) (node (lf 3691421737) (lf 9371981916323250487348) (lf 3691421737) (lf 3691421737)) (node (lf 53332690034719) (lf 1103489669972656136) (lf 53332690034719) (lf 53332690034719)) (lf 3277145)) (node (node (lf 102814874558611) (lf 864783495485456424) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 954865382295502906) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 1103492972131467326) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 918826692020633640)) (node (node (lf 55528894341157) (lf 9371765739143089799212) (lf 55528894341157) (lf 55528894341157)) (node (lf 990906280989769868) (lf 123159530176596) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192074449) (lf 7969885237237047148570) (lf 132507192074449) (lf 132507192074449)) (lf 1144014369970962486))) (node (node (node (lf 9740061023700435124228) (lf 131950456012912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 864790091213045812) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061571270) (lf 1080981565830103126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195173)) (node (node (lf 10403111059) (lf 1080949680529866780) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 8855301946572114755638) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621479630) (lf 1103469879568367636) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3285391)) (node (node (lf 1279039888305586188) (lf 918826689671823400) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 116561924366530) (lf 131954281152576) (lf 116561924366530) (lf 116561924366530)) (node (lf 16108036326) (lf 8191029983444245594120) (lf 16108036326) (lf 16108036326)) (lf 918828891312324652)) (node (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 139652607492186) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 8560262118987189125158) (lf 2023635) (lf 2023635)) (lf 1008911878976176192))) (node (node (node (lf 42334217805837) (lf 7895981168451274506268) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 8043699249423435006004) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 1035947769116541018) (lf 15101272277) (lf 15101272277)) (lf 3424567)) (node (node (lf 14295474325) (lf 7527082322370501181480) (lf 14295474325) (lf 14295474325)) (node (lf 34638576148511) (lf 8855401025763917086774) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714698912) (lf 1103475377931894816) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3187075)) (node (node (lf 4228112407) (lf 981877085797302312) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 8043744292016778559552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 827469) (lf 7010456379322219577356) (lf 827469) (lf 827469)) (lf 837768496066019380)) (node (node (lf 2751782921) (lf 954857685714108460) (lf 2751782921) (lf 2751782921)) (node (lf 132506252353681) (lf 954875279242330188) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798679) (lf 8191327257303536304202) (lf 7986798679) (lf 7986798679)) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p23865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15d276fc33b06d53b762c880b081b3036408c4edb807a01a276cc34706c91c0e1f487029c670f9471942ad855a0a9c2f44e3d84c638f22e9c4110ba538ce1a08e329dab0f941be46658cca243a381c6250e053a5e13882d89c67116c1be47c787b2100a0b6c0c902da0ee404b4707804a0d8a0d3c1a703a50fc604e83f08ba71a3c2e9470384c616aa07bc0f7038a009a37bc6f706311c062ba851103ad1bfe0d381d68def098c31346ef8c0a189a332c6650d060b42376c62504c60c7a374c26301611b9606280688c9b0d041b24347868e0d142f440d780be193406b46e38c0a133c31346e18772185a15cc0cf08050ac615885e105711b7e750836c8dbb004c76a446188c2118a355c1011c65077612681dc870f01d43e3406d80da1aaa02fc04f00bd018e027806280c3013c030408180da02021b7c05506dd0db602a836c86e701c41c3436b80aa0daa1b8c05506e5078602a837083bf014c0ef410f80a60782028c051021d0e160388384871301c41c4408380da020a36ac6f70dd11aee37b86ba8cff1bdc33f46558e061952340c6ef0d01027637f809c8d471bfc36e46958dfe1a8a349c6950d251a3e34a868e8cfb1a5433e465b8d2a196a369c6d50da51b1e36a86c68d6b1b5435a46598daa196236dc6e30db51b6637186d88d5b1c1c37246918d221ab2365c6cb0dc11a1636586848d7f1b7c35f46838dbe1a0a32fc7010cbd174e37685d28dd71bac2e946e58dca174a487c053121d035e06b80511d2d393603b8e4c9c4f01747134e37819e38da1cec079073902660398098852b17b414a41ef80b607ba0fac05b03e907ce02d81f283e3016c0f8422f80ee08ba710c0771c4110f62f5843c86ff01741bf411980b2046204bc073012d02560398094888717ac221443f8bd610fa21dc5eb087511062f58440852717b414942978bda0a5a70ac0751c29052603a8148828f01d40a3414d80ea05321c0c05d07010df602e837c9c8717b47214e3f869238fa707c05b1c1d3b5e28780269dab00940eb4ed389f21022003c1fd000d3b4626f84e11d9f107c24e4ecd8b1e18b2003c0bb000d281e2608a0680d3015c0344ecb8222039a764c1a303a53a561ed80b09d23197431a490f84a23a42373c69b0d4b1c0435246ab805602021f8c6ab07e1199e1fe80b08c8f0324122409d8c8e0272328c7030dce174a135c2f7121d0776194826a800f013c00086cb0cce077400380031d290006027863d0ca2000234bc6ef0d2d1a8634886a08c8b18e43224ec7882612e42444ec58e121a2638186889d87097c18e4ec1832a140a75fc18106653af6234812308bd3aee17783328c6718cc35a4eb989121c24361c7030d851bd637b86f48d7b1af436a870c8d631c0c3584eb784e20b6a75ac1e505653ace0f482b29d630fe42e24eaf8bf613043104ead85de0cc2745ce8b066d3aae139830105b53a2e0638e8a8e0b1a3c34a86c90911192e38387051cf118de32587010c6d3aa61ee80b09d1f0fa426f4649818a192231cc6ef0c711a1e38386868c871c0432142699d1e09a2753c18f066d3a760298e9c9d4b02dc11c82688c9301cc01d80948c631a8404e86310c913a8e26f845e9d43199c365869e9d3f08ec0eb4e9d8342077a000c05f0002043a71ac03d1c693a6e32187010cd919c603c83d7016118be31786709d1701cc0b48e8a9d33017c746c09d1d1a18d274bc17b021d198637f86608d33031c19b465d8dfe1a620c2c185013a3a3432e414b80ea052a327c64f0dbe199274ac10f00be193632686ff0c693a4e317866683b3097c15b41d183a200440ec414f80ea053a748c1a103b9053e06f814e9d1f02743358e8d8dfe191a745c04101293a2602d825f034607ba743c05b04be068c0f84e2b8be2187c70cce190c2500fe01f8e2a9d0b01d40a741af8b2a18a20d6c1ad035e17a2044c4b3011118ce31986fa9d0717ac30b4e81830213aa73fc067026d39f608a82b69cf704f40ad4e798be2188233ac7030ce939de07e8e718bda39c273ac0cf033139ce0c083369ce309d41494e659cca13aa737c1a7004d39b635984349cd7010c0e94e698bfa1882733c4e91ccb1ac438186ce9cc717ac20b847b096203fc21e4e618bd609dc08282929cbf104421a4e5d894a185a374c6e90ba5396e1fe85c49cb3195c359c6f70d65395e06783369cab1b1c36a868c8d831c1c3604e538d821c1c3784e518912174c36286f70dd11ae638386b88cef1bdc33b4089831a02240b94e4f8bae388a726c25b045d392e2528395077539263098e4789d2102e37a86f70da1100620080a50815391620784329c630d2471842918bda0a4234ec69d0dbe193a721c27705211f1e03b82ed0f8d390605480ad004d069e0d381a90bd11186304846100ba0f7c1bf4e3f80ba0f7c1be4e3d87d202c271dc4ab077d38e62ee85e308c538de27a83db081138d602b821100d138ce07981c7004d38c603c83df0739119e23385df08c113de27b861689e313c430b4e2f87b238b602e834106fd38ae02b80cd00d138a627a83db09bd389e1ec837c9c4b1764711c4b30c2d38860d5822e9c3f1bcc36bc7030dad387625586169c37179c2ef81e9056d38663788e178e0e1c1270ac0e50291384e20d841d004d384613982f105b1383e0d5825903e938365aa847116b1382e16282cf1241) (q (ReplayFast.packedGroup 6 0x47c0828fb70fb1014e00a873900360464053807300ea014c23e811f02461c4c3a4831900d60bcc390813d097d0bce03a871f0f461ec409e81831b5501ae3a487130036014c0918125023e046423d847d08aa005439c807900e601ac03a8f9f08ae1c7c38887ab0f4604f40c182f305ea36446be8dad1b62358416780eb079a02d474c44578e72006c08c80530e92029c18c845708aa0b14180862b0fd91d2600d80530232115c091847d08aa02a4053809f06660c84313858f081201e403983bf0e87202c399c57b0fe11c6e38d877d059a1cda38dc2c1058e1cca389c01b02323c6c38940538036046478d80530e271ebc1608f010f1d131e039807705ae361c0ab8d9a84a705546cb81571b09014e00d81191f4a3d3400a8739014e014c18c87a700c3006c08c825300c20bc41808faf1f4101860868721027a17dc139807900e601ac03b80751b120b6c6c98db51afe1a2c346803302b219fc36382c51b560a8c3ec87131f4e048412884111de6359c24487ed016a01841e684c71d19094e390807700ea04f47da8db71b7a048412982ff1b7d014e7ba8052897f35ec6d540538646006c08c8fa51e9a005439c807300ea0cdc090871b027a014c3d58fa91b2a360c6b480ed01d602d425f82d100be1a1431e44bf814e007403a81f703fe07bc6d940538e36014c3c88297058e1d240e488450b021d9a029c5f704e604f400d8121030204647a6810d00d601dc03a8dc105b61a2c34686f50cfe196436386d30546057416082c700a61d0c20884731e4212246db8d690c2613bc1d484bf0976094405a85b907e11d0e3c48743052e072441085810ec1370600d812102323d3417e82ff1b7e11cc1608fb89b7f029c03c807300d6007403a8d951b82360c6b482c7053600cc02780b500be36cc31a81f51e3e02746e383cb0a7236fa38dc71f05823c0438d4fb580e601d47da8d948f230b043c84fb99e021e227dbc07300ea104423984351f6b36bc0ac8d829f67133c27e4fb18b021ed27d7cef30fd93eb620483be9f4b00547d286168fbb1f743d74fa5803600342f685eb02151f7616287dc8e430b143904f9d897a122278dc07900ea3b3a3e6c02b00c2191403640158f9a3e743e6801b0232398c39c80a9014e005403980750632062478d8fa502de05cc07480fd094e3eb43d4857f0f693eb603c807704e617dc16087890f221e3c2088473086a1abc35685050ae93e767ce8fab83120cca7cec07900ee3e8c07e8f9c9f531eac23987b09f4f1f6423987de9f4b01cc03a84ad031605ca7d1cfa30f460b2c3be4fa3858a0b043c14fa19f3e11cc3ec82f10f553e7e3ef82f10f611f363e6818902361ef43f4807900ee0af43cd8f9d852617942ba47cd80e601d40b780fd0f7a1e6c15e83370fd11f0e31984348eff1b5438547398f860cdc3e6879f02361ce23acc58f0b891ce616082c70efe1ce414b87cb039216043ac4d7b9b2605646bf415582a605546bd47c38f9a1f0c162879e9f3709640d581f09c5b045420b843b08c611941f28e2c836306c40d985e89f331b0c36784ea9f2f068c10681f09f2b0f3c19f852306e13e4e08082969f230f9c1c04ddb834a08ba6b7cd6f1ae607fc6ed4d6f840e07ec1028d6e9f1f15545f84f8d8aa215345f5464b8c961bc27c5c637016201d41764f89878e3c540f0463780ee096c05840ef8862018431b80ee9f0f012c0134f858a16182c2f44f83811609027c0c3d30a3e0db21b3c3df06cd3dfe172825b06313df6182827d05cd3dee259809302ed3de67b984c10d5e3dde70b861c9d7f0bbc75f4f75832a0cda7b9c40f08da10d27b6c40f1ed93996207846d0982399421a4f7188da13047578f6f89d61b4c3864f6d88da3abc21a86b30e153dae07e82929ed304141494f67883e12627b2c0db028d3d8e32a86ce9ec3096c18f436786920dfa1b1c04906c50d7e1af801306cd0ece064809886c301141d9834306c13d7e25e84ea9ebb128c20c843c9eb709dc1764f59883211027abc27705253d5608a8f538c1a11a27a8c2751e913d3e30682b4887f105c21f4f4d882e10f27a5c27505293d26306811505693d1e11382ec9e8b12941ca84969e87183408a847b08c539b62088e6d0d893d0612d831c9e7f072477a41098212110279ec473086a10cc074835502ee0f0c0c083eb09dd3cee2ec86169e7316740584f378b1e189a79ac0ff08793cce2eb856e9e631a1c3294f2f844e15c2796c22705cd3cae13b82e69e5309c416f4f2783060572792cebf09d53c8e1ed83ff01613c86208848a9e3f01c41e7809c9e3b01cc06380b09e3712cc04480b100e605ca78cc4a509393c5e02280969dd3033c7744f159d22017a74ac0cf1d293c4e284856e9b3b12b40bb4d899b7636740ab8d889e2300ec04b44d389a6107c24b4f0f81be051a786c4db1e1718143144f0981c609dc0a34f07883e128426484969e0b036c0b081469e0707440e98279052503960a3814b01ca125a76bc5111dad3c062f686169dff12bc741490f8962185a327c6070c4d0d361a6834b0bd10a8615080d3121e193c0284efd87b20dfa77dc6d50d8a121a77cc59b0c4d3bde1f3837e9deb09d41484ef38c0a133c3154ef18b4a189a777c4ad0c2d3bb62c785729dd701640584ee989ea0662773c4af0c2d3b9618f827d05d93b8e2d58ee18a12) (ReplayFast.packedGroup 6 0x30665f6855b1299219e1ab89428a97152c2aa8bf290c72fb47c68be8909b03147884843834a074a41fc50d004d20f62f88e190c3914b62968ef6817302e402f464f863a193c18c482d8a1e0e4c2b74829905220b443a81bd110520b60dc81bb112520a64328871037e219a318c1a303e9111e113823e82fb011404a406f80de0154223817d0c623b7a40ec829103a11c440c482988e611bc41642578a46095a40bc4b302ed205625784408fe3104421947158e821c5407687308fdb060427747a980b2017423380ad1eba1ea426f47e9894a0efa3f2c017001611fc085408184720202319c6330c251f7e2f385e108d109461288e9c8fbb183471647d9843a384232fc65f0cd91f5600c800b0bd60d923b2c1430ec91f062f185dd08c91ee62f68e228a8b1a9433145418a8a17742a047b18be218723d7c3950add1b9e04983c2870b0cfc7ca86e707091eae19f83848f5318143c747a7894a3c023cdc4af1e011e4600c800b06c91e3e02e8059082e1192224c05d00b2015c6bb8d5f089235d23c4cf770d991df673384328eeb128c30b476780b6016413a82b68adb016c02c830d056115ae2b5856d0a791d9613e82e88ec3067412bc25703bd1a5e34b86a68ebf14242bb475b8a623e5a3abc5a10a1214f20c2c179064e06123a9c6070c511b2e0d681ee8b130dcc2c486cb0d510d461a885e88e9f125471844d3894a0e342694749983215fc64e47398a1217342e58f130ae20e0c10e84871caa0b6239bc273027a3942399c5950e5b180c31347218be6184a38fc4170e3718342f44701822a18343804713895a13fa388c607061a18aa380c41f092e0d9c23446eb8be2184a341c395078119fe25e84868bdf024c120443782be396421b44ed80f201dc770425380e601dc12944c785ea0bfa25fc297024f049c19b44798d72113a0d7c603035d11d63cd80ed0e59048e255812285ab01e4039801f001a0b5222bc6eb0d6a10ca22ac6b50dd5101e25983be80ff160c03f43cd9e1a18b21d0c5850c3d0bfe3ae858105fe15f442942ff814e0cc41d3832085fb16342e142a385461d7a16ac36507810a8e2bf876a846f12a423c8f4c82bb05743a6854d0e9d05762a98559109d048e03c807307f20efa03fc5811029014e03c80750946014a03ec5cb0869018633e86b680a7106424e4015846e029c39c801500a601840918321003604641d486050e5a1ef441f8273027a0b6c34686c700fa172c300848910ba12dc2cf862680fb1ce4030801500a6006c08c82370e5a1ef413980a702460c841d4883f027a0b6c346865900fa39cc0ae407d8e72014c00d8119046e1ef4139810d00c2005439680a702460c841d4883f027a0b6c345867f05461a3432c807300ee0bf40ad80e900fa03b4412841708f610f4257881700fe09043b9407d806603a4191879b052e0bfc3a982d503921a0c3b9863b00fa017c03b8075066e04846b282351ac50bfe03a81fb03fe0cdc0908d6485fb39cc11b42f38056017a0aac1b70425048e39687bd04e6055416d868b0d1a19fc36382f300ea1ef4191801b02321114086806b1b26048c0908dbd1ace0bf415185cb0bde17f443183a90c5620fc25b848885fb01cc03a8d7f016a00cc0ff805f0c761a0c35f82d501da11d20aac01b0f7a046403c807300ea04f441f841f1e0e3c641d4849f10920bcc40b8863096e36240aa8e6907421c3436984ec846f018402980150e72006c08c80a706321ef43f4872d04e6027c03c8075046e1a3c16d813d107e107c7838f1905fa127c0cc8849102e1c3425b81830da613b41d08dcc846f1fa403980770e1e0bf441f813d046e0b0c15e87730ea6094c3cd42fd80f201d420f83a9093e218c25b8e68846f01cc03a8d7f00ee08dc6da406180a61ce475687bd05e21fa2029c0150e72006c08c805300c21c8c17a870105fa04f417f83cd075215f441e43cd85de131c179845685ff1d5c3b2830107521dd217ec01b02321c8c177809f00e601dc03a87110c0a3bcc315845505fa066417f84af1f4236e46db8d831b5e08d4194875a85ff3e7c054809f00e601d420384bf05fe0bc43f2875b07da01fc6c042ff8e661ee217ec01b02321c4430282ef0c56115477982f30666048417e87b90afa1d5a17ec2fd05fe36fc1e6857d0b02214a1e6c76f0ece11cc1e687608e2302a4053807900ee3b8c2b9470180c20bbc198870088af006c08c807900ea04f422b47018e7201841d384c7898e1f0417b87a2898f0bc418087ec897f1f5417887a888af12fc22b84c7083e115424f44bf90860c043d7445780f23c1c2518fa906022134239882885eb01cc03b824080c3018417a811b066d0f362578732875301e403a841f09aa127a1d3c07900ee3bb217ac06105ea029c03c8073001a01dc00e8241066e04842ba85090bca07d4149870104250bd603c8073001a01dc00e82410aea074c2f282950e350bce08d833280c301cc03b80610f463e8c16787371f621d5c129c1c90485018600a8721014e0c6402980150e72006c08c807900e601d403087dd083e3c1c24f84a3094a11541628fa70faa362c1d48df480d701cc03a8253097d0186139801b023201e40398075027a35fc6dd82db0d161acc1628fa300d611f425484ab00c21f643ea80e908220e9c21b406b80e601d46bf809f03321f7c6d581591b26))) (q (ReplayFast.packedGroup 6 0x1e6275cc5fb098a104c75c861ca1030c542ce86288f771eec3f3507f8b0226923b8c5810ee1408e18a902305cd0fce1fd83f3016139ae0d28e6aa0fb3f7c83dc471185141e630485e9107f142c41f5077a026009a72cc4c51cb141d61ad84408d7b1af4227507388e22782838c5d1091141be2088e598de61bc43618e171cb21222836c10d056111e623c86f0a0d707140e68026926724cc16289169ff73fec4d35069859629ea137c26f0bfa1b527e7cfcf16d9419e3068e7ca0cb10847c24b95972a2ab2831c2c513713f5e1658a8e9f1f3f5c5584a3b9f1e0b2c51d4f8f9f1e296a830c5950b853f3e7e78a868c831a543204269858a26ea061c0c30b6e093c134505f8c52166c26d505d86ae2ee282dc5fb0826131475c8620811f023c40b5059896e3dbe7b786208b97172c24447898f1213aa627c4bd0982313a82bcc851d8e31b2503c4bd140d40ae815849ca0ab12dc71c505388c611941f284dea0a30984365504f814a13821e6c0af04ba0f32826c2cf1229412e3018628a09310847da504784ee3daa822c4210bd1410e25e841104ee11cc81f86c50e163e7473c813b05de35d281fc6b3207e10d2820c0e91ce140fe07482929ec30bb47b082e8979f17e45e7503d8df21b6c292503b87d612dc274503983120cda81bc2bd16c140d620884889f3b10447ce48fb80b2016c15b48f991f20b1447d48f991f20b3c5185033858224726cbca711b2e29aa818d02f204b409415e82bf127d40be16582cd05822442815c3e109c13eb60398079013e02a47d64bbda05636bc5de8bc4a05b0a0c173502b977e2f942378bcaa053016402b81349f77015c02d8218955711c45364aa19f762aac25c8aa09f77130425e8a96921b3eec53242eb921a299a142c07500ee0baa141c283050a009a813c07500e605d2812c92305922b82811c25d0c51408605784daa00b03fc8024eb38c163aca80fc3051b0540761ee8408a0373f5c16082cb15b1406613e831305d1405e13e831305cd40561828332989712f4625490f8bd6243a809c60b0a1a17a27ebcfd71731316e26284bd18b5240e1678902a0230b14519500f85820b3448f4c55898a3152806c5e505cd0d8e251841906c5402e2f885f31839402630485e886c710ec7ae834306c5401e25184190096011c2204e599cb239e2723ce470dd540160c48176a00714f42a3855d03dd40062bf8a889fff0d0c7164fd9860a28fe0f48fd8830b241c1638a3e818303040c24ffd97260b244bf490d859e24327fdc2cd11ed3fe616089ac9fef031c04a4ff5859624ea7f1c4ab1fc53b960a48ee505d53fce260861c9fe30b2c44f4fef88e622d27f6c27d1fd7182c15b4e9d9d3a0a327f4c60d022a118a7f3c3f909fd3f9616589aa9fc70fe427d4fe18a92170a1a8c34f06a13f7e237847318a93f762a483a10b813f6e13e830505d13f663058d829f7f010c04b4f9594ae2a4c7df8b7a94af3e5452b4fd7857a2c227eac54d0e413f4e16689389f7b0b2c7de465b8cb60bb409d8f2700f609027e8c5f517153f3e15e8af691f70b1c47d4fcd8436213412249638592258a7e5c2cd1261395e72b84029f930b3c47f4df587ae37d27e3c30506613f1618986070c553f0e1658b9c96d30b2c5b44fc184fa3e127dfc2bd15f93ef616489829f77242c1618a449dcb05247724fb9859221ca7dbc2630b893ed630285e89f6318242a34faf827a22da7d4c2c517d93e9e16082cd12413e962aa8a76881713ac2058612989713046254109895e0d740844fa396b6371e1628aec9b5736ac6e387e705821e827d0cba9059226324a0c2cb059a25027cfc0211d093e5e74281749f2b0b2c1608ad296170b145854f8f85822b5a7c6c421004d29861628a609f132a4c52bca57058a28da51eca3d14b928ee1628a3a9ef304ec0ba4f3d89661bcc37d86b10da63cf27bbc6030a8d3c7e13682b29e37182c1594be788e62f9a788c47317c53c362c385511c553b8e15a8ee181be052274ec5d108693a360678408947b0b1451e4e6785962e7a72cc2ef02760ba2612c4bd098230925dec471177919fe208867e9ca7104433f84731ca61baa72ac4230bd139461638a3c98af131462b4e2d80960d92710ce530c25386636086cc9c2319dc3624df587c617126e6c4730871036606c81369b8f0b2c3ddc2bd0f75370617b8b489b7f1bac30985f5154136f66cb8a989b771ad437d86ea88ab141c22a4db987d617126dbc8df01da311a5cac2cb17291486290883c9b6b11cc45d4db388e62fb26d8c18302b536be239846d17a536b65318a43058a2b026d5c7810f320b143bc4d9b866206626cbc47314f116261e7858881ef073407b406f87a201ba6cac5fb1ef11f7605e8f88854311ec3ee417f82fe0a82003c24b000d0206016805e806b00d40404683894a1a0a38fc5eb0e3d36262a68f8e83bb02fc0ee47a9894e362211bc2370f511b9e25986e69b2712ac16a406d816a01b2372c03b0dc905b6020816c9b2309647104d8b8aba0dfa6c4c1430935361e1f48d8584ba02c2389c18f0e25360e13e82b29b030c343a94d7f8042003c0ea41f3834607ca6bec5e50a8535ee2f382b69aeb09dc17440d981b204e26b4c3e90c4a137a6b3c04702153596254843c8bff17fc2fa85fb1959358e5398bc101da22da6b0c0ed1ed9357e306845b056d) (q (ReplayFast.packedGroup 6 0x1f3c6e1813d1081058642584a3015a138420c84990ffe028402d805900ae005c07f8137028e066480f88610582369206bc02b10721e7407480ad09c2183c3ff805b00b2015c00b800b1282209c0858f730d621b3c09b8181031205840b587eb09d6212c24c82bd0bce0adc6d2402b815a13843ff801700160a74085844b0982112442380591b4e016c6ee8057026e07fc14f816102d2370c6c680b50056035a225c01700160a74085878b00b2015c41a82cb226a1f6a14ec60f053a212c225878b106a20ac074805b00b2015c16582c10fb61eb4158901f01fe04dc17787c90e4a060473c8e7b0caa1c22225c29d109602b4270880d0ffe11c402d8ddd00b2369c224801701fe05246e1817b000e37a214ec0ad09c23cd435e87ff101a17ec20c84a3093204ec074805d00b6016402b84711bfa37746d3844b053a148409b818102b63d8c275452180b6377402e8dfd0a421064251849900b2005c3db81470e563fb438e46bd906a10643c584a30d7a1262897c2cb0fb53cd620c80ad09c2128c24c87ff09821e2c41a86bd85961af43ed481d88d61edc40e441585961e12069c0d3082a113a3d9c571043a3ca2307cf35225e450489c8785101a204416682c1228a1ecc3075145a28a0bbc325854900b6015c10c873c9e6b1ffc406912f08e21fda3dbc4b11e691af68a386bc8f671cd402d8057043215743d985790f6d451e02c8057002e45141828147031203fc0974f259e4a184a8a2c05b00b20ac28a1c13d1d8d3c9637d86d31e4945063038785225a203289cc785101a44e4303912ca27344bc89c87fea27f1ffc02c8057104e3dcc07480ed025e0624397513d80b2015c00b800b026a04dc0c48f05021644ee25184988d7b0b043d645218a46148214ec29d1cf20a7c35e484b8ffe212c26084bd105544e63fb84c1102136963d684c10f7d0a7602d8059053a0a6c6d2512b826e016402b8017001644aa89bc10b026944d60c48136a25f44bc406513382520cda898c0ed087144be3c2860d225b0b043d2512b826a062408551298c1a1d9a893c4b70c95449602d8059224717942ee82b68d5b09c43565121881e1f0e3e18612a23f025c122511d8c161d9a423c445103a208c2368846a23739c40ea4007853e001a84fc093213d424e2539092806b02dc01a50ed894243b2817c4a7205d1b7e29186df04ad39be01e8e6ea21b1284886511983920a4288bc413027a122288ac11904f60a4a754c0cf1d513ce631285c49acb11fc6b2459b8b363ce2889c1c91c850e361c68496a2230cc4887c30f0161443626584fea217060c275464b8c961baa734c4bd1cd105be022804902dd44262b88d910a8d441e03980790781441603a8079093943de18e82b4a187045c23290d308c5379685990c29b9f044415b4b1d843209842e140c58506009c078813f084643da04cc0c501310cae58e8de50656373a80dc2cb202128f680d8a3ca207019c85a51018bca177415a50ff83c606d25eac46f17a914de29b85e8a1fb0f5c2014c778c16150a62dc419083a3a12612cc5b184a31da87dc0a1015a100a87cc42106a543de08980e6a08b09f483350258c1a41122ffc5ff2049244687b82cf122143de52982cd125d258e4b18a869f973f2c52a50f58346419a879c2751f0943c62c98570a1df2d4c2378b54a1db13247b350eb8b1a15c22e6c5cd0c4139563048e54a1d301d403b82ec9f3f3e7c11750e180f24382873c2f705b543961ed84e08b130cfc2918588a05f0504817471b883e1c6a871ced1093543861a18026a1bf2ca42398b22a1bb098c19050db86ea0d4a86cc34f0739435e2f38292986718847348c32890b1a24328848505b50ece1fc83b2a1ab04548338f4f04be07c2869c3e506fd4346235846717793bf613a871a9d4702bc1bf8ea29def3bf477b85c6a19f2b94575847315e142d62e490b50b85433630590b30bd1432e17b8ac892230b2c47e426ba15e09ac48850c992f20b245c450c7859a24d2862c0a30639430e3068e54a18315d42c9822ea17f279423989dea17b09e413d8026a16709fc85950bb80b602ac84e50b98c1a045482950b7822204c285ac3dd080542ce1408026a1630f6c20150af85f20c0449250ad84c207c27decde31bee0b5c6e24c5187d23b42481c2cb120530962608c508c4730943114bab8806171252ecfbd14b9212e4258841097220e24a0c82708da20e2175c2eb1282263c1648baa9237246c25e891ca157365c1658d6a97cf2fe45f38bc6a15304547f4846708420dfa853c093080d429608a82b0a14703f414b4ec59b2e35ac6e5c2cb1adf0af45784d6b96c22d4c2398b58986717e45884b1d864a0c9c6e54b1b85ee0b62311cc27098a30ca104c2f705b23b143114207963a131458d42019ade082410382011ad542860c380b085d70bac562509f89660f027e9c4a7092d3ef67de8fd3173129765588905059e297284ec059063a0ac2817c427093140962f98c68921b23e4812890c91f340bc47c509b860e02c284cc2cb132d41a68348b629f130b047c450978c1214fa7e8c6eb0c260b2c7e850958be217d4636509382861272848c1bf037a23d2847c3f707fe3e2a846c5590aaa2542845c2c113313f762f886f30e123f7430950898c1614fa843d06b05214216208840f16fd420e1ab8bba8f77165c2e247998f76) (ReplayFast.packedGroup 6 0x19f22c4cd051a1a33f42c48d06889317b42f58bbd022a060489f43298baa176400f80a91b16119408a801482ff17ac5de88cb08d6175c0bf83371a1635ac7418329184e172422480b0865334dc2e183291f6505fe0fb91490b92112c58e85c302420974130826319de34bc695817f1a81112e61385d50bb2112c0584fb384c63502465c46b1f6618541ff88ca9f671cec033846b01d217ac2f68bbd119b407c762442d97c236cc5e0413182622334308842c889317542ec8fb3089145262eb8e8380ee01e42ba442d885a1524741514786623b128a2c5eb0c9944fe19b8ec49d0711d407485eb0bda2f1453c80ed117644fc74151418afe2eea89fc615030e05dc89ec0c90b913a0e23585d50bb23a0c7d9845f07b20f9c2e04fb387b61722741c46b184e02c46b1c5930b8510b62168c2b97da202e2bc8bf4885b44f423580e90c2a17ac2f6842d08e6202c5f08d6317d630ac0c584cd0a063674064840507620edc84f8da69017309c2a480e90c2a175c2f68fa50aaa362407688b917c6202c0c58fb309fa140c6ce8e8317ee12dc26684c9019204ec0588bdb0912079c36390970e1a16143d8513d8bd644ee5e08555178544e60c48138a26716742e1447581d218542f585ed204e11d441240158bb60052613c5d50bb2016402e8464957b17ac2f68c4501da2af200ad0e9002923363088bd2826304c44a38bd30ab22f32098c46b119a04c48998473184e23342f688fd01da21b2613c0e9184e252a899c13112a5309e0c58c26826311ac46685490262153c2ac855701d217b44068a79101e2fcc5fa80ed1176309c2e485c31bd316647544c278c2a05dc37281388ab716642e1413197da11ac46680e90c2a17ac2f684730aa6156c6138de908b62f846b1818b02ee1b940984de988d630ae30a85eb0bda2f846b1818b09f9309e2a4846b01d218542eb85d50bd617b42ec846508be01645f08be91ac62fac08a84cd0a7a150c0c581770b3237a40648502919b17ac4668bc10bd615645e248cd8bd62512465c1930a0520662f585ed119a2a6c0768c2a8f1717ac2f688cb153203b461347258bd617b440c872501da1e2a453c5eb0bda2dc452c80ed114d44be1bd8466a25b14242b850f5844e08b40e94de58a8e1b2c15285e88d97097c365430986120cc23d4cf651e311c1e2cf853c8cbf004438342499bca009a119c30d0661080e1ca87a883830fa41f08f12833f129424b402f817609240cf802f0466080c132865f038143ce1868753065e06442cd50eb882e39263068775822a119234bc5eb0ee90d6625e87b0867b17d425c8e4881330cf41b9869706b100ee01d80989e87105c7a1509d860209cc16c501f822a04d27f6c50921d53d8e25884408537163478942558536095279ac07704ba3aa2741c61502e1095612a810e99e30f641c04ccf83d208522e5c4bd1c2e1b042e5861c999b333c67881591999333e0ab8153199d1b7e0ab8e8283430cec0d083d30dbd3a0e21888b09d03261c48581bf11e906e60dc81bb157137a6058801d03dd06c60d8822e9bbb0b940724dc389523a0a11ac235049209926ddc1b11c99369e2be857913cd369623f8138928309cc16d48b3917a22d425e88b284b306ac12c81ee90c3322461d8473193d217e0e88ec9109709d4023829287ab0f541e484e88a4f15342934847872a3c62420c4a10996126241cc83915a20b2c51a4839858a0b0452a482b822a04da413c105052d208e25c84ea8fd71f5c85990668fcf012c0eb47dba17a009c07982928faf142c1bc85428f9f103c2378dbb08691f2613a90f521a91dfe3bf86208f7f0f841ce47b78bce178423147a18bda43ca3cec30b06611e060f482b08ef3142429f4755843a3a5a39dc191066d1cbe2c28e2a8e5737d42c8856e8e3b199c2e246bd8736125a35bc2731e4e0bc4329868705b519f615e8d968a432c445d282bd1579112e74a844987b2117a1b5c07704b202c219fc3cb067e0daa0d9c22f036615ba077c02d01dd058606483d70762025c009839c82ab163c2e1402b8056183c05681550bd605842c786170c4e128c26d416182c2217c2bc885482c300ac3c282cb058205843e8429d8b1e15c20b0c56d0f4905563c2860f0ffe016c02c8057002e002c5de8481026e04d4074810b031236ac15b826d02c205543f387d70bea0b347b9829d0e75055602d805705960b2441187511ee61adc33e815505190586897883481af02ac02d805901ad00ae0b0880d0056183c055805b00b2112c3c282cb0582112416685f50ffe11ac02d805900ae44b415882b70bb614843aa812f030208642a486130de61bec35886d30c2e44fc27584a31095148617787ff08d61304757870d0da6016402b8e81025d112e406802b0c1e016c02c844b22661e0429082c5056e1de2290c0ab00b61e04162877904fa4272225c0ab00b6016416582c1226611263d080d781ae427214ec05b00ae1adc35a867d0df60a3430981b70a92085a0b0c80d0056183c0b0878a82d714247974161907211ac05684e100b6016402b848105960b3416087db0e8a1eb415882b7228e0bbc2f382190a92192c89d884a81af09f415b402b80b2015c09a802b10721ffc06b847110c1035e06b802b0f3a02b4270860f00b601640b08ddd1b4e218414f82cb0f7e1fac07f82b7203e451c39785e7227a)))) (q (q (ReplayFast.packedGroup 6 0x1bc00a806700ca00dc8a285eb06ca0ce40fb855f1c6a083c28e819b051634446878d1504960dbc34f8e93021e0b0481b419b8bb617b40cd4037802a019c09885db0bda00dc6a68e35041e344c145819b833629e45299067202100de2f585ed08622f1453582cb16a500ce5df80ed116900560ef80e9026207dc0378033006e08e4235813502260b5c02c81390c2a17ac2f680630c6a18ec33086bf08ee1e6480f845b1d8a00540c984fb07b2112c0f08d4d0abe14c428e8d2304aa094469d86371a5907868a28e2f0096079c10941df81d204c40fb806f006600dc11c846b026a044c16b85eb00c618d431f81df0cba1a446a68d5306be0cfc1cf8d5706c20eb466d8d5b016a0f1c1f741df80de157c28e823901d211ac09c8037006607dc31a865d03be350c3ee81e11a8e0f4471b8d4a83bf03a4235813500de04e42f5863b0d7e157c08982d708d617b423b8799203e3b1400a819303bd0b5e23585eb0bda13944668dae847303a42358238806f11ac0748037197e08e62188113026908a60458244806f17ac01b8cb502623324037846b01d217b409a81390516365c0c9819b203e00542af81df043f14c410941df8faa175c2ea85d908be133405885a303ce3ec20cdc5ed0f322a7a01bc06f026233242af851d03ee11ac07486150bae17542f5820d026a04e465b8cbb00b2092c0898431197e0d7c025864d06ca33042a383390686330c1e583710d3e3a4c128803719723cd41df41138bd617b47ca81150f3230ba01bc0430bda077c128819b1d3e32e2019c1f7026217ac0148003005a00cc01c8037199232fc6588cb50abe19341b0820d0a3a33046618cb719760f2c12581e11d42077a077ce9100c5035e1db8f1681ab17b42c4406f82263dd40898131119611ac30a85d50bd617b42ec806f01ae309c779821f045202c406a80ef08c613f47f184fb02420d7c58e85bf1f2a10c46a58d4f1a6234ec30d832516c508a630a84cd07ee13ea10fc46b0bb617ac03a8077001a007c19483651a9a33dc6978d4108620b5c1c340ef81de053e2eb90f081df01bc06a80d70226132426680ef08d603a430a85d70bd617b412e85c507f213d41af8133029e05c42b7822104520e740b08013199a075c10f8a570862334c6988d13047221ea10fc8c30b06221a0bfc5eb0bda2f1453c816381da22ea077c46b01ae309c0378113119603a42ed90e905d20b9c07784cd099202c412e821f0b8a0fe427a81331dc2367401d813881df176c874861509fa13ec115844a81af01bc089846b0bb6035c17487990bb643a430a85d50bda2a7c41a81630316050c27e850307ee3c8c81184e281af044c23586150bda035c3cc8475153e20d40b1818b09fa3c8c28140d780de044c06a85930baa17ac2f686290b8a0fe41af80d701de2c045b082bd153d03be07784311a762b9c1808b2481df17ac2f68f8915f1035e2f58c6f17aa30c206ac5d50bb63ad2037c46b1196044c0bf84490bda01bc18b831301aa132c26880d703161c9445380b108ea0b2c3c640d781d218540998eeb029e01cc8138ccd0e4d035623581310c2a17ac27e8fe309f6193c0c5835f0b7e1c946a68ea90862206a037c46b1196044c0bf84490baa176c2f580d70fce0c747a0824704be098c2e182b70b8a157408883f919e20d7c1d9818b09ea04840a3881904263efc06a80ef0a4632dc6918d291a3e33cc05d806e876703a42f6813900ca38d411f83b31b3a229c0a38ccd119e0b2c44847e788d6044c46586150bb643a4188908f016213ec33ec3e90b8911262ea85db0bb2309c7f48e7d099e133412f8f8b063905fe08988cb0bae176c2f684490cfa36ac0bf87998bd617b487786df859629b233ec5db014e43a418c44498226232c23586150bae17b423a8799089213f42818e3d07ee18dc2b8444988ea17b40c584490b13058c54f44498bae176c0bfc17f06360c7c7b082e504c615c20bfc59b0dc5058e2f58c2f01da233a089c131119611ac07485d50bd617b42ec8bbd184e05fc2ae83290226118c23290d306ce0f940118341026602c40b1859b0c520c3c18b8ec482c70f9430a8ed102c606241988307028d058e2f586150baa176c2f6819902c60f043e385c504c2098c1598ec4822717ac5de846b0baa1764089844908be0f641f385c488930fa4201c3db0b89068626c8ef8822717ac5de846b02fe0ca461388cb016216240bf855d02260d9c799415785822f12089c8cb08d617ac5de817f0652309c05881150aba03a422481570b12171420181130c6e06822c4c5eb177a045413181a1866217ac2f68ec4822700942ec85eb177a1754235845f0652309c0588115022607dc2eb85ed03420d4c33e858904be451a33ec5eb177a0454089846b0652309c30a85db0bda166c13185bf18a20b9c1df814702c644fa2c4c39f048e16b42f685c50b120edc09082410fce084a0d0c0b10c2a17542ed83430722137c811859b0b8a18a41d8825f061e3e5c7748d051a1a33fc67e81a11a05055e2f58bbd08d6309c0588115219e044c2f68d970c2a17542ec867d1ad60cdc0c4833102420c1c12f8263061e051c2e28ea31d9e100c1d883ad01aa03bc55e8d2319e61b7c66840ef8bd633746a786df19f103566608cf51a86335405a80d502ae03ba55ec52305822af446e467d8bd62ef408a90cf0bda) (q (ReplayFast.packedGroup 6 0x2af60c88e7e94af079418590a4883b12a4082843d0bce106c20e906b052928f613a87a120ed27f67b28ece92ef036c0a44041818e010404b490b92aa15645f749078c1207a473e81150bce176c2f2846506f24334032881b0425240e2c78f0a920328f47c74789897a1e22471c4bd1f321222467cc25193523365b08af1057a29e2465c025045e097441648c3872a3bb228fc51f0899229e28887989123008400781d290c7072c122485b860a3f6c06fc0df0569212e2c6816a906b164c76e482f90963bd2414c27502020a5240fc21d05b1207628583790a79206e023803d0269206601380f32235202613a90668c2b01e430a47e7897231b22dcc5b10b7616e46f847e3989a130463947dd98ea313c64247d58bbe179c15a47cd88f63d323dac4131cb11e7e11385748f330e542ba4761804e384c1ad8f628d430eec1e0869f81920252334c5e50bba0aca2a5c8631b12152c5fa4661858229ca247c47108e62dc21bfc48f029107c61f3805d0162007c1bf41ad835a07c2296c3410a59101620284ab0811066e1f0819a89e713cc26d453b8a6a14ec2f445378a6614da031c6270bba15ba002c6690cc21a8431a836d000a018a1a3c2630a5a0f9c00f80b0813b05e4126809c86770d1c7c341f98346082c0f840bd83f20cec291869f1d261d8202fc0bd00bd0dc61d786168677148c19d83d306e1021e0438176880702c42cd84031df11e5630383130c53163c314478d8b0215fc4fe478b9b822e823becb7705ee2cfa293c5070a4d1de65bd88ab01da29923afd0b31e9d1c9e19d8f808e4b17b40d181d48e0f134477c46ef822a120235fcff5120d1a6e05a87cc8d230104085465d8092042a32bc94508e6252a322c5d50bb60ada31fcc670ab225da31dc2cf129918561f080b08b7f16343bc43b981920ee4858458989be11d405840e381c6051a298c58113950be617c90ca8a3b17ec5e744fb8afe277223bc1831cf5057617a815d08b716043ae415d88b605743c9880f001a00742a482f503ae13ec667861488b705743c9880f059a1d320aec3b70f960574407845b0b7e139419b80e9020a03f413a8f750302208439488451cf61044239903f0cad116e28e815d101e1f8422d83b70f9609d473b8729027a0e9c3f087cb014e0c7442c8f4905ee416c419445b858a1ed20aec47700ee14740ae807f0a3a116c3fe44fb89f6201223bc5310ffa11dc2c4461b8c3611bc239882e8c37206c238881e8c2b0b043da447788b601d403c84a50936014c039801f001a38dc23b445b80ea01e4252849b096e3c6420f840d00a6048c5de87f508b620020afc0ed02bd14c628e86150a3a203c19b82cb0a611546207846f08691476276880f0a3a214c2a8884e8a3b1474407415d84a63fb40ae4615901e01dc7f687930a9a1e522dfce7109c914c603b8fed0a61162617a807e8a63203c3f0854d0fc50a8e0398077048505760ae880e80ff01fc151451d8a9a155442d44fb901e153440444e5876e131a266c0a7092b0c84198447786ca0ef223ac0a900f201d4871445b80f201cc1df910707d60d543be444b876e094c17f444980f201dc3af44318bc2179429e43ef83d208621e8c2f705f21e7a1e3c5e11af90ede03b80751eb50ece30185090e0d0ec60f4855d04290eb60e490a2870f008c21281471e310dbe0c480ff1ef50d861ad839107810d0e0e4823e8653135437742d79c863d5c02390f484ab151c71f856e84a315e4631423988fa140a0efc58111c501b6322806c82ff15e45604159871e15ba098c5db00ee01cc874824105fd03562a3855e807f17b4539854d14e900ce86482cb218d0056074846b002a00fc0bf81df01aa056409881150065078651b82c7120106ee1668e50826303a42358159037606440f080338bd617b46cb8033026107862ea85d908c611941f286150bb63d24185830d0162441482941bb8bda24340cc8115019604d20acc6150baa176c2f685d9204e06240c3890d022a3d2473e8fe908ca097c1f280b081ab05fc01f80150bda05640dd80d50312297423990c881ab00540ac817f01a9077e0bf846b0bb2309c392881d106906ee2f585ed1b7a2a2a06ac78b08e603520cdc49509b505fe01f8193032a005423585db0bda05fc48684491e9105fe01f818b032a00542f680d51206229a01fc46b01d200fc09c41139572242c0dd89a4807f03a401f811282b317ac2f68967185e0b345454157859a245a089c46b02660cdc0894131a19e0afc160896c807f005423580e90c2a10c437281770066140c01f8d03086211ac07486150bda1b9409881770066140c01f8d1302ae334a019c5eb0bda365c0768db50065055e0ac8245105104c62f6803d03aa06940e886e50481043e1d880c907ae1012037c2631d5100de1138f7c802b005403781310bb617ac2f6810f02fe019c7ba8d97177a00dc2af85311c6a419c19b90cf02420a2c687829f19d900de0bf8f7500ca451401b8d4d0862176c2f585ed1b2e2ef48338157219d05fe23580e90bd617b40bf410f802a11ac07485eb0bda043c0bfd139027205fc0ca8d97177a0b0480f90ce821f005419b846b0baa17ac2ec8195024211945de40378bd617b41058d1b066e0a2c0ca8d96802b04c42f5801500ca00dc1af914506ca0e7c19c8343021e354c6ab83cb067e1a6c3528372821f) (ReplayFast.packedGroup 6 0x16f46f64c198af229da559caa31aae15541608aee954729cc550c2c115d91e865508ab31545155e2f58bbd1ab914be09683368417082c8468c1917d5082e5fa8c190aae254a0fcce3713d901a601e81a304161c940348e05014607e4297860b013e015c3d08275069a3332297c1a3007a082c7028069014607e4305809f0e4a015c749852f0a663b7413a8e771d3e17a470a8ed11dd63a8c87a82ec9dd7082c065c0cb066d3a8e01e80691d460ecc8624ee3896a185a5c8cb91172e12e45c34edfa26203b46a04edd807a068c10581d48dbf1b7c5e94e93841600f403480a303f2015c04f81a31c0a068c749852b03aa3a842b74ed1841600f40d18e05023a446a249c49307c24362767c0751d3e25da762c13d20b52c061db831c8f83183423287c10bce092249ace13088109268128248923324645808b89058e24d2580c2c5058625e248cc91916020b3c56a4ea38c163a8a754c14b01cd3a8e13a82b496e7104c5b94ea180f20d3c6664e9f8bd22b6e2138425004d247e74c8b0d123e0b3c56d4e999d32261c1618ba09d330b1c162893a90e72c4c5d482f1169921a6434887311320b1c455487385860b3c44f486990d221cc162886a8f4300f40ea434f869e1e824b1c96316d925ce237847312e53a4e30581a30a7a07542858ccc95bf0b1c56f4e918f3e0f8c79740d180ce064c0684e7f87fe171273ec2cb14ed383e7078212844b144411285709cf7089c1204e7983920a5a737ce39212d361e03b8d8685c70b8c0714e6b86620cdc0c886e895672acc2628a9898ab31546474e598a1e14446964e519c9640ec7a24e3788e62792702c069014607ba066c5c50c4e03348584de7855607d2491c41f08c524762ee85708b6b38142da8de6817300b405c4917923a248c23989169c6b3b7c01880ee9c3317842f2853e82fb0efc0be83ba93f727ec60a8583144927ee2c0857f13f5356e2c084fa94b7070426d4a479f7222aa445c2250a2243fa363c3951e251ace5ea85468d1b0a0476541b5844a14440da406180c2397a32cc13d1ab5139e52d888b027a291a0adc68b0d1a1acc32c86c71cbe056c273903485fb157417e4d7b9af61bca700cadb0afe2b426f8c0351d363a921a0c4170f9a11ec1b58d2d068210ea6e0c2f9166136f62398e5e9b6b15748304db1a06a38648854daf85ee309a065c0cb1db51c3625e8c268b9b1b24363868f0e1a17326d6c57b0af2305a329c2f7027a39ec3298e170d0e17326d5c21d2259369601180130215363659e857f168d2cee2bc857b16753626005801700ae44da6c2c55916b51c1609e84110e0a2502613c13d184d076605390b303b122267f888889afb070c0e5802683b318340ec875e85e7029c18e40b5816a0bca6bdc6b11cbd35de5238eab146117362e690e69ab70bc44a04d579f4a29e26a9c579150925864af857912c12da65b48a829a9b261c5d082c91571352e7e582cb1f91351e55688930306297a6a1c3f90b9120e61658b6a88c3107c23084968f1f20e47e7460f8c1e1e3a230c41f1ece3c3c2304d4180c20a3269bcb5b14e60b2c5f6469b9b623cc434d4d318b1e0ca234dc2f71d6d03860708118874737fc7008d8d1aee0e8c34d4d2f828e127236fc6df16a9321e6128c869a5b03d4081802690b70a0442d4d2b8bf63fca1b0c4a306c10e1e1c88386846b02dc11a45278be6149a694c1951b491eae1e587aa903b182440e4c33847639aa3ebc4af20e90dae23d90ea834318243eb416980b60daa020c1690081035e30281a08193032406b4bdf80ae39ba1e4ce791865030e1e480c2879b0c3c1e64bd78bda3bf22ffc5f10bfd13e613f901287b30f6427c4bc997922f7c2608bd69a3715bc2ba83e71b09344e0638f1686ff12ac281416781b6059c1bf4d0b8bbe35ea5e7cbcf035d33fe2078f3c99f303a46d84cf786023c3267ac13d1f3932c62e18cb10b9133ce26b8ef899e320f42c28db91c8d11e623c861299df181c80c827d06263b8a676c4ab1fcd334e2a485c8990b07d470782e682b703b40ad404586be0d940228e3a91c3321409e88e0857b36b415e8adf05962c4a15ec2bd05822ea2666c82f0fb522b65be80ed1159018e05884d70b4a018a65cc0b109ae3bc265bc59f1e250ee62788617077209120b6c1c9052e09140b68f0099630f741988337019e1ba264dc5750ade09742d54c75895e10ea27cc4f9057131ce138828c835b0ad415b825f035931b610981f584be07d2633c13d12813146182827d1e91207e785857105de207a626c2730ca123ee26a8775883e3d123a7ce711dea040476446ed8f32178c423462585ee3aba256ced70ae90f0e2aa8bf8847341745e1413f866e098c31284ad02e60fa4376831d04fa050c271860d11f6098c31284ad02e60c740a18d6907d2138c03a813f0e063c8c11c413f84c618942568173063a050c6b486ed07d2138c0bb82e5027e01d428485750e9e0fcc1e1804921c207ac822474f8c1a43643a7847d0ee912b625384ad1ad130c620c83950f5211022d4c5a90c4d30be0a3849e984f39e416dc7090d121b0c83882da97ab0d341be4bcf84be0c625dfca7314d20d5c5354867929a219c4a24b3f808a3b6258ec58f1b011bde37b862a95f30bc41808b6287af0f5c1ce433f9e2a0cfa0fec04f03fa092c74c4ac1813e066206ec0dd1f19))) (q (ReplayFast.packedGroup 6 0xcf612d81b3092636ea0ffceed03fe0a7216cc735067a2ec45908bad05b22d440e08bbb176e17cc5da850708222c745718c4d0de60ecc25b8737207222ba1d9c58f0c4e18145d7846f1fa90b665d88b2105b207060058733035e1654301850905363fb41d981c11c62124c1ce86370aba3ddc8848de500261c9432385c485b32eec5da8411176e0b1457186070be6141c2c7858113ba1d4c31382ef096e0b641388a691e7e0e962b0815485b31b5477d868b07060b6410e8eec867b1cd471b83a50afe2f642c78b1d067a180c2848733053606bc3df8e31061e0094801433d8b1e3f842c78be917da2c7457685f704e62f043a8841109ea2f8439086f30d1219442e2850507d6207c19e8bcc89eb002c2c788050b8a39fc1fb910f1d9a13d419a43a58e7e15fc1d244878bba18a21d2ce370e6a2f045ad8bed0822163c3a883a517d21ccc14d81af076612dc1c182ef0a92121c39c8e20874b0e943b1c54902a91d465f68db30ea10e962c784110e421bcc34486b10d861fc41d28487096e189c2ee8607053a1f64576475188de2f843718bcc8e970b2c534474783920a5c093821a8e8b2d4c1628ae48e8304f479443b3876638c465b44938bbe43642498ef08e7f15fc5ec473d8a12167c2bb47358e622ee42bc8bb48e6315ec2bf8bea8e5b002c42381451e8a0e5417284ad0ae638f41fe80850fd11c56113900d0f3d1c0e35e82e5108d1af61ca87990ae6142438142039e8a080c2f186bc8deb0b145b146bd894a0e543cc8ddd09351a9e5e2908317d919160058adb0d7a009a319c4a10996178c2ee84970ace005a307c2cb14e515b62f4854380163b5a27bc6390d4d058e0b18bc4884f03cc20a416b8b3e05aa20ac00b210d0e6600581c520d6143c74f426f8732018a11bc19b0add07fe28787be815b12941ca8f4509363894213814681570c347d540a18d9e442a03ec59f0e59016e1ad8c7480b30b940a5405783d64222015c50704de1c2a00bc4cb0c4d002e0ff805b0142005c7dd8751005613dc03e87ff08d61cc41f5805900ae002c097818109de1b3c35880ab0e821c541608dbd0e6a1d1c87d86451cb9002e094800a80fb10543ef8ea70fc900ae42a841500b2015c2a1912a802f016c056846b0a9202841f581ff082a13dc0058181032a1dc43ff802b046e13bc36786d10d621bd400b87510e2a1d0403e8612802f15242ae860f1019002e02c8057002e002c09787e50216150e11b802a89ef10540c48337082902b620a805900ae44d427b805b10aa02b227bc0a100b23622050c05b09ee016c05080ad9dfe43ea050c56d0ece016c2a18fbb0ffe152420a83eb015a028420483370aba0604319860f09dd18ce23987f28c1f1b4437a8721100d15b60ff873c89ef10542f684f7066d01762558f0080b7016c6e1805d00b607fc055c0ab0e9615fc77f873e815702ac20a405d80b608dc02d81050055016e0ff880d00ba03a42b687ad0ffe1d8c02d80570e7a1fcc3fb82190bea18cc7b9456d8c1e203402e80e903fe016c02b87ff0ada1cf43f98219225211cc2a4879110061e942fb86130afe1bcc3f786b11c9636f43fd456d882a005c00590390215017640681ff00b6016402b87df0ffe04d4097846b0902060439e82190a9215b43d285f7081612dc02e829305821e122b6c41500b60164158856d0e8a0bbc89388108fbf105402c8057032a04ba3d6cf75082907fe0ff880c8c1f11f442a41ff882a3dd4307805b0f5a12043b187df040a07fc6ec47ad858e1e94166805b10121e12307cc13144608dc01582c7020a39c43d6423788f6183c11b4c139446111401582c7020a39c43d24bd78d82450a3efc05700b635b40fd8d7080bb017402c87de8c8b016c02c86448ecf016c02b8766944711fc42ac41500b2015c0ca81369063128c7ac458b8c96162a3e8c0930489183e082860e8ecf0724109474580ba016c02c8d0b1ea5105620a87d110aa1d9c30390bb1eae398440682cf0e891d8e3fb846f0fe51d1607487670c0e447402c805b1a1644945eb87451022201c3f987cf0a9a200a3a2c7451e7e1d8c2c0883090ab1f4440682c50f4918ce2a48632882b1f4420a880c90a3060c7b84771815a0284769476d8a0e40f23b4c5090b3e3dda220c7af0bc63d120d8c5e715b608b417640ab8032015c8148d2908f600aa00cc5eb1cc23da414b8edd1ce239e42f385e10bca09ec00c906b015606c422045438ee22152220c0ab0882150c198829d0641150e42885810ed911062bc857d0ed10f8e51185831825006673c8f690bca3b747028e6107c600641cb83311cd639342b843e39cf23da42f385e50bc239842f58ea28097150c7b485e7020a0a5c1f1804b08810f8e2a181051ed2179c2f085e51c0a0a5c73085eb095e128c0e9801307c53bae4a98bf30a9e2fb21f1cea3073a0f8c057822f0ae1012e0258f029d27130420545439ed23b7408282970a8609ec70281cf066e064419880270bca15bc2b883970c6d150e39d8543020a39c476e8e6106623a4c374454384c60cc2218c5e50bc2179c2a1905108613b760828e711cc2131a768c5650a85035610680d49d4715bc2ba825d03613a4e2d283209c6f15fc5954e15924e0b1c56449c18b022702702c2791ed137b62cd910f1e1503de01180171ce203dc77a45bd91fa0b3c52945b38b66) (q (ReplayFast.packedGroup 6 0xbb40cd862689231d9480d88cc84df1e14382826f092216043d689e0892309bc03085ed0c2e12943c887b904ee1e145de849117ca22ec5ee84b91b62160409d8f4713d912463c88bbd00c209dc382826f0bda185c25287850c9e1b442c084910e96060c41187ad13c51d2e3d689e489231ee43d6887a84df1e14137857f0e962eea137c7850f222ef43828061101609bc13b85ed0afe2eec5d988af0c9e060c3688d5b1046185c1138f471762124477647658c0e0c4c7e2876520bd1e163c88bbd0e0a2fb45f08bcd1a6e018413b864f0da2202c45b910b096e1e12420cfc51add1e46382806110821e4448e49c183fe189a48ecd5b0b1e12ec1138f2f03fe177431348b9859621562bf8a6890831c1469b80610bda38745da858313ce212c88983a4903f002c13b860501ae133c779847d2102423c7c581930a0120467e28dc69017411c03047ef8a1e412239ccfa317d91c9625587348e0b0184382857909262d7c5fa8227202e1ce2382c06117da2fac5ad8da7044e0b1480b8aec8c9f103c237903e85b339f45af426f8afe2eba030c06105b209bc031c00b0b1e0e9c1ca88c30366088472d80628367163c1ca88c30f5e06cc2ee83b984b618a2137c26f06af2f042bf8bac84df0d5c16c8061074e09bc1dc858f1cae1712265c80d05250ee600583a709963b343f783ff221d0d5e03082d906ae1c9440583b90afe1c121dcc3b91ab509be00580af014a09ba1dcc58f07723b34313891d0442193a1dccf010bda163c246829b02aa17142b081c90771202e5f68b5b17c222dc3f9880b1a622f32405c5f503061e1425b876308151e162c786270c0e371a392c06109760b62389ce770c1d1c162ab8bba8c670b144d6435780c2129c1af82d91a6212ec5de84810f0a3c041ab8d490c2d0d5e3538357177e0b2c5a844bb8b1e132c00b86331d9a177c303829d1efe210224dc0e509350b6625d880b09760b64030870517861c9438984b7099613545f18f1117a2103c2fa880315de181c1868f250416152c22b81e91e3d200e2fa840f04e6200c22bc5130a2e115a401c5f5081e184c37986b1189a145472247138e26018425286170bb23d12392c7050e4a12ea3fbc2c516bd1c963928b5e8fdf065488647df8af22f0a398c57f16a11c4e382873117711c162bc84ba8aaf1d2c5a844bb80c212ec25287050c2e0e5447d8cb70902152c2af85568e0b132c25283950c663d1424d87990bbe38946ee862a89771cc45da42d99656018459780eb05b212ec3d38a4905822c7456444bb965615fc59042d9965e2c642bf8b210f4e12ea0c7c5ed04ea2f5203ec0e91e9501863ef80610fde2f02030c00b0e0a0b6403e8061031e2ef406b871308e6203c3fb47138016063c5de80d710021fda0c7c46b07f212ac7604089a1be2cba030c7df1006022416c807d0e0a1f7c389881100c20b6403e87050fbe20440c787fb900a1fea408c00b04660bfc2c7882d101a0a44149810101e61f6c2a181a5053920362f085e504f206fe3148e4d053901865f689ed14f2058c0df8060900f16044d647fb801629cc16090f315d9022616c807d0e0a1f7c04483e197da0f362c089ec81131ee4044818f8b02265c58e8ff88113002c25986170baa393c402818f0b1e0a74313856f079a0f840588f9f01111c4e4e08b2a831f0fe40c787131e720cd23fbc73b1bd91e962e485950ac1199e1778eb6890f002c17a858f0cce171430b83fd07ea0ebc88784870add1c163828bc10f4a1fbe2c089de8f4b1c145a982d90f4a01f23f2c6670fca185a3d2cbc50f5a1d42382c07d0e0a1e943ef87ef0fee1fec401cbd90b02278a3fdc7fb0a62160443d89e50b1e04f46d884b70972189c30289e08fff0e0c14d47fb96b62f8445b813d1b6212dc25c8bcd0c0a3cda3f7c2d90fbe1fba3fbc1f90b021fce6d98be08fdf1fbc29887b90b0242644f647ef8f7234da3efc07d0fbe0b623f2c00b01ae163c48185c507fa0ebc31b8eec8fbf002c2c783a70cce185c2e283fd075e3bb42b782210bba100a333c00b074e163c2ea85d70c520a7439585c504b6199a3ecc00b1c460bd42f785d70b1e1cac110871c8f7f39c444d47ad9e0217b42c781550b8a1b841d78245053607242b047a585b201f43c8c3f90eb11e167808d368e6f183c5ad470585b201f45958b2f1632270425d800b0f8a163c112882d199a1cda25dc2cb149101860308c7287670ecc249c5790b0227aa1d9cda717d503ae2498b2a80fb1d9c1d982d901d630ac2a5820b0a921dc425d855517b601f43c28d5680fb08cc577833105de1ee445c8705096e01f225dcbeb09761d1c6d347719656155459640eb81d6202c16c83b301d61dc42bc8a770f0b0b041198aee8ee3124c2f6857917b608cc5778e1d0bee104478886130de61ac4330cc4d0a2a1fc2075c3b305b22f645958bed01d612ee330823315d903ae208839f0bda08cc3dc8e1d15da22dc5f085f7027a11cc3e1861301d61bcc35886c30fe240d47908099897602623b3cbc30af22f023a8c2cb14d5090e04982428e7f15e45af4737858a2b221d9c3b30af21cdc5af4739858a2bba39bc57917ea1c961628aef0af216044f582cb14ee3cfc16789508c8f2bbc2aa8af08c772d7c2aa8b6089eb0b2c53a44938af22cb21d9cb5b1f522bb45f58bed1b4e0b2c5398f3f0c75) (ReplayFast.packedGroup 6 0x1d441e1913b0be2041c2aa82e11e2211ac2378bd10c1243b42648f0f12450b86075913b007606c43a883c30be2041c20182730416115c2068735076605de1ca87a91cf1041e1e1840306022fac08387090b5e187a075c767036200ec075846b08de05dc2bc8f11021e2f420bbc46b03621fcc5e6810f894243b42648f0708c23c3c1a4846681d703ac3ae86eb0de6041c37586f30d1215fc0508eab213a04ec10e85790dda2ee2083c68915da3aac84e813b043a1bb439a403b8076082c2018549058a121431d8738807703ac0d884a70bda0184083846b021e0c8c3ab8ea709fa0b841808475177a062407e8f6b083e05dc0b882970272178413d813b17be01a4372803b1d5608441c8868f0342125c38784b70791043e3a2810708d606c423786451e22043c5e846458af21ce2083c0eb03620184083857917ee2bbc375857f0de62ee43448eab213a04ec10e86ec820f01845f78beb0afa041a280c6f515e513f6253846b031203f414b813901fa0eb40438eda85c32d8c7538be6820f1bac3798689094e20145f58aed13ce09cc1808cf71c56192c5f48585096e44b4112902f043a1914170808d020e3de2087c18b01fa13247838d9d021e14020d8cc2b0ee206c42a4820b090b1d1c1d941b18f0e1dc424280eb0eba06c427e87df0af23dd478844fd860211ac5e08bd9116e1fcc61384b7032a1c9427e4485836217dc07582730eba1bac18086f30d12250439f8579178612145ed475d80c21d745f74787a0721dc2242c64b0dd61bcc35887f10a2a12123aec57917ed1d5e75390ce8e7f3ebc5ec4647858a1cfa201c64715d90f0e0308bef07862fda1efc2c521dd0be62d082f18b4602c20ffc1ff159e07fc57c8b18846f16843ab83df1e2507fe6e082f105f22bca0fcc58f03fe18a20cdc733129e06ba0b6c58f120618a476685e10bba08dc174406183f2066c1848061080615fc0b686971dfe2ec20b6c85b0336100c2c0806102da356c2578b1d1e021d720b6c48310b6066c201857f00c208cc77f8ae302da0b04534416d8b1e07040b685c4838305540e085608ebb3fe44cb440390b6066c3fd8bbf0337066c0fccbed00c206ce2bf8eff1775066e0d9885b00c2370c77f869703f2066c6ad41f990b6018434b8eff1b862ed42c189e70337066c30281f8836701843ae81b310b61efc2bf87610596181c3c38a690c52163c18b85c507fa100a473ca5b0e651efe69b81b380c206cc3aecc4d16b506ce03081050f7e054442d85eb175a32c416282cf0b02356c3ae89ad11ce12bc40681b30c0e3d2c0e681c50677058c49a833b02223aa2658c1051ce20b141678e7912252eb65d6806098eb01a409747bf80c21efc48788a28f7f018408282c5121e1efa2a9c55317d131362bf8eff16a1304e2c785c097c716743a9433d8c52189c0ffc33d03fd2f5610e879880970b0453b4019820a00640254b218e762c825dfc23315da01845dbc2c7129a041400c4bad8e7234dc4efc1051ce1253e8108318919b209c14981cf038e179c3eb876490b7018477f87348ec31d84466481189b202c22d4c60509b216a23fbc4b908151d8680d8acf0582294a084c1090ec11dc63b887388f5b024c7cb47718af22fd43fb8aee8ea31dc459746b38bc6179c35947058ab215344a743579fb6216c0a440d781ae20420d8caed014315e4577406181420c2403040a181422d4c5e287510e0a02845e081b10b021eb44ef41b186ae0286050870500c22d840d88a5305821e5456741b181422d6c382857f16a21eb4298400b801606c249ac00b12692d7e0058d868f83002c3e04b2d80163b3a590c00b22212b6e0058ada8493002c1244a3d80163a82511c00b1cd527ae0058e588097002c025434180160d024f0c00b1af927760058d2c83b3002c0ec49c18016346a037c00b00dd24760058ccc920f002c65c48b9801632c2256c00b09591076005841c9033002c40c46158016185206ec00b01b920fe005883e915f002c83c487b8016241a3f5c00b0fd521060058a3c906b002c41a4811801637b21a3c00b068d19c600586708677002c19d46e980161ba23b0c00b0ec11d7e005875e8807002c201480b801643322c4c00b0b111f9600590f28fb7002c6f44791801640b23c2c00b221d1d9600587da8b37002c2cd40c5801603123a5c00b21411c7600590e08dbf002c84d46ab801642f21f9c00b07e518de00590b28c67002c835428380160a0a315c00b0c6d159e0058f1c89ab002c791449f80163a52248c00b1c790ca600586aa8163002c05840278016009a0b1c00b1c250286050870502c61f94137d14117d9058e005816300c21c1405086052102035c137858f074e1c72137c8b90c1d07e62c782271381058e3c8870502c609bc3f985810f5a07e2137c1630e0a17b40308617094a1e44711826f06521eb41e6432980c21c143c880a10c0a17b40b18e230c2e129413787ad0b0218a4189863284df2fb45f088b717b2204425b8db1027640646e341638f22028438280611016058c6ad800b04ee17b4302908101ae3c0425a84d5083e0ca4399862b1f6a3e2c2b3849f05ca0d0c12085612279058e03085ed17da204426a8ee281431e4438280610f0a09bc36f8bbd09221d2c5f288bb14f2058c7b988410d6212dc050474b8b0242640cdc58f1e5e089c2f285dd1dda))))) (q (q (q (ReplayFast.packedGroup 6 0x31c229ccaad059a260229bc04b0a671c142a9894c893b10642518d2f01b61272025c2f1009614cc0ae85490b861f6c19b453399a60bc2285c0a509bd11362f584190bd101460288d2a81a726241668aba80a315442078e4501a6113422780510d3a1c9a26ad07b186d0e8e4b3847112d10aa631187b0846f0c5c05841ed862202c2067c5e7055211a2025c5bd04ea3da40f684d505e2142c2ca859709c208dc26a81ed0b7a09d428585ed05e216542cc860b0b2e063c29c85370a6607ac73b86f502ba012c167891d12161094493894b10da252417b870c809707ac73b82370c16120437282750bda05747ab8e43123a28f40588101165a01a476484251aea0bb4118804b055630cc1d180cf026d14e60ae854918ee143429c450b8b7a09d42f6860b0a9215040f585c10a160d3429e45c182ba24722a0c2750bda182c0ae85490a8214fc1a6850d123914e6285891c83db0bc40ae85490e4a07b4221c5970b3202c20f6c2f109aa182c2a4853903da170221ec4af088610ee21e843b06b62772221c4af0836058c4ee835d0885012e025890a8e6b12943f48497010a2b6a398c3bb167e0efa372c6e50ab21c6e5e6846f17811b964a3846f128917060ae85490e4a17041fb80b08a73150429f850b1c4e170226ac4d50a7216f42f682750dca3d248338d690a661c6a29cc15d0b7a1b9440481eb0a723d54210891c8dcb152440e85bd02ba1b940f5891c8dcb20242dec2370dea0b2c2de44d589aa1cc417844d588fa0bc42a486e509aa07b42a08e191abd1cc62cc859702ba1524058872587fe172237acd85125d13560ae854909aa1702372c549022a057473785c1225e07b41ff80b08d6f14fc2a0850b1da919fe30581e90b7d042607f81088cc303ec31b42f185e2152a2d7c71107d23602178c20b046f07a4305815d0a9214242d782370a7e019c17846578c1607a432385ed0a622102323c2811b9d19167338ab68c77181c1cc8cee8bfb15f451045af8a920fba21ac40f01da350421a4531839a20a227ec3551ca1132613a8e71094f0ca41484485973a0b2c55a447f88fe2b3c163892e88ff0b14167891288c30fe43e890a71ffe1b9a20ecf5704ee0a440e281cd0bda1424201c0dd20110dfe6cb83498582433a0ffc1ff07650c0621088ae83ff00ec0ff8aef05820b1c53b911312a107fe2bc81fe85b70e6c3cf42738dbe1e420ffcaed00760b041638a73129a05de13b9119076500ee030808917f22bc4597810703fe22ec7ba8be5007605dc087c3011cd212f409e82da8077022401d806117f22fb45788b2f020e3dd45f28bc5060209cc0878bdd0692185c25291408693018408385d706620c84131825b0ae107fe81c810682ef1a5c5ee410f8bfa39a425e84110e121dfc36185070cfe1ffc5f9410781122bc45f68b61020e2f940878761165e22ec16189530afe16045dd89ed0392446412285e701c601ec42386b7027a2f72087c76101122d845f68af10586254c1d683cc820f1d840448bed01d715fc02e8bba811300ec0308107021e131c1a482c102ee022453d8a4914e629c444683010e1a29bc34b8d9711721524075408982ee0d2416382c10bee043c083803b00c200640ff808906fe100c32b83310642096c1a18581217d100e20e83010806252c38689490afe1e9c4a1440386620c84131825b0686170c2a486eb0de2385c2c0840313ca39a44f1441d92aa0cc4190825b06860f7e2c089ee86ff17dc45e837f116a21b41808331066e06047b783211166096c1ef4089966238540448b2906620cdc17781811ede0c8425e825b164e0f7e1a1840283ff00ec083810f02ee006403083490bee2fbc59588b717c210b45e0830106620cdc39d81ff03022f647b78321096e13040578263179a107c7a28baa8693043c083803b00c22bcc5768ac9113605dc575834907be1a5c57443df9d5a1c321a4caeb11362b2457984c715ca433c1a48a3307be2ba42bf8ae3066222e42a482ef1ac22b9c20f91271e890f7e0ff889a86932bac579889b159207fc5748f01094a06c20ffc411027a1c3475f88e282ef3dd4087c10700c207fc3b087390a02043c1a482c5058e24bc0bb81051cf214c20bbc8a316322d643868b5716a635ac4018b55083e15fc5a8858102ee272a1a4c10f00c2140439c8761020e07fc564889b159e0b3c4898349020a39e4403434995d61c3457481830be22b948678f711ede2b9c25b87750361043e03085010e721d8408381ff0076118416282c716321f4c451892f083a0d2423583df08fe043c5ab447f984e12dc2bf8fe316a10d261a48eab0d121214398441d88fe1072230c10711362b2403085010e721d840ff803b08c22ba4250c4a11e0112161fc8fdc88c3309c262857f096e2b9c571845788fa3f8a201c5811ab61e9c4cb43c9882219821e1c4c912450dfe7f788b0869304ec4518b53027a2d5c40190ed16a90b861fc837e820f40e40838738836315fc57141078ec2041c16282c7125e0eb429841078ec22b3c1678913075a201a050c39b0add012e5e484bd098a2f2a01dcc2b00762a8c02582c11831012e0508aa2807700ec00c81070076191c025410780760284025caed176e1ce201dcc2b00762a8c050804b007615e455140eb8dd615fc37986891d56427409d821d05821bb4534403b985606c401d80eb0a96) (q (ReplayFast.packedGroup 6 0x740e94377800217b430b8337032206542b083338b1a0a6c0bd85c4800f210c14f400180023bd414382971c86159410580070ff1097612e822e80030cdc2b2820b00010a7e2b8857300f2150a12cc57507261aaa125c55d0b6d0126024836480df032c09383370662019c7388f57089601bc2e382630b360c82037c06f0b8508160c8829104f203840808ef51c86131c3b285e10bce17b414380070a1a10c41bb83310d961ba470c40e181c20654240808081c3038419941ef85ea12120bdc3af21f9046614882790b6d0206738808081773e441a9409b819612fa040d115026900be7448330800f0c8c0ca81291e0a046c5de8dc51b5235e46ea817b1bd600bc0038de304b2377a000c19509022ef46bc8323050e37ac10280011122020408c881b1b523b24421885081030c8c1438299105e217c4218664800337ac05d8205032a0c8c1438231038e000404d8ddf0496099433786390d0202041688da3053e046c6d4409b9d1209643f181ef0e8a02bc1308fbd1d1a16cc4954001817608141918287053239c4168811b0d021a146d4866f0002026c13248519bbe0a7c33247f981b23dd424042359b1e378c11a8dea8feb1fd440087f91eda204a070c29301c204ba3f3c21903ea0cc22dbcc6d066116ce2d98e091bd616dc701452b8a5637923eec7e70fb921062f283528fbb316464c84c50fb91f9e62787e70fb920a60578320903f3c445e143c38c1a11f408a83c2903b2cd425c8b3890332ddc2378b82802f181c00b480591aa04f463d480384fa0e1c31b47ff9f0a20fc40546b78be617d45c245958c0e07a439985950aba1ada1e4c6b107911fee08288cc8e8b3c243a241878b022652043c187010d1bde30284cf103e1bda3f9c2c712611fae536846f14d51d9e3b38a8b08e22a323d8d0850f610bb64bb82ec8fc73a2412c8f2a8dcf1b9c38e90a68a6701845e3442784ee109a067c5e1019d14362998eea80af143402b47df80c22fba070c2a701c11f5e20d87d683ab20640ea47918c1a1faa0fec0bb03f90cfe2f68840806300c419f4747894a30c204ec0bf013914863a385208ab742fc4f64285850a1e42187c55d08960cdc198855b0b2a1ccc187849f0b8d1f6e39986030b2a15745e786b689b3136459047d3814e2c02204c40907791efe08290d71ac910761db841c8ccb378c3328dde8f632dcc5b847878d561e1a3d4c2c70f5116d678584d90f0916ce2d985b482e303fc25881708f533e9c52147878eca008420a4427884e3d5a3bece0b15be24f23bac1cd1f251dc607685508ecf11cc2378a988ec717d42fb8afe8ebb397c2a88c528a83312c2a04757811a218a008c0110386447a253c277094e3d5a218c5db086113567ef84d48ea31f8c25e8c5689cf139c6bb47478e8e0b04530474795ba0b2c520463184360864318825f06611d167b282928e7f0b2c56a4739858e0b1449247279fca264224ec49d1eb91c964708b4e80b711ec20b84af00b61c4e4ee87cc8e170b0448945a986621cec2d487848e03152483046f58aa607fa2adc55b06411b460798403907e100a29fc83f0a7d1b3639d86de8d770b34539464f80ce086a1dfc08b077d14de4358925027a24da211c4230a6d184618b8be28c1f385c69545c182c617021d1c973074517064ee8d648867170421945e9906a171a2e8cf9b215a15c22e0c411081e2a5c2e88411081e3b7c464459981e242da247c48f170211bc5ba45378c1a430a099c133026a019c0cc451f8bba06b227ad099139512162e185c900de0cc217dc4c122150bc61fe83f50161012e27a8b5c807f17042cc803f0a6e0bc42a48d371e7e279c6a1804a80a3279c025c583176900fe01f876305e100fe2e08be10b822fbc025803f0dea1704730860e80971bd42e087130c221bd402584850be617045e684c116561c9c45b404b807e17040258e631e862cac15088b7096e128c6d78bd8807f17045f0803f0b822fba01fc5e90b8200fc83e84850be61c040288c2905f639dc7eb42fb898223140c1910b1ede1b3c16582ef0caa2a3c6ba8f57027633e2028c5c10e2609f424285f30b82166414c82cb0c9e130428f88931a8e442c7b886cf0da21b3417d86b10d76385c028464f8b822f3228fc40f098217cc7ab80e90c9e3dcc38586af1a561ae428f45e98b8200fc83e8bef0b321704242803f0dea0b2c2f987250efa2a3c6148e77098217a446247258b821c9473b8a728e4f0bdc2f447258b821c9417b88b710a22f32392c5c116551bd62e08700807f1bd413e85c10b3214dc025815d208a2d6c0f182cb14e600fc7ab853101e61c162a182488e0316645ad46f58b8214dc2cc8b5b059629cc2decf511012079418e44858b7a170402586f5168a166473084848b7b170402586f5168a09f465085f1191216645ce853702ba30ec4308fc3156a390c7ab81cd038a03a48218c7915b639dc38088d30b7a3172380c60d0bda39dc48e8f5111a60d34177818320b23d5237ac5c10096166437a89df09091bd62e0804b0b322e746508c8905ee17c429b8c3b10c23f0c55a8f3f1cee288446981830e1a3dbc7b88c79096e317438084a50b063042372c2cb15351a7619384ea8c470b2c55f45e983063dba2e0c54d009616645ae8537059629d413a91190b0227a22dec1831cc91666178855382ba152445c454198aa) (ReplayFast.packedGroup 6 0x41c1db87751eae109c0118277066600041a985dd033e04ac033811d08ce3d840a4816709a61624115c22b0241067e0008775020e444c1db842706660d4c7ab802501ba0d9c0118277033e0524252849708ba04dc7fb8ee90fd1067e1b38107076e109c000877506660d4c7ab802501ba008c13b8453033e05221b3c333020e0edc213802304ee00041c8814886a70edc7ab802501ba09dc2f683af1ec2059c30b4333820e444c0284297852e15fc2c089f080a3356c02843298af215fc60f42ff909a383a15bcdad19490a5e4ff858317f50a3e06587bf0eea08146c9828f0f0e0714287825c8527177410f428f852e0a4408085e70bc21794147425d8aea09742b7428f8bda081475141078002041a12cc211220508d62bd8579182905ee0bd8616843f43042b742018046128c1cd8d2e829305247b041f38bca09620f3c387094a11d401341d5981611cc5fe41a38c362094424846d106d068611a866f0d020b42094ce830491049e287829f1c8216aa090c3930ae9046e815849881c330f472f8c7a8197032c2be857b0af227da065c3e30afe16044fc409b8ea2320425c8c6881031d4464a403d87160d4a017cc25119e321c25c8c6e800300bc00081271ce100060178001013600bc0938e78800300bc08d80cb005e046c034803d0102000410881c502520a4c2f385e10bca1aac0d08067066204841ba836701c1048619b8121025a1192094c127005d046e25f802fa0723dd401740f9906a171204fc01f06ca027a017c001005e3bd441780f91e7e071c09482f503de046c2b04129805e3bd407c81c704023cfc000860d04ea20bc2f684851db2027c3e4811b84ea17b483281d481f300040178275105e39c477a82010bda08cc0d180f9066e0cc43d3812902360bbc182830b07ce0ada07cc02f040203e40f3409f80e601e404f80a90811079e000860d04ea17b44178ed91dea071473886171d1607cc0f3824883e701e404f80a9080a0ef20f3c50f0f0d03e6017800104ea20bc7388201095e1c7c07c8fad0a85068e7648808823315741f7402f8232139445c81a30ac2046419b8201005e0ed40d183670352139419886310eea1e1c1a3882c83530ff406383bc83470004100811906621e9c19b84e503523c040d187331eae0c840518332834700041008119066e04a408d81a3051e011c3d383310bda06a471c8301034a3fb20d1c331066e1e9c7218291098e06a43db4119834604642cd41a389ca068c000802f03ce011c0f983790652159476482fe83cf00041bc81e683e717b40f98047051e071418085290a6a08620f9c21f0435079e14881010d5500be100800109ca00bc3d383370662112c0d4cd690b8a396c2da8e2883473d5c01d402f8352139401781a30ac607ca0d4c001052e0a442f385e10aed068e2728119005f000410081a30f4e06a40f382930522011c01785b300420fb42cb8a2283cf000430485e70bca0cdc29d819108960a5c06b802f1d1e151a0d4c331083a15746da821904be0c820d1c0010c12079c25383c70526011c2d981a903463b421e3c43103cf000420e84d9038a07342d982930bca16a42db83c703ce12522dbc0010b52107430480d521ba0cc22d9c5ed051e1b4226cc001083a182414b82910bce14ec1d784d904260cbc0f38320894f10c414844858f3608021f3c80f0f8a1c8c40087fd0e1a204a100c2011dea000424287c90002080413a882f1ce23bd41f385ed20ca202407981a30e86009a242c20107ce117e79f83b2875f117c234430f83fe30aa11ec3b7094d08061f38201047a046608c8485052d046608c828f038a157c10c8c85007508f61008001083a00ea100c23d052617b41f385e10bce15941d7830f040108f61f3823d0b37158c2cd81f383e60bfa2cdce43007508f61f3800101e6040411e828f0b360edc01d459b8bda20fc18081a30aca0bfe10083ae847b0404721829104f2166c3b2807700e608f417f459b8522179c000860906f215de19b853b8252046c232445f823e117a242c1c50abe1f9a218c5650861112e22582930bce178475e444b823604a423343ed8c1220fc2a343e7800217b419b833103220f9c77a8e71105e09d44048115061604a415b82f510be083485a43e787ce0cdc19881910002131c06b882905723edc19043e7866e06441988001076e1b347ab81010252046c1f6844b06f60f9c1ba85c70f0e1582225c67d08cd0fb63e390b108cd0ade30682b703461f0406e875b069a14ec77b43019caa0c0401343b59e020ed42e4852d0b890ebe0ff8952800340e4000437797ea2eec1f68be4803327b42be8bf48003006400041ef83de0cda187c6cb066102061db82fe80df0cdc2b081ee8003000414b81270101000604080010392084403783b2840b01e41c9878681c31b7c72686e90aed020600080811dea0a44721827901c20c3c2db40e180021dd40408ef508960a443558e430436084c3fc81910abe079c0588331072e32dc4144081800208141988f750e760bbc04080e10b86055407487f51069020619b873b1eea0cc40e481c50eea0834240808101e60a3c08d837708961e1c41a85430b8a20b439582b886ef0c1415b8e4d0bba0a7c741872b1445081600081c90765001e34286a88003026c1bb8001040a0cda000c00106ee03840798101066e06440f78007106a))) (q (ReplayFast.packedGroup 6 0x44b4110816b0632412a094c00b1e7e094c04d81c9034608a41488e790bca04043c381f30252088405841a380160eb40058f3f0392091417f83428343207459b4129872e16942b740d9991615fc605400b801603642ae8db50cfe026a08ec2ab026d036606c89df00a204a406c81bf0bfe39dc08e81cd038a002c01f827500e60edc7ab842700ba0814074850f105a08ac2c2859105e202c4270873512ee2ef4174861305de1bcc71586b10eba14ca039c1cd038a00040398e7101e608140a4821f0fa619a208fc8350ae101ce0df8e77039a071414c800103ee0a1c1068d911a8639c407982050292087c03987d303462b04880811f065606820dfc0011ea220240df87d303ca008c213831c83f31e341f641498a86052401341bf8a6209d400085ed1ea220243e981e30e09063e22c8e8282cf009c1cd84ac81430a7c03b85430142009a094c00b01b217b43ca86070c22163c1d38627023a17146ed82f11dda0cf42468616823b3bd406cc00b0136047406c8e61020a132a08ec00b013600042c785ed0c0a34c478586f70c4e096418c81f90b8a096c1b88eec81b30364721808881b3002c04d858f0bda07342e280951eae096407984f107ee0ffc14f862b0c59025604d858f0b8a071400085ed012a3dac094811d02ce0cf42ee829d1c9a055476682111dd203620b3c58f07f20fd40b3829d0bba136c31341679c9a136c766411d838a059c1cd811c82cf07340e283a70ec904a62c785c50252063c19e81670bba047414e839709e63934316418f87f212020b3c33d07ae0a4a094c4bb090102562f085e5037d002e13489df001609a404a81e904ea419c38d8579178611bc5e840998c0e0c5c75a40958bda09a413a800b01320edc72181c5039a018473b84270a1e09240658205105a326c05283dd012a38ec5de4107971611bc5be4099820e09a413a80010bda14c404c81c5031e03cc0b38f5102521f4c2a1416780160a3c0b3418f9ce209a20b3c45309a9041e005846b04d209d400085ed1cee14c477a81c51ce203cc0838809022a1fbc0348137082a390456084cf2151041e134800b0a623bd40e28e7101e609d42f68107051e186a083c6070a86009c1a8856f0aea169c117400b84d2277c00540e18c0e0cea04ccef504d1002e1348e77001500e62838524801709a401f82750bda14c401c83b71c863d5c21381c501d203cc03e80990c163f040f48a3f083a20fc1a68b2d00160bbc2a385851c56059c2fa825121290266134853100723d5c079807d01d2390c0e283b7084e00fc13a85ed0132143c12485ff0c261bc470b8167019608144168c9b0b0a02941ee861d012a38ec1b3409984d214c401c8f5701e601f472181c5076e2b6c0658107040a3d143d783e9193501f672183b704ea17b431d403984d209d400080990072182c0f48f1b20ce1f4c862850905f20c742a380af031d00e6000809904d214c401f807d0196101422584670bfe184c379803909560c5203ec09904d200fc23285ff0c261bcc35880cb00fa0e5425285df0bba0f1c12e409984d214c413a85ed0c0e02640f4859f0a1211242a3834d0f0d02661348531007e0e6407080cb089612ac18a86f301310c5606586b10d860ea41d7857d187a31ec4028314875f27fc50a88830fe204f41aa8f2107061a821d4c6c30d6215e42c0845d1402285c18acf210fe20e0c1aa86a081c30004134803f080a112c01c80998e4202642fe8c9c813315e42c08a288073032c1cf86f30df61ac436186d307520c5401c904101c100e62be89ff142a220c20887f11cbe04f4885848b007202621d4c6fb0da61bcc36186b10caa0ebc09385790b02102422e8a01142e13bc7938f210fe20fac03d838306aa0ef21ccc2690c0e00fc1d4807d0d6a1bec39086130bea28342be8c6480fb032c1348399090a15f461e8c5f10a601f2242c2690ed627fc03e8a0a873315e42c08a01141e1dbc03ec551073201f2233c53104ea17b4404814b03c604a408385e301e63b2a232c0010b79117609385790b0204f450b44598bc644121ccc395038a097429882750bda0e6456d811122023d146dd86bc875314c413a85ed0fde0ea43c344538af20ebc2c084731401112e22585790b02271a225c9c50afa2d1a18acc8b0afa286a134c001062a09a4202433d8b1e0cf218ac40520c615f458542698af21604134425983fe39840b6c09b02da0edc18a858f1c8617142f6861705e209dc0008f6b0b1e171425a8e751a62120412c80d88883143c301859f069a3ddc106853c8863161441644258af216044dd4409824e060c1d74405880a15f42c08b9e880b275c2bc89d486c70d8c24e43ed982e160c51343e78afe16044e643e389a60e5464d431f896e161422042e7863e0b9a1e3c0211a5d0ed60c980f8875f16042bc8a1c86eb144408341278af2160444241078a86049c03b829e8137026c823810686cf1f742bc854086a7415c64c43338bce210211ac2350652328a0a4c8cb0241029605180a50b55049e2a18569014e049a08ec50f043d026e199805d020e09dc2f683b7084e04741a6834b06ce0ccc01180010292026c2528459092d067e0338193026d0476199805d06ce0ccc08383b7084e000408e809b804609dc0a484a5084a125c27083e91059020604d808082cf184c37986b10eba31242be8a04823b) (q (ReplayFast.packedGroup 6 0x1ec11f81a3043a057c37582b682bf1bcc37d86550d121ac43698e9705de0cbc0c084ef03aa2fec0af88be83ab15ec1d588d5226230f206cc09701b200fc0ff40d99eea025c06c857f0af2075206cc2ab1eea025c065833d0afe15e406c84470dd62ff44608b3d0de603b433a86b11b9a0d2628c8c728557025c125c00706e5025e7ba80970556014204bc349012e092c1608af50b0626e21a4c09707463dd45de846b069204540288245066e2134020813486933dd41a442ab85ea08fc1228331066e096c39d884d008202c410982ab106a1cac09a85c50bc612041ec849f1ea90e8e1d18fc707623dd41ce80970afe402c30986f30caa1a24028823f048a0cc419b821d00f60bbc0c08e971142057c59943a3800e0734125c24503de1cec125439d8a92193c85a4097800e025c539439b8fda0cda04bcf75000e365c04b424b80222134125409787360ec47e38f75000e15fc1c8824515022a24447900b149608fc1988337018e0bbc3158181012e3dbc386872b1bea003c25b8a7f0bc630ba1cdc007072208fc198844704420c821c0c38106e70cfc1b9439981da1f3a1cbc58313410e462c0857f13310616807818484ab15e412a425984b223fa1c0c2cd00e50dce55b857b150507362c0857f21160732100c41904010dc6011842286cf001c3e441218a1e048206ac0d50ac90d4e25987ac82ef05dc37f42038e5a1c0c10143519a96258a0adc0ed02b50d360c8832e869715fc54243438af2363219fc57f1aa50cf62bf857918410cee3cf8e91073907266d58c10838b07240e2432b964611bc592416f801a1d2c0b7422b9c1a0b2c115431993ba20c218bc4a905410c5654082fb111d0c065a08a95186a1d0446342ff915a299a174c5f50be61b9435b42d78c462e9a169c11508fa04d2159c48f059e0e8a156c72506a50a762589004827304e4377812e85270c0401385e706f211a2148c2a1094609e2147c4e121ca19f213cc41708f642e20d6cf0f035909a67be8fdb1f363b84158425d848a344c19b415782ae28da12ac7a904a906ee0dd9033120909661638a3484ab2484160890884a717142818197832e20d2115caab14e102d61ca87af094a1e7c64d83e9093501b603680b4843f43bc16587ea8327064c41a420592ae1fc44ad41f380c2001c4b7846f12f5005e0008016839b15fc2c089ae839315fc2c088e8802f001c00b891f059e0f9a00bc007123e005c1f341c591e6160c4af41bf859e23920d7ce311381069e49982cf058e2b4a0d1cb3b1b19066e2fa847882f72b6c19f4177800e17b40d3416d88f610fa0b2c58f0c06058628482548293001c16b411791da154447540f78b4e169405840df81b215ec60440af85862c42050c8710afe21ba04dc2c5122901f616782c71c0101e62bf8af680e701cc4c2857b12bd01ce2bf8960802f0b14005c57f1229001e0058007002e3cfc77a81c5147a0a6c00c40178136001c00b8277076e17b421384411c85005e0398275000e07a400b86090566000403e807700f21cf43e9407d800e09d42f681e91fd6419408b841480e702840038001013601f4080800b00e5028673c809b000e002c000801900fb15740d791330631005e00380010bda02bc00380170b2a117c00bc007002e01f488c827904f61dd42cf80a080fb01f40034017800e00042f68017015f026c13a860b03d23c6c3e9831d0cae02bc13186b2802f001c2f68603002e09d40f48feb1e36191c06f89df002f000400b80070336002c3ba8073846a081465b4017800e00042f6807304ea182c0f482b301ee14c432380171dea1f4c0e28adb0ffd005e2cf801681ef000400380730c1609d40f482b30bda14c432380f71dea1f4c18e8633107e098c1a6854681ef01cc003860b04ea17b40f48feb05661efc32380df8a12167c1568f77069610a2039c05d00e501f600580010fb60062039c001000e026c3ed800b0469001e2f68073076e09dc0a48ef5038a0734003824900fa03dc2a1407d80e6052403e81bf000d028e1f98e3a800f052403980a30f2a058402e8ef5039a07141db8427105a16440038adb09c23d12003c0a302c201cc1db8427105a164419c81491dea0734102805d1dfe2ef43ca8299073e002c0fb828709ba00bc24083811bfe37f41e58373000e0b4a03ecef5039a09dc30383132032037c03e414980e6028c0b08eff00ba05b2094c22705d9028e0bb8072812b2b6c1c88f191fa60594872840680e705843dc817b03e6025404d8f3f02c2028c09481c5039a03cc039815d029105ee08280a28253025411540a3843e02560b081f3012a072488c87a70bca04a4122409583e602540b082750132163c1d382f10b8902560f980950002181412e82590bda163c0d18eed014605ec2e2409584a602540f942539dfe05820f9c161001600042f682691e7e446473c826d01d2094c70e81f30eea1e1c1c3828f0af232a46238b1319060a4428386010ba50a3e5d08b4911ae31f4646828f1e6211da148c8df169a21cc5898c6719050a3e5a48b0d0cb231f2134c00b003109761dc81a284b31b8c779859d06310586030809b1e7e0582128c78b194d08ae77a809a843f39c404d41f38392209a0d1c3190c5105ae6308c3f1ee6323204ac80d012a0a420b0c00b13f504a62c785c502c215ba005c00b00023cfc094809b0b3e) (ReplayFast.packedGroup 6 0xb040358a7a8187030c098806f0bee053c30986f3058217dc0d885791522293c3cb873b06620f243c28aa709ae02b20a7c06f058204c40d88487056e17dc2c086131336264c4ce83c90de504c603782c100d606c42bc85811586053c4d3406f80d601bc1848af281af0e5424e406f80de030e77f81b080df3dd403780c30362160406b857916062c1c5658afb113a290c09e833102b6199a06bc4c7090e163c4db89a91362264443b89b51cb603b46de80d70d5e2f5c4d940c380de15e40d888fb072a018c57f8cb715962bec3b1889d14861dc42078b0f04e21152037c06b036215e42c08b15029e26fa035c1b10262055c037800710d2073403582c7058a1ce485789370a6e309c386905b0af212dc49c891908ae1df2035c1570c3204c403781cd0636001c43481b10186054c0828581037e1fec3d18ac107a201aa0a9c1a702a611cc1ce891682a71bac37986c302a60b3c48d826b0c95054e56b8ac719ea2b62061c06f00ba06c2037c15700de0b041628a5280df06c477f813102ae28ec0378901097a23e40fb8f9508e6394c375864b0706054c17782310e2a030a091c3f9030d01be0ab806f08d606c42bc82bd07f2048c0c3c3b505c101be0988157147623e430c81b10dd61bcc344818705820b143c183970b02265422382270386072c09082830b820a1417e8f470f6a3e541318ee100de41bc797847d20a9061e0ab8619036212ac2bc8581057a1c9c173808882af06c477f8157030e07820abc195030e06ac000815708e606ea0d5c131032a061c37580010df61b4c0dd819703be054a0cbc2f503560cda0a9c6fb0da61bcc36186b10b02054a0cac1870362017412a819505c233b423584b71d5a192a0c3c007030e0dfc04481b1000e07e40cb8227088e0bd40908f83039609cc142838f05de1cbc2b941f986620bbc1838e2b0b0a396c2e283f50ce218ac2b94187811206c40038d9303f2061c0cb414f899a0cc439d88290dd218ac19085c50482053c3704197865a10920c3c4ab07f217141298585032e11ac0a4cebb1c5504c60d880890262061c47c83b71c863d5c0a48101046e229c0e941878262001c0d88089094a063c11b818683c3000412a415782ae0b040f04203894a185c2ec8203066104c60d88089094a0cc430b85d90262080a196c2c104b1030e23986eb0de61bec37e86750d621b4c3498349059622248858a2f0ef61ddc0c184c305ee13bc71580c306590d265188ac7113203b41a49130873b0b3c56c41bf837e26aa0c3c39d05820b140c3439d8b021c9a0efc2c70582077a18fce2b063e192a17fcb9b16fa0bfc7b98b8a872f139c533434387f216342e242e7844e185c0a785db05cd0bf611382e685db048c12e42b7874e163c03187af0bc6177410186288557129423a823683f312ac6c986170bb6175c0fc425d894a0e5472e85d70f5e164c41a82f1077d09662bc85811345092e75f840a846f0e543cf87150bc6080a0fcc2271e5a3a447c186de82a721dc4db89b1136a11cc6de8f9d02a63d7a0eac5611a8506c60d880070afe00040ea41f5800e11fa0eac1d5058a1fca0ead04d15a107367ab814904ee0bb20d8c855058206c20d5c73b030213bc41a8db8819715740f740118f9e25aa005c0cb0022002c0d540cb81960b2c0088a72835f078c83341ab800e3bd448f40cb801600445ad409b822a11f40cf81ab0196026a0d5c3c308fa179c2f281af1c9105b65b38b6f0f9e2d92008c01102d9068e1158b510596223c5448a8114fa060c2f88e92834322945b28a5516ce0e645b7416d8016057e2bf855681ef03b406fcd7b0dd5032e30380f70c4e1d4c268823680233bd4008409ba0ce3b0c7a440978c0e167c0f4816080fb14244054011801601f400580110afe026c498406f80de0b0439f406f94b20b1451c40118016001c2bf878e8017004404b8ef50702025c77a800b0022032c1668a8300de0e5a065c011012e3bd41c08011012e01bc0e240978022002c000818480df01bc17a83370662064418580b1002f1424395400b80163bd400b80110702032c16680970721032e0e28097847e0cdc14d858d0b8a08840c88670802f004400b800b1dea01bc1c0400b8022000404b82cd0582002a04bc57f04b1005e00880171dea0e4416681c4802f005c0e6404184b6047a008c061002200fc0038ab300223dd41ce401180221f7c02080111769010600880410af62faa020c0cb02be025c34b8f7500220cc402082ef08f6150432540cb8022160c4f340119eea05b4008846b012e037c23880cb0afe07fc5d78fd90341032e065816d0abe3f320d0c36304f1032e065816d802211ac020805082bf11ac020c245109a08fc19b833103de084c020855d0356379c09a40df8afe3dd45d94011802200fc7ba839d03fd036617e8a748023004406c857f067a3dd46078097048a1a5c19b81ef04ba301c0c080410aba05b480587f7180903660fc801180221bac379868901b2032c223823f068608747568e9680231bac379868901b2025c7ba85810afe13ec11f82450d2e08744268331066e1cec12e81ef04260bbc020801102da15743258e9703ea3f1c0d040d9812e001c7ba9001000e1bac37d857f0da62a0434b8a7f1ce63d7a04bc09701b2037c125803f1541037e06c8f75085a0aac06c8f75012e032c06f8245088e)))) (q (q (ReplayFast.packedGroup 6 0x193c005804d021612bc0988803013202c2085c0e1001601340b181bf003e33bc08580270fae04ac10d404d80ca0132085c281022203d475440e1845600fc17486130de61b5c0db81cb014e03842578607007e04c4401844d01321414058851b01160d541b0831881c312bc0e5860719de07e42f5828101ea0382048c79d0161007e08584ed0122042c00f818b899205661a7829a820f018408382cf03e504e609c813f8be217d45c582cf12f504e615986130de61bc43588e17027204fc21882a8827f397c2a88971059e2dfa09cc75d16fa0b3c4b7401f803e024417a81390216244419b83310616064417887bb016104e600f809105ea01bc19b801786620c2c0c880b1002e1582085c01f0ac1024600f856480df15fc1a8401f803e01bc048855d08fa04541b8819f02720c5c085800b047e3ac45af8fe2827311f40c581591056083c833410b800e072c106821120ce0b4c0ac810a812301bc7ba855f00de007c0f4860d08fa045485290451c36118c26782f310f501be037809106620c2c17a873b01f2025e81c800b0396083404b409180de007c2af8fd903d208cc3068115214a419c32391230bb609fc0dd8139013e035412287d10122079c044829281ab157c0e589e105260de406a8e8f09220e1c0c6808b027d04e62af84ed0466157c0dd835f207208cc0dd81e920ce09fc2ed8115224618343238a57000e002c0e5821113c2359c149813906f2064430a90f88377295c08a847b06d63d0c13c8abd06f6128c2c4406f803e098c0dd855d000e0bd4135806f215641a402581ff208a083422341ff843e072c10681fe843f141c01f86eb0df21b6c2f88115048a02440ff81db03ca14942c28213905a082618e875e83ff00fc852906705de18dc2188e2a8377001c0b0c57905b101be77f8262809317c42f9806e803f01240b084b3012606ec00f82331d4e3eac0c4836f048a0bd424083051ef6023c0b981c30b3204d67428095004d007e0b08049000e243c10f81ff08c20584024890f003e001c10f81ff0abe182c0f4813483ff243c0dd8093073e07dc11884811c4633640368cc6837708443e84161809240e41314087896203fc04341598bb63bba08fc4ed05f20582024c0491eea05640dd81ff05ea07a43058647000e058408f82f904260644103cd67027107fe02481590376182c0f486471eea032c2578fad03eb058417c822903c227820ddc55f06620bd439d830b01f30bc407c4159809208cc003803f0016072c106809702b2002c10681cb012e157c30586470bd6182c119800b0396070c01f84ed02c227840b1858505f23e140c8832f054e0bbc55e846b1c560cf204bc33105ea1cec18580b10e5617743238542809306ec024860b03d2025c13184ab05aa04d60b085a30b4204d209bcfd11b7d04d61f980b101a3022c0684097837601242ae8007014e027c0f4860b02c2025c109811f80ce0be204bc049007e001c0dd855d014e07a430581610b4216142d1809f012e191c10f82111ace278409c812107263a342b38289043a3d043f48eb304a615e413687a1149e298c1048ac2813f003404f4097812e01262af826305ea09cc0248eb105da16440c984e319d901260dd855f04c6047c106820f000e0ba401f821f04e6184c37986b10de2120422381f50bbe0abc09b81351e0a3694024884709ba02046fc85191ba5020617487a101020b2c28382ff0f621ab410341f5888e079413981ff05ea07940f1800703ea009c048886283eb369441681390b22159c122411f8abe098c17a82850bba07d473d82270116047a0fac2850bba001c0dd821f0abe098c13982e9007e184c3788e170de61ac434482f50506044415890c503e90a162af826304e60bd432382851b060c44144c227046e3b92142c00705d200fc0dd821f0abe098c13986130de2385c37986b10d120bd4141c2830426019c0328835044a20b40134283800e06dc0e181cb0422359c4f081e7027220b409083930332161410e81a906aa10cc154830084e70bd4135c61103bd098e003815e84ab019431b425385963f4437986c30af22e4441e82ac809b0244081835d009902ee1ad882d072602ea11dc1f903ff0a0408890f683f3058c2f580270ada0d6c41683931f220cca0fac04106390786257812106b60e4c11d83c083bf0bc43ac41bf895e10ea0ddceff000e370c01f8061034715fc0d141b183620b2c5578a9d19fe2a420d8cb9716f233fc5c341ab883e13f20b7c6b10af205bc28381a70a320a2c21c41a78d6219d436b851b1d3a0a242178650832b31246168c39030f13047578ebf09d505be63288db0ee2310a0adc1570af2056c54e8a63155e22545488e4503060d54277882307d6392c553415b859622a45c3877116f105662bc857f067a0cfc5fe88c1073230020abc48f05961d9a054c51b0a0e15e43a440a78af215fc41c833e803f12cc03a801f014e02a4883816f06c9054e095812d1ef5030e2598f3b0185053e81c806a8263106426b838c81b312cc40b817301e23a12052c0a52039023e07d808e81870e54849408989be3a3c0ac406f8afe3072035c0c303ea030c035854d0aaa0af42908fed0112089c03740c38dea01aa037c06b0ab2153440382c103fe036447e406b80de01ac030850080df00040d88eff018601bc1608f751b2d030e061830900de) (q (ReplayFast.packedGroup 6 0x27bc37586f30d6202847e38069051e02b44f983910ee20a5a050c5810af2049c12c8a0f0ee2280204fc6071b020c342d3834d120d02562c0801f008e025483989e4812b007c023805d007200fc34b807307be02267e386eb0de61b0c2c080690112284c50489c3098a445a044c5f1140e092c3254069910221e438c887f0e2e01a2041c30d0e220d3440840738b5e136c38840698dd61bec36986f11c2e17c475784c11a560c0c20584e907aa030202ed0390071013630581e90aba14fa01cc039003e013402cc809000e1d3a025c47d0245012613f81ae808f011c04c805b04fe07ac8334047882e11ec73185eb022a1834005881b02ed00e60268039009201740238e7704ea0184003801f007e0acc30986f30de21bec3588e170d721b4c2c08059139e274c4e889db1ee61304207804b01d2102c22782950302043463a4059859e23dc47688f105f62192026c01f0b0213d2025c03f1d5e1304177906d0335012677f8039803e00e400383e7059e071201cc01f07220b2c1f3401f85ea00e42f680491c3a007a023c061000e04fa00fc039000200fc00f80391ce23bd40e38047099239dc025804901d20184003804d094205640e68d630bfe01642bf861302da1bcc16786b110ce081202cc35f00c2001c01f810721de0cac16782f710ce0c746f9404d8072001c2bc857f00e60b3c5b5404b80721efc024c03900020122023c0f3008e09d42f6840306cd012617a80391ce203cc77a80470a86132413a85ed204a04140748061000e00fc78080491cba04e2024c039000e39c408280f31dea011c2a184c904ea17b481282b300c239dc0e380e9007e12d40bd85ff0c261bec369857f02da0b3c050895d12ca0bec4ac403980963dd401c804b003e07bc2bc8951059a29da01ec5eb1dce002a01cc01f0072182c0f48ccf07de072c033811f09da1e4201cc01f0096022411981ef007e013402c857900720a8c10d8065007a14bc04a403d903e0d7c1a58239009237ec145812b1b3d00e602681ef103e08cc01f81b70092027c5f881cb036e295c08a8089064608c401f85070e421bcc37c86d70db6146c1aa8069043200e40ed875f065e1f54880852703220da401e80b080d30454306806700d202c43238d0b2246020c1c590da80730bbc2f9844503ee00fc10c81db054a149c01c836907a638d46648d730492093c2f182671eaa19ac25b86a30b15025652b8115157a025426980b08093207c02482390c26387c05440958c1a0dc48298421004d016600f804b009a07bc11981f7064608c401f82990bfe2ef424086131bd61bcc37c86f10df61b6c70b86d300b215e404a82150fa2076c05b81950072093c133866f0d0205bc16840958af2007c0258059009a07bc04f8089046600fc0e580a703123eac0498f7b060a0364078809513c1029e2ff8bbd0c261bec36986f11c2e1bcc0ca816f14ed01660268bbd007e12040f7835f1bf615e411c404d811207bc119803f052217fc053836f095e3eb421e846b0c261bcc3448579018a013410a821b047e058c092812b025a087419787d705de0c14152802701ce04ec02c82dd063e2d3a062c03f03de08cc2ff8089087a11ac30986f30dae15e437d86d30de2385c25781b7039602dc283851b06aa24d40f089dc816f32ac648818718c9029e0f785790afe2ee2044c1e303860852025c9110096058400f867e81072784041404b8096007c0b08d4302bd02061fd80d080db072c026404b9222012c040806d05ea057c011c5ef0046079412d90a480471f440e187570112031417880230dcd0226135831d01123d22036c1f70102012c731801f046200fc053839f012642ac7118d5d19b6054c0368cc88113176c7114083a0ce095410b404b92220bd4040801f007e057c05b816104d6020c82281db03ca0bc42e385850095020e00f808102be058413581150106193c085821b00ca20d410940838102057c0b081150396020c2c9882d03b1020e04081150106057c0b0826b039604c41098089025e019c41a40898102045418e8f4922021d7c40183930332022407281a8809741a402585f10eda1baa098cda50411042e0f2821481cb19341b283451ea902de04090ab0107020c04cc4af0541020e00581c30682128c030827881030bd4488801f007e026404080e502be17bc049839f02a2055c0fb823102aa39ec110831d090237ac6c78df7016e0c9412682651d36020a072c0810132055c174803f0c26029c049857903610206085809902ae007c01f815502621204040839505560e1c072821b1baa019428c83651bf503961c384a50386072c7168adb0776046c87280e4810300fc0ab81370de61ac4378801f09ba381c040827d1e8e04a477081328263055c09b86fb0da615fc0d082cb14fa0c54544410b8132055c174803f0c261bcc37d86b10da6056c0534099921e00fc09881a30132007c08584191e8a413c87285e8821700fc09881a3003e0634026821b042a111c0f1810b02c617740df80bb0256009c0a5868c831b04c426e803f045604dc3788e170de61b0c36b81a305d2007c0db81c3039607840b189e113ba18dc08880e7102a04ec1aa851b0b9e141c16b87511bde18842448325171d04c604c801f02a9042e11d81f903ca191a04cc03f01323bfc0d140998132038613f81e3038606d204cc01f01c2) (ReplayFast.packedGroup 6 0xbdc38486891d6e2c6c09d821d1fda262c2838651081e104c4b6803d12fd03fe054801f16c1021e259809301fe021c3e881751afe316c41a8225021103e605480230032030452e80f904fa007c0118a4705d6212c7968107208a042e7438446820f3cb41778f470276089c019905b1d5e1c3c2bf865b06a208dc5c940f9803e008c0548a4705d6030452e801901ce03e42bf835104ba041c1648b1f16f61de45c98c731c2233d2083c93f125a25b44bf818301da12f4329408d820e0b2458f808d16f5041e49f892d12da0bdc6b040f98046006405480c105d629742bf835100d2097413c40698bd6007c0118a47006603e41648b1f02062e4c20c8068820709c42fd813d08263ae48a185850d8a1b2436a868f0a0a1eca07cc4c10bf624fc49680db03060bdc3848f6f0d8611ac8a180d712fd039e52e8a4705d606f4145893f125a1a6c09e897f01c7097403740c1803e030483f40db927e189449640cf803e008c05640c1804602a405dc01f015b160447a82c913b102a600c8023003e02a400b907e815340e400c8023003e02a400bc337002e07ba054c0e7046602a40568305019e080c4fd40ada12202b42c089fb110e28b44e48a03017603046398a2b0cf219cc33d85070bf21b6436086ad0da6146c67a840d06aa10ac7288a1881830a6c7f6858d071e364472d862b214902b68488581110e27245088a03011b09c40604069872a01a4423829b0bca17740d64019803e05fc00c8023003e03da00cc0e30312405400c80e3011a02ac0c48023003e15e4194898d192e32bc6238b4d012612cc0458f7b037a09c40b980e901b60a3409d85430ce61b043438f9d05be2f54641408d83120a740b8836f011a03e40b180ad18b503e607f8023003e3d8c2b2865f06ee100488d8da105163742071c023003e038c07bc5791f41038e00c8023003e08cc07185790652263464b88df195e311c6db8037037a2d3463986730cf61b0434386b51ee631ac3068cf519060e5420f8f19010204ec33340e3803e006401185eb046615e4194898d006e06f40718419108e1d1c06b83871e1e0d7423d880300fa147c03440e3969a09c42578caf11be325c641813d097a038c339828d01d21f342b284dd1bae37246bf814c81c712bc36085cb1d8e16146358225105a1c4a06ac305019f09a43058356818311b421a40bb940603b444340a18c163fb46c885be813738fc2b540959eda0c9c7324091882e13e41a0408f8b0a1b1a040c8471e1e038c15a404d83d23fac171878080970f8c423814106e9008e00f8023008b0bd42c087728047008c7ba801f0142008c02580f522820204255827d044e3cb4090831103da0fcc1c780450775012e03080bb00460134025804d0136008a026c01f0142008c07a804d0176023c0038b6114f22cbc5fc8bf317a6147417b82710a0e15fc2078bbb0ca23ac438483a0811f15fc5ff8eb1010220d2026c04d017501962c38d948047007c01180a101761f9404781150092295c03283cd0e76024419b81810e7607bc1988be517f22fcc2bf85f917760bc426985c51ad22f742c2834721a21e22032c00701960ec408c806503ad023e00f8007014202ec01190390fca2f14198873b05de0c2c2bf808f14f22f4c5fc8d611175023e07c8c0c81170624047408383d204547f585db224618343238781010601246288189011e1f4406a879080470184011407b8afe306a011c0bb018203dc0508007003e03d45b08a7917ca2fe403d86a7004622ec0c180ed0a2e09745ee84bd0ca62cbc13e8447208a39ec094820d011606646cc407b803e02ec0608bf917ca001c53c8b6101ea03dc04a80231176060c076825d17ba104425e84370ca601ec73d8b2e81830284003801f177a030407b806116c229e45f28bd317f217ec28b85190a2a033a07bc0a1003e2f12060c061003e2f9400f80a1178a2ef45b08bd317f2391435786b11c2e1b3c060404d8c1607a42ae83ef0c8e01940338443009903d600f83cc81cf160450f40e58b0228aa068c27d0502427c0498683072619841a940cf834e1b3c38480c0818b06dc114404380861a7a060c4c10d3a3aba05dc579003e2fd205bc60f0d5d00f6251803c815b088c7be40a99dfe27ea04cc09913d602a420d80ba815303d408189dd13c218dc44540a784fa0c4c79640a19dfe025600f914080d33d143d78799209e2d7a00cc01f003101765628ab114ca2a7c3128a50807b106408d4039958a2a7c82d8aa8803f007c22d8039000200e47ba805d0072007c034803d0b0208cc7fd855b0129027e05885c50616098485240958b02007c01f86eb0de61b0c04a8c51013e02844ce899b10ea267c67a899281430b3447588ef01ee219204fc03f003e025462881d10016107c18f884705de038c7a440958dd61bcc3588581132e0b3408b88eb01da219201ec05d003e01a40e8803c80d3007c2c080950ab6025402e8039003e00fc0348a570106027c05080a701520bc42e285c90b0a3a3c2ae8e2b05de3d24852832f019e06440f840a98afe16041c8829713ea03dc43e40a78b0215e40938259142e03dc50040a1807e007c01c8a570926356c26982f1016217140c885850291027e1ef808394ae020a044c5e50bae1cc2034c58100ba00e400f803f00d201cc04489ee80d302542bf858100ba00e400f803f013e))) (q (q (ReplayFast.packedGroup 6 0xbc6458ab7194a2d1c61e88d501da00e43758c7b0de6134c33a86b10162031474e402f803e3144119804900b60064046842d007e18340178aad00ca30dc46880ed0be2037c3e18c71081a021a017c0190fbe314408a803f003217c437586f30de21a2470b806d0f02013470d82ef108e187c32585850b6212f4896802f0eaa2d0a036c03f0dd61bec36986f11c2e295c00c839b0abe16c42dc835917b2134c2d5404b8312022c04180d9083e012a00fc0191a6e3dd400c8d37011a007c023806d012f025c0f7406d803e011c198830b05de032c04682330bfe00fc17885c50b0a3bfc5de86131c561bec03286d3032d019e2bd8b6880cb00646468b950466323a00fc01917d6007c00c857b176900de6468ab911ae30fc64f80ed00c9007e00f8f750121007e00c8047003e34dc2598093046606247d5808b048a3dec0b98305038603c409a401f803234dc0238233006e006400f860b03d2191c08f82290322019c103401f97d6152c5de806d194e318c00f8c410bfe4482036c54b177a12042af8deb17d2161c2dd8e09014a380a01bc047046600dc036860b03d2191c0fa406d81c210f4235806d02c600642a580990fae009c088868d029602d488082ef0fbe0c7c5f64047808e024604680190e6d011e7ba8046811319d46394047808e006404680518d762532023c04700322f82023c08d007e006453987df05962d6c1d98fc720722cac45b8091179a18340248a57008e08bc2168bc1007201445ec84a5072a1e641788088812311c42608cf0811b00645f6406f807e1bac37d86d30de61b0c358860d003201bc526889319ea2a9420f8087863e0bbc040406f859a24a44388039226206ac4be406992d60b345474063804a09e202ec0df1719016635f82cf059a297a012c5eb0946009201cc0ed0071015e77f8c14808b040c5a440399cda33d2019c147108d00be55d8aa5097a391a012c0910541008e75d8f0c803f236455d80ed18810066011801f003a00640068ef505ea074a00fc019004a007c0754025803201842f6802501ea39c477a81cf038e00bc06e84c91ea220241b38fc11d8500be00c80f50066062c00c8e7101d200940308023003e00bc01c8105008a153c31f8ba519260254622402f803203d477a81c71ce203a4030802504ea008c00f8e7709920414017803d8a1e00f2017c0450afe143c2e88057005e0e1c6118c0317fe0254606402f89ba00bc2b08de103f637ba02bcb99171222ac5bd8b1f16da3dcc1c386af17ae2e4a022c983127e263c4b6809512f100ce00c8033008309d42f680591ce2132407981011dea10844578366806700640308025003e39c407481050af200ca01ec2db025100ce6578ba9192e311c04a8c6a804b000400cc01f008a00640198607004600943838611016239fc1ff87a48067008c00c8f7500de0064019802509560fe41768eb10326164428184ff08fa138a012c01f004a05fa019c01f20fe00960118025003200cc2bf835106860752019c01f004603dc012cf750033007c53c8019004a008c03187010a19009600c802300ae00f401980410416009406740418046006410580230a9214343058fed01360a6a019c03d00ae00cc0678023003201041054033803e00f402e803d0046007c01985791f4201a41758a5d098217ec02b8019127e24b417b82710afe144c3bf8351081e021c4b64069804600f405d40638046082a02bc019004600f402b80630416036c067406380ae008c01e82eb003e291c056805d00462974019827d003e034449f405780460064031820b003e00f452382eb0a9214342c680a11fda015c073821d00ba24fc496827116361a2c33b8c730afe03b41a8805b12d9018e00f8023007a0bac5238a5d006603dc06780e7011a01a4037405d85922d8201ec0190046154c1054039931e153c65640198046006405480c10072033401180190182018c01cc03d0182008c00c801f00ba035c13e8039004b09f47a490451096089c7a390d51d0e050c01240399e8e3cb409d814305de00e206bc0230152017406b80c10082006206bc01f015200f4532802305d6294417b805d0182297400c857f150e024c0438a9f152602547b880e90302205a02ec0a900460bac00f803d0032030444b805d04fa035c06dc27d1e924114425810a81af299452e8a9f01a3089c796865b05de1c3c757405d803e02a40118a5d007a0bac528889714ca030400c805d1526029c0718aa8814f0bdc25e8cf5027a173202ec01f0152008c52e803d05d601747a1836b08f60f9426f8eff06c501765328a5105ee225c0c18a9f00ba17ec2608f710e123dbc54986c30afe11ac8a18a8701ae2aa201ec0c1004602a400c803d014e03363ec806e814f008c00c80c1007a018e30880a700c634c40ef81c080c7181c314858f014e036c0318cf302aa1d641d280cd0572059406884810239036e303858f0c4e239c26d83db0ac2304a068c5eb083208041be852b0ed100f607c80a900460bac0608019003e00f413e884b044e3d1c796813b02860bbc7fe905b0066411486a8e87004b00942888243067500f607c80a90046030400c803d008301bc08a825d01a2431418e825f22460102068c1151e9e4294880827f050203442e88353053603ec38e403d8152008c1758a5d0032007c01985fb01fe0b2449680db04e2) (ReplayFast.packedGroup 6 0x2c01d4001802e000400482c705862d82004c1f7003e00340048001002900260fb801300120014006401f850e005e0fb801903ee002c51982c7002d0016005814f000a002c3b040058016053c003800480330a1c00c4015805e2442009c00b2061003e0078001003223f2008c013002229ca009c00b15da001c0008e988023002c57682c117d9003e00289528007030c00184a51e0200f41ca8011001e1b7480380131c5a0eea009ce2d00860f02001c003002312941ca818f0dda229c46185750ae600e42f18593106a0bc424b8085003d000e1ca84a50c2e01dc01e84a509060e7c2ec85ed0bd6176c2ea8f192126125c0a282e500061fa41e083f907ea0ff4178865d02d22d7c12390230b86439422280110b5a07dc2ae8e2f0026344469c8d351a3e34cc0ce803304ad004e0098d2719a2349468787ab0c8200d2009c013002a37c466a4015833a0054331866d04ae3a9466e40158d4a190c3d5803519ad004e68e8d171a2a0f4c1c24011888a175c2ea85db0bda15847d88e3308a20aec0088ce1002a3462008c02300420612001c5d91e320b942528497212617542ed8077007a192401383f907ea0ff434f82f1019205a45af80130052408c8728d9b088a170c19a80111b16000c6868d031a0233ec68280bd19f900462f68010800716b40fb8d8b005a34e465d8d1f000634ca016c02d1a7a33046aa8d511a4a05e403883cf03f900b605f8037005a32d40188d16806f32fc6a78d451a76348c1e9807102f207f2016c0bf005a35640188cca805b015405e83d31a4e34840388036804f176484985eb0bda3c640a28691007a192417284a500ee16b4241839f02fa0eec05980c7010a17142e4852d053608b401383390ac207dc016803f0082013c05c8ce319ce3394674824d00e20f140bc83f08083331465d8cbd1986330403883c500aa00da01fc6350c7a1a5431783891a6a077469f402d99be32cc6838d09005a017c27b8388807b0bd411b400d80162c340058a450b0226f4006803f159a09dc7ab803d047900fe000800b00f2002c0308ae1001a227c58b85ed0f7a1fec57e803f1c3a2c2201fc00b014e00fa006c00b01fa3dac7ab827b008200341a94041801601e201fc00d160900de0ee809d0cd500ce2a287aa805f002c0a78184804b00940058521005e001c4c5402f804a00bc5d24025806600dc5a58331060e217401285c505e2306c2bf8c9e804b00cc2c8885d004a00dc5a583310dbe089c34c8240807305140b34037a07223747ba803718fe002c5888c93021e01846564037804a327c42e803304ba01ea019cc9f0af232a2017c00b015d00960728c9e8013002c48f4005801611fa001c3d30a46001412b8009000603bc1b640239d02008c0dc90911349008e4c381b91449008603590910225007e3f480a30a150076005830e8037002c6e5800b159e0b045b040198032005e005801680330b34005870a802f2bc44a982bf14f10046005890c801f06940eb8007108500360068b130f7a09744de8581161900362bc8b0c8017003400c800b000e003c3a687e1059e215a007c001001b024400684ed001500367ba800b00321e4c4278857001e08cc005801910ae211442780751fb60574008882108e61c8437986c310b221143e5801b001a007417a903900fe1ca40f38cf5107500460298278801f002c00c884502ba20cc23887210de61bc43588e17001e216405580730e52014c3b88820801f006c00680771a56161414f400b801e0104005400f801639dc0058275000e00640078061002e007c73884c901d200bc00884a1004600fc1678021174601745bb40238942018446b8c6118fa00f465382511d8a2d2200fc01700160184007800700320094074801100460064005800700c2005c01280e9001e00bc00f85ed0b06387460a4011930e00fc008402f803200bc0198023807e008a019cca718c22e8461f8095191900be49d89751302262404a896a804b39c40054023859e2e8c5c187cf16ed00861678818802325d44c48011130d007e4ea88f3059e289200bc9df0015003e000800b8032002c00f8f750016006400f90390016006400f80470016005c0058019001e007e02c8d4c801f007c0058019046601240118025005e0114628820b085a0064005841f0c1a159401c823511ae12941ca8081070e211c01989fd05c6008400790d500fa2ae40768cea80470064005801f009208cc0118036809314e4646403781aa0064022842d006d01160698ca6806f00640178039006e2ae201cc06f070100de63e8b490072235a017c069187d008e1198279003f002c00c8051001600646308d4d191a328c55c88d70466329c00f8023187e00dc2bd80ed182a05ac04780b680470064651857b00ad007e00c8c6111ae03540228c7c8017024404680470016007c19b83310616025c0c882f1013e16442e2400b81223dd4017808d003201240468019003e002c731802f007e08cc62881891f560bbc5f5842d1b5a1bac0118e2b0de616143448373167615ec0e48e96801700bc0468019001601260338644801700bc0468019007e007c1198c5100c610b41b98beb001606dc59d8dad0af61bac45f8bfb0de603b4044402f803e02340238019005e1cdc049823318a2012a017c08d00321cdc00f804900b60064046842d007e011c1198a5718a2)) (q (ReplayFast.packedGroup 1 0x2f14208801907c2006c0308bf900222bc419880cb1eea0bbc0128be5005639a2003c1b30021000653c80070001000e137800300110006000800e8013) (ReplayFast.packedGroup 0 0x44002801d001600040018bdd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23865 : (runProg 6 (evenMask 217) (s23865,get4 s23865 0) p23865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h64 h76 h79 h88 h94 h100 h114 h117 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23865 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4488 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z979 28),Z5274,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2077 u100 100),Z5722,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3033 57),Z7843,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z270,Z4930,Z270,Z270⟩,⟨(R u121 Z1277 121),Z5366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5831,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3583⟩,⟨⟨(R u76 Z480 76),Z5078,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1566,(R Z5479 u124 124),Z1566,Z1566⟩,⟨(R Z2505 u128 128),(R Z6306 u88 88),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3868⟩,⟨⟨Z758,(R Z5172 u114 114),Z758,Z758⟩,⟨(R Z1816 u100 100),Z5618,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6927,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4568 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z5298 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2123 121),Z5751,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4968,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,Z5389,Z1358,Z1358⟩,⟨(R u126 Z2377 126),(R Z5856 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3651⟩,⟨⟨(R u76 Z577 76),Z5099,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1605 u79 79),(R (R Z5521 u36 36) u100 100),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2623,Z6414,Z2623,Z2623⟩,Z4072⟩,⟨⟨(R u1 Z823 1),(R Z5202 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u54 Z1927 54),(R (R Z5641 u114 114) u124 124),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u117 Z2863 117),Z7165,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4646,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5322,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2187,(R Z5778 u114 114),Z2187,Z2187⟩,Z3372⟩,⟨⟨(R u7 Z343 7),Z5009,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1398 28),(R Z5415 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2407,Z6002,Z2407,Z2407⟩,Z3733⟩,⟨⟨Z632,Z5126,Z632,Z632⟩,⟨(R u65 Z1689 65),Z5550,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z6594,Z2662,Z2662⟩,Z4150⟩,⟨⟨Z885,(R (R Z5223 u36 36) u100 100),Z885,Z885⟩,⟨(R Z1975 u118 118),(R (R (R Z5666 u36 36) u100 100) u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7384,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4368⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4730 u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1174 71),Z5347,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2237,(R (R Z5805 u114 114) u124 124),Z2237,Z2237⟩,Z3498⟩,⟨⟨(R u65 Z427 65),Z5055,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1473 u61 61),(R Z5441 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2452 u79 79),Z6114,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3824⟩,⟨⟨Z679,Z5145,Z679,Z679⟩,⟨(R Z1760 u100 100),(R (R (R Z5596 u36 36) u100 100) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6764,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,Z4216⟩,⟨⟨Z942,(R (R Z5249 u36 36) u100 100),Z942,Z942⟩,⟨(R u71 Z2018 71),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z7630,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4448 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4496 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z990 28),Z5278,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2081 u100 100),(R Z5732 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3058 121),Z7851,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z288,Z4937,Z288,Z288⟩,⟨(R u28 Z1291 28),Z5372,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5838 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3591⟩,⟨⟨Z484,Z5085,Z484,Z484⟩,⟨Z1583,(R Z5492 u124 124),Z1583,Z1583⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6330,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3882⟩,⟨⟨(R u76 Z796 76),(R Z5182 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1896 u53 53),(R Z5623 u124 124),(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R Z2848 u53 53),Z7003,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4276⟩⟩,⟨⟨⟨Z35,Z4588,Z35,Z35⟩,⟨(R u117 Z1062 117),Z5304,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2131,(R Z5755 u114 114),Z2131,Z2131⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z326 71),Z4988,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1381,(R Z5395 u124 124),Z1381,Z1381⟩,⟨(R u126 Z2386 126),(R Z5866 u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3668⟩,⟨⟨(R u76 Z585 76),(R Z5109 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1614,(R (R Z5525 u36 36) u100 100),Z1614,Z1614⟩,⟨Z2642,Z6438,Z2642,Z2642⟩,(R Z4100 u114 114)⟩,⟨⟨(R u65 Z847 65),Z5208,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u54 Z1934 54),(R Z5650 u124 124),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2868,Z7288,Z2868,Z2868⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4668 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R (R Z5328 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z5787,Z2198,Z2198⟩,Z3390⟩,⟨⟨(R u71 Z364 71),Z5021,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1405 28),(R (R Z5419 u36 36) u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2428,Z6022,Z2428,Z2428⟩,Z3741⟩,⟨⟨(R Z647 u79 79),(R (R Z5130 u36 36) u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5575 u114 114) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6614,Z2666,Z2666⟩,Z4164⟩,⟨⟨Z901,(R Z5233 u124 124),Z901,Z901⟩,⟨(R u7 Z1987 7),(R (R Z5672 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z7395,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩,Z4386⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4906,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1205,(R (R Z5352 u36 36) u100 100),Z1205,Z1205⟩,⟨Z2241,Z5810,Z2241,Z2241⟩,Z3506⟩,⟨⟨Z440,Z5062,Z440,Z440⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5446 u36 36) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6150,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3837⟩,⟨⟨Z689,Z5150,Z689,Z689⟩,⟨Z1765,(R Z5602 u114 114),Z1765,Z1765⟩,⟨(R u117 Z2758 117),Z6775,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4230 u114 114)⟩,⟨⟨Z952,(R (R Z5253 u36 36) u100 100),Z952,Z952⟩,⟨(R u71 Z2023 71),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7727 u88 88),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4464 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4510 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1012,(R Z5283 u124 124),Z1012,Z1012⟩,⟨(R u57 Z2089 57),(R Z5738 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u28 Z3091 28)⟩,⟨⟨Z292,Z4943,Z292,Z292⟩,⟨(R (R Z1336 u92 92) u94 94),Z5379,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2330,Z5844,Z2330,Z2330⟩,Z3613⟩,⟨⟨(R u76 Z522 76),Z5089,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1590,(R Z5501 u124 124),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6358 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3914⟩,⟨⟨(R u76 Z801 76),Z5193,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1902,Z5629,Z1902,Z1902⟩,⟨(R u117 Z2854 117),Z7053,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4598 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5314,Z1076,Z1076⟩,⟨Z2151,Z5760,Z2151,Z2151⟩,Z3328⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4992 u36 36) u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1388 u92 92),(R Z5401 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2393 126),Z5954,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3708⟩,⟨⟨(R u76 Z594 76),Z5116,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R Z5531 u36 36) u100 100),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2649,(R Z6502 u88 88),Z2649,Z2649⟩,Z4126⟩,⟨⟨(R u65 Z854 65),Z5212,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R (R Z5655 u36 36) u100 100),Z1954,Z1954⟩,⟨(R u54 Z2881 54),Z7304,(R u54 Z2881 54),(R u54 Z2881 54)⟩,Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4682 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5338 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,(R Z5794 u124 124),Z2220,Z2220⟩,Z3428⟩,⟨⟨(R Z386 u88 88),(R Z5036 u114 114),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5432,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2435,Z6050,Z2435,Z2435⟩,Z3760⟩,⟨⟨Z652,(R (R Z5135 u36 36) u100 100),Z652,Z652⟩,⟨(R u65 Z1704 65),(R (R Z5587 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,Z6630,Z2671,Z2671⟩,(R Z4182 u124 124)⟩,⟨⟨(R Z912 u114 114),Z5238,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u7 Z1995 7),(R (R Z5677 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z7559,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4422 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4915 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5356 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z5817 u114 114),Z2248,Z2248⟩,Z3550⟩,⟨⟨(R u76 Z467 76),Z5066,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1554,(R (R (R Z5452 u36 36) u100 100) u124 124),Z1554,Z1554⟩,⟨Z2482,Z6234,Z2482,Z2482⟩,Z3858⟩,⟨⟨(R Z701 u94 94),Z5157,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1790 u36 36),Z5608,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6835 u88 88),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4246 u124 124)⟩,⟨⟨Z966,Z5258,Z966,Z966⟩,⟨(R Z2053 u36 36),(R (R Z5699 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3019 57),(R Z7732 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4472 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4554,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5290 u124 124),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u121 Z2115 121),Z5744,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3211⟩,⟨⟨Z296,Z4953,Z296,Z296⟩,⟨Z1341,Z5383,Z1341,Z1341⟩,⟨(R Z2344 u125 125),Z5851,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3642⟩,⟨⟨(R Z545 u79 79),Z5093,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1600 u79 79),(R (R Z5509 u36 36) u100 100),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u54 Z2579 54),Z6386,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z4055⟩,⟨⟨(R Z808 u79 79),Z5197,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u117 Z1911 117),(R Z5636 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2858,Z7080,Z2858,Z2858⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,Z5318,Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),Z5771,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u7 Z339 7),(R (R Z4999 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1392 u92 92),(R (R Z5406 u114 114) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2402,Z5982,Z2402,Z2402⟩,Z3716⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5120,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨Z2658,(R Z6530 u88 88),Z2658,Z2658⟩,Z4136⟩,⟨⟨Z875,(R Z5216 u114 114),Z875,Z875⟩,⟨Z1965,(R (R Z5660 u36 36) u100 100),Z1965,Z1965⟩,⟨(R u54 Z2890 54),(R Z7349 u88 88),(R u54 Z2890 54),(R u54 Z2890 54)⟩,Z4360⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4692 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z5343,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2232,Z5799,Z2232,Z2232⟩,Z3456⟩,⟨⟨(R u65 Z415 65),(R Z5046 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5436,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2444,Z6086,Z2444,Z2444⟩,Z3780⟩,⟨⟨Z663,Z5139,Z663,Z663⟩,⟨(R Z1735 u36 36),(R (R Z5591 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2681,Z6670,Z2681,Z2681⟩,Z4200⟩,⟨⟨(R Z916 u114 114),(R Z5245 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u71 Z2010 71),(R (R (R Z5681 u36 36) u100 100) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),(R Z7584 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4432⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4923,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2269,(R Z5823 u114 114),Z2269,Z2269⟩,Z3568⟩,⟨⟨Z476,Z5073,Z476,Z476⟩,⟨Z1560,Z5464,Z1560,Z1560⟩,⟨Z2498,Z6290,Z2498,Z2498⟩,Z3862⟩,⟨⟨(R u7 Z713 7),(R Z5163 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z5614,Z1805,Z1805⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6879,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4254⟩,⟨⟨Z971,Z5265,Z971,Z971⟩,⟨Z2070,(R (R (R Z5707 u36 36) u100 100) u124 124),Z2070,Z2070⟩,⟨(R u57 Z3029 57),Z7812,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4480 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4490 u36 36) u100 100) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R Z5275 u124 124),Z982,Z982⟩,⟨(R Z2078 u100 100),(R Z5723 u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3055 121),Z7844,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z271,(R Z4931 u114 114),Z271,Z271⟩,⟨(R u121 Z1279 121),(R Z5367 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z5835 u124 124),Z2295,Z2295⟩,Z3585⟩,⟨⟨(R u76 Z481 76),Z5079,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1568,Z5485,Z1568,Z1568⟩,⟨(R Z2506 u128 128),Z6318,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3875⟩,⟨⟨Z774,(R Z5176 u124 124),Z774,Z774⟩,⟨Z1871,(R Z5619 u114 114),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6928,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4582 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z5300 u114 114),Z1054,Z1054⟩,⟨(R u121 Z2125 121),(R Z5752 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4979 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1367,Z5390,Z1367,Z1367⟩,⟨(R u126 Z2380 126),(R (R Z5860 u114 114) u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3661⟩,⟨⟨(R u76 Z579 76),(R Z5100 u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1606,(R (R Z5522 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2632,Z6418,Z2632,Z2632⟩,(R (R Z4076 u36 36) u100 100)⟩,⟨⟨(R u65 Z840 65),Z5205,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z5642 u114 114),Z1928,Z1928⟩,⟨(R u117 Z2864 117),Z7168,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4648,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5324,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2188,Z5780,Z2188,Z2188⟩,Z3373⟩,⟨⟨(R u7 Z344 7),(R Z5010 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1399 28),Z5416,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2411,Z6006,Z2411,Z2411⟩,Z3735⟩,⟨⟨Z635,(R (R Z5127 u36 36) u100 100),Z635,Z635⟩,⟨(R u65 Z1692 65),(R Z5560 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6602,Z2663,Z2663⟩,Z4152⟩,⟨⟨Z891,Z5228,Z891,Z891⟩,⟨(R Z1976 u118 118),(R (R Z5669 u36 36) u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z7392,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩,Z4372⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4732 u124 124),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u71 Z1175 71),Z5349,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2238,(R Z5806 u114 114),Z2238,Z2238⟩,Z3500⟩,⟨⟨(R u65 Z430 65),Z5057,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R (R Z5443 u36 36) u100 100),Z1485,Z1485⟩,⟨(R Z2453 u79 79),(R Z6126 u88 88),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3830⟩,⟨⟨Z680,(R Z5146 u124 124),Z680,Z680⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5597 u36 36) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2717 u100 100) u124 124),Z6767,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,Z4218⟩,⟨⟨Z945,(R (R Z5250 u36 36) u100 100),Z945,Z945⟩,⟨(R u71 Z2019 71),(R (R Z5690 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7683,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4504 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R Z5279 u114 114),Z999,Z999⟩,⟨(R Z2082 u100 100),Z5735,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z3059 121)⟩,⟨⟨Z289,Z4939,Z289,Z289⟩,⟨(R u28 Z1302 28),Z5373,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5840 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z491,(R Z5086 u124 124),Z491,Z491⟩,⟨Z1584,(R Z5496 u114 114),Z1584,Z1584⟩,⟨(R u121 Z2547 121),Z6342,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3883⟩,⟨⟨(R u76 Z797 76),(R Z5185 u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1898,Z5624,Z1898,Z1898⟩,⟨(R Z2849 u53 53),Z7005,(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z4278⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4590,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1064 117),(R Z5305 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2138,Z5756,Z2138,Z2138⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z4989 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,Z5396,Z1384,Z1384⟩,⟨(R u126 Z2388 126),Z5867,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3689⟩,⟨⟨(R u76 Z587 76),Z5112,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1623 28),(R (R (R Z5526 u36 36) u100 100) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2643,Z6442,Z2643,Z2643⟩,Z4102⟩,⟨⟨(R u65 Z849 65),Z5209,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u54 Z1936 54),(R Z5652 u124 124),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2876,Z7298,Z2876,Z2876⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z5329,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,(R Z5790 u114 114),Z2204,Z2204⟩,Z3413⟩,⟨⟨(R u71 Z365 71),Z5022,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1407 28),Z5428,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2430,Z6026,Z2430,Z2430⟩,Z3756⟩,⟨⟨(R Z649 u79 79),(R (R Z5131 u36 36) u100 100),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5579 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6618,Z2667,Z2667⟩,(R Z4166 u114 114)⟩,⟨⟨Z902,(R (R Z5235 u36 36) u100 100),Z902,Z902⟩,⟨(R u7 Z1990 7),(R (R Z5673 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z7440 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4400 u114 114)⟩⟩,⟨⟨⟨Z194,Z4908,Z194,Z194⟩,⟨Z1207,(R (R Z5353 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2242,(R Z5814 u124 124),Z2242,Z2242⟩,Z3545⟩,⟨⟨Z458,Z5063,Z458,Z458⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5447 u36 36) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6162,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3840⟩,⟨⟨Z691,(R Z5151 u114 114),Z691,Z691⟩,⟨(R Z1787 u36 36),Z5605,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u117 Z2761 117),(R Z6807 u88 88),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4232 u114 114)⟩,⟨⟨Z958,(R (R Z5255 u36 36) u100 100),Z958,Z958⟩,⟨Z2030,(R (R (R Z5695 u36 36) u100 100) u114 114),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7728 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4512 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5285,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u57 Z2095 57),(R Z5740 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z293,(R Z4946 u114 114),Z293,Z293⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5380 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2332,(R Z5845 u124 124),Z2332,Z2332⟩,Z3619⟩,⟨⟨(R u76 Z523 76),(R (R Z5090 u36 36) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1592,(R Z5506 u124 124),Z1592,Z1592⟩,⟨(R u54 Z2561 54),Z6370,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3922⟩,⟨⟨(R u76 Z802 76),Z5194,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u117 Z1903 117),(R Z5630 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2855 117),Z7059,(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4600 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R (R Z5315 u36 36) u100 100),Z1077,Z1077⟩,⟨(R (R Z2157 u46 46) u58 58),Z5761,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3337⟩,⟨⟨Z334,(R (R Z4994 u36 36) u100 100),Z334,Z334⟩,⟨(R Z1389 u92 92),Z5402,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2394 126),Z5970,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3710⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5117,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5532,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2652,(R Z6506 u88 88),Z2652,Z2652⟩,Z4128⟩,⟨⟨(R u65 Z856 65),Z5213,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R (R Z5656 u36 36) u100 100),Z1957,Z1957⟩,⟨Z2884,Z7328,Z2884,Z2884⟩,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4684 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5340 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2221,Z5795,Z2221,Z2221⟩,Z3451⟩,⟨⟨(R u1 Z389 1),(R Z5042 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5433,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2438,Z6070,Z2438,Z2438⟩,Z3762⟩,⟨⟨Z653,(R (R (R Z5136 u36 36) u100 100) u124 124),Z653,Z653⟩,⟨Z1706,(R (R Z5588 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2675,Z6646,Z2675,Z2675⟩,(R Z4184 u124 124)⟩,⟨⟨(R Z913 u114 114),Z5240,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u7 Z1996 7),(R (R (R Z5678 u36 36) u100 100) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7561,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4424 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4919 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z5818,Z2254,Z2254⟩,Z3563⟩,⟨⟨(R u76 Z469 76),(R Z5067 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1555,(R (R Z5453 u36 36) u100 100),Z1555,Z1555⟩,⟨Z2485,Z6242,Z2485,Z2485⟩,Z3859⟩,⟨⟨(R Z702 u94 94),Z5158,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1791,Z5609,Z1791,Z1791⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6837 u88 88),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4248 u124 124)⟩,⟨⟨Z967,Z5259,Z967,Z967⟩,⟨Z2058,(R (R (R Z5700 u36 36) u100 100) u124 124),Z2058,Z2058⟩,⟨(R u57 Z3020 57),Z7774,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4474 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4556,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5292 u114 114),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u121 Z2117 121),(R Z5745 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3231⟩,⟨⟨(R u7 Z314 7),(R (R Z4954 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1346 28),Z5385,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2345 u125 125),(R Z5852 u124 124),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3644⟩,⟨⟨(R u76 Z573 76),Z5094,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1602 u79 79),Z5512,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R Z2584 u58 58),Z6394,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4060⟩,⟨⟨Z811,Z5198,Z811,Z811⟩,⟨(R u117 Z1914 117),Z5637,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2859,Z7114,Z2859,Z2859⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4628 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5319,Z1108,Z1108⟩,⟨Z2183,(R Z5774 u114 114),Z2183,Z2183⟩,Z3355⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5000 u36 36) u100 100) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R Z5407 u114 114),Z1393,Z1393⟩,⟨Z2403,(R Z5986 u88 88),Z2403,Z2403⟩,Z3719⟩,⟨⟨Z599,(R Z5121 u114 114),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5536 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6570,Z2659,Z2659⟩,Z4138⟩,⟨⟨Z877,Z5219,Z877,Z877⟩,⟨(R Z1971 u118 118),(R (R (R Z5661 u36 36) u100 100) u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2894 54),Z7364,(R u54 Z2894 54),(R u54 Z2894 54)⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4700,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z5344,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,(R Z5800 u124 124),Z2233,Z2233⟩,Z3458⟩,⟨⟨(R u65 Z418 65),Z5048,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5437 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u79 79),Z6094,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3789⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5140,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1743,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1743,Z1743⟩,⟨Z2684,Z6682,Z2684,Z2684⟩,Z4204⟩,⟨⟨Z917,Z5246,Z917,Z917⟩,⟨(R u71 Z2012 71),(R (R Z5684 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),(R Z7586 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4434⟩⟩,⟨⟨⟨Z247,(R (R Z4925 u36 36) u100 100),Z247,Z247⟩,⟨(R u121 Z1271 121),(R (R Z5362 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2272 76),(R Z5825 u114 114),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3569⟩,⟨⟨(R u76 Z477 76),Z5075,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1563,Z5470,Z1563,Z1563⟩,⟨(R Z2501 u128 128),Z6294,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3863⟩,⟨⟨(R u7 Z716 7),Z5164,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1808,(R Z5615 u124 124),Z1808,Z1808⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6892,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4255⟩,⟨⟨(R u28 Z975 28),(R Z5266 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2071,(R Z5711 u114 114),Z2071,Z2071⟩,⟨(R u57 Z3030 57),Z7813,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4482 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z987 28),Z5276,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2079 u100 100),Z5724,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3056 121),Z7845,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z286,Z4934,Z286,Z286⟩,⟨(R u121 Z1280 121),Z5370,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,Z5836,Z2308,Z2308⟩,Z3586⟩,⟨⟨(R u76 Z482 76),Z5081,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1580,(R Z5486 u124 124),Z1580,Z1580⟩,⟨Z2507,Z6322,Z2507,Z2507⟩,Z3880⟩,⟨⟨(R Z779 u12 12),(R Z5180 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1893,Z5620,Z1893,Z1893⟩,⟨Z2825,Z6937,Z2825,Z2825⟩,(R (R Z4266 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4584 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R Z5301 u114 114) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2126 121),Z5753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3257⟩,⟨⟨(R u71 Z322 71),Z4980,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,(R Z5391 u114 114),Z1378,Z1378⟩,⟨(R u126 Z2382 126),(R Z5861 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663⟩,⟨⟨(R u76 Z581 76),Z5102,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1611 28),(R (R Z5523 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2635,Z6422,Z2635,Z2635⟩,Z4086⟩,⟨⟨(R u65 Z843 65),(R Z5206 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u54 Z1930 54),(R Z5645 u124 124),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u117 Z2865 117),Z7224,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R (R Z4322 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4652 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5325 u124 124),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2189,(R Z5781 u124 124),Z2189,Z2189⟩,Z3375⟩,⟨⟨(R u71 Z361 71),(R Z5015 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1401 28),(R Z5417 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2413,Z6010,Z2413,Z2413⟩,Z3737⟩,⟨⟨Z644,(R (R Z5128 u36 36) u100 100),Z644,Z644⟩,⟨(R u65 Z1694 65),(R Z5572 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2664,Z6606,Z2664,Z2664⟩,Z4154⟩,⟨⟨Z892,(R Z5229 u114 114),Z892,Z892⟩,⟨(R u7 Z1981 7),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z7393,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩,(R (R Z4376 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4904,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1203,(R Z5350 u124 124),Z1203,Z1203⟩,⟨Z2239,Z5808,Z2239,Z2239⟩,Z3503⟩,⟨⟨(R u65 Z431 65),Z5058,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R (R Z5444 u36 36) u100 100),Z1487,Z1487⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,Z3833⟩,⟨⟨Z683,Z5147,Z683,Z683⟩,⟨(R (R Z1762 u100 100) u114 114),Z5598,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z6768 u88 88),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,Z4224⟩,⟨⟨Z948,(R (R Z5251 u36 36) u100 100),Z948,Z948⟩,⟨(R u71 Z2021 71),(R (R (R Z5691 u36 36) u100 100) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R Z7701 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4506 u36 36) u100 100) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1000,Z5280,Z1000,Z1000⟩,⟨Z2083,(R Z5736 u124 124),Z2083,Z2083⟩,(R u121 Z3060 121)⟩,⟨⟨Z290,(R (R Z4940 u36 36) u100 100),Z290,Z290⟩,⟨(R (R Z1313 u30 30) u58 58),Z5375,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2323,(R (R Z5841 u114 114) u124 124),Z2323,Z2323⟩,Z3595⟩,⟨⟨Z493,Z5087,Z493,Z493⟩,⟨Z1586,(R (R Z5497 u114 114) u124 124),Z1586,Z1586⟩,⟨(R u121 Z2548 121),Z6346,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3885⟩,⟨⟨Z798,(R Z5190 u124 124),Z798,Z798⟩,⟨Z1899,(R Z5626 u114 114),Z1899,Z1899⟩,⟨(R u117 Z2852 117),Z7031,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4594,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1067 117),(R Z5312 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2140,Z5758,Z2140,Z2140⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z329 71),Z4990,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1386,(R Z5397 u114 114),Z1386,Z1386⟩,⟨(R u126 Z2390 126),(R Z5868 u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3696⟩,⟨⟨(R u76 Z590 76),(R Z5113 u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5529 u36 36) u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2645,Z6462,Z2645,Z2645⟩,(R Z4116 u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R Z5210 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R (R Z5653 u36 36) u100 100),Z1951,Z1951⟩,⟨Z2878,Z7301,Z2878,Z2878⟩,Z4334⟩⟩,⟨⟨⟨Z87,Z4672,Z87,Z87⟩,⟨(R u7 Z1137 7),(R Z5334 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z5791,Z2210,Z2210⟩,Z3422⟩,⟨⟨(R u71 Z367 71),Z5024,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1409 28),(R Z5429 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2432,Z6038,Z2432,Z2432⟩,Z3758⟩,⟨⟨Z650,(R (R (R Z5132 u36 36) u100 100) u114 114),Z650,Z650⟩,⟨(R u65 Z1701 65),(R Z5584 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z6622,Z2668,Z2668⟩,(R Z4168 u114 114)⟩,⟨⟨Z904,Z5236,Z904,Z904⟩,⟨(R u7 Z1992 7),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7455,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4909 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R Z5354 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2243,Z5815,Z2243,Z2243⟩,Z3546⟩,⟨⟨Z459,Z5064,Z459,Z459⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5448 u36 36) u100 100) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6178,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3841⟩,⟨⟨Z696,(R Z5155 u124 124),Z696,Z696⟩,⟨(R Z1788 u36 36),(R Z5606 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2764 117),Z6814,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4242⟩,⟨⟨Z961,(R (R (R Z5256 u36 36) u100 100) u124 124),Z961,Z961⟩,⟨Z2044,(R (R (R (R Z5696 u36 36) u100 100) u114 114) u124 124),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7729 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4532 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5286 u114 114),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u57 Z2099 57),(R (R Z5741 u114 114) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3205 126)⟩,⟨⟨Z294,Z4949,Z294,Z294⟩,⟨(R Z1339 u94 94),Z5381,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2336,Z5846,Z2336,Z2336⟩,Z3620⟩,⟨⟨(R u76 Z529 76),Z5091,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1594,Z5507,Z1594,Z1594⟩,⟨(R u54 Z2566 54),Z6374,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z4050⟩,⟨⟨(R u76 Z803 76),Z5195,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u117 Z1905 117),(R Z5632 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2856,Z7064,Z2856,Z2856⟩,Z4296⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4614 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z5316,Z1079,Z1079⟩,⟨(R (R Z2159 u46 46) u58 58),Z5767,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R u7 Z335 7),(R (R Z4995 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u92 92),(R Z5403 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2396,Z5974,Z2396,Z2396⟩,Z3713⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5118,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5533,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2655,(R Z6510 u88 88),Z2655,Z2655⟩,Z4130⟩,⟨⟨Z859,Z5214,Z859,Z859⟩,⟨Z1961,(R (R (R Z5657 u36 36) u100 100) u114 114),Z1961,Z1961⟩,⟨Z2885,Z7334,Z2885,Z2885⟩,(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4686 u114 114) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5341,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,(R Z5796 u114 114),Z2222,Z2222⟩,Z3452⟩,⟨⟨(R u1 Z392 1),(R Z5044 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5434,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2439,Z6074,Z2439,Z2439⟩,Z3763⟩,⟨⟨Z654,(R (R Z5137 u36 36) u100 100),Z654,Z654⟩,⟨Z1712,(R (R Z5589 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2677,Z6650,Z2677,Z2677⟩,Z4186⟩,⟨⟨(R Z914 u114 114),(R Z5241 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u7 Z1997 7),(R (R Z5679 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z7562,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4428⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4921,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1265 121),(R (R Z5358 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5820,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3564⟩,⟨⟨(R u76 Z470 76),(R Z5071 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1556,(R Z5458 u114 114),Z1556,Z1556⟩,⟨Z2489,Z6266,Z2489,Z2489⟩,Z3860⟩,⟨⟨(R Z703 u94 94),(R Z5159 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1802,Z5610,Z1802,Z1802⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6866,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4252⟩,⟨⟨Z969,Z5260,Z969,Z969⟩,⟨Z2059,(R (R (R Z5705 u36 36) u100 100) u124 124),Z2059,Z2059⟩,⟨(R u57 Z3021 57),Z7783,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4476 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5295,Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z5746,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4963,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1347 28),Z5387,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2346 u125 125),(R Z5854 u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3647⟩,⟨⟨(R u76 Z574 76),Z5095,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1603 u79 79),Z5513,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2613,Z6398,Z2613,Z2613⟩,Z4062⟩,⟨⟨(R u1 Z814 1),Z5200,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R Z5638 u114 114),Z1919,Z1919⟩,⟨Z2860,Z7139,Z2860,Z2860⟩,Z4310⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4640,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5320,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2185,(R Z5776 u114 114),Z2185,Z2185⟩,Z3357⟩,⟨⟨(R u7 Z341 7),(R (R Z5001 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1395 28),(R Z5410 u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2404,Z5994,Z2404,Z2404⟩,Z3722⟩,⟨⟨Z609,Z5124,Z609,Z609⟩,⟨(R u1 Z1666 1),Z5539,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,Z6574,Z2660,Z2660⟩,(R (R Z4142 u36 36) u100 100)⟩,⟨⟨Z879,(R Z5220 u124 124),Z879,Z879⟩,⟨(R Z1973 u118 118),(R (R Z5663 u36 36) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2897,Z7366,Z2897,Z2897⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4704 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z5345,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2234,(R Z5802 u114 114),Z2234,Z2234⟩,Z3469⟩,⟨⟨(R u65 Z422 65),(R Z5049 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5438,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2450 u79 79),Z6098,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3818⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5141,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1756,(R (R Z5593 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2699,Z6694,Z2699,Z2699⟩,(R (R Z4208 u36 36) u100 100)⟩,⟨⟨Z938,(R (R Z5247 u36 36) u100 100),Z938,Z938⟩,⟨(R u71 Z2013 71),(R (R (R Z5685 u36 36) u100 100) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z7627,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4440⟩⟩,⟨⟨⟨Z261,Z4926,Z261,Z261⟩,⟨(R u121 Z1274 121),Z5364,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2275 76),(R (R Z5826 u114 114) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3570⟩,⟨⟨(R u76 Z478 76),(R (R Z5076 u36 36) u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1564,(R Z5471 u124 124),Z1564,Z1564⟩,⟨(R Z2503 u128 128),Z6298,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3864⟩,⟨⟨(R u7 Z720 7),(R Z5166 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u100 100),Z5616,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6917,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4256⟩,⟨⟨Z976,Z5267,Z976,Z976⟩,⟨Z2072,Z5714,Z2072,Z2072⟩,⟨(R u57 Z3031 57),Z7827,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4484 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4494 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z988 28),Z5277,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2080,Z5731,Z2080,Z2080⟩,⟨(R u121 Z3057 121),Z7849,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z287,(R Z4935 u124 124),Z287,Z287⟩,⟨Z1288,(R Z5371 u124 124),Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5837 u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3589⟩,⟨⟨Z483,(R Z5082 u114 114),Z483,Z483⟩,⟨Z1581,Z5491,Z1581,Z1581⟩,⟨(R u57 Z2509 57),Z6326,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3881⟩,⟨⟨(R u76 Z795 76),(R (R Z5181 u114 114) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1894 u53 53),Z5622,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2830,Z6978,Z2830,Z2830⟩,(R (R Z4268 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4586,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z5302 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2128 121),Z5754,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z325 71),Z4982,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,Z5394,Z1379,Z1379⟩,⟨(R u126 Z2384 126),(R (R Z5862 u114 114) u124 124),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3665⟩,⟨⟨(R u76 Z583 76),(R (R Z5103 u36 36) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1612 28),(R (R Z5524 u36 36) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2637,Z6426,Z2637,Z2637⟩,Z4088⟩,⟨⟨(R u65 Z845 65),Z5207,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z5646,Z1931,Z1931⟩,⟨(R u117 Z2866 117),Z7287,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R (R Z4324 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4666 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5327,Z1129,Z1129⟩,⟨Z2194,(R Z5786 u124 124),Z2194,Z2194⟩,Z3382⟩,⟨⟨(R u71 Z362 71),Z5020,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1403 28),Z5418,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2417,Z6014,Z2417,Z2417⟩,Z3739⟩,⟨⟨(R Z646 u79 79),(R (R Z5129 u36 36) u100 100),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1695 65),(R Z5574 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6610,Z2665,Z2665⟩,Z4158⟩,⟨⟨Z895,Z5232,Z895,Z895⟩,⟨(R u7 Z1984 7),(R (R Z5671 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2929 u88 88) u128 128),Z7394,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,Z4384⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4905,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1204,Z5351,Z1204,Z1204⟩,⟨Z2240,(R Z5809 u124 124),Z2240,Z2240⟩,Z3505⟩,⟨⟨Z436,(R (R Z5061 u36 36) u100 100),Z436,Z436⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5445 u36 36) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2461,Z6146,Z2461,Z2461⟩,Z3835⟩,⟨⟨Z685,Z5148,Z685,Z685⟩,⟨(R (R Z1764 u100 100) u114 114),Z5599,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u117 Z2757 117),Z6770,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4228⟩,⟨⟨Z950,(R (R (R Z5252 u36 36) u100 100) u114 114),Z950,Z950⟩,⟨(R u71 Z2022 71),(R (R Z5692 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z7723 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4462 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4508 u36 36) u100 100) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z5282,Z1006,Z1006⟩,⟨(R u57 Z2086 57),Z5737,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3069 u124 124)⟩,⟨⟨Z291,Z4941,Z291,Z291⟩,⟨Z1322,(R Z5376 u114 114),Z1322,Z1322⟩,⟨Z2325,(R Z5842 u114 114),Z2325,Z2325⟩,Z3596⟩,⟨⟨(R Z514 u12 12),Z5088,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1588,Z5500,Z1588,Z1588⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6350,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3886⟩,⟨⟨Z800,(R Z5192 u124 124),Z800,Z800⟩,⟨(R u117 Z1900 117),Z5627,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2853 117),Z7032,(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z4284⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,Z5313,Z1070,Z1070⟩,⟨Z2145,(R Z5759 u124 124),Z2145,Z2145⟩,Z3326⟩,⟨⟨(R u71 Z332 71),(R (R Z4991 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,Z5400,Z1387,Z1387⟩,⟨(R u126 Z2391 126),(R Z5872 u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3707⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5115 u36 36) u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z5530 u36 36) u100 100) u124 124),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2646,Z6486,Z2646,Z2646⟩,Z4118⟩,⟨⟨(R u65 Z853 65),Z5211,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1952,(R (R Z5654 u36 36) u100 100),Z1952,Z1952⟩,⟨(R u54 Z2879 54),Z7303,(R u54 Z2879 54),(R u54 Z2879 54)⟩,Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4676 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),Z5337,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z5793,Z2212,Z2212⟩,Z3427⟩,⟨⟨(R u71 Z369 71),(R Z5027 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1412 28),(R (R Z5431 u36 36) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2433,Z6042,Z2433,Z2433⟩,Z3759⟩,⟨⟨(R Z651 u79 79),(R (R Z5133 u36 36) u100 100),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1703 65),Z5585,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,Z6626,Z2670,Z2670⟩,Z4172⟩,⟨⟨Z907,Z5237,Z907,Z907⟩,⟨(R u7 Z1993 7),(R (R Z5675 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7457,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4418⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4910,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5355 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z5816 u124 124),Z2245,Z2245⟩,Z3547⟩,⟨⟨(R Z462 u12 12),Z5065,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,(R (R Z5451 u36 36) u100 100),Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z6226,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3854⟩,⟨⟨(R Z699 u94 94),Z5156,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1789 u36 36),Z5607,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6816,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4244⟩,⟨⟨Z964,(R (R Z5257 u36 36) u100 100),Z964,Z964⟩,⟨(R Z2052 u36 36),(R (R (R Z5697 u36 36) u100 100) u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3018,(R Z7730 u88 88),Z3018,Z3018⟩,(R (R Z4470 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4548 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1020 u92 92),Z5289,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2112 121),(R Z5742 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z295,(R Z4950 u124 124),Z295,Z295⟩,⟨(R (R Z1340 u92 92) u94 94),Z5382,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2342 u125 125),(R Z5850 u124 124),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3635⟩,⟨⟨Z535,Z5092,Z535,Z535⟩,⟨Z1597,(R Z5508 u124 124),Z1597,Z1597⟩,⟨(R u54 Z2572 54),Z6378,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z4053⟩,⟨⟨Z804,(R (R Z5196 u36 36) u100 100),Z804,Z804⟩,⟨(R u117 Z1909 117),Z5635,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2857,Z7073,Z2857,Z2857⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4616 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1086 54),Z5317,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5768 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u92 92),(R Z5405 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,Z3715⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5119,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5534,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2657,(R Z6526 u88 88),Z2657,Z2657⟩,Z4132⟩,⟨⟨Z864,Z5215,Z864,Z864⟩,⟨Z1963,(R (R Z5658 u36 36) u100 100),Z1963,Z1963⟩,⟨Z2888,Z7339,Z2888,Z2888⟩,Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4688 u114 114) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),Z5342,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2225,Z5797,Z2225,Z2225⟩,Z3454⟩,⟨⟨(R u1 Z398 1),(R (R Z5045 u114 114) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5435,Z1461,Z1461⟩,⟨Z2441,Z6078,Z2441,Z2441⟩,Z3776⟩,⟨⟨Z657,Z5138,Z657,Z657⟩,⟨Z1729,(R (R Z5590 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2679,Z6666,Z2679,Z2679⟩,Z4196⟩,⟨⟨(R Z915 u114 114),Z5244,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2007 71),(R (R Z5680 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),Z7564,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4430⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4922,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1268 121),(R (R Z5360 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5821 u124 124),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3566⟩,⟨⟨Z472,Z5072,Z472,Z472⟩,⟨Z1557,(R Z5462 u124 124),Z1557,Z1557⟩,⟨Z2495,Z6286,Z2495,Z2495⟩,Z3861⟩,⟨⟨(R Z704 u94 94),Z5160,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1803,(R Z5611 u114 114),Z1803,Z1803⟩,⟨(R (R u117 Z2771 117) u125 125),Z6878,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4253⟩,⟨⟨Z970,(R Z5262 u114 114),Z970,Z970⟩,⟨Z2064,(R (R Z5706 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u57 Z3022 57),Z7792,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4478 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R Z5296 u124 124),Z1051,Z1051⟩,⟨(R u121 Z2121 121),(R Z5750 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4964 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1349 28),(R Z5388 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2347 u125 125),(R (R Z5855 u114 114) u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3649⟩,⟨⟨(R u76 Z576 76),(R Z5096 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1604 u79 79),(R Z5519 u124 124),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2619,(R Z6406 u88 88),Z2619,Z2619⟩,Z4064⟩,⟨⟨(R u1 Z817 1),Z5201,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R Z5640 u114 114),Z1924,Z1924⟩,⟨(R u117 Z2862 117),Z7150,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4644 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5321 u114 114),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2186,(R (R Z5777 u114 114) u124 124),Z2186,Z2186⟩,Z3359⟩,⟨⟨(R u7 Z342 7),(R Z5006 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1396 28),Z5411,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2405,Z5998,Z2405,Z2405⟩,Z3729⟩,⟨⟨Z631,(R Z5125 u124 124),Z631,Z631⟩,⟨(R u1 Z1672 1),(R Z5545 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,Z6578,Z2661,Z2661⟩,Z4146⟩,⟨⟨Z882,Z5221,Z882,Z882⟩,⟨(R Z1974 u118 118),(R (R Z5665 u36 36) u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2910,Z7379,Z2910,Z2910⟩,Z4366⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4722 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5346 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2236,(R Z5804 u114 114),Z2236,Z2236⟩,Z3489⟩,⟨⟨(R u65 Z424 65),(R Z5054 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5440,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2451 u79 79),Z6110,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3823⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5142 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5595 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6761,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,Z4212⟩,⟨⟨Z940,(R (R Z5248 u36 36) u100 100),Z940,Z940⟩,⟨(R u71 Z2016 71),(R (R Z5686 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7628,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4444⟩⟩,⟨⟨⟨Z267,Z4928,Z267,Z267⟩,⟨(R u121 Z1276 121),Z5365,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2281 76),(R Z5830 u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3575⟩,⟨⟨(R u76 Z479 76),Z5077,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1565,Z5478,Z1565,Z1565⟩,⟨(R Z2504 u128 128),Z6302,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R Z5170 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),Z5617,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6923,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4260⟩,⟨⟨(R u28 Z978 28),(R Z5271 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2076,(R Z5715 u124 124),Z2076,Z2076⟩,⟨(R u57 Z3032 57),Z7837,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4486 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23865 ok23865)
