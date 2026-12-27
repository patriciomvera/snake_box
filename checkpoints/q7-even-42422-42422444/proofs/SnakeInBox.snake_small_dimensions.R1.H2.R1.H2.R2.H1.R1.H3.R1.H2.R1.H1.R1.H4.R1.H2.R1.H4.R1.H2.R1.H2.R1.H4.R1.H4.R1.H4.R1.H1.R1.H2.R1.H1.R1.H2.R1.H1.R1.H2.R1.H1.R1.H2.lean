import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s14590 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372063008604333998182) (lf 155653) (lf 155653)) (node (lf 44535120453641) (lf 1071971067906293840) (lf 44535120453641) (lf 44535120453641)) (lf 3227927) (lf 8265096202707324796972)) (node (node (lf 10404369013426501156891) (lf 137999849701414) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 122610110881943) (lf 116558702215196) (lf 1008906378532159542)) (node (node (lf 32438747504683) (lf 972865486348091400) (lf 32438747504683) (lf 32438747504683)) (lf 7181492323) (lf 15033172040) (lf 9371972912422530613306)) (node (node (lf 450613) (lf 7969885233938512265236) (lf 450613) (lf 450613)) (lf 17047617775) (lf 954848888949997596) (lf 125351439925320))) (node (node (node (lf 42333143932933) (lf 138002668584968) (lf 42333143932933) (lf 42333143932933)) (lf 58829979607107) (lf 3359035) (lf 819754095341912116)) (node (node (lf 6375596059) (lf 138003608223786) (lf 6375596059) (lf 6375596059)) (lf 6510288969) (lf 139649252048936) (lf 954863183674900534)) (node (node (lf 15839133869) (lf 6979665928) (lf 15839133869) (lf 15839133869)) (lf 131407143526567) (lf 15301640282) (lf 954868680159297600)) (node (node (lf 34638576050203) (lf 87963749056538) (lf 34638576050203) (lf 34638576050203)) (lf 2056403) (lf 9150395800859894513704) (lf 1117004865827717196))) (node (node (node (lf 3557007381) (lf 1130491477466808342) (lf 3557007381) (lf 3557007381)) (lf 5302214727) (lf 3318163) (lf 9150539922645040398388)) (node (node (lf 99517413531813) (lf 16845176894) (lf 99517413531813) (lf 99517413531813)) (lf 745557) (lf 125356405981236) (lf 9150620988537844842550)) (node (node (lf 91882494649641645491159056) (lf 972891874627551240) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 66527500754985) (lf 9150341751067296202780) (lf 8412724209487914467392)) (node (node (lf 1581232) (lf 96764002959402) (lf 1581232) (lf 1581232)) (lf 2039929) (lf 8265060171711282511912) (lf 1035944469642133588))) (node (node (node (lf 5972959255) (lf 138001997414426) (lf 5972959255) (lf 5972959255)) (lf 16107962577) (lf 3424633) (lf 8855274924974350483510)) (node (node (lf 2751782949) (lf 1130534362850115672) (lf 2751782949) (lf 2751782949)) (lf 15034212566) (lf 12482986042) (lf 102261695512634)) (node (node (lf 1387137825643986964) (lf 6979665932) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16175177933) (lf 819740901202378780) (lf 116554273030216)) (node (node (lf 56630687883331) (lf 130849266532414) (lf 56630687883331) (lf 56630687883331)) (lf 3252619) (lf 7084369473998944649260) (lf 1117019159478976602)))) (node (node (node (node (lf 548883) (lf 9372063014101892137072) (lf 548883) (lf 548883)) (lf 48933703852101) (lf 3277089) (lf 1008900880974168108)) (node (node (lf 18143888236557) (lf 137999849963558) (lf 18143888236557) (lf 18143888236557)) (lf 122609976533143) (lf 126454307012636) (lf 8265060179407863906358)) (node (node (lf 58827831861283) (lf 90162772344840) (lf 58827831861283) (lf 58827831861283)) (lf 1603338648727339076) (lf 16643981384) (lf 1144016568390074426)) (node (node (lf 450601) (lf 7969714098252183502870) (lf 450601) (lf 450601)) (lf 1657386792662138960) (lf 85769021243420) (lf 1080990361923141704))) (node (node (node (lf 9887797121271134814221) (lf 138004682096648) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 5436448843) (lf 3162439) (lf 864790091615698996)) (node (node (lf 87046201075363972919820304) (lf 1130512369932877872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 136903762043093) (lf 11543314476) (lf 9150548930943806783542)) (node (node (lf 3154468903) (lf 108856349278216) (lf 3154468903) (lf 3154468903)) (lf 130857387704486) (lf 16643981402) (lf 954868681233039424)) (node (node (lf 2048187) (lf 130849266188314) (lf 2048187) (lf 2048187)) (lf 1728691) (lf 8264961092519480180776) (lf 963886874530332756))) (node (node (node (lf 12080873621) (lf 137998776123414) (lf 12080873621) (lf 12080873621)) (lf 7449731143) (lf 3539301) (lf 1144013269855060020)) (node (node (lf 125355869667493) (lf 1130522267014070342) (lf 125355869667493) (lf 125355869667493)) (lf 794701) (lf 139650057355316) (lf 1144014369366818870)) (node (node (lf 132504104607913) (lf 122052770775048) (lf 132504104607913) (lf 132504104607913)) (lf 62129454227497) (lf 7084360458003596869660) (lf 8855473088855513284672)) (node (node (lf 1613893) (lf 6979829802) (lf 1613893) (lf 1613893)) (lf 2089211) (lf 8412670153098246389800) (lf 9150666041026793046100))) (node (node (node (lf 270357) (lf 138003608223770) (lf 270357) (lf 270357)) (lf 14430150867) (lf 3219847) (lf 7527136373262611120182)) (node (node (lf 7046766631) (lf 720657306387382280) (lf 7046766631) (lf 7046766631)) (lf 1843297) (lf 136351925076026) (lf 954865381624414266)) (node (node (lf 1098977826827436180) (lf 130849266532364) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15906480301) (lf 837755298638151708) (lf 1117009263874179144)) (node (node (lf 98531217821735768159698950) (lf 7969930296323065118788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3178761) (lf 8855256905078282829868) (lf 139646433312858)))) (node (node (node (node (lf 2483134469) (lf 137999446966280) (lf 2483134469) (lf 2483134469)) (lf 48933166948361) (lf 3309863) (lf 9150611975841031946284)) (node (node (lf 10738704532) (lf 137999850209318) (lf 10738704532) (lf 10738704532)) (lf 6510288983) (lf 139648446742556) (lf 8855355989767643299894)) (node (node (lf 26941055131685) (lf 792724797103849480) (lf 26941055131685) (lf 26941055131685)) (lf 130307497435301) (lf 123158993305676) (lf 105559156654144)) (node (node (lf 8120705077) (lf 792716001950433302) (lf 8120705077) (lf 8120705077)) (lf 132507124990160) (lf 9150593952646429409308) (lf 136347495776328))) (node (node (node (lf 5435957261) (lf 138000520839180) (lf 5435957261) (lf 5435957261)) (lf 130306155323589) (lf 3342667) (lf 98962086887476)) (node (node (lf 15033958561) (lf 1130525564072607792) (lf 15033958561) (lf 15033958561)) (lf 136354006221012) (lf 131952938975276) (lf 100062672404534)) (node (node (lf 7449468967) (lf 936856480001851400) (lf 7449468967) (lf 7449468967)) (lf 62129454243941) (lf 136354743648356) (lf 8486466149786613104704)) (node (node (lf 69823350956087) (lf 792723701350400036) (lf 69823350956087) (lf 69823350956087)) (lf 2007253) (lf 9150449844055423057960) (lf 116555346821204))) (node (node (node (lf 5838921751) (lf 1130522263792844822) (lf 5838921751) (lf 5838921751)) (lf 62127843418185) (lf 3285391) (lf 1144013269855191092)) (node (node (lf 88859811084653856798556166) (lf 138002668585034) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 630813) (lf 116560447045686) (lf 7527136375461634375738)) (node (node (lf 131954281685160) (lf 82470351585292) (lf 131954281685160) (lf 131954281685160)) (lf 66528037642313) (lf 9150395794262824747036) (lf 1144019866924957760)) (node (node (lf 55531042086981) (lf 1071953475719905328) (lf 55531042086981) (lf 55531042086981)) (lf 69826438225983) (lf 9150593959243499175976) (lf 9150666042126304673878))) (node (node (node (lf 5972959241) (lf 137999447048224) (lf 5972959241) (lf 5972959241)) (lf 1098997070630109380) (lf 3408255) (lf 8265006136212335362102)) (node (node (lf 3288670217) (lf 82467533013000) (lf 3288670217) (lf 3288670217)) (lf 123709622460577) (lf 125357211287616) (lf 963872580879171642)) (node (node (lf 3691307031) (lf 675621314945531924) (lf 3691307031) (lf 3691307031)) (lf 69826572574827) (lf 864776896402423836) (lf 123151745499208)) (node (node (lf 15436792007) (lf 7969930297422576746566) (lf 15436792007) (lf 15436792007)) (lf 3244301) (lf 837764095804915756) (lf 9150621013826612281444)))) (node (node (node (node (lf 319495) (lf 16844832776) (lf 319495) (lf 319495)) (lf 57729796874249) (lf 3522861) (lf 7084369478396991160372)) (node (node (lf 2214846491) (lf 138001997414442) (lf 2214846491) (lf 2214846491)) (lf 6510288981) (lf 125355600674856) (lf 954863182601158710)) (node (node (lf 1351106279510458404) (lf 1071947978161569800) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1892455) (lf 125358553464916) (lf 8412634137495366893632)) (node (node (lf 532521) (lf 7969885235038023893014) (lf 532521) (lf 532521)) (lf 811091) (lf 9150666010240467468316) (lf 954875277229064268))) (node (node (node (lf 5436088337) (lf 138003608223756) (lf 5436088337) (lf 5436088337)) (lf 5436465227) (lf 3342673) (lf 8265060178308352278580)) (node (node (lf 1351717) (lf 16844931134) (lf 1351717) (lf 1351717)) (lf 6376087579) (lf 12080185396) (lf 9150593966940080570422)) (node (node (lf 62126769446957) (lf 972886377069330440) (lf 62126769446957) (lf 62126769446957)) (lf 66528037642343) (lf 136355548954736) (lf 1026926274868363328)) (node (node (lf 1581121) (lf 792724800862027814) (lf 1581121) (lf 1581121)) (lf 8121147479) (lf 1026913080728682536) (lf 9150593983432754987092))) (node (node (node (lf 14362787991) (lf 137999849668634) (lf 14362787991) (lf 14362787991)) (lf 132506252353741) (lf 3391859) (lf 7822257256844736544822)) (node (node (lf 12215189671) (lf 138004682096714) (lf 12215189671) (lf 12215189671)) (lf 69825498701911) (lf 139650191573046) (lf 864793390150582330)) (node (node (lf 12282405043) (lf 972865486348091404) (lf 12282405043) (lf 12282405043)) (lf 61030076604459) (lf 7822239228152575868956) (lf 112156226453576)) (node (node (lf 15302492357) (lf 6979928126) (lf 15302492357) (lf 15302492357)) (lf 17114808558) (lf 9150620980841263448104) (lf 1117018059967332442))) (node (node (node (lf 50031738724379) (lf 137999447310368) (lf 50031738724379) (lf 50031738724379)) (lf 1098997070629994644) (lf 100066027552796) (lf 8855301946572114755638)) (node (node (lf 97318121824421) (lf 90162369609736) (lf 97318121824421) (lf 97318121824421)) (lf 123709555343520) (lf 139650862661696) (lf 1080966172667232314)) (node (node (lf 100617260679318) (lf 720657307058569236) (lf 100617260679318) (lf 100617260679318)) (lf 140203907735783) (lf 9150449837458353291292) (lf 136347495645256)) (node (node (lf 57729259987013) (lf 999907975907491910) (lf 57729259987013) (lf 57729259987013)) (lf 3244303) (lf 864785693569187884) (lf 9150666049822886068324))))) (node (node (node (node (node (lf 286725) (lf 1117024657037197418) (lf 286725) (lf 286725)) (node (lf 57730333745223) (lf 1071975465952804952) (lf 57730333745223) (lf 57730333745223)) (lf 3293463) (lf 8412670155297269645356)) (node (node (lf 10404369013426501148690) (lf 1130500274633703462) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 119311441649815) (lf 10469720092) (lf 1116992771199664182)) (node (node (lf 32438613270563) (lf 999887084514967560) (lf 32438613270563) (lf 32438613270563)) (lf 15504023779) (lf 15301640264) (lf 1035930175990972474)) (node (node (lf 8120623157) (lf 891794097059708948) (lf 8120623157) (lf 8120623157)) (lf 17047609574) (lf 8265096193911231774748) (lf 1080989262411497544))) (node (node (node (lf 42334217805837) (lf 138003205521416) (lf 42334217805837) (lf 42334217805837)) (lf 12175256455500821782594) (lf 3391803) (lf 9150404814656219037748)) (node (node (lf 4228112407) (lf 16845176874) (lf 4228112407) (lf 4228112407)) (lf 8120967257) (lf 100067101294636) (lf 8855392018564662329398)) (node (node (lf 15839109284) (lf 130849266024456) (lf 15839109284) (lf 15839109284)) (lf 127008828350631) (lf 15435874394) (lf 8265096213702441074752)) (node (node (lf 1414164371814629418) (lf 972865486348091418) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 2056371) (lf 9371756729744811786280) (lf 9150593979034708475980))) (node (node (node (lf 5704491029) (lf 1130494776001740822) (lf 5704491029) (lf 5704491029)) (lf 6375989323) (lf 3375461) (lf 9150548929844295155764)) (node (node (lf 125905692598437) (lf 138004682096702) (lf 125905692598437) (lf 125905692598437)) (lf 745549) (lf 12080463924) (lf 9371981917422762115126)) (node (node (lf 106114751766697) (lf 999913472794427400) (lf 106114751766697) (lf 106114751766697)) (lf 57731273269289) (lf 6715389547731715719196) (lf 1026926275271098432)) (node (node (lf 1581216) (lf 108856349278250) (lf 1581216) (lf 1581216)) (lf 1693419988264484952) (lf 8412634124301227360296) (lf 9150621005030519259220))) (node (node (node (lf 188425) (lf 16844931098) (lf 188425) (lf 188425)) (lf 5839167571) (lf 3449251) (lf 9150422830154240180278)) (node (node (lf 3288670247) (lf 1130534363252768862) (lf 3288670247) (lf 3288670247)) (lf 139653010940118) (lf 123157785346106) (lf 9150503897146556252218)) (node (node (lf 99517816152213) (lf 96761184387084) (lf 99517816152213) (lf 99517816152213)) (lf 16175177901) (lf 9150404801462079504412) (lf 1008922871206674504)) (node (node (lf 98530627489893313900199942) (lf 7674737355146901635140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3293443) (lf 7822239236948668891180) (lf 1144040757645852762)))) (node (node (node (node (lf 548899) (lf 16844423176) (lf 548899) (lf 548899)) (lf 57729796874309) (lf 3195173) (lf 1026915279752085548)) (node (node (lf 15944730714125) (lf 1130517866820010022) (lf 15944730714125) (lf 15944730714125)) (lf 1777753) (lf 10469851164) (lf 8412634131997808754742)) (node (node (lf 10994520702001000833058) (lf 90164114522120) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1603338648727339044) (lf 17046683720) (lf 9150666026733141884986)) (node (node (lf 991287) (lf 8191075027137100775446) (lf 991287) (lf 991287)) (lf 1657386792662138928) (lf 1116978477548650524) (lf 1117019159478976584))) (node (node (node (lf 9961593105864873607174) (lf 16844537868) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 44535388921869) (lf 3211591) (lf 9150449850652492824628)) (node (node (lf 123708011454621) (lf 138000521052208) (lf 123708011454621) (lf 123708011454621)) (lf 136904298930391) (lf 117659287601196) (lf 9371909859828724056118)) (node (node (lf 4228243499) (lf 4966563848) (lf 4228243499) (lf 4228243499)) (lf 127008761233574) (lf 17046683738) (lf 9150539929242110165056)) (node (node (lf 16778748082) (lf 108858631045146) (lf 16778748082) (lf 16778748082)) (lf 1126034062429536434) (lf 9150404808059149271080) (lf 9150548947436481200212))) (node (node (node (lf 14228357269) (lf 1130512368188047382) (lf 14228357269) (lf 14228357269)) (lf 7449862223) (lf 3359083) (lf 9150593965840568942644)) (node (node (lf 125356406538405) (lf 1130525565549002822) (lf 125356406538405) (lf 125356406538405)) (lf 794653) (lf 102266795671606) (lf 9150666024534118629430)) (node (node (lf 105564995944616) (lf 130849266532360) (lf 105564995944616) (lf 105564995944616)) (lf 66527500738633) (lf 7527082315773431414812) (lf 9150620994035402981440)) (node (node (lf 46734412161093) (lf 972885277557686314) (lf 46734412161093) (lf 46734412161093)) (lf 2056379) (lf 1008898681950912552) (lf 1117010363385856086))) (node (node (node (lf 172041) (lf 16845176858) (lf 172041) (lf 172041)) (lf 12544182333624451366932) (lf 3416479) (lf 7822284278442500816950)) (node (node (lf 57727112241161) (lf 81368021368840) (lf 57727112241161) (lf 57727112241161)) (lf 53332689952801) (lf 139650460008506) (lf 8412670162993851039802)) (node (node (lf 134152566636692) (lf 5903633724897170210836) (lf 134152566636692) (lf 134152566636692)) (lf 1080994217999302828) (lf 8264979100320919928860) (lf 117653784674376)) (node (node (lf 1753287) (lf 936856481612562500) (lf 1753287) (lf 1753287)) (lf 3211529) (lf 9371765739143089799212) (lf 1117024657037197402)))) (node (node (node (node (lf 4630618117) (lf 137999849668616) (lf 4630618117) (lf 4630618117)) (lf 57729259970569) (lf 3195179) (lf 1035922479409578028)) (node (node (lf 1310877) (lf 1130534359494672422) (lf 1310877) (lf 1310877)) (lf 66526426882121) (lf 94569274638376) (lf 9150503894947532996662)) (node (node (lf 26941055131661) (lf 91263626166280) (lf 26941055131661) (lf 26941055131661)) (lf 1099008066820260036) (lf 136353133035596) (lf 105560230395968)) (node (node (lf 434217) (lf 792716004769005590) (lf 434217) (lf 434217)) (lf 132507124990128) (lf 9371954881531346681884) (lf 139646433312840))) (node (node (node (lf 2214731785) (lf 16844832780) (lf 2214731785) (lf 2214731785)) (lf 13960323268) (lf 3178833) (lf 1116991671688036404)) (node (node (lf 123158188531868) (lf 138000521297968) (lf 123158188531868) (lf 123158188531868)) (lf 136354476007638) (lf 136350985551916) (lf 1116992771199811638)) (node (node (lf 7449600047) (lf 972885277557686280) (lf 7449600047) (lf 7449600047)) (lf 66527500755045) (lf 136354877866086) (lf 963875880487796800)) (node (node (lf 69823216705591) (lf 891802890870964260) (lf 69823216705591) (lf 69823216705591)) (lf 2007221) (lf 9371810772940340330536) (lf 1117009263874228308))) (node (node (node (lf 84023517546408279781031942) (lf 1130534358420930582) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62128917192777) (lf 3408241) (lf 9150666023434607001652)) (node (node (lf 88859811120685952419553286) (lf 138003205521482) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1826911) (lf 12214550582) (lf 7822284280641524072506)) (node (node (lf 1466419) (lf 2818785292) (lf 1466419) (lf 1466419)) (lf 66528037642281) (lf 7084369465202851627036) (lf 9372026958916594040896)) (node (node (lf 125908377247941) (lf 972885277557686334) (lf 125908377247941) (lf 125908377247941)) (lf 1720444884563640414) (lf 8486529186987256873000) (lf 123152416637018))) (node (node (node (lf 729121) (lf 1130500274231050272) (lf 729121) (lf 729121)) (lf 1098997070630109332) (lf 16643981319) (lf 8412580088802280210486)) (node (node (lf 7046832169) (lf 972859988789870600) (lf 7046832169) (lf 7046832169)) (lf 123709958062288) (lf 12885770304) (lf 1008908577555562554)) (node (node (lf 34638307581975) (lf 738671705165348884) (lf 34638307581975) (lf 34638307581975)) (lf 69826572574823) (lf 8265006121918684200988) (lf 125351037190216)) (node (node (lf 15436792007) (lf 8191291226307494019142) (lf 15436792007) (lf 15436792007)) (lf 3326221) (lf 9371783753541599313964) (lf 1080989262411546724)))) (node (node (node (node (lf 581639) (lf 138001863180296) (lf 581639) (lf 581639)) (lf 57730333745161) (lf 3178801) (lf 7822239241346715402292)) (node (node (lf 4228128799) (lf 16844931114) (lf 4228128799) (lf 4228128799)) (lf 66526426865737) (lf 11275157544) (lf 8265096208204882935862)) (node (node (lf 130304007577765) (lf 96760244813832) (lf 130304007577765) (lf 130304007577765)) (lf 57731273252903) (lf 131955623329876) (lf 918839884214009920)) (node (node (lf 991297) (lf 891795196571336726) (lf 991297) (lf 991297)) (lf 1666396739890462770) (lf 6715425583125804515368) (lf 8265096220299510841420))) (node (node (node (lf 5436219409) (lf 16845176844) (lf 5436219409) (lf 5436219409)) (lf 5436465223) (lf 3391829) (lf 9150503893848021368884)) (node (node (lf 55528894308389) (lf 138002668585022) (lf 55528894308389) (lf 55528894308389)) (lf 6107521051) (lf 116560312827956) (lf 1026920777712959542)) (node (node (lf 62125695672337) (lf 999907975236206600) (lf 62125695672337) (lf 62125695672337)) (lf 62129454243913) (lf 139654620758136) (lf 105560230543424)) (node (node (lf 4362592305) (lf 91266445033510) (lf 4362592305) (lf 4362592305)) (lf 8121147447) (lf 1035920280117641256) (lf 1026937270387376212))) (node (node (node (lf 188437) (lf 16844668954) (lf 188437) (lf 188437)) (lf 131956429430988) (lf 3252619) (lf 837769592289312822)) (node (node (lf 15436415143) (lf 1130525566220091472) (lf 15436415143) (lf 15436415143)) (lf 105785658228184424664121374) (lf 105565599039546) (lf 9150449853951027707962)) (node (node (lf 12550840499) (lf 90166933094412) (lf 12550840499) (lf 12550840499)) (lf 1630363545429098538) (lf 7896026204447548293148) (lf 1008918473160097864)) (node (node (lf 15302557893) (lf 130849266286654) (lf 15302557893) (lf 15302557893)) (lf 17114808542) (lf 9150666016837537234984) (lf 1144039658134208602))) (node (node (node (lf 50031738740763) (lf 1130522264463933472) (lf 50031738740763) (lf 50031738740763)) (lf 1761367) (lf 105563585773596) (lf 9150449851752004452406)) (node (node (lf 11342758052) (lf 4160962568) (lf 11342758052) (lf 11342758052)) (lf 1859683) (lf 13690830920) (lf 1116994970223067194)) (node (node (lf 12282282134) (lf 7969714097152671875092) (lf 12282282134) (lf 12282282134)) (lf 139654084813030) (lf 9371810766343270563868) (lf 139646433181768)) (node (node (lf 40136939708425) (lf 1071965570348154950) (lf 40136939708425) (lf 40136939708425)) (lf 3260687) (lf 9371810775139363586092) (lf 1117019159479009382))))) (node (node (node (node (node (lf 548869) (lf 1144046255204073578) (lf 548869) (lf 548869)) (lf 48933166964745) (lf 3195163) (lf 9150539918246993887276)) (node (node (lf 1286173) (lf 137999849865254) (lf 1286173) (lf 1286173)) (lf 122609976631447) (lf 123155772080156) (lf 7822338321638029361206)) (node (node (lf 58827831877675) (lf 87967909806088) (lf 58827831877675) (lf 58827831877675)) (lf 15436906723) (lf 868424) (lf 1080966172667363386)) (node (node (lf 532535) (lf 8781623037976501747732) (lf 532535) (lf 532535)) (lf 1974385) (lf 9150539909450900865052) (lf 1117018059967332424))) (node (node (node (lf 9887797112474236461060) (lf 138003608223752) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12175328519692063703115) (lf 3350935) (lf 837768493851426868)) (node (node (lf 6375858207) (lf 138004682096682) (lf 6375858207) (lf 6375858207)) (lf 8120901705) (lf 837764092583575559) (lf 9150539923744552026166)) (node (node (lf 3288719403) (lf 96761184387080) (lf 3288719403) (lf 3288719403)) (lf 131407143297191) (lf 868442) (lf 8412670166292385923136)) (node (node (lf 1414164371814629402) (lf 130849266024474) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1859795) (lf 7084369471799921393704) (lf 9150611993433217990732))) (node (node (node (lf 5704687637) (lf 137998775959574) (lf 5704687637) (lf 5704687637)) (lf 7449731147) (lf 3391845) (lf 1008905279020679220)) (node (node (lf 125906229469349) (lf 138001997447238) (lf 125906229469349) (lf 125906229469349)) (lf 745501) (lf 131953475846196) (lf 1080963973644107830)) (node (node (lf 132503030833321) (lf 114356189265928) (lf 132503030833321) (lf 132503030833321)) (lf 66528037642341) (lf 9150359765465805717532) (lf 9371972915721065496640)) (node (node (lf 12953452704) (lf 4966563882) (lf 12953452704) (lf 12953452704)) (lf 2040052) (lf 954855486019764264) (lf 1117009263874359380))) (node (node (node (lf 5972877321) (lf 138002668584986) (lf 5972877321) (lf 5972877321)) (lf 6107603027) (lf 3473785) (lf 9371783759039157452854)) (node (node (lf 26940786663433) (lf 4160847880) (lf 26940786663433) (lf 26940786663433)) (lf 17047486687) (lf 12483117114) (lf 9371864826031473524794)) (node (node (lf 134152566751396) (lf 96764002959372) (lf 134152566751396) (lf 134152566751396)) (lf 15906676941) (lf 9371765730346996776988) (lf 116555346772040)) (node (node (lf 98531217785703672605851654) (lf 7969885260326791331908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3318163) (lf 8264961094718503436332) (lf 131948912394330)))) (node (node (node (node (lf 9518817198302440767492) (lf 137998775795720) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 44535120437257) (lf 3309861) (lf 1116987273641672748)) (node (node (lf 1946378253) (lf 1130522264866586662) (lf 1946378253) (lf 1946378253)) (lf 66526426882133) (lf 131951865233436) (lf 8486421108292781178934)) (node (node (lf 10994736881380318601250) (lf 90166933094408) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1603336999258325028) (lf 116561923440716) (lf 9372062984415078187066)) (node (node (lf 4362510377) (lf 720658410730946582) (lf 4362510377) (lf 4362510377)) (lf 1657386792259289136) (lf 1144000075715526684) (lf 1144040757645852744))) (node (node (node (lf 1140957193) (lf 137999446966284) (lf 1140957193) (lf 1140957193)) (lf 5167996941) (lf 3227975) (lf 954862082686779444)) (node (node (lf 12886220956) (lf 1130517867491098672) (lf 12886220956) (lf 12886220956)) (lf 136904298930389) (lf 126455380754476) (lf 1008906378532306998)) (node (node (lf 7449468971) (lf 6979829768) (lf 7449468971) (lf 7449468971)) (lf 130857387475110) (lf 136354475212896) (lf 9371900858127027437632)) (node (node (lf 35738356244535) (lf 747687705076613156) (lf 35738356244535) (lf 35738356244535)) (lf 2040053) (lf 7527136365566029725736) (lf 1008922871206723668))) (node (node (node (lf 14228553877) (lf 137998776221718) (lf 14228553877) (lf 14228553877)) (lf 1712209) (lf 3391851) (lf 9150611980239078457396)) (node (node (lf 125356406571173) (lf 138001997692998) (lf 125356406571173) (lf 125356406571173)) (lf 696397) (lf 864791188308672519) (lf 9372026953419035902006)) (node (node (lf 131953275011240) (lf 81366679191564) (lf 131953275011240) (lf 131953275011240)) (lf 66527500738601) (lf 7822230220953321111580) (lf 1080969471202246720)) (node (node (lf 55530505183301) (lf 891809487940730928) (lf 55530505183301) (lf 55530505183301)) (lf 2056429) (lf 1116985074618417192) (lf 9150593984532266614870))) (node (node (node (lf 729109) (lf 138004682096666) (lf 729109) (lf 729109)) (lf 119311307530389) (lf 3359103) (lf 7896071254737473241142)) (node (node (lf 2751766537) (lf 972858889278226440) (lf 2751766537) (lf 2751766537)) (lf 123710025179345) (lf 112163071557696) (lf 9150539925943575281722)) (node (node (lf 1499191) (lf 675621312126959636) (lf 1499191) (lf 1499191)) (lf 1957999) (lf 7527136358968959959068) (lf 1008923970718318664)) (node (node (lf 1884359) (lf 972885278631592004) (lf 1884359) (lf 1884359)) (lf 3227913) (lf 7084387488397454164012) (lf 1144046255204073562)))) (node (node (node (node (lf 73735) (lf 16844668936) (lf 73735) (lf 73735)) (lf 57730333810761) (lf 3309867) (lf 1080958476085968940)) (node (node (lf 1286292) (lf 138000520839210) (lf 1286292) (lf 1286292)) (lf 5973401673) (lf 98967321215016) (lf 9371864823832450269238)) (node (node (lf 24741897609229) (lf 91264431472648) (lf 24741897609229) (lf 24741897609229)) (lf 1099008066820260004) (lf 139651667968076) (lf 1116998268757803072)) (node (node (lf 8120606761) (lf 82470351912982) (lf 8120606761) (lf 8120606761)) (lf 1085498367919390896) (lf 9150611967044938924060) (lf 1117024657037197384))) (node (node (node (lf 3288473609) (lf 138001997414412) (lf 3288473609) (lf 3288473609)) (lf 15839396045) (lf 3211601) (lf 7822338320538517733428)) (node (node (lf 2885984291) (lf 1130534360165761072) (lf 2885984291) (lf 2885984291)) (lf 136354476007636) (lf 100067638165556) (lf 1144014369366687798)) (node (node (lf 1450033) (lf 107759119400968) (lf 1450033) (lf 1450033)) (lf 57731273498697) (lf 16107044970) (lf 9150548936441364922432)) (node (node (lf 69823216705583) (lf 90164920041508) (lf 69823216705583) (lf 69823216705583)) (lf 8523817079) (lf 918826688061177896) (lf 1144030862041104468))) (node (node (node (lf 1491095) (lf 137999446966298) (lf 1491095) (lf 1491095)) (lf 101553310987325458780586000) (lf 3457393) (lf 7084387493895012302902)) (node (node (lf 88859811120685952352403462) (lf 138003608223818) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 53332690034775) (lf 123157516910646) (lf 864793389076840506)) (node (node (lf 3959857203) (lf 118753161592844) (lf 3959857203) (lf 3959857203)) (lf 62129453998121) (lf 819740898920677404) (lf 9372062987713613070400)) (node (node (lf 125358554316997) (lf 107759119401022) (lf 125358554316997) (lf 125358554316997)) (lf 1720444884563640382) (lf 8855464068462118993960) (lf 1117015860944044122))) (node (node (node (lf 729097) (lf 137999447212064) (lf 729097) (lf 729097)) (lf 9002984002601856041108) (lf 92369446043676) (lf 8486367065097252634678)) (node (node (lf 57727649128457) (lf 999881586956746760) (lf 57727649128457) (lf 57727649128457)) (lf 123709958062240) (lf 131954281152576) (lf 1035930175722438714)) (node (node (lf 12282380454) (lf 81366679240724) (lf 12282380454) (lf 12282380454)) (lf 69826438324327) (lf 8412580074508629049372) (lf 7114276936)) (node (node (lf 44535120453701) (lf 936857581124190278) (lf 44535120453701) (lf 44535120453701)) (lf 3162383) (lf 7527136367765052981292) (lf 1117018059967381604)))) (node (node (node (node (lf 4899282953) (lf 138001997414408) (lf 4899282953) (lf 4899282953)) (lf 58829979623499) (lf 3211569) (lf 819754094268170292)) (node (node (lf 2080595991) (lf 138002668585002) (lf 2080595991) (lf 2080595991)) (lf 5973385289) (lf 131952670539816) (lf 8412670160794827784246)) (node (node (lf 11812577444) (lf 4161093640) (lf 11812577444) (lf 11812577444)) (lf 61029808136231) (lf 14362034262) (lf 9150503900445091135552)) (node (node (lf 991273) (lf 936831192845123606) (lf 991273) (lf 991273)) (lf 2056437) (lf 7084360464600666636328) (lf 9150539935839179931724))) (node (node (node (lf 1812127763) (lf 138004682096652) (lf 1812127763) (lf 1812127763)) (lf 6376005711) (lf 3359063) (lf 954862083089530932)) (node (node (lf 55528894341157) (lf 138003205521470) (lf 55528894341157) (lf 55528894341157)) (lf 52232909840411) (lf 12080332852) (lf 9371972910223507357750)) (node (node (lf 91880723694654925561987088) (lf 108858631045128) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 62129454243881) (lf 6715371533333206204444) (lf 1116998268757950528)) (node (node (lf 4362592289) (lf 1071947978162110502) (lf 4362592289) (lf 4362592289)) (lf 8523800679) (lf 1116985074618269736) (lf 9150611997831264501844))) (node (node (node (lf 2214780937) (lf 138000520839194) (lf 2214780937) (lf 2214780937)) (lf 15034097868) (lf 3375481) (lf 8412553067204515938358)) (node (node (lf 15436529831) (lf 138002668781648) (lf 15436529831) (lf 15436529831)) (lf 105785658223678075989245982) (lf 12482838586) (lf 918836583665827898)) (node (node (lf 12550856883) (lf 4161093644) (lf 12550856883) (lf 12550856883)) (lf 1630361895557480490) (lf 8264961085922410414108) (lf 1117004865827602504)) (node (node (lf 1630279) (lf 114356189265982) (lf 1630279) (lf 1630279)) (lf 3187075) (lf 9150395803058917769260) (lf 126450951569498))) (node (node (node (lf 10404224882845128286226) (lf 1130525562998865952) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103367511432038939215151126) (lf 10469572636) (lf 9371810780636921724982)) (node (node (lf 11812544678) (lf 108856348983304) (lf 11812544678) (lf 11812544678)) (lf 6913040483) (lf 14362001480) (lf 1144016568389943354)) (node (node (lf 100617260679318) (lf 738671705568083988) (lf 100617260679318) (lf 100617260679318)) (lf 139654084813030) (lf 954848888547246108) (lf 1117015860944044104)) (node (node (lf 48933703852103) (lf 972891875701358672) (lf 48933703852103) (lf 48933703852103)) (lf 3293455) (lf 9150503889449974857772) (lf 1144040757645885542))))) (node (node (node (node (node (lf 286739) (lf 1144050653250650218) (lf 286739) (lf 286739)) (lf 57729259986953) (lf 3277083) (lf 9371900847131911159852)) (node (node (lf 18143888236565) (lf 1130512369261789222) (lf 18143888236565) (lf 18143888236565)) (lf 118211661586583) (lf 125354795368476) (lf 918834385582129206)) (node (node (lf 58827831894059) (lf 747687700647411720) (lf 58827831894059) (lf 58827831894059)) (lf 1876069) (lf 16107044936) (lf 1116994970223198266)) (node (node (lf 8120705079) (lf 720658407912374294) (lf 8120705079) (lf 8120705079)) (lf 62129856716849) (lf 1008892084881145884) (lf 126450951569480))) (node (node (node (lf 9887797121270329483268) (lf 16845176840) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12175328519692063694914) (lf 3547567) (lf 7822284277342989189172)) (node (node (lf 1318945) (lf 138000520953904) (lf 1318945) (lf 1318945)) (lf 123709622509781) (lf 105564659515436) (lf 9371900852629469298742)) (node (node (lf 4228259887) (lf 96764002959368) (lf 4228259887) (lf 4228259887)) (lf 130857387704518) (lf 16107044954) (lf 8486457142587358347328)) (node (node (lf 1414162721943142426) (lf 96761184387098) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1859763) (lf 7822239234749645635624) (lf 1117004865827848268))) (node (node (node (lf 117110136348821) (lf 1130500273559961622) (lf 117110136348821) (lf 117110136348821)) (lf 6375989319) (lf 3457381) (lf 1116991671688183860)) (node (node (lf 125906229502117) (lf 1130517868967493702) (lf 125906229502117) (lf 125906229502117)) (lf 794709) (lf 136351522422836) (lf 1116992771199942710)) (node (node (lf 132504104607917) (lf 118754235842568) (lf 132504104607917) (lf 132504104607917)) (lf 62129454227529) (lf 6715425576528734748700) (lf 1035933474525855808)) (node (node (lf 5033746499) (lf 118753161887786) (lf 5033746499) (lf 5033746499)) (lf 16712106200) (lf 8265096200508301541416) (lf 1144030862041235540))) (node (node (node (lf 729111) (lf 138003205521434) (lf 729111) (lf 729111)) (lf 6107619411) (lf 3187075) (lf 864791188845625398)) (node (node (lf 2751782921) (lf 675621309442588680) (lf 2751782921) (lf 2751782921)) (lf 17047478486) (lf 131953878499386) (lf 7896161328929044070458)) (node (node (lf 134152566751380) (lf 4966563852) (lf 134152566751380) (lf 134152566751380)) (lf 15906676909) (lf 7084387479601361141788) (lf 1080980466318344264)) (node (node (lf 98531217821735768226848774) (lf 891820485338775620) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3482023) (lf 819749697295401004) (lf 136347495776346)))) (node (node (node (node (lf 872488965) (lf 16844537864) (lf 872488965) (lf 872488965)) (lf 57730333745221) (lf 3227943) (lf 1026915280154820652)) (node (node (lf 18143888187405) (lf 1130525563401519142) (lf 18143888187405) (lf 18143888187405)) (lf 5973401685) (lf 136349911810076) (lf 918834386655871030)) (node (node (lf 1417261) (lf 91262283989000) (lf 1417261) (lf 1417261)) (lf 1603338648727093284) (lf 13690945612) (lf 954868679756546112)) (node (node (lf 532533) (lf 82470351749142) (lf 532533) (lf 532533)) (lf 132507191877809) (lf 1008892085552283676) (lf 131948912394312))) (node (node (node (lf 3288473613) (lf 16844668940) (lf 3288473613) (lf 3288473613)) (lf 44535388872717) (lf 3195211) (lf 963869282075738164)) (node (node (lf 15033704604) (lf 1130522265537675312) (lf 15033704604) (lf 15033704604)) (lf 123159866687700) (lf 11543593004) (lf 1026920777310224438)) (node (node (lf 4228243495) (lf 891820483057057800) (lf 4228243495) (lf 4228243495)) (lf 1071983720075411622) (lf 131956697071716) (lf 963875879414054976)) (node (node (lf 69823350956091) (lf 90166933143588) (lf 69823350956091) (lf 69823350956091)) (lf 2007269) (lf 7822284270745919422504) (lf 1035944469373599828))) (node (node (node (lf 116560313417877) (lf 1130517865746268182) (lf 116560313417877) (lf 116560313417877)) (lf 53331750395977) (lf 3441003) (lf 9150620987438333214772)) (node (node (lf 88858040197222780681601030) (lf 1130534361642156102) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 696349) (lf 105565330604086) (lf 9372062982216054931510)) (node (node (lf 131954281685164) (lf 972858889278226444) (lf 131954281685164) (lf 131954281685164)) (lf 57731139051561) (lf 810733700873879580) (lf 1116998268758081600)) (node (node (lf 55531042054213) (lf 96761989808176) (lf 55531042054213) (lf 55531042054213)) (lf 16779215084) (lf 1144006672785293352) (lf 9150611998930776129622))) (node (node (node (lf 270345) (lf 1130494776672829472) (lf 270345) (lf 270345)) (lf 119311307415701) (lf 3383707) (lf 864791190053584950)) (node (node (lf 7046766629) (lf 720658405899026440) (lf 7046766629) (lf 7046766629)) (lf 123710025113761) (lf 12885639232) (lf 9371900854828492554298)) (node (node (lf 4228309031) (lf 7969669061156398088212) (lf 4228309031) (lf 4228309031)) (lf 62129856929895) (lf 7822284264148849655836) (lf 1117010363385823304)) (node (node (lf 15436792007) (lf 1071964470836527172) (lf 15436792007) (lf 15436792007)) (lf 3195149) (lf 837764094731173932) (lf 8855473108646722584676)))) (node (node (node (node (lf 188423) (lf 138000520839176) (lf 188423) (lf 188423)) (lf 48933703852041) (lf 3375405) (lf 1144008871808679980)) (node (node (lf 10738704532) (lf 16844832810) (lf 10738704532) (lf 10738704532)) (lf 8120901719) (lf 11274879016) (lf 7896161326730020814902)) (node (node (lf 26941055082509) (lf 91266444738568) (lf 26941055082509) (lf 26941055082509)) (lf 1099004218327990436) (lf 14227816532) (lf 8265060184905422045248)) (node (node (lf 991285) (lf 882787997316579350) (lf 991285) (lf 991285)) (lf 132506990543024) (lf 1144000075715657756) (lf 1144046255204073544))) (node (node (node (lf 5435957257) (lf 138002668584972) (lf 5435957257) (lf 5435957257)) (lf 15839371460) (lf 3244369) (lf 918833286070501428)) (node (node (lf 2886000675) (lf 138001997414462) (lf 2886000675) (lf 2886000675)) (lf 6376087627) (lf 105565196386356) (lf 8412724203990356328502)) (node (node (lf 62125695672361) (lf 936857579513495560) (lf 62125695672361) (lf 62125695672361)) (lf 57731273498665) (lf 16643981418) (lf 1008911876090445888)) (node (node (lf 69823216705567) (lf 91266444771366) (lf 69823216705567) (lf 69823216705567)) (lf 8121147495) (lf 954855485617012776) (lf 1008922871877861460))) (node (node (node (lf 1753239) (lf 137999715434522) (lf 1753239) (lf 1753239)) (lf 101553901350691461298454544) (lf 3482023) (lf 7527109351664846848054)) (node (node (lf 127005875314855) (lf 16845176906) (lf 127005875314855) (lf 127005875314855)) (lf 69825498701915) (lf 136351656640566) (lf 8412580091001303466042)) (node (node (lf 3959873587) (lf 87963749056524) (lf 3959873587) (lf 3959873587)) (lf 66527500509225) (lf 7527091322972686172188) (lf 954875276826345544)) (node (node (lf 14228750533) (lf 108858631045182) (lf 14228750533) (lf 14228750533)) (lf 140204511707358) (lf 9150611973642008690728) (lf 1144037459110920282))) (node (node (node (lf 32437673631771) (lf 1130512368859136032) (lf 32437673631771) (lf 32437673631771)) (lf 1098995421161226388) (lf 98966515908636) (lf 864791191127326774)) (node (node (lf 7046766601) (lf 82470351585288) (lf 7046766601) (lf 7046766601)) (lf 123709957996704) (lf 136352327729216) (lf 102261695660090)) (node (node (lf 12282380438) (lf 972858889278275604) (lf 12282380438) (lf 12282380438)) (lf 69826438324303) (lf 864776897476165660) (lf 131948912263240)) (node (node (lf 48933166964805) (lf 972886378143219782) (lf 48933166964805) (lf 48933166964805)) (lf 3211535) (lf 7822284272944942678060) (lf 1144039658134257764)))) (node (node (node (node (lf 79791760605864921497911300) (lf 16844931080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58829979639883) (lf 3473717) (lf 8264961099116549947444)) (node (node (lf 4228112411) (lf 138003205521450) (lf 4228112411) (lf 4228112411)) (lf 8120901717) (lf 136350717116456) (lf 8486457137089800208438)) (node (node (lf 129754184655012) (lf 108856349114376) (lf 129754184655012) (lf 129754184655012)) (lf 131407143526599) (lf 15033172058) (lf 9371864829330008408128)) (node (node (lf 1531963) (lf 972859989864153110) (lf 1531963) (lf 1531963)) (lf 2056419) (lf 8855247895680004816936) (lf 1008918473160212556))) (node (node (node (lf 1220629) (lf 137998775828502) (lf 1220629) (lf 1220629)) (lf 7449747535) (lf 3277151) (lf 8265096207105371308084)) (node (node (lf 88253503491431971867082756) (lf 138003608223806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 794715) (lf 123157382692916) (lf 8855473083357955145782)) (node (node (lf 91882494582086001678942224) (lf 6979928072) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 66527500755017) (lf 7084306414808068325404) (lf 1144019866924826688)) (node (node (lf 35738356162593) (lf 96761184387114) (lf 35738356162593) (lf 35738356162593)) (lf 8523800631) (lf 7822338313941447966760) (lf 9371972926716181774420))) (node (node (node (lf 270359) (lf 16844832794) (lf 270359) (lf 270359)) (lf 16107839692) (lf 3408249) (lf 837769593363054646)) (node (node (lf 1384489) (lf 1130534362313244752) (lf 1384489) (lf 1384489)) (lf 140202833862871) (lf 112162668904506) (lf 102260621770810)) (node (node (lf 1482805) (lf 4966400012) (lf 1482805) (lf 1482805)) (lf 16175177957) (lf 8412535038512355262492) (lf 963886874261880904)) (node (node (lf 56630687899719) (lf 118754235842622) (lf 56630687899719) (lf 56630687899719)) (lf 3195139) (lf 6863008545114027376684) (lf 1080990361923141722))) (node (node (node (lf 10404368998033204142098) (lf 1130534359092019232) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 122610110881991) (lf 112160655638556) (lf 100061598515254)) (node (node (lf 11812544676) (lf 87965091233800) (lf 11812544676) (lf 11812544676)) (lf 7181475939) (lf 737352) (lf 9150611983537613340730)) (node (node (lf 4362526773) (lf 738671706910261268) (lf 4362526773) (lf 4362526773)) (lf 16108085478) (lf 85767947354140) (lf 1035953265466703944)) (node (node (lf 57729796874311) (lf 999913473465630800) (lf 57729796874311) (lf 57729796874311)) (lf 3326223) (lf 954857685043019820) (lf 9150666050922397696102))))))
set_option maxRecDepth 524288 in
private def p14590 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f252fc20511c1296600a83c905ce0b9413d81e303d2081418c838311be0bb4470489f802a0f2410081e305c6095202eca4b0792296c52f889f07c208fc122874d11a22104177805d10f1227e52f8133013e292c00a83c900560fe422d842d11362234422c8990e9a2114173827f00ca227a446c1c7002a0f2417382e504f6078c102820114b1210e1e488870e9a210c173827f00ca2232532c8af00ca211a531c88d05da222a00bc133013e005401583f908b610b41e4889b1102298c44c874d002e2112531c0150792071c18e81e904f60b9a52fca4b14b6229200bc2e7007a05cc13d801694bb0bb41724a5b813e00541e482e505d2297411083811132297c1c28a5b114610a4216820708ce116c21983f904ae00ac093887a94bb0f241738a571106297452f8a618e9a09fc44f80651089297e44c82411135220e093812f1105297604f801500560fe422d842d14b622641e482e704f6027c3a6888114aa211252dc3c905ce09ec00a889b038e07a418c838294b32274176889e94af0f24173827b013e0e7c09a838107060cac3a6889b110221ec422812f0472295601e8173002d294e18e870294a30dbc3c94a4f82de2222526c03504820f72525c2b905762352524c0eb01a1291611c8015038e2912523c015148b08040f24a43806a00b4418474982261d2216ac23d006e0054100825705aa079a516c27b00ad231e1e48381044222a41c788c690f722541c7889c90db214c461803d10af068404148519092213408682268c4b0f4431243ff87fe00aa420c853048a2132402c89904421ff230bc617025604b445b82211185185e44b88990442185a3fec89b048a22923fbc617112e04b4461474f82ca290c436422786b2089a30bc12b0c2d0c961ac82bb0ded08861e48324821b04ac0d080090016020c110810c87bb03d4103801507b90f861f088cf048223623a4c1bf034217b2389c651024e225a384c85b016e0342383c24310c51c1607588c08d8f090c45c41318d8e04c409988848d8f224c09788c288d70ca40f843e586b21bda068c3e501a111661ac8896873711ac22c839a8c270f241e58613035a06c437e46bb87920f2c337873f03661b52171c27b05d20b8a328c12b024a229a192c325070518961ac88d48c2f04cc4524615879a0e141c98325113222a443b88b7025600d40df814088ab0bac12b424b84961152309c3c907961ad40d7865a882b00340158a2d07bd0ff61fe810b08821052307c86d034222922f4c3f70055118e44a81a1114d018603084628bcf179c015447188e2108e235842282cb203c0b280f710d510e61d1817487e710e421283f28bcf11441fd406180c22104038880c80c30194030881088c7214443d805d104511861c7838082cb059424d443b88c611821bec46b087505962f4816506f90e761c3870486fb0f3409084ae82cb17a40b2839d07460e7c1e483cd10be179c0a281430c4a0df40d7880502ea03e406b886b062a1ff419887f686fb059442f85e7028618940a283a306fa17e606b817486fb0f241be874910d9179e42f8165073a0e8c1cf83c9079a185c0d781b30bf2179c0a4861502ea03e406b886b062a184c198860e8c4b0f2431281ad03661d42312c3c90d9206bc33b4165879617c40a186d902ca217a2f4c5e9078b0f2c27241658e120e741d183cb0362197c0ba80f902ca0f1431281910e0d18a60a0838506f517a62f4885e8c4322e412288c28bd3216c5228651035e215c087839d074617a431080f902ea0f140cb86c68c430e741d181c10cee05d406b8747078a21ac3a7833f0e2517a61ce83a30bd207043148677018a05d43a180d70e8e0f1443583330e9d17a61ce83a301f205d41e2886b0cee18843638149018a17a41a286ba90af215c08a882a8ca30f24364865107460f240ba80f910ba07040dd8750948b0f240d981ad0ea219440e080f902de2162328c39d07460e7c1e483cd10ae287432880bd062a1fda0d2c15703660692521c85b06b2218a506ca0d101d29061e483cd05de28fe1cb8380947b0e7c1e4832b0705034e00c80cf01a60c7444c43ed88b60fb251dc359111110061228888802f005c015840100a5108623784208e930f243a3874906e61d4251cc889063a2312514c46907dd04fe514813e946f11b42214a35918e1d3446d4a3188d2104a1f0c245049223121eec02b07ea0fe41ee83e107d210b4518801e946700ac0f283f908b610b23a9c0b701a11d361e4828905cd1b1612288aa883b11a420e45e9879619842f481050d891d261e487530e9a0dd43a444018802116c1fc4a31800a0792203c451080d28be2338428945b11a41fb444d88d611321f2c41100560f941fe40cf816e033a515c13d145300ac20d846707e9115612188d887cf0f9c22a4a07876a0f5450383c2944f031450e43d986f20f621e3c3b105520f1a512c3b302b2059a511c3c907b128861d683c4943f02ac17c443d88de10f250ec3b302c9286e50d894103fe24e250dc1fd128a080c49b41ab879606aa50cc28905c1285e1e483ce83fb08540fe893c942b056c0b24a1387920bbc5064a11875a0f1a384c3c907961c22507c42908ce10ca506c81f057a2092177c2ef05c9282e22f844588d61112504c369079d281e22e846d88de11b21c6c139071928160ab81ad0345094e12882530f45) (q (ReplayFast.packedGroup 6 0x22dc00288988017017400a8201001607843fb802b07ee11a421781b5044f0fe422d842d07ee11a4217840500ba00541e4822505ce09ec0f1808d0012215a112c05d11c6228406888d483c308040f481e1117d07a6100801507920b9c172827b05d210d20f0c05d079621d4450400b80ba005400587f700560fdc234842f02de06d644b88c301a222e20b7c05d07920f2c270852b07a2183a005c24d00ba0f340058833046a22e4096c22b0a1d002e1e483830632017400a83cb09c214ac00581b5005503460e382268143225c4618225117102361fc845b085a223444d4085813e028445f400b87f2116c21683f708d210145228a47025a22e2001c003001622ec02e80710103230c45c84590a4901c61e484608017000c02e83a3079201c4040800b010a0f843a6817d1082214c20081730d6a0ddc358408583ba0f82040c0810496238c12288d481030f241c0838f11b6090c4684071813e000c02e80150102002c098802b07f2116c216808503d2210c0408003013e005402e800b026200ac1fc845b085a02140f483c905ca0b9c13d82d314aa213c17782ed00e21d34030407190ee01c4464408587920b9c13d82e5002a237c42982ed14be1b82040c09f000601741e4808505b2027c00a8003010a04c401583fb08a210fc02e83c90796020404680d103421bdc31286fc81a3228404f808500ba0e7c16e827b08d5023602e83cb000a2292040c05d073e0f241e5832f0452020418e86f50fc606841e888a081030fdc2348405013e017445281a10102023441e408587920e041c7888b113a04bc05b8a48803b043404082d10445000e214800300ba007411f82390016236200ec09f0006017400a83c905ce09ec005813100560fdc1fc846908b61014209842f085a0074042885310861d3452a8851002d02161e482e704f60174005809f002a00ac1fc845b085a00741fa846708660b94174888714aa212c14088c9042e0954462822b1069007600a82010dc1002e1e58a57000b0684270400380ba00540f0816f010a22fc44288b7014222e40018131118600ac1fa83f708ce11a41f4842f0e0a002c00281ed06320074068400387920e0c18c88c1112e0864094800282df08f411c88d4810b078402e83c9010a04c4114816f05b3223c449824f87a214aa0b7c09f002a00ac1fb8469085e01741e483cb05b2085c0b7824f03421bf43bd809f00ba0fdc234840510da23841418056849f0fec228843f07ee11a4217809f00ba093c452416f813e005401583f908b6103c00581ed063205bc06a42d987ee11a420283f508ce0fa404f805d002a11540d0808300020b623bdc227113d115602e83c9114a1dec450422987920f2c46588cf07a21bf40d08898810b01741e483cb07020e0c1c28319010a08a44488881043221d2114c09f00ba0054097802b07ee11a421780030432235c111822b1075000e073801500560fd423383e9003e000c0684085813e00540048229111e224410c8881010a04ac015408580ba0fd41fb846708d210cc202825708aa01fc174886f010a02ba114c00b013e0054097802b01a20fdc075846911ae1014209810d114508961ac822904491c161138896800b00540028705003d227e1e888d4849f22841e882db049e088c44d477b87a21dea16ec3d105b90b66073801e83c3017400a839f0792077411d8201147a04c419781e1117e221446180a1063a00ac3f187dd07ea0fe41b8846708b610cc216825705b21b820f0c1dd147a04c4100823b002a027c01583f908b610b437083f908b610b41fb8469085e07741cf832f047601740f08a47113e28e418e82271101227e02e82010796229443ac1a10dbd07861e481c703c2235446c83d10fc51b860ee81e303ce071c51c88d8825b027c02e8009038e020c0d0889a80bb292c02e812d006600dc1f8412d825a292c1e488cc885309341e68833046a230445c822b043213ea096ca4b07920b9402e812d085201c41f84615838e2342214c8bb05da22f204cc09910e904b602e88b900ba005452583c905ce09ec17282e9040210d4461823b0796071c0f18429085a119c22d843307f20954115821d025a00ac03d86e0825b04b4417443584760f241c08383070a0fbe18c83ee87e321d4124c3c905de22ea0f4c24903ba0f24173827b05ca00540f481c71472299c0f341e984920f24173827b05ca00540f181e9040a0c7453143ef83ce283c12b4025801e071c115802507e20fbc22d8469085a10d444f405d94960174019802d006e185251ac17306b2197a30ac3c9106e0bbc41643c5879220dc177887080fb0f241e6824d047e28fc46c405d94960f2403e82e711a60174462874d04fe1854426405d80ba01f40d0821f07890e5e12c839691a70f2417282410476234417782ed10f201c4469407d94960f2403e88cd857623143a6884d05ce09fc30ac06511a503d61e482e505d208841c08383146a22a452088cd01ea1852429c3c905ce233c429827f00ca238251ac1350792231c1108381070a095c10c88cc909f28d44274a69802a0c6406880e501d622ca429c8cf0e9a214a52ac09f14a9292600a83c907020e0c1c783191492237203ec05d0256027c00a802b07f2116c21683f708d2068452583c905760b9c172827b14ce01f40f14a67840a080446982ed11a101f62028009058a) (ReplayFast.packedGroup 6 0xe8c01c817d07920f3400b8a3d00160b94173827f046a0be4053805d11720fc44608833117a08ac10a84fa80bb0f2c0d084cb09c2139426f821d149d002e1d1817d00020f2c409880d103228340054039802e00e43a78001073e0f2c4098819103e20a40d083590dee28343a6832f14a6207201cc001101e005c51e874d0002283400080830342206201ac8d1007221e2019c001102200e4410401780022052001c003025604a444240038066225a000c00110be01740008061002e0184001888300020f24431886110b200d4173828904fe20fc0328866806b000442d80b702ca21740728035002a0f241e5800510d21c1c534807706f60e1409f8105056e1bf2030c00300020f2442e8863024e00241c1831910d6293404d800505de2152001c00300bb00043a7400380e20004432800300e200041e6882b046a04b44314033825e2202001c0030002217a001c0710002219400080330006005e110886080070f24038800307060c6400b812b0002059400a83cd07962164431886b046a08e410e80eb09be14540db870880670f24038800307020e141c18319002e04ac0008015047607a4002802b07ea0fe4233845b086610b416a8868803b28bc1f440178002216a002c0a510d10006000802d000a20ca003c88511860e7c19788b7063a1f72002c3cb00ba0014000802d106600040168033006e0f1400388a500ba0f2412788a0800f001c0388a430001001e0008003806e00b441b4001800e000c02e83c90796005c030824b003a000404081a10dee1bf41bb88e305de071443f81bf0da90206003862100c3005c0038061044203d445b8241117101860da80070792020404c86c7117e22dc17382ef051209fc030409980ba000c012c43903820092040c007048e090446988d4804b184c35d4017800e005c3fe4001800e000446f824511a1007636288b4802f001c44b889b0486296c450400780ba005c00380d10101001e00b80010132005400380030e2600ac1fa84670836017445288970e260f240e081bb01e21cec39f83710281005e0008099000e000c00b87130792007407a838304420c6445b83dd118100761e4838304420c6444c83dd1145005e0008099000e005400e813100560fd41fb83f908ce11a422d841b080a103c0128017014222dc44280e50ea60c640f640a180ba04c41e581a10dee028451d88928143000404c805d03420f2c1e486fd002a0394067875302da028402a886c802f005c44b40a187960dd41b986f7035e050200bc01d00ba0f244528017049e05ba012c0010132005400e813100560fe422d840f000e009405081a1110a230c072831d0ea5028602e808387961382012c89711020174000801d073e07741978099002a04c401583f908b6103c00380e503ba0f241e588a501a60c7437a81b30fc50076000809900060074012865101ea22dc44280b714d207b203bc01500560fe422d840f07ea119c20d83c901ca033c53481b10c51009644b80010132001c02e80150746049c01583f508ce106c44080e500ee0e140a081750c2500760ee8a3c800f000c00e8007115201740f088b1004a2252003c003114e027c00a801d116a04cc01583f708d210bc00088ad00ba0f2444a8007004a08141128a5d115d007600188a7013e000400e88c7112a001c10388b2803b000c453809f00ba0054441802b07ee11a42028413085e22ac44a8463003901f6137804a8003000c000823900f9002e0d081730cb500061268003079a020c1ca800b00ba0f241e580a1026e00041c381e30df205bc0d088448003020c3fb801500ba093400183cd072a028409b809f00560fdc234842f082610141fa846707d20f2c46c88a50c1e043400086f904a2088a0f1c3c9070e0f443f640a1849a000c1e68083072a017405041e187920b9c144827f14c906d6001800880ef0f241c0400b849a000c1e68083072a080402e801507920284005809f010a230c17382e5070e01dc13d82e907dd04de46183870a4d01de1c380768107000c126800987920f3451f4007802a000c328802b07f2116c21683f708d2101402e84630106002401e81e3145a211a000c05d002a0f2c04186f90002001c00f8137021502861e483cb08c622d437b86fd06e21be203bc3c90fda1f941ba87de804b229c04688b4800701741e481350006009403b80a1100a231c07a88c30a560ddc29240f580ba0342050c07703ba0904468807107c101de11d823f0472236411088c4804b009403b8099813e0264124808480ef01dc0128003026a0174463808103c20284068c3cb000902861e488a5049e225a046c3c9079606841e886fc80ef009402e8015079202843fb802b07ee0fe4234845b085e10b40da8077044e0894172808d14ce071c0688a5880ef005401280a10fee00ac02e83cb000a01da050c135002a0f241c0838300e221ec18c88bb0c2a23740958207146501de1fd8451087e0fdc234842f00ba22941e882db1136071c1648222804b01741e483cb0142027c04e808510920b9c14484e1116e20cc45c807700490286001805d002a002c30b802b07ea119c20d8433014203d404081e180ba0f241e5816f05ce0014530889882df0f2c45088e303420f9446a40f5844203d446540a1802a000c005861700560fdc234842f00ba07840b780a083c3000c02e83cb0442))) (q (q (ReplayFast.packedGroup 6 0x35618f894501aa251a18fc32f063d0e561c9878506a616e21c9c35506a2175a1c7c1d1039e16d21c3c331068e0d143c541c58f0a07143bf438591da018c4b7408f807a027420a4087811e021c4aa437786ee083410989f486ef278c10c89e6863b07fc18e435d820a2812101c203041e24ba19ec33d13ca086c4f3433d8422084c4fb420583f6081c10289ec865f0814100820713f907de49e81f712690c961b183ce863f0c7c10b821913ed0c7e4f8821b13e90c760fc8930862f0c0c04d4315876a0f4a189c20103fe252217cc06711dd0bde02f88e685df23bc02d88e885db01bc035806312d50bae181832a81cb0954072843685c706640c785a085bb0ecc50442db87960f3a046c37901190b661db83c285af09a41d542d5839e0af617f8308807f0ed41e14039807e00e215bc1c1026a0e2a155c533067a127a144c367018e048a13cc1430182047212cca2104f20964294828182d60b14247427f80f214a213cc25904ef288429682bf0a5109d61568a1084e30aac508425984b209c4139c18b08f20b14269427182d6062c26a42598596062c23c8259058e134212cc095008e065c25a423586c208d212bc2d1058a143a128c0cf083d093e061811c848b051c122416f854e05ba11ac2590469092e17f830a84870414045c2430496022404589788497090c4a6808712ad09261248043008212ea124c477008a1202123c48f058a14a2122c3630241090e4a989a1011e25d211fc23f09b206bc267423f835a06cc27c401d84820072114c34d068a1272113c0c10245089613082348443135c27b821f82fe131a0fec08b12b107a616b84e083cf03e4064814d03cb0d7c1e741e381f2036a0f0c5c90b7e07342db40f1877a0f52071c0e3124e039c4dc40e381e6038c078891683bb0d2c1a28788838b0ce419f83330f0506f6153813184d204c209ec2ff061904961c583e708c9001e092813d000e042a0d5c15d035506de17e830a836b0dc41ea41a9874a02020bec149072505ce062803882df09a4041416d87660f3a0b5c0ab038505a6060812882cf07241844099808e02620b2c15b035505060238038827f10ec227413782860702099c2ff06b904c60238082803b071c10380d3003a007a097c369046d04b618f83aa825709a4032412982b22872086c2df010903d61b083ce81d70eb41e740e587da007a06ac21703f9007e00a801e81a7006c0f240d1884e1062067c457088d02de237844a8153110420640a188d20282051c469081500361f1800c81430f7c006409f87920f6204dc3af062902661d98168811b0f241eb408587920f6a041c3b104e502061d7831280f70ebc18b4077876209e2038c3b104e901961d8827080bb0ec413b40538766059a01cc3b302d500d61e581a880670ecc50a40018002208a015c00110410096000881a8017000440540098002209a003c41d0825001621284308007000440780011032005c0d08005000600041e58817000e070400481bb0da900260008a130011001e0008817103e0f241e68829004a0bbc1ca8038800b001400b81a100020f2c40f832510510016000881f002e0684000807110420f341e5880b046a08ac26f40038002206400181c50015000e00088190002207c0018001079620a400288148007000440c80030792001c1c1831907020e141108071013e00cc44d88d1006a231446b812b003608ec0ff802b07ea0fe4233845b086610b412b82e303cd00ce04f800307920e0c18c822100e2000440a803310422074413812b0472006c0e381ff1465001e0008819000e0066000881e800f001c0e1805310fa22840d081bd0031014e15e80530342023400c81bd10fd014e1e488a510e20f440de873e800f01c400088150342001a001c0030002203a001c0010006206201cc0010796205441081a106b20e72012c001102a2834046882480330f2c36a86d9057a0d64471400b879a0484000881500f6205a001c00307460f2c00588ab113606840ba81c1149e06ec32a400b80060f24005801905de014c01281a10006220c04f83cd0796048401c8113005e17bc25285f1057a087c447802b016e0ff2012c3c905de0092029c3c905de014a00cc0011026000c0e288830792017417282e900320f34090809300ca01dc03dc001079620443a4880a80ef06841e58873106202240de856680cb027c44a882f10e2022401781bf015215dc2b88409043e179a030c3fb0055017600181c500b9009601288b080bb0f341e58121012601740d0806100ca0af443e8749107101961e586d50bde06fc089882c80c30f2c43988311162022415e856880bb22544178871114202240df82bd0ae1002e001800a80a7009445040399072009615e80248017220c04f80011026208440a8817003200ec11c81a1016e00ac1fb84690826042c089880a800f0bdc00083cb141a2094410881105d61bca002c1a10649000e1cf83cb000600143a7809f013a021445c8885112e230c424874d06b20cbc45b8007063a01ec38140058072217c0518005001620fa01cc09f013a0214424800b8e9a28f2001c0010072002c3a7801710320e8c0be800307920f2c0d0805d1112213446c8019016e00f40b986650cbe0f441ba88d501aa0b9c208827b0882100c029405d874605f40d080010796204c4068a351051002e000880f00e2) (ReplayFast.packedGroup 6 0xd651080348bff135c0c084c6806b23f448f8929006a068427445f1944217be29883350a1117a6289821d0a51163e1b280808b1b0d2c1dc841e8adf1c8c165856e883f107c15e456b86960a6a2b4c56b0de60b2c2b4456b858a0afc2b544b58b1a0b2c3eb441d883a0b2c16287368807100c2c782c50fa5047e060811e808b1614022855087ff12d40da43db82b217e204dc0c306ce026a1e9c1d300c90a6e16a829b083d068e0d9815703450d6e1b8835a85ef041436e821d0dbd007e016801e8113253c4bb808912f502f61a787f8814f14c425980bd098d01ce02f806f00e623ca034c069014e0bb417b4007816a0444003417d86be05f211ec0471449088e05c812883fb0dc41e9824a82f70d140e7829b061e282c1ed412781ae05ea052c23d014a049a085c1fd024900a60628128800b071c120801b013a0ffc2f48005146228a4111810b00f200a2206c67f057e1a020fdc1fb13d50ff61fe840c8bcf030450e45d38ac20b3c35045c98d420b0435845b7833619da2dac0c1006516c62b082c50d610e461c18390846f074c11b41f9840a24cc0fc89468b5313dc0bf84d6885b0c0c21645a389ee16760c784c6885b035c216451585820b3428744fd852e0a9427e40978156025a14ec29d058e0b343ad44f989f21d52171c40905c614522c8c19d0b13062c2d24119820a04622c3c0470129160e0d881af0bbd16060c586668ae30ebc1af84d88adb064c3114385870a01ac02d88f2899f065c2674567808e14ae02e85258752014a28ac197033a167227cc70d035a1b3a234c15902e907e60fc8938886b0e8c1e740f381e611a205bc0b706b50a8e151843489c327e418989fe89bf0a7c151876288d31b6c0d9867a85330a6423487b889b3000c1e7444f889e0f0a204c40905c6064c2d8445188a206140cc85aa88a319ec0c485b08897066c33e40f3836206bc33140e381c603dc07980e9122103960d780e485270a7c1528764851b0a3416082a5052e1d7a146c29305360a343b542938f520a4c3b04447888e0b043d582950ed1111e3d9828f0f9510e633b80510e65104e0cb841288130b8c31543d5866a1ffa132c26504c61cba16fc19b0e5104961b88125007d07460e883d4811b0b7c04643d3888a0f4a1fdc2c10e790fde3f482c10f8d0fa61f482c108110fa61fb87b287af061435243d5839e1d720aec2c70e49056e0ad819707a9056e1f4815b02ba12fa1eaca2102ba0fa40ad83fb0c9505761ea819707d2056c0ae83d5057e112a1eac3d707d2057451083d487af0fa40ad8a2107ad10c61a3863287ab0afc1ea43e98872114451083e9035610c221cc19707d10fd60c585a887d30fd422883e9087206ac22343f588a22884325843907e9114615f8450899f06742d144138336104a228c451032e133a228c1ab08a2112c2674127824e00ec51544cf857e28842288647030206ac35944a586da288a228c43907d10fee0ae843087eb133c510840487d3114425283e902ca06ac16083fb07e90fa6252845102ca18fc0d583e8894b114451083f90f711146163845102ca06ac2358183094913560c3872889a70b04356445194421142268c3c31416092a267ca2107f1132e0cd866a897718241608600896b28dc12544a5858e103a240c2bf058e17fa23cc2ff06b511ae163846a88df0afc3d7446b857e18f2169c2d304f911a6150876880f7031403d44678c7e0b04322438b82720e2a231c2c7059218d2230c63f059a18e222dc45b058e0b243ce445b8f720b343d1445986be0c5a1f8c3f108b20b2415f879888b31e6c16187ac88af0ebc18183aa853b1d5c164876285330a6414e877c88ab0b1c160873688a30afc3d9444f876a0eec1db86c28897062c30e44478316187a220c30106de0d6a21fc3510676193a21dc15b0873011c02944378162024a21ac297054a1db2219c3bb077219b20f2c3af03c910c60c086b8862b0dc418a432981ae0c0c194442f860607b2216c1eb0655100620082c7057e1ec2200c4010f6d10a6214834506a21e02214c7f306961e3a201c2cb0805109e21387d5058a1642213c2bf0596162a212c6b7057e1aba20fca0b078510762b882bf0ae5106e168863a88330d7c18180808827062c30c441188221c5c168857288230b24165856c881f1a6415f869a881b103415f82c50b0510363d682cb0b01102e39082bf0e451026161879c880b1ecc15f87b881d70d8407543fd859e0ff2201c2bf0b11100616082c70fa50ff616082c70b0d0fee0c186ac878b035c1e243f9858e0b043ea43f7859a1e821fac2c1058e19121f8c2c1059a0b1c3cf43ef830e17da1f6c2c70ab90fa60c1869a87cb05240e042d586960b521f1c0c3023d03c61ba80f087c30d5c19f85d287bf0ec450b43dd868a0d1c3c843d583021aca1dfc3d70c950ce61df81b107a90b6619c82d887b70d441e143d9868a0e2a1ebc2bf0c8d0f4e2298388865f0dc41ba878881ab0cbc06a43ad839e27521cfc39f0f1d0cf61b88a0681cb0dcc0784037806e0392126c24d07590c76103831c840b081419e42e383360b8a16bc3b105ad077619981dc87970cc40db43c582ba05d20fec1350381021e04381fd134501b603688e687270d1c1c943bd868e0cec1a887f0875b08041bb43a5873e29443c6439f86e60dc43c3439d86060c9a197c31f1435)) (q (ReplayFast.packedGroup 6 0x24040318988815301d417c409d81e613e204dc1870d79024e04989ad01ee241a049c0ed01de245a048c6a70dde06b4396406985da01a4177408f840207d449a408b9286081c4f940898a1606bc26e4061829203fa00ac3810739003e04d84a6800b003c04480050a4e0d4427f400f802a003c044800502ca139c1a884dc801f003c00ac089011d003e00a800f033e027404480050512022c1a98173012211d424982430935003e0448015058a003c049848c801f0b140308015000a0d4400784b9008e11f2051c365046d02760448005013a0d2c1a28506813b0014044852f06a2140a045c091091a12c4045409b88f613cc27784ed0046136a044c015003d008e082802312be254c10e807909c9021e0438088803f007c049848305860afc23f82350909007e16582c504ae08d428f4015803e0054047c00500c213141a884b880c3065c002403b8076144415f850e80770b0c164851e803f0054002801f003500be01d8006803f007c2b88015048a033400280ff005e0d5c1a58498805f0014281834d092d007e00a8571000a052400f834d032e130200fc1970929006e0cd8197096d005600a80b1015a0254023801f046a006a00fc015000a007c0cd800509e20d1427a401f802a02b404a80470766006c1b284d88037145428b82c30a19005612c815904b2289400a80af008e007400d836107e1006e12c8a25002a02bc023801b000a007c1a285270582146a00fc5210582146200dc2590052006c1af801c802b096400a8129076600741e68021003e00a41af801a803f007c064402183ce05d200fc0ab00420d8407e80d704ae007a010c00500420d14016c521058a121a010c527058a123200fc00509120ccc243401d800605b200dc005003612741a88496803706740024015800a09141448279002a12641a9852e802b08a4002ca21000a14a2007c093009500165108005057e14b2002c005001e09c40f5400f801e08d428982c30a51003e00784b3002a05ac2478539003604840a18061093d006e1b482d10a25003e0078015035613a4002801b0a6e14ec0b5848f0a7204141b8838104fe269200ac005001e13dc0d584e9002a006e08681ea802b14dc29c853b07020dc40d789db13520aec294400f800a07ac29c80050a1214a41aa8347093e14c4217809b09660a0427b814f0272043427b853709ae14e429d838106e206c44e84005805e00840078a2102b2289c00285ef0a65003e0078a21005e001406e802101f603142f7400f803600165108319005e059401080df000a13a404e84d7002a007c2f38259096613dc0d68537020a2574007802d138a00744e1401f874e0c9a00ac005004200bc04e84d702ca13a418c815f01be0054087827901820a2427b811d024614c40d6814506d214e429b8513068e023c00f8109045a2712047c5e912cd007e016800f003e0fac05180bf136600744da401580aa135c274801504b212cc27b81ad015214e40a78139134e26fc4e68963139e264408181010482071c016800f011d02a61b683790a6e14ec08281a308e20ce204ec16509d2056406b85e7065a0cac07e80fb09660db417d8135017214dc01ec119020a02dc20b402f804200bc06980211442027427b83e50079028606b80fc813b28842ce407f840e0dda010ca21004100d615682a905c1008600280f7093d00160108035000a288424f80db01c500361b28224800b28840068035049e12cc03f84f70a6e00140d584e9020a246c0dd891c80ff070401ac021000a00d403f8a21035605240a185370a6613a41bf8539096604141b7892280ff0014510807f0252168a03fc005006a2884010803d028a12cc299853701f201fc08281ab09d100f651085330a720cec28440359442003424f8021007a027427b814b051200d204ec0210a6614dc06d80050356091427484b3020a01fa01eca2100790086002800d06060cac06b80211442127c29c806186aa1422010c00d000a0ebc1af8021144206ac29b84b309d2041400b83ce8043003400283030656035c144824514421022002c00d000a018412c83030042026c06c82ea8043053c0a58459018a008203fc91f0636243a030c259144202a201ec2ab0a7100be12c802194420882002c259144211cc26b853709ee02d402a84e9014206b447d891d11ca24ac49288f1020e0414084802f0482071c04e803d000a018420a821d080e008403f40b584b213dc05a84d6815313dc26b853301ba02a427480b582ca087a054c0a1035a0c6c48940a1923e180447e4035831a131a006c00d0be2006e51085328023243c1ac8918801b2884050853b006a006c05d84c702ca13a421584d700aa06cc47888e5125623ec48e803d02e2071c48980d901be14d44858011016a045400680a9017d14d648e88e501f203044928113096510ae29880d30c1102ee298815f085606ac06984e9093e032c05d890b11f2068448440a1806a027c0508a210a6214e41a4849f01a610ae12c85a881a7035c19583a702e9028604f8a210a6214dc29c84c70692127c05083db04b1028629c8349093e0d1c18c84f70a6a0594274801b09ae01540d688e5125623ec478891d0482071c01e81050212034c259842b01820284008890a8c13127c1a785088a6b056429c8349093e035c2f3814f01f912c62588535020a139a300c1a11251) (ReplayFast.packedGroup 6 0x41409981a705761ed20dcc7bf05821f6a08ac00502b600fc22f8445022a09fc2db82d509950456002815b007e117c0ae8115064106d60c386d882bb001401f845d08da0ed40c381b482b7026c225800507760f0c22f8115030e1d4208ac423088a0b5416c40e1837a0a9c12c8055015a01ca017c25901c2056c01783c101c6057407540e187fa00be0b28587016e0f0407582a501be0bb40dc8005080615a417d80e1007e00bc22f8327089a0452070c4b5057e0b142c940b787b609640b280b7006a0014152825101c2172412b819b08660a6c33540e1800a0eec1e1845f08ba10f413382c104ca0b4c2b580e10c150c860c382d305821ca2128c18b0b0e01160cd80450cdd08de2ba82c50e71057600281b304a20eec1e1845f088a108c226815d08020b5411b8320816f0964191810d086e02da193c54305961792191c587021a0bb60cd841c85b3061c17642d3830a1cea132c6f104c60b4a070c42306ba0994070873884cf00141dd83c308ba10f422f844d08460fbc13382d909aa08de0ab835d020a069c11b872084cf1b9c374826705a7014416980848643061c36941b3881e0b1c269402f87760f0c23283e708be113426882ff067a0dc4092835b036600ba18ec7c7059e165a18dc37107150c662f182cf0a8506d605a81b485f7062c21241bf80a206fa164c1af03d5093e12785c7059216fa17cc7c70dde1cb41ae860685df066c3a340dd829e0372176c0c30e5906a61b281a885c31a2c168855e81bb037407e415d830e05743a042d98d3a1eec301835d0e490a3614684108573118c23041ad8d2a0b34353409181220b3434a871f035a1b92154c18b033619ac1668668851b061c15482cb05190a062a982cf0cd502de05b818705021a6c1658558818717dc36980c30e510aae36880c30e35014e02580528553155c164855c85331c641688574852f062c0cd867883a70c0c0e9407f80fe0c74497820b126d0a460cd8588851f062c0cb859a851b0b44344428987820882140c2cf07d9026e04d874484af095c34e427f833619ca13ec69d059e157a13dc2c10e71095e16086ae84ab066c3934251890212ea0e9c1d30b1d05de1d3805702ed08e6167853e83c7067429f41a983a606a41e9417183c60702081c171020605c411c85b8849f0b1c16685c0849b076409541b58e8606d43a2402f805e0e22121c361072d0906153812a81d714240c5824101d5045608281148483062c110816b081904460928111022908e61a0877e846f0aec0994035806a11f416284fe845b0dfc511422384ce0ae413e40eb8aaa0b1433f4035844628440428223006a03aa115c4ff057e1402114c94700c6267a111c2230a12065c25c42238b0e03aa0c8c633052e18ba081c34d066616ea070c2ff01c103ae111810303220f24075422382060644111876906c20f240b681970c59088e0818191046a0b04163877083a30f24103419194420642068c0d1049506460c881d10ec20afc162876302d615f20e8c19105820b1c167877102d615fa0c8c1910ed2066c387419185821dcc3bb87790e221dd41a281870cfe0b1c08381910c620a7c11184d081a30344224410382061d64160875682070b0c08141b18ed207443c2414b829606c2110c2210b021c52110c19b030a1a0a10fc8f700de263210ec19709850266031805f12090176023805d0131081e1b0816c80bb0ea402e4077808e01da0ffc1ff040e1fc41a7878a840f0d0c19b878483ff16f42eb83350bb107ee047894503f627d20fac9b701ce2482047c24d011e24f20f5c9e113b20d644e4411988521fd41ee880281a3034408c40bd817a08a41ca878306ae175205ec1eb0f2a02f42ed41eb87260e541a485bc83cf0b1c23741e1891612341b88490833f0ee40cf4027847208ac12a83f3004d06fe4c68995037e264a0eec15902ed071e3e881df0ffd016e031805b11d507164b6806b11e104fe16c813f088106ee0dd828f053e1aa20ddc697052e1a920a5c27b05460a443be4145829605120d8c2a30ede0a843e641a38af20b1439e4045858a154a021c0450086010432040b78ade0b3c1638572816b02d405b419f87760ed4355408f83fe023a0c6c01b0b4505ce146844682e30d2c1f04161879200820afc3b101e905561b3814307c5047e1858251023d052e0a587ff06ea200a0a5c37106e61fea0a2c80110120dbc403411f82aa0582070c1570735024e04980e0822f045c2e181e1022e072c2dc4117871e078208ac37108f104260828440812703a404940fb81f60ef4084834b067e1fba084c3bd02121fe2070c09301ce03844864109860e0ef41ea4107820e0ed408481970c9104261da83bb0d6a0edc3f18159033a17e42e74107820e147a010c3b302b204a401081c0820f04341dc851c82070b343b040ff81fe25944ad811112c10406080898b00c6240a080c06f00be23d2054c3a902ed01ce03980a8818704140d1407587f2101201ec36f060200f2036c36701860c5a033c38500ce01d403640ff81fe270408a89b081ff045c08989ae81f707140ee83870f2903ce19183aa81df0c841d540ed94420aca071c29901a70a9426f40bf8096289205dc363028a047a05bc6bd0e8a06b438040b5816a19cc0d986d6816b06c40d7865c815702ac2f085ed036617ea055c5830bd606b42f940a98152)))) (q (q (ReplayFast.packedGroup 6 0x98400c81770b1e0a7200ec00b02d6002c03b8173002e009400c80eb004e04a41ed801c804f03ec055401d8016007403b817300020b740644025802e098200ec00b002e007412f8a1e803b002c03b8173002e096c14e801981d20064105820d128d00664a0821313f9005e00b8a2100160ac41598047012d005e5088019001615c400e8047002e020a00ec571003205cc0ea8001040d006600c800b0ace05ac15740198ae2091400c801d04b203241ed81f0803b002c0b58a110ace05cc000816d06c207e414e4019801628442b38173000205b41b0816b0ae204a4075801901d2018408b80d9012500661b0825c802f0e840af81d8802726741068996801703c412c800b0072004c11a857103b1004e0ac800b002610640b881748027002c1f2801680170964005801306220072009c0df001602f40b080390026284400b83db01f600240b6836b04620b9c1794017817a0322009c26f144a0962005c0df017a002c12c806507420082005c25901be00e4295826d017a058c174816100e2002c00b817103e20dec03f809b003200144fd89ef12d2252c11d8013045e039401b4019800a280200bc30308ae0f34040400b855a0ba41d9823306d60b6c0b68009004a00ac005801700320464009820b00620bdc013407181c200e6078803907ca00e406f8a21056602d4000815f00e207940ec40718072037c51082b3017a01c420c80c88073028407680f7016a00e4062826101f6251c05581ef063d00e607680df01ee028405e81ef007206a412d80d502ca008a01cc0b50072015c114407180e2058c12c80db81b605d207bc0ed1421028607b80ff0142096207fc0f908d2096205ac0b5029503de0e0814d017b02f4078c12904b102ae01a814b06f6280c04dc0ab013502f60e080c704f2051c08d8a21017a00240b640b5854602d2038c52500e103a64f689e9043224ca011c50509f61374254847d004613fa073c7c503961e9a04cc099043d037e51080df0562012c03340df817e0162008c0e701be03a400840e781ee039c0fa89bd06b226ea072c0e7137902ae1d280aa8023004448a407f80fe07ea070c2f10385037e49f892106b2252a061c20503ed02de1008a00816b0a8414a87cc81631bac082860281570cbc3cb40a5820a181204fc2cf0582162a04dc39f0f2501762bd82c50e7d00ce02e82d100650246048854f05821532048c2cf058a18f2046c27b0e4901ee1db83b90e6101b60a8812080bb152c161854e807f02c40cd818b007e06742d2404586060b5a01fc18b0b6e062c022818b007e001420980070122026c036810d089e117c232845d089a0f9c236816500ba027c04680a5021204e403d40a58bd602ac19e409f816a198202ec5e10cf219d402e865480db026c01f8413012206f4003818b01be0014087810d089e119422e83e708da01b42da809f059a00bc05240b58d7e1b340d780f0814b1a4432b868d01ca1a5204fc6a30d3e196407286a680db133433c806d0cf9026e0c5803f082602440de84cb059a0b041d98687000603d2048c18b0122066c33882c70cd502462c38412811b177c18d866480f70494361406d86e2049419e8315014a0e2202ec105027d00fe01f818b0b6d00fe0cd8433007e00141e1845f088a10cc0028413000e062c335866d0cea098c180839b02a6287405c80c5036e19ca01fc251082500e608181fe80670b1431b400f853e0a943874007800e09e4003800f005f0da4113400f800e05a4154800704f2001c1d9800f06d210d42f3400f800e0304007805d02d201b41e080eb0bce0ea4032828b02160a9c146400f800e01b40ec4007800e031401980070052096400380c5062e0d94181807b03ae001c062831700520d9422c8005001e001c062831700520d94070803a801f053c02c858701fe02b400784a3037e12aa003c3db000e0f940b28039000e00bc01f809f046a067c00283c1056205cc07581d5078627b44ef809108be02d4222809b039e1a1201fc08d046a0f04075800503aa0a9404881ad076a09fc01f845f088a026c342829b0d1d026e00282cd039a0af43504091800a0eec1e1845f084602440c380c3059a02da048c005013602441d682f88073059401c410b8316042a058c2a5051100e60178007078200e40758587013e0a94058823502170b8408582d1033619a2085c55b0ac2155c0e6858c816308d4002819f054a0f0c22f8423030e0a6405880b705a2073420f8576816f0aac2fa40b18af60b4438f403987660a9c00180f5049900be003801f8162007a003c3db04b20a5c1ed8111016e00bc0b283c101d6037c00282a5022a04cc003816b0216062c2e94007800a0a9400385b7000a0a94003819f0786117c1be844502ba13540e7817b061202e41cc803904d504ce0cf82a502b605ac18e818b0d4e15ac35e4115800a0a9406f8115026605ac085818b0b6104ce00280070b6e067c0da80050786117421e845f0846061c0d287330872088c39d4115833e0014152818b0d921af420f81c90ace159416286b4800f00fc22f844d076a0cf41b88125016a02ac23c813b09a204e40828006822300bc1e080eb016e03840b28005054a0454099803f02d6117c222844d0316174c18c827d0222092a099c1330d4e0b0435a4133800a0eec1e1845f088a108c22681b907ee0b54377860702ae) (q (ReplayFast.packedGroup 6 0xca00fc01b0002006c003801f06d2016c016823d0079007e00d8007003e01b2016c01b005a0ed409480b9000e001402d80d300e500f616880528067001c03c401b803600f40b58065003600140228033038101161d88009079d00f600d807d0286011403b83690079011602283690075011600d807d02860f7c267824500e204d400283c1043a0bfc1b8812507b20114023845280670da408d803280ef006c03e8143060e01da03ec1c1003501ee0ce84a080f3014c168805a80ef032c091407389a20b3416f4071833a065c2cf406f832e1322034c4bf057e12f2032c1970121018617f811e80bf11ac233405d8a8e0b3c30d405b833606742d640538336078a023c44502cd00ce0308197006500f601e824e807f01240b7403d832a0ae201cc19d051d00de162861c806b0a9414f8766805b0f040128007033606742d94025805a009401a803702b20f241d98a23010a077414280ee806f11a40124035804a00be0ac800701b500b6012802980ae0772013c45103361642012c001000e11440ce8007052100662e282c70b9500460ce83f4800f288400883db000d004600c8587005a0004008873d05821caa008c0190b0e0004016803700210066000802d034606142b1800b858a1aca003ca2102ca0004003802f0016009c21b80250031009e000802d006a00bc0058129017205a40148026804b04a40ac802502e900be00c802f0032074401a802d000200e401481290172009e01383fb00a60b043f086fb0c1a1f9c09c803c807300b401a800100220fec01bc2c1030a1aca013c6ed0f86009c39540358b0e001e003802d0002001429d84e909ee14dc1c182c8804b03e41214007800e074400c4007804a001a013c6050f7a1f243e2813906620342003c02d006e00b401380c50172000401a80fb03de011c01c805d007e07240038445011e114c02d405d8b321c2c3f581c700d100e62bc874b0e6a1b6c01c873c807f0c3c2228453034600fc252838a808f1bfc2ca87f10fb21f3c01cc07903be26aa013c129004d00de0868426804f000406e40199442019400c843b00bd006651080190016019411e805e80330064012c0bb045900665108019005a116c2c380648033019400c8029047a0434012401980ca00b4000806f018a0254023810d017207540b980190562272c01b803900ba110c21082cd004d01be016806502820fa200cc019036100e601c87f480cb2884016824680bf00b41f4405d861a04f417e87fa804b0ac401a81d503e2009202ac74b030a1b0201fc545058a1832016c02d005200fa016c03f02b217e401f815900aa00b4182800305ad00b627e802c80b70e341c484af06de12b202ac001005a066c007402d807e05642fc8001005a00fc02d823d000a018405c819b00ba08dc1da805e805b00fc1e4805b047a056400080610172001418282d7005a019417e805480d301e44d5406589120b1429140558616033c232805507850186094803e80b700fc0ac85f900b5017e1e184d108be11140db82ee80b700fc0ac8a1d01720004002805b0336023202dc05b076e079c08382c104a9016e1e184d108be11140db87dd05821f0202ac19b00f500fe000803e809709bc0ed4045851604ac05a40398dfe0414308400b82ca011402582350015009e01c86e280170004005805b018a030402f8059144200fc04e8027008e015202fc045009608d4000804504e2002c01f81bd07d1009e0ea8221056205cc013405b8016012c50e83a30282288400083b3007e03d41f4405580b60712025c1650002288401f83810095014e3e482c10fd5012e0028537013a07aa022c00b000210da01cc71d0d2617f41ae87a6806f1f1405286ec8063022c10c83131275008649689dd0402275a00cc01900421ef2015c09f0f660b142c2402793a6271c0738019016200860e581cf0f4900660e681cf0f3900461eb872a8017059400c8001015a0044025800b055a09c417382f480170004056805500e600040568011009600641538001007e016404e800a803300040b2805501660b940058101047e138c0f484ea80230154034400b801601bc02f88f08017261c03188fe800f092c1e587fa8003001c0b5800b04b2001c11e800104b204a4003823d0022031c0ed812f07e1004601082588003288415a8000801b076c00c40078006002c12c8129000e02fc010824105ba031c0ec40078006001c00583c707f9001e0038245000e00441b48224800f09640948011000e02fc05180c8800f096405f800704b200a40058159060a0b5a003c011040e0964008800d0252001c064401d93f602dc4a54007800e109a008ca210016007412d8259144a009c015804b02b20ecc13482d7085e07b40ec80f3025a05e41418019092e0044282402b805607b2013c259144a007412d8027045500ae0b48161005204a405c83c5000a008c00385390a6e14ec298825303f9009e03f807d01a9007600581c10292051c12c812902b20584029815901920d7c022825d0721000609880e30001006600e80190436083c10a8930804b07e410282030185004e00988f6803b006400e82110412251200ec935042e27aa00bc5d1057e1732005c00b02d6002c00b8587055d005e5088017001600940b5800d001600742c381da804b0074005858703ad0076005801700ee00740b9825902d6) (ReplayFast.packedGroup 5 0x1a0c0ef8295004207bc0068059004609bc1f2807f0d960bc419d8098804726640318938804300745108003003e00e42b685aa803f0004006401d944200340c0818b0312007400085a0803b28840c58181000e18cc0c0818b1442001c3218051001a000c00380090c86077c0f7805913360f9421f8652803707bc4c04015802a06040c581890aa2001c2a040158006158c0cb819d0a8e001c29e400d8032001413a801b000e00540c281890019005600d8007000600540cc82808037006c001801d031e017200ec0030501006e0c081850a920b3c3134019944205ac002c0050319005629e82cf0b4d003e007800100be288403a8183000606ca007c00f002a000c0bf81b2802b017c00380188013002400180548013002400181810d810026000864e800b001c013800380060014004802f144200940ac802908ae02a41438571002900160028a21031900160028a210036005e00080168037002406b832905d610b407e8149070204340428a19024d001600080051442005e00b819d0079005e24a8197093d00165108017000a007400d816b00ca00aa00ec009003e0074026401f802e0024510838302fa0e0c00e80e3056a02540578249010e07844c2401d814600ea00bca2307ca0dfa002c009003e00241c1817d144200c40b5801d0012288401882e702d60e0c0be81550356028c011825f00120e0c0be81f31442001400b401f809a0124051816b00750076016801e802f007400b8021028a0f44037403180ae0acc0334009801200fc01884f0807f063c0cc84c1000e1262018c001001213040048197144214c200fc2b1008605cc027814506f6261200bc03109c100261838009003e288400b849f0252032429b803f033213da01fc0b9000a092c2228453004a14ec122853906e20ada01ec193098d00ce1678640802f00cc00b80091442007c171803582d615441628646802f064c00f8a2105c6002400b816b0a820b142e640339442002400b8033057e064c32340338326192a00bca21003e002400b40198332006200fc009060e001c0028a21098e06340d584e9003e05ac2478049008200cc0a1811d0172018429b4033814e03344be8973034225fa00fc00904ed006e0b5803e8013002400f8307019204a401983070012007c06481290035007e00f800700670f040c6816b005b065c23b82c50979007e003801b832e01a200cc019057e0b042e3400f88aa102a006c2390b5d002600d8001003e006c00380330782006c0128129000e0014004807b076a059405c83b3060e016c0168073064a0a2c01a829304be003c1ff800d011100ce1b4823500d900b600d8001047a))) (q (q (ReplayFast.packedGroup 3 0x16840a486530012074c326864300a2000c00980590862267a009ca210016060400d800d031216840a486530c9a190c02880030c660d1c02c801312e201ac47b40138096004c17880988043002c00d8a210302190c02880030c660d1c02c8950803b288400d800b0302006420d80148017006c00c8a21002a000c005401b8032000c13940098032288400a8003003a00840038009032e00da004c021000e007400c8a21002a000c31180410046013c00181bb0d52002434182b103be006a011c0191442005401080070006007431180410d520024006868303de077c011898306760f9436540239442002400e80030d52) (ReplayFast.packedGroup 2 0x7c00082710006006c2ff4001801a000400d8a21001a002c0c081890b42002409b85dc8013002c00d8a210302006400a80330016006c51081810c860144004801d03a6193400982430ca600843198003068e01644c98113131d004e510800b0302006c3218013052a0642009ca210016060400d800d0312)) (q (ReplayFast.packedGroup 1 0x12000c001000600240058a210d71002e00181970022001c30f40098002003c16582bf0012288415f80030d6500261e08197002a000c2c3861c8003) (ReplayFast.packedGroup 0 0x10302062c5108005002e001c1df8007006a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14590 : (runProg 6 (evenMask 217) (s14590,get4 s14590 0) p14590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h69 h76 h94 h95 h100 h109 h116 h117 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u68 := (R (R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76) u100 100)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s14590 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1825,(R Z7848 u116 116),Z1825,Z1825⟩,Z3425,Z5270⟩,⟨⟨(R Z623 u5 5),(R Z6404 u85 85),(R Z623 u5 5),(R Z623 u5 5)⟩,Z2222,(R u69 Z4084 69),(R Z5447 u100 100)⟩,⟨⟨Z1025,(R Z6789 u68 68),Z1025,Z1025⟩,(R u57 Z2518 57),(R (R u69 Z4488 69) u100 100),Z5576⟩,⟨⟨(R u28 (R u12 Z1397 12) 28),Z7154,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R (R (R Z2875 u87 87) u103 103) u117 117),(R Z5013 u109 109),(R (R Z5694 u100 100) u117 117)⟩⟩,⟨⟨⟨Z265,(R Z6012 u68 68),Z265,Z265⟩,Z1888,Z3589,(R Z5323 u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z6484 u85 85),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u12 Z2260 12),(R u69 Z4188 69),(R Z5469 u117 117)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z6827 u68 68) u85 85) u116 116),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,Z2652,(R (R u69 Z4628 69) u109 109),(R Z5609 u109 109)⟩,⟨⟨Z1461,(R (R Z7295 u77 77) u85 85),Z1461,Z1461⟩,(R u121 Z2959 121),Z5086,(R Z5730 u109 109)⟩⟩,⟨⟨⟨(R u12 Z452 12),Z6176,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u7 Z1990 7),Z3756,Z5380⟩,⟨⟨Z901,(R (R Z6596 u95 95) u116 116),Z901,Z901⟩,(R u62 (R u46 Z2354 46) 62),(R u69 Z4292 69),Z5501⟩,⟨⟨Z1207,(R Z6874 u68 68),Z1207,Z1207⟩,Z2675,Z4919,Z5632⟩,⟨⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z7641 u85 85) u116 116),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,Z3071,Z5141,(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R u12 Z553 12),(R Z6268 u77 77),(R u12 Z553 12),(R u12 Z553 12)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3860,Z5428⟩,⟨⟨(R u28 Z972 28),Z6700,(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R u69 Z4392 69) u109 109),(R (R Z5528 u100 100) u117 117)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z6980 u70 70) u85 85) u116 116),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u126 Z2812 126),(R Z4962 u117 117),(R (R Z5664 u100 100) u109 109)⟩,⟨⟨Z1779,(R (R Z7796 u95 95) u116 116),Z1779,Z1779⟩,Z3322,Z5209,(R Z5830 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5872,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1829,Z3472,(R Z5285 u109 109)⟩,⟨⟨Z654,(R Z6428 u101 101),Z654,Z654⟩,Z2233,(R u69 Z4104 69),Z5457⟩,⟨⟨Z1041,(R (R Z6794 u68 68) u85 85),Z1041,Z1041⟩,(R (R Z2581 u54 54) u58 58),(R (R u69 Z4508 69) u100 100),(R Z5583 u117 117)⟩,⟨⟨(R u28 (R u12 Z1402 12) 28),Z7198,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z5032 u109 109) u117 117),(R Z5699 u100 100)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z6028 u68 68),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u46 Z1926 46),Z3642,(R Z5348 u117 117)⟩,⟨⟨Z782,Z6508,Z782,Z782⟩,Z2271,(R (R u69 Z4208 69) u100 100),Z5479⟩,⟨⟨(R u7 Z1141 7),(R (R Z6849 u68 68) u95 95),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2661 u116 116) u123 123),(R (R u69 Z4644 69) u109 109),(R Z5613 u117 117)⟩,⟨⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u95 95),(R (R Z7369 u77 77) u95 95),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u95 95),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u95 95)⟩,(R u121 Z2963 121),Z5095,(R Z5753 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),(R Z6200 u95 95),(R (R (R Z487 u66 66) u73 73) u76 76),(R (R (R Z487 u66 66) u73 73) u76 76)⟩,(R u7 Z1996 7),Z3783,(R Z5396 u109 109)⟩,⟨⟨(R (R Z913 u66 66) u81 81),Z6640,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,(R u62 (R u46 Z2362 46) 62),(R u69 Z4312 69),(R Z5505 u117 117)⟩,⟨⟨Z1226,(R (R Z6881 u68 68) u116 116),Z1226,Z1226⟩,Z2679,Z4939,Z5644⟩,⟨⟨Z1712,(R (R (R Z7658 u85 85) u95 95) u116 116),Z1712,Z1712⟩,(R u126 (R u121 Z3151 121) 126),Z5151,Z5786⟩⟩,⟨⟨⟨(R u28 (R u12 Z558 12) 28),(R Z6284 u77 77),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,(R u121 Z2112 121),Z3868,Z5432⟩,⟨⟨(R u28 Z979 28),(R Z6733 u68 68),(R u28 Z979 28),(R u28 Z979 28)⟩,Z2454,(R u69 Z4416 69),(R Z5543 u109 109)⟩,⟨⟨(R Z1339 u94 94),(R (R Z7036 u70 70) u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2818 126),(R Z4971 u109 109),(R Z5670 u100 100)⟩,⟨⟨Z1791,Z7808,Z1791,Z1791⟩,Z3351,Z5219,(R (R Z5834 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5972 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1833,Z3505,Z5301⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R Z6444 u116 116),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,(R u12 Z2249 12),(R u69 Z4120 69),Z5461⟩,⟨⟨Z1077,(R Z6807 u68 68),Z1077,Z1077⟩,Z2605,(R u69 Z4528 69),(R (R Z5590 u100 100) u109 109)⟩,⟨⟨(R u28 Z1407 28),(R Z7239 u95 95),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R Z2925 u116 116) u128 128),Z5040,(R (R Z5703 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6060 u70 70),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1962,Z3670,(R (R Z5355 u100 100) u109 109)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z6524,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,(R (R Z2292 u76 76) u100 100),(R u69 Z4244 69),(R (R Z5484 u109 109) u117 117)⟩,⟨⟨(R u7 Z1148 7),(R Z6858 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2667,(R u69 Z4688 69),Z5620⟩,⟨⟨Z1560,(R Z7520 u116 116),Z1560,Z1560⟩,(R u126 (R u121 Z2997 121) 126),Z5125,(R (R Z5764 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u12 Z503 12),Z6220,(R u12 Z503 12),(R u12 Z503 12)⟩,Z2042,Z3823,(R Z5414 u117 117)⟩,⟨⟨Z940,(R Z6656 u101 101),Z940,Z940⟩,(R u62 (R u46 Z2368 46) 62),(R u69 Z4332 69),Z5510⟩,⟨⟨(R (R Z1233 u72 72) u87 87),(R (R Z6915 u70 70) u116 116),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,Z2683,Z4950,(R Z5649 u117 117)⟩,⟨⟨Z1729,(R Z7704 u95 95),Z1729,Z1729⟩,Z3231,Z5176,Z5814⟩⟩,⟨⟨⟨(R u12 Z564 12),(R Z6304 u85 85),(R u12 Z564 12),(R u12 Z564 12)⟩,(R Z2183 u110 110),Z3882,Z5436⟩,⟨⟨(R u28 Z987 28),(R (R Z6755 u68 68) u95 95),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2498,(R u69 Z4448 69),(R Z5551 u109 109)⟩,⟨⟨(R u28 Z1349 28),(R Z7051 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2827,(R Z4983 u109 109),(R (R Z5680 u100 100) u109 109)⟩,⟨⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z7823,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,Z3375,(R Z5231 u117 117),Z5855⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5996 u68 68) u95 95),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1837,Z3534,Z5314⟩,⟨⟨(R u7 Z707 7),(R Z6468 u85 85),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u12 Z2255 12),(R u69 Z4168 69),(R Z5465 u109 109)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6817 u68 68),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2613,(R u69 Z4568 69),Z5602⟩,⟨⟨(R u28 (R u12 Z1411 12) 28),Z7274,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,(R u57 Z2945 57),Z5054,(R Z5709 u109 109)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6092 u70 70),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1981 7),Z3696,Z5366⟩,⟨⟨Z864,(R (R Z6580 u95 95) u101 101),Z864,Z864⟩,(R u46 Z2299 46),(R (R u69 Z4268 69) u100 100),Z5492⟩,⟨⟨Z1197,(R Z6865 u68 68),Z1197,Z1197⟩,Z2671,(R u69 Z4724 69),(R Z5626 u109 109)⟩,⟨⟨Z1606,(R Z7586 u116 116),Z1606,Z1606⟩,(R u57 Z3021 57),(R Z5132 u100 100),Z5772⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R Z6244 u77 77),(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,Z2070,Z3835,Z5421⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R Z6672 u101 101),(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,Z2407,(R u69 Z4368 69),(R Z5517 u117 117)⟩,⟨⟨(R u121 Z1265 121),(R Z6942 u70 70),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2735,Z4956,(R (R Z5655 u100 100) u109 109)⟩,⟨⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z7785 u95 95) u101 101) u116 116),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R (R (R Z3259 u95 95) u123 123) u128 128),Z5185,(R Z5826 u109 109)⟩⟩,⟨⟨⟨Z609,(R Z6328 u101 101),Z609,Z609⟩,(R Z2188 u110 110),(R u69 Z4064 69),Z5440⟩,⟨⟨Z997,(R (R Z6765 u68 68) u77 77),Z997,Z997⟩,(R (R Z2506 u110 110) u128 128),(R u69 Z4468 69),(R Z5563 u109 109)⟩,⟨⟨(R (R Z1391 u92 92) u123 123),(R Z7070 u85 85),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,Z2856,Z4989,(R (R Z5685 u100 100) u109 109)⟩,⟨⟨Z1821,(R Z7830 u116 116),Z1821,Z1821⟩,Z3385,(R Z5243 u117 117),Z5860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5869 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1826,(R Z7851 u116 116),Z1826,Z1826⟩,Z3428,Z5271⟩,⟨⟨(R Z625 u5 5),Z6408,(R Z625 u5 5),(R Z625 u5 5)⟩,Z2224,(R (R u69 Z4092 69) u109 109),(R Z5452 u100 100)⟩,⟨⟨Z1028,(R Z6790 u68 68),Z1028,Z1028⟩,(R u121 Z2535 121),(R (R u69 Z4492 69) u100 100),(R Z5577 u117 117)⟩,⟨⟨(R u28 Z1398 28),(R Z7156 u116 116),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R (R Z2877 u87 87) u103 103) u117 117),Z5014,(R Z5695 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z6016 u68 68),Z267,Z267⟩,(R Z1893 u5 5),Z3591,Z5325⟩,⟨⟨(R u7 Z722 7),(R (R Z6488 u85 85) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u12 Z2261 12),(R u69 Z4196 69),Z5470⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R Z6828 u68 68) u85 85),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,Z2655,(R (R u69 Z4632 69) u109 109),Z5610⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R Z7303 u77 77),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2960 121),Z5087,Z5736⟩⟩,⟨⟨⟨(R u12 Z453 12),Z6184,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u7 Z1992 7),Z3775,Z5388⟩,⟨⟨Z903,(R Z6600 u95 95),Z903,Z903⟩,(R u62 (R u46 Z2356 46) 62),(R (R u69 Z4300 69) u117 117),Z5502⟩,⟨⟨Z1219,(R Z6875 u68 68),Z1219,Z1219⟩,Z2676,Z4922,(R Z5639 u117 117)⟩,⟨⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z7653 u85 85) u95 95),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,(R (R Z3092 u58 58) u64 64),Z5142,Z5781⟩⟩,⟨⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z6272 u77 77) u101 101),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,(R u57 Z2086 57),Z3861,Z5429⟩,⟨⟨(R u28 Z975 28),Z6708,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z2450 u79 79) u109 109),(R u69 Z4396 69),Z5540⟩,⟨⟨Z1322,(R (R Z6983 u70 70) u95 95),Z1322,Z1322⟩,(R u126 Z2813 126),Z4964,(R Z5665 u100 100)⟩,⟨⟨Z1787,Z7798,Z1787,Z1787⟩,Z3325,Z5212,(R Z5831 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5956 u68 68) u70 70),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1830,Z3489,(R Z5286 u109 109)⟩,⟨⟨Z657,Z6432,Z657,Z657⟩,Z2242,(R (R u69 Z4108 69) u117 117),Z5458⟩,⟨⟨(R Z1044 u5 5),(R (R Z6797 u68 68) u95 95),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R Z2582 u54 54) u58 58),(R (R u69 Z4512 69) u100 100),Z5584⟩,⟨⟨(R u28 (R u12 Z1404 12) 28),Z7199,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,(R (R Z2900 u54 54) u64 64),(R Z5034 u109 109),(R Z5700 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z6040 u70 70) u77 77),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1928,Z3644,Z5350⟩,⟨⟨Z800,(R Z6512 u101 101),Z800,Z800⟩,Z2274,(R u69 Z4220 69),Z5480⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z6850 u68 68) u95 95) u101 101),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2663 u116 116) u123 123),(R (R u69 Z4648 69) u109 109),Z5615⟩,⟨⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R Z7381 u77 77) u116 116),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,(R (R u121 Z2964 121) u123 123),Z5100,Z5759⟩⟩,⟨⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z6208,(R (R (R Z488 u66 66) u73 73) u76 76),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,(R u7 Z1997 7),Z3801,Z5401⟩,⟨⟨(R (R Z914 u66 66) u81 81),Z6644,(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,(R u62 (R u46 Z2364 46) 62),(R u69 Z4316 69),Z5506⟩,⟨⟨(R (R Z1229 u72 72) u87 87),(R (R Z6883 u68 68) u116 116),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,Z2680,Z4941,Z5645⟩,⟨⟨Z1723,(R Z7663 u85 85),Z1723,Z1723⟩,(R u126 (R u121 Z3157 121) 126),(R Z5165 u109 109),(R Z5794 u109 109)⟩⟩,⟨⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z6288 u77 77) u116 116),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,(R Z2160 u58 58),Z3875,Z5433⟩,⟨⟨Z980,(R (R Z6739 u68 68) u95 95),Z980,Z980⟩,Z2463,(R u69 Z4420 69),Z5545⟩,⟨⟨(R (R Z1340 u92 92) u94 94),Z7038,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2821 u117 117),Z4972,(R (R Z5672 u100 100) u109 109)⟩,⟨⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z7810 u116 116),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,Z3352,Z5221,(R Z5835 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5980 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1834,Z3519,(R Z5303 u117 117)⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),Z6448,(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,Z2250,(R u69 Z4124 69),Z5462⟩,⟨⟨Z1079,(R (R Z6809 u68 68) u95 95),Z1079,Z1079⟩,(R Z2607 u116 116),(R u69 Z4548 69),(R (R Z5594 u100 100) u117 117)⟩,⟨⟨(R u28 (R u12 Z1408 12) 28),(R Z7246 u116 116),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,(R (R Z2926 u116 116) u128 128),Z5041,(R (R Z5704 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z6068 u70 70) u95 95),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1972 u70 70) u101 101) u110 110),Z3689,(R Z5361 u100 100)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z6528 u116 116),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R (R Z2293 u76 76) u100 100),(R u69 Z4248 69),(R Z5486 u109 109)⟩,⟨⟨(R u7 Z1149 7),(R Z6859 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2668,(R u69 Z4704 69),(R Z5621 u117 117)⟩,⟨⟨Z1566,(R Z7532 u95 95),Z1566,Z1566⟩,(R u126 (R u121 Z2998 121) 126),Z5126,(R Z5766 u109 109)⟩⟩,⟨⟨⟨Z519,Z6232,Z519,Z519⟩,Z2047,Z3827,Z5415⟩,⟨⟨Z942,(R Z6660 u101 101),Z942,Z942⟩,Z2401,(R (R u69 Z4340 69) u109 109),Z5511⟩,⟨⟨Z1235,(R (R (R Z6920 u70 70) u77 77) u85 85),Z1235,Z1235⟩,Z2684,Z4953,Z5651⟩,⟨⟨Z1755,(R Z7772 u95 95),Z1755,Z1755⟩,(R (R Z3232 u61 61) u64 64),Z5178,(R (R Z5819 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u28 (R u12 Z565 12) 28),Z6308,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,(R Z2185 u110 110),(R u69 Z3966 69),Z5437⟩,⟨⟨(R u28 Z988 28),(R Z6760 u68 68),(R u28 Z988 28),(R u28 Z988 28)⟩,(R (R Z2501 u110 110) u128 128),(R (R u69 Z4456 69) u117 117),(R Z5559 u109 109)⟩,⟨⟨Z1358,(R Z7054 u77 77),Z1358,Z1358⟩,Z2830,Z4984,(R (R Z5681 u100 100) u109 109)⟩,⟨⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z7824,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,Z3380,Z5234,(R Z5857 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6000 u68 68),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1838,Z3545,Z5317⟩,⟨⟨(R u7 Z713 7),(R (R Z6472 u85 85) u101 101),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2256,(R (R u69 Z4176 69) u117 117),Z5466⟩,⟨⟨Z1115,(R (R Z6818 u68 68) u85 85),Z1115,Z1115⟩,Z2623,(R u69 Z4580 69),(R Z5604 u117 117)⟩,⟨⟨(R u28 (R u12 Z1413 12) 28),(R Z7276 u116 116),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5073,Z5710⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z6096 u70 70) u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1984 7),Z3708,Z5371⟩,⟨⟨Z879,(R Z6584 u95 95),Z879,Z879⟩,(R u46 Z2304 46),(R u69 Z4276 69),(R Z5495 u117 117)⟩,⟨⟨Z1198,(R Z6866 u68 68),Z1198,Z1198⟩,Z2672,(R u69 Z4732 69),(R (R Z5628 u109 109) u117 117)⟩,⟨⟨(R u28 Z1611 28),(R (R Z7621 u101 101) u116 116),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u57 Z3022 57),(R Z5133 u100 100),(R Z5775 u117 117)⟩⟩,⟨⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z6248 u77 77) u85 85),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,(R (R Z2077 u100 100) u103 103),Z3854,(R Z5423 u109 109)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z6680,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,Z2425,(R u69 Z4372 69),Z5519⟩,⟨⟨(R u121 Z1268 121),(R (R Z6957 u70 70) u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2741 u54 54) u61 61),Z4957,(R Z5656 u100 100)⟩,⟨⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R Z7786 u95 95) u101 101),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,(R (R (R Z3260 u95 95) u123 123) u128 128),Z5190,(R Z5827 u109 109)⟩⟩,⟨⟨⟨Z615,Z6336,Z615,Z615⟩,Z2189,(R u69 Z4072 69),Z5441⟩,⟨⟨(R (R (R Z1020 u68 68) u92 92) u116 116),(R (R (R Z6770 u68 68) u77 77) u95 95),(R (R (R Z1020 u68 68) u92 92) u116 116),(R (R (R Z1020 u68 68) u92 92) u116 116)⟩,Z2507,(R (R u69 Z4472 69) u100 100),(R Z5564 u109 109)⟩,⟨⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z7078,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,(R (R Z2872 u103 103) u117 117),Z4990,(R (R Z5686 u100 100) u109 109)⟩,⟨⟨Z1822,(R Z7832 u116 116),Z1822,Z1822⟩,Z3386,Z5246,(R Z5864 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5870 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1827,Z3443,Z5275⟩,⟨⟨Z652,(R Z6416 u95 95),Z652,Z652⟩,Z2228,(R u69 Z4096 69),Z5454⟩,⟨⟨Z1032,(R (R Z6791 u68 68) u116 116),Z1032,Z1032⟩,(R (R (R Z2556 u81 81) u97 97) u117 117),(R (R (R u69 Z4500 69) u100 100) u117 117),(R Z5581 u117 117)⟩,⟨⟨(R u28 (R u12 Z1400 12) 28),Z7169,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,Z2878,Z5019,(R Z5696 u100 100)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6020 u68 68),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1895 u5 5),Z3613,(R Z5336 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z6492 u85 85),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u12 Z2262 12),Z4197,Z5471⟩,⟨⟨(R u7 Z1132 7),(R (R Z6830 u68 68) u95 95),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2658,(R (R (R u69 Z4636 69) u109 109) u117 117),Z5611⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R (R Z7342 u77 77) u85 85),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2961 121),Z5089,Z5741⟩⟩,⟨⟨⟨(R u12 Z456 12),(R Z6188 u85 85),(R u12 Z456 12),(R u12 Z456 12)⟩,(R u7 Z1993 7),Z3776,(R Z5390 u109 109)⟩,⟨⟨Z905,(R Z6632 u101 101),Z905,Z905⟩,(R u62 (R u46 Z2358 46) 62),(R u69 Z4304 69),(R Z5503 u117 117)⟩,⟨⟨Z1221,(R (R Z6876 u68 68) u116 116),Z1221,Z1221⟩,Z2677,Z4935,Z5642⟩,⟨⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z7654 u85 85) u95 95) u101 101),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),(R Z5149 u109 109),(R Z5784 u117 117)⟩⟩,⟨⟨⟨(R u12 Z555 12),(R Z6276 u77 77),(R u12 Z555 12),(R u12 Z555 12)⟩,(R u57 Z2089 57),Z3862,Z5430⟩,⟨⟨Z976,(R (R (R Z6722 u68 68) u70 70) u95 95),Z976,Z976⟩,(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R u69 Z4408 69) u117 117),Z5541⟩,⟨⟨(R (R Z1336 u92 92) u94 94),(R (R Z6990 u70 70) u116 116),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u126 Z2815 126),Z4965,(R (R Z5668 u100 100) u117 117)⟩,⟨⟨Z1788,Z7799,Z1788,Z1788⟩,Z3326,Z5215,(R (R Z5832 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5964 u68 68),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1831,Z3495,(R Z5290 u109 109)⟩,⟨⟨(R u46 Z661 46),Z6436,(R u46 Z661 46),(R u46 Z661 46)⟩,Z2245,(R u69 Z4112 69),Z5459⟩,⟨⟨(R Z1049 u5 5),(R (R Z6804 u68 68) u116 116),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R (R Z2585 u54 54) u58 58),(R u69 Z4516 69),Z5586⟩,⟨⟨(R u28 Z1405 28),(R Z7200 u116 116),(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R (R Z2904 u54 54) u64 64),(R Z5035 u109 109),(R Z5701 u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6044 u70 70),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u46 Z1933 46),Z3645,(R Z5353 u100 100)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z6516,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,Z2280,(R u69 Z4236 69),(R Z5481 u109 109)⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z6854 u68 68) u95 95) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2664 u116 116) u123 123),(R u69 Z4668 69),Z5616⟩,⟨⟨Z1554,(R Z7499 u116 116),Z1554,Z1554⟩,(R u126 (R u121 Z2992 121) 126),Z5116,(R Z5761 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),(R Z6212 u101 101),(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,Z2030,Z3803,Z5406⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z6648 u116 116),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,(R u62 (R u46 Z2365 46) 62),Z4317,Z5507⟩,⟨⟨(R (R Z1231 u72 72) u87 87),(R (R Z6889 u70 70) u85 85),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,Z2681,Z4942,(R Z5647 u117 117)⟩,⟨⟨Z1724,(R Z7698 u95 95),Z1724,Z1724⟩,(R u126 Z3197 126),(R Z5170 u109 109),Z5800⟩⟩,⟨⟨⟨(R u28 (R u12 Z562 12) 28),(R Z6292 u77 77),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,Z2166,Z3880,Z5434⟩,⟨⟨(R u28 Z984 28),(R Z6744 u68 68),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2485,(R u69 Z4428 69),Z5549⟩,⟨⟨Z1341,(R Z7044 u95 95),Z1341,Z1341⟩,Z2825,Z4980,(R Z5673 u100 100)⟩,⟨⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z7813 u116 116),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,Z3353,Z5222,(R Z5836 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5984 u68 68) u85 85),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1835,Z3524,(R Z5307 u117 117)⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R Z6452 u85 85),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,(R u12 Z2251 12),(R u69 Z4128 69),Z5463⟩,⟨⟨Z1082,(R (R Z6812 u68 68) u101 101),Z1082,Z1082⟩,(R Z2608 u116 116),(R u69 Z4552 69),(R Z5596 u100 100)⟩,⟨⟨(R u28 Z1409 28),(R (R Z7263 u95 95) u116 116),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2928 u128 128),Z5045,(R Z5705 u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6076 u70 70),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1974 u70 70) u101 101) u110 110),Z3690,Z5363⟩,⟨⟨(R u1 Z817 1),Z6532,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2294 u76 76) u100 100),(R u69 Z4256 69),(R Z5487 u109 109)⟩,⟨⟨Z1182,(R (R Z6861 u68 68) u116 116),Z1182,Z1182⟩,Z2669,(R (R u69 Z4712 69) u117 117),Z5623⟩,⟨⟨Z1568,(R (R Z7533 u95 95) u101 101),Z1568,Z1568⟩,(R u57 Z3019 57),(R Z5127 u100 100),(R Z5767 u109 109)⟩⟩,⟨⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R Z6236 u77 77),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,Z2052,Z3829,Z5418⟩,⟨⟨Z943,(R Z6664 u101 101),Z943,Z943⟩,Z2402,(R u69 Z4344 69),(R Z5513 u109 109)⟩,⟨⟨(R u57 Z1242 57),(R (R Z6928 u70 70) u77 77),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2685,(R Z4954 u100 100),Z5652⟩,⟨⟨(R (R Z1759 u97 97) u100 100),(R (R Z7774 u95 95) u116 116),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R (R Z3233 u61 61) u64 64),Z5180,(R Z5821 u109 109)⟩⟩,⟨⟨⟨(R u28 (R u12 Z566 12) 28),(R Z6316 u95 95),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,Z2186,(R u69 Z4052 69),Z5438⟩,⟨⟨Z989,(R Z6761 u68 68),Z989,Z989⟩,(R (R Z2503 u110 110) u128 128),(R u69 Z4460 69),(R Z5561 u109 109)⟩,⟨⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z7056 u77 77) u85 85),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,Z2836,Z4985,(R (R (R Z5683 u100 100) u109 109) u117 117)⟩,⟨⟨Z1819,(R Z7825 u116 116),Z1819,Z1819⟩,Z3382,Z5236,(R Z5858 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),(R Z6004 u68 68),(R u12 Z161 12),(R u12 Z161 12)⟩,Z1879,Z3546,(R Z5319 u109 109)⟩,⟨⟨(R u7 Z716 7),(R Z6476 u85 85),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u12 Z2257 12),(R u69 Z4180 69),Z5467⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z6820 u68 68) u85 85) u95 95),(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,Z2632,(R (R u69 Z4592 69) u109 109),Z5606⟩,⟨⟨(R u28 (R u12 Z1414 12) 28),(R Z7285 u116 116),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,(R u121 Z2950 121),Z5075,Z5715⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6100 u70 70),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1986 7),Z3716,(R Z5374 u109 109)⟩,⟨⟨Z882,(R Z6588 u95 95),Z882,Z882⟩,Z2310,(R (R u69 Z4284 69) u109 109),Z5498⟩,⟨⟨Z1203,(R (R Z6867 u68 68) u116 116),Z1203,Z1203⟩,Z2673,Z4906,(R Z5630 u109 109)⟩,⟨⟨(R u28 Z1612 28),(R Z7632 u116 116),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u57 Z3029 57),(R Z5136 u100 100),Z5777⟩⟩,⟨⟨⟨(R u12 Z551 12),(R Z6252 u77 77),(R u12 Z551 12),(R u12 Z551 12)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3858,Z5425⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z6684 u116 116),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,Z2427,(R (R u69 Z4376 69) u100 100),(R Z5521 u100 100)⟩,⟨⟨(R u121 Z1274 121),(R (R (R Z6973 u70 70) u85 85) u95 95),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2744 u54 54) u61 61),Z4959,(R Z5661 u100 100)⟩,⟨⟨Z1765,(R (R Z7789 u95 95) u116 116),Z1765,Z1765⟩,Z3318,Z5206,(R (R Z5828 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z620 u5 5),Z6340,(R Z620 u5 5),(R Z620 u5 5)⟩,Z2212,(R (R u69 Z4076 69) u100 100),Z5442⟩,⟨⟨(R (R (R Z1021 u68 68) u92 92) u116 116),(R (R Z6772 u68 68) u77 77),(R (R (R Z1021 u68 68) u92 92) u116 116),(R (R (R Z1021 u68 68) u92 92) u116 116)⟩,(R u57 Z2509 57),(R (R u69 Z4480 69) u100 100),(R Z5565 u109 109)⟩,⟨⟨(R (R Z1393 u95 95) u123 123),(R Z7083 u85 85),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R (R Z2873 u87 87) u117 117),(R Z4992 u100 100),(R Z5691 u100 100)⟩,⟨⟨Z1823,(R Z7844 u116 116),Z1823,Z1823⟩,Z3388,Z5266,(R Z5865 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5871 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1828,Z3446,Z5276⟩,⟨⟨Z653,Z6424,Z653,Z653⟩,Z2230,(R u69 Z4100 69),(R Z5456 u109 109)⟩,⟨⟨Z1038,(R Z6793 u68 68),Z1038,Z1038⟩,Z2560,(R (R u69 Z4504 69) u100 100),(R Z5582 u117 117)⟩,⟨⟨(R u28 Z1401 28),(R Z7193 u95 95),(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2888,(R Z5029 u109 109),(R (R Z5698 u100 100) u117 117)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6024 u68 68) u116 116),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1897 u5 5),Z3620,Z5342⟩,⟨⟨Z758,(R Z6500 u95 95),Z758,Z758⟩,Z2269,(R u69 Z4204 69),Z5472⟩,⟨⟨(R u7 Z1137 7),(R (R Z6837 u68 68) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2660 u116 116) u123 123),(R (R u69 Z4640 69) u109 109),Z5612⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R (R Z7344 u77 77) u95 95),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2962 121),Z5092,(R Z5748 u117 117)⟩⟩,⟨⟨⟨Z485,Z6192,Z485,Z485⟩,(R u7 Z1995 7),Z3780,(R Z5395 u109 109)⟩,⟨⟨Z908,Z6636,Z908,Z908⟩,(R u62 (R u46 Z2360 46) 62),(R u69 Z4308 69),(R Z5504 u117 117)⟩,⟨⟨Z1223,(R (R Z6879 u68 68) u116 116),Z1223,Z1223⟩,Z2678,Z4937,(R Z5643 u117 117)⟩,⟨⟨(R u1 Z1672 1),(R (R Z7656 u85 85) u95 95),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3120 u92 92) u123 123) u128 128),Z5150,(R Z5785 u117 117)⟩⟩,⟨⟨⟨(R u28 (R u12 Z556 12) 28),(R Z6280 u77 77),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,(R u57 Z2095 57),Z3866,(R Z5431 u100 100)⟩,⟨⟨(R u28 Z978 28),(R Z6731 u68 68),(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R (R Z2453 u79 79) u103 103) u109 109),(R u69 Z4412 69),Z5542⟩,⟨⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z7003 u70 70) u95 95) u101 101),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u126 Z2816 126),Z4966,(R Z5669 u100 100)⟩,⟨⟨Z1790,(R Z7801 u116 116),Z1790,Z1790⟩,Z3335,(R Z5218 u117 117),(R (R Z5833 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5968 u68 68) u77 77),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1832,Z3501,(R Z5299 u117 117)⟩,⟨⟨Z663,Z6440,Z663,Z663⟩,(R u12 Z2246 12),(R u69 Z4116 69),(R Z5460 u117 117)⟩,⟨⟨Z1076,(R (R Z6806 u68 68) u85 85),Z1076,Z1076⟩,(R (R Z2586 u54 54) u58 58),(R (R u69 Z4524 69) u109 109),(R Z5588 u100 100)⟩,⟨⟨(R u28 (R u12 Z1406 12) 28),(R (R Z7236 u85 85) u116 116),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,Z2914,(R Z5038 u117 117),(R (R Z5702 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6056 u70 70) u85 85),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1937,Z3663,(R Z5354 u100 100)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z6520,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,(R (R Z2290 u76 76) u100 100),(R (R u69 Z4240 69) u117 117),(R Z5482 u109 109)⟩,⟨⟨(R u7 Z1146 7),(R Z6856 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2665 u123 123),(R u69 Z4684 69),(R Z5617 u109 109)⟩,⟨⟨Z1557,(R (R Z7510 u85 85) u116 116),Z1557,Z1557⟩,(R u126 (R u121 Z2996 121) 126),Z5117,(R Z5763 u109 109)⟩⟩,⟨⟨⟨(R (R Z492 u66 66) u76 76),Z6216,(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,Z2041,Z3805,Z5410⟩,⟨⟨Z938,Z6652,Z938,Z938⟩,(R u62 (R u46 Z2367 46) 62),(R u69 Z4320 69),Z5508⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R Z6897 u70 70),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,Z2682,(R Z4944 u109 109),(R Z5648 u117 117)⟩,⟨⟨Z1726,(R (R Z7699 u95 95) u101 101),Z1726,Z1726⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z5171 u109 109),Z5805⟩⟩,⟨⟨⟨(R u28 (R u12 Z563 12) 28),Z6300,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,Z2177,Z3881,(R Z5435 u109 109)⟩,⟨⟨(R u28 Z985 28),(R Z6749 u68 68),(R u28 Z985 28),(R u28 Z985 28)⟩,Z2489,(R (R u69 Z4440 69) u109 109),Z5550⟩,⟨⟨(R u28 Z1346 28),Z7049,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2826,Z4981,(R Z5678 u100 100)⟩,⟨⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z7817 u116 116),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,Z3373,(R Z5227 u109 109),Z5854⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5988 u68 68),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1836,Z3527,(R Z5309 u117 117)⟩,⟨⟨(R (R (R Z704 u70 70) u94 94) u110 110),(R (R Z6460 u85 85) u95 95),(R (R (R Z704 u70 70) u94 94) u110 110),(R (R (R Z704 u70 70) u94 94) u110 110)⟩,(R u12 Z2252 12),(R (R u69 Z4144 69) u100 100),Z5464⟩,⟨⟨Z1088,(R (R Z6816 u68 68) u116 116),Z1088,Z1088⟩,(R Z2610 u116 116),(R (R u69 Z4560 69) u109 109),Z5601⟩,⟨⟨(R u28 (R u12 Z1410 12) 28),(R Z7270 u116 116),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,(R (R Z2930 u116 116) u128 128),(R Z5053 u117 117),(R Z5706 u100 100)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6084 u70 70),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1975 u70 70) u101 101) u110 110),Z3691,(R Z5365 u109 109)⟩,⟨⟨(R u1 Z823 1),(R Z6576 u95 95),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u46 Z2297 46),(R u69 Z4264 69),Z5488⟩,⟨⟨Z1195,(R Z6864 u68 68),Z1195,Z1195⟩,Z2670,(R (R u69 Z4716 69) u117 117),(R Z5625 u109 109)⟩,⟨⟨Z1569,(R (R Z7576 u85 85) u116 116),Z1569,Z1569⟩,(R u57 Z3020 57),(R Z5128 u100 100),(R Z5770 u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R Z6240 u77 77),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,Z2055,Z3830,Z5420⟩,⟨⟨Z952,(R (R Z6668 u101 101) u116 116),Z952,Z952⟩,Z2404,(R u69 Z4364 69),Z5515⟩,⟨⟨(R u57 Z1248 57),(R (R Z6934 u70 70) u85 85),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2686,Z4955,(R Z5653 u100 100)⟩,⟨⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R Z7780 u95 95) u116 116),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,(R (R Z3258 u123 123) u128 128),Z5181,(R Z5822 u109 109)⟩⟩,⟨⟨⟨Z602,Z6324,Z602,Z602⟩,(R Z2187 u110 110),(R u69 Z4060 69),(R Z5439 u117 117)⟩,⟨⟨(R u28 Z990 28),(R (R Z6762 u68 68) u116 116),(R u28 Z990 28),(R u28 Z990 28)⟩,(R (R Z2504 u110 110) u128 128),(R u69 Z4464 69),(R (R Z5562 u109 109) u117 117)⟩,⟨⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z7064 u77 77),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,Z2839,(R Z4987 u117 117),(R (R Z5684 u100 100) u109 109)⟩,⟨⟨Z1820,(R Z7828 u116 116),Z1820,Z1820⟩,Z3384,Z5237,(R Z5859 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z164,(R (R Z6008 u68 68) u101 101),Z164,Z164⟩,Z1885,Z3568,Z5320⟩,⟨⟨(R u7 Z719 7),(R Z6480 u85 85),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u12 Z2258 12),(R u69 Z4184 69),Z5468⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R (R Z6822 u68 68) u85 85),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,Z2651,(R (R u69 Z4624 69) u109 109),Z5607⟩,⟨⟨Z1447,(R Z7288 u116 116),Z1447,Z1447⟩,(R u121 Z2958 121),Z5085,(R Z5725 u109 109)⟩⟩,⟨⟨⟨Z440,(R Z6172 u77 77),Z440,Z440⟩,(R u7 Z1987 7),Z3754,Z5375⟩,⟨⟨Z885,(R Z6592 u95 95),Z885,Z885⟩,(R u62 (R u46 Z2351 46) 62),(R u69 Z4288 69),Z5500⟩,⟨⟨Z1205,(R (R (R Z6872 u68 68) u101 101) u116 116),Z1205,Z1205⟩,Z2674,Z4908,(R Z5631 u109 109)⟩,⟨⟨Z1614,(R (R Z7634 u85 85) u95 95),Z1614,Z1614⟩,(R u57 Z3031 57),Z5138,Z5778⟩⟩,⟨⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z6260 u77 77) u95 95),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3859,(R Z5427 u117 117)⟩,⟨⟨Z970,Z6688,Z970,Z970⟩,Z2433,(R u69 Z4380 69),(R (R Z5524 u100 100) u109 109)⟩,⟨⟨Z1288,(R (R (R Z6976 u70 70) u85 85) u101 101),Z1288,Z1288⟩,(R u126 Z2809 126),Z4960,(R Z5663 u100 100)⟩,⟨⟨Z1773,(R (R Z7792 u95 95) u116 116),Z1773,Z1773⟩,Z3319,Z5208,(R Z5829 u109 109)⟩⟩,⟨⟨⟨(R Z621 u5 5),Z6348,(R Z621 u5 5),(R Z621 u5 5)⟩,Z2220,(R u69 Z4080 69),(R (R Z5446 u100 100) u109 109)⟩,⟨⟨(R (R (R Z1022 u68 68) u92 92) u116 116),(R (R Z6784 u68 68) u95 95),(R (R (R Z1022 u68 68) u92 92) u116 116),(R (R (R Z1022 u68 68) u92 92) u116 116)⟩,(R u57 Z2512 57),(R (R (R u69 Z4484 69) u100 100) u109 109),Z5575⟩,⟨⟨(R u28 Z1395 28),(R Z7086 u95 95),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z4994 u100 100) u109 109),(R Z5693 u100 100)⟩,⟨⟨Z1824,(R Z7846 u116 116),Z1824,Z1824⟩,Z3390,(R Z5269 u109 109),Z5866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14590 ok14590)
