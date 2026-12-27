import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s38731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162431) (lf 972891879862042662) (lf 90117)) (node (lf 87046200935750735069642768) (lf 1080992562758418538) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 8486457135990288580660) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 7453160220494521352200) (lf 15772442787) (lf 15772442787))) (node (node (lf 42333143932933) (lf 3506547) (lf 42333143932933) (lf 42333143932933)) (node (lf 26940786647049) (lf 8634103130781108699160) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 7896161328929044070458) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 972891877848776712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 1116985075893731368) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 8634103132980131954716) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 8855392030659290234956) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 1071938082556821524) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 15301959780) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841255) (lf 131952938975276) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 8855446081551400173658) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211535) (lf 118760006991898) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3293515) (lf 999917875941326890) (lf 1204359)) (node (lf 2885984291) (lf 8486258962213521129496) (lf 2885984291) (lf 2885984291)) (node (lf 6912860231) (lf 8486511179185817124916) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 7305631303900850290696) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 7822230220953321111580) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 123158993305676) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 7674512144379207122956) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516071190675) (lf 12080021515) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 102265856147496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 8634112166567665778764) (lf 52232641372183) (lf 52232641372183)) (node (lf 991351) (lf 7674728321559367811092) (lf 991351) (lf 991351))) (node (node (lf 972865490711134344) (lf 981896878281670732) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3691323417) (lf 8634040091381441675308) (lf 3691323417) (lf 3691323417)) (node (lf 53332690034775) (lf 8855491120846208843872) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 7674701306558673305632) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 972886383914434622) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 100065759117336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 663621) (lf 116560447045686) (lf 663621) (lf 663621)) (node (lf 9076870067985174806694) (lf 972868788104249352) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 1008889888475185176) (lf 1433739) (lf 1433739)) (node (lf 129205167055019) (lf 123155772080156) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192783) (lf 125358687682646) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 6272613637970259607564) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822122132367603810436) (lf 12214951990) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 7896161319033439420456) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 8634058127770183745620) (lf 135804653068439) (lf 135804653068439)) (node (lf 991351) (lf 972868789043773462) (lf 991351) (lf 991351))) (node (node (lf 85837127663781805736280084) (lf 1080980468130512980) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911276715) (lf 8855473077860397006892) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708973726) (lf 936836691275677728) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211559) (lf 999890383049900068) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001391241) (lf 3457383) (lf 972891882009526342) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 8265060162915189489688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058124478226456714) (lf 8634103147273783115830) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 991345) (lf 7305766411889671651336) (lf 991345) (lf 991345))) (node (node (lf 5435957257) (lf 1026906486276390940) (lf 5435957257) (lf 5435957257)) (node (lf 90673421238059478307602444) (lf 8634031075386093895708) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8855446076609906966672) (lf 126459138850916) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856716849) (lf 7674701295563557027852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985504407) (lf 1080966174479351866) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187621) (lf 98967589650476) (lf 3557187621) (lf 3557187621)) (node (lf 136903762026649) (lf 8412697199984778100822) (lf 136903762026649) (lf 136903762026649)) (node (lf 1974497) (lf 891800691847462938) (lf 1974497) (lf 1974497))) (node (node (lf 6375596059) (lf 1026943869671735392) (lf 6375596059) (lf 6375596059)) (node (lf 4228309023) (lf 116560312827956) (lf 4228309023) (lf 4228309023)) (node (lf 123710025113761) (lf 630578717038575624) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 7305676356389798494246) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 7010555475006696325162) (lf 548871)) (node (lf 88521223381137) (lf 6346382606463792283672) (lf 88521223381137) (lf 88521223381137)) (node (lf 6778691653) (lf 8043744285419708792884) (lf 6778691653) (lf 6778691653)) (node (lf 6778806309) (lf 720650709317664776) (lf 6778806309) (lf 6778806309))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 8855491081263790243864) (lf 2751766537) (lf 2751766537)) (node (lf 936861435992506508) (lf 9150548933142830039098) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857656139946) (lf 8781650052977196253192) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013707411) (lf 11543863340) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 9150620974244193681436) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 8265123241897275113548) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023651) (lf 6493974571253223391252) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 15704580202) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 8486421102795223040044) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244874) (lf 9150612001129799385178) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 118760409694234) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3457357) (lf 7305793455477668479024) (lf 1335443)) (node (lf 12013854883) (lf 7822194189957278826520) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8634103146174271488052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 8191075019440519381000) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 774702708119928856) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 8633886960198017777692) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 131955086458956) (lf 14027448519) (lf 14027448519)) (node (lf 7584211051) (lf 720652908340920332) (lf 7584211051) (lf 7584211051))) (node (node (lf 117110136283283) (lf 954862086377865268) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 116559507521576) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248573974) (lf 9150639015030982262860) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974903) (lf 8191291198819703324692) (lf 974903) (lf 974903))) (node (node (lf 50031738724379) (lf 1053954472319729740) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120606761) (lf 8486484153190006341676) (lf 8120606761) (lf 8120606761)) (node (lf 6376087639) (lf 8855473108646722584676) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 7674728328156437577760) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3539291) (lf 8781560010671462629438) (lf 188423)) (node (lf 88859811120682653817520134) (lf 9150422813661565763608) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 125356540198966) (lf 1663051) (lf 1663051)) (node (lf 6913040425) (lf 7010528434717234380808) (lf 6913040425) (lf 6913040425))) (node (node (lf 1695879) (lf 1080947482513244184) (lf 1695879) (lf 1695879)) (node (lf 8633913991695816810634) (lf 131951865233436) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7584096337) (lf 136353804124246) (lf 7584096337) (lf 7584096337)) (node (lf 131407411994831) (lf 855760899175383052) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7822230220957885309060) (lf 963870385144250422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282405043) (lf 8634040089182418419752) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 8634085149367948017748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958525) (lf 7305793441184017317910) (lf 958525) (lf 958525))) (node (node (lf 87971467526284) (lf 1026938372113596502) (lf 87971467526284) (lf 87971467526284)) (node (lf 12550815914) (lf 9150666019036560490540) (lf 12550815914) (lf 12550815914)) (node (lf 1843297) (lf 936853183950094398) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 855780690384781348) (lf 3326247) (lf 3326247)))) (node (node (node (lf 756688309476966532) (lf 3441003) (lf 8191291228506517274698) (lf 756688309476966532)) (node (lf 8486322024707295297670) (lf 8043735262827291246616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 9150639002936354357302) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 7453367386077380771848) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 1080949681804935196) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470540) (lf 9150548916650155622428) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839167571) (lf 128658296356966) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 8191264172823892541452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782145171) (lf 14227767307) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557072917) (lf 8633895976193365557292) (lf 3557072917) (lf 3557072917)) (node (lf 1117012018962530456) (lf 8634085150467459645526) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3219847) (lf 122052099211290) (lf 3219847) (lf 3219847))) (node (node (lf 10805829783) (lf 1080987065200279648) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 125356405981236) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101272225) (lf 8190984947447971807240) (lf 15101272225) (lf 15101272225)) (node (lf 3424565) (lf 8191147093527231856678) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 972881984525680682) (lf 286739)) (node (lf 725166411895472272) (lf 8043483061248158040088) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125907840311429) (lf 9150548929844295155764) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369781444) (lf 891787497707880456) (lf 15369781444) (lf 15369781444))) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 335881) (lf 7822176177757792567324) (lf 335881) (lf 335881)) (node (lf 1695823) (lf 8855464078357723643962) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 666609713080860684) (lf 7584194667) (lf 7584194667))) (node (node (lf 945853788350218387) (lf 1026915282369413164) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16040452267) (lf 94569274638376) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 8412724216084984234060) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 972865490374623252) (lf 1859763) (lf 1859763))) (node (node (lf 119307280507017) (lf 16107233392) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161190) (lf 8412670155297269645356) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241869853) (lf 9150666044325327929434) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 999910174259494938) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 972891880533131312) (lf 2483101701)) (node (lf 1017911383730471075) (lf 9150359763266782461976) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 126458200121478) (lf 8855473082258443518004) (lf 126458200121478) (lf 126458200121478)) (node (lf 135805726941351) (lf 936823494652755976) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647215) (lf 837753102903230488) (lf 647215) (lf 647215)) (node (lf 90068884532267569981440010) (lf 8633895967397272535068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 123159530176596) (lf 14966972619) (lf 14966972619)) (node (lf 7449960551) (lf 792710503452590092) (lf 7449960551) (lf 7449960551))) (node (node (lf 99516071190661) (lf 1035926879670681652) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030833297) (lf 125355600674856) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 8412679184486756958292) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130791) (lf 7010483406417541988374) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 963886877818667092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1405189058061467672) (lf 8486511174787770613804) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 123710025195727) (lf 9150666049822886068324) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 972891879459389472) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3408225) (lf 8781650082664010203198) (lf 1237127)) (node (lf 100616656707747) (lf 119856968712216) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291233317385855918090) (lf 136351656640566) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 991335) (lf 8781415865796572561416) (lf 991335) (lf 991335))) (node (node (lf 7600842271574581133446) (lf 837755301926486044) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 8486421093999130017820) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 128657491050586) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 7010528436916257636364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832447000599) (lf 12482723851) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 8486529186987256873000) (lf 12550856883) (lf 12550856883)) (node (lf 123709622509781) (lf 8634103163766457532500) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711431637323710524) (lf 8191246163922941165590) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 87971467526284) (lf 1080981567642140758) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094124061) (lf 8855256909476329340980) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457348688) (lf 118761215402064) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260715) (lf 118760006991908) (lf 3260715) (lf 3260715)))) (node (node (node (lf 221195) (lf 3285391) (lf 999917878491463760) (lf 221195)) (node (lf 22542605918217) (lf 8043744270026546003992) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 119859250413626) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 8781532959386884407304) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 11274616839) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 8855419025868775440412) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 136355146301546) (lf 14430150867) (lf 14430150867)) (node (lf 16174948529) (lf 5903633724897170210836) (lf 16174948529) (lf 16174948529))) (node (node (lf 7896026202252887867526) (lf 14630469643) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148162708) (lf 112161729380396) (lf 12148162708) (lf 12148162708)) (node (lf 52233044189267) (lf 8855464093750886432854) (lf 52233044189267) (lf 52233044189267)) (node (lf 3211529) (lf 792726996127137818) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 1080989262411497479) (lf 14966579351) (lf 14966579351)) (node (lf 105015575691422) (lf 136351522422836) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 5903624711100845686792) (lf 6913040483) (lf 6913040483)) (node (lf 3277113) (lf 7305793449980110340134) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 8781541985277836836906) (lf 1138821)) (node (lf 1008894837821472912) (lf 6715371531134182948888) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125358017388676) (lf 8634058110177997701172) (lf 125358017388676) (lf 125358017388676)) (node (lf 1876164) (lf 999873890375385096) (lf 1876164) (lf 1876164))) (node (node (lf 112711552835717) (lf 3359103) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768366002312) (lf 7822194192156302082076) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449747535) (lf 9150666026733141884986) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 7010429357724455305228) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801155093) (lf 1116987274916986924) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 8043591156435308150824) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 9150593979034708475980) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958565) (lf 882786895388770324) (lf 958565) (lf 958565))) (node (node (lf 119307817394313) (lf 16644104312) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653868811560468630) (lf 9150539918246993887276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 9150612004428334268512) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 130856380121114) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 7305793463174249873470) (lf 9463472261)) (node (lf 55528894308389) (lf 8412526029114077249560) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294601) (lf 9150666023434607001652) (lf 4765294601) (lf 4765294601)) (node (lf 1108016365720846502) (lf 7231871349203642138632) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302673) (lf 10201686040) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 112160655638556) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 131955623329876) (lf 16040845519) (lf 16040845519)) (node (lf 7449927759) (lf 999876089398640652) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670533) (lf 1080962875944468532) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855234388183685070992) (lf 136350717116456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631495) (lf 9150548947436481200212) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 8191075027137100775446) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 1026937272601968724) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834534455804051498) (lf 8634103141776224976940) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610245099727) (lf 9150666053121420951658) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 792724797103849508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2751668233) (lf 3375461) (lf 972891881875308612) (lf 2751668233)) (node (lf 127005875314855) (lf 128653061865496) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314784459) (lf 8486421108292781178934) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584129065) (lf 7674638242969750470664) (lf 7584129065) (lf 7584129065))) (node (node (lf 3288473613) (lf 918820095219302428) (lf 3288473613) (lf 3288473613)) (node (lf 59926672416805) (lf 8043735265026314502172) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353681) (lf 126458870415456) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 8191120057635816423436) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 981886982677020730) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 8855473075661373751336) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509721) (lf 9150621005030519259220) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640521278) (lf 87963346403354) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 4228128799) (lf 1035947770391609434) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 8412553066105004310580) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 5460866824533992112136) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506477) (lf 118761215098916) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 2751782921) (lf 8486484142194890063896) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114947084) (lf 128655343566906) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535279146) (lf 8191246156226359771144) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14027071633) (lf 963862688562855976) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 8634085118581622439964) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 8265096220299510841420) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 765693303332225044) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 15033524320) (lf 1677910037) (lf 1677910037)) (node (lf 4228309015) (lf 123156845821996) (lf 4228309015) (lf 4228309015)) (node (lf 12765570287955625000986) (lf 9150639020528540401750) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178765) (lf 1071950177184858138) (lf 3178765) (lf 3178765))) (node (node (lf 18143888220177) (lf 1053968765970890854) (lf 18143888220177) (lf 18143888220177)) (node (lf 5033746499) (lf 9150503893848021368884) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 6272568599774962565128) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 7674737338654227218470) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 999917875672891430) (lf 155653)) (node (lf 10625756950164884619280) (lf 1117021359509012586) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5704818755) (lf 8634031088580233429044) (lf 5704818755) (lf 5704818755)) (node (lf 1053968771944571042) (lf 7674521149379438624776) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670245) (lf 8855464059666025971736) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 8265096210403906191418) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 8191291192222633558024) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 837764098019508268) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 8855464061865049227292) (lf 7449600047) (lf 7449600047)) (node (lf 51132995510293) (lf 9150539935839179931724) (lf 51132995510293) (lf 51132995510293)) (node (lf 811059) (lf 720657306655916052) (lf 811059) (lf 811059))) (node (node (lf 1677893641) (lf 15436144742) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841239) (lf 136350985551916) (lf 105015642841239) (lf 105015642841239)) (node (lf 14899962066) (lf 9150593986731289870426) (lf 14899962066) (lf 14899962066)) (node (lf 3244303) (lf 999903577189629978) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3342667) (lf 1071975469979385898) (lf 1335431)) (node (lf 2886000675) (lf 8633832914803465977880) (lf 2886000675) (lf 2886000675)) (node (lf 6912925767) (lf 8634085131775761973300) (lf 6912925767) (lf 6912925767)) (node (lf 6912794663) (lf 7453205256490795139080) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827026571307) (lf 8043591149838238384156) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 125358016593996) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 972858892767887372) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235091) (lf 12080734260) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795094032) (lf 7822257249148155150376) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65426780905495) (lf 8855473095452583051340) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 7674755343157132083220) (lf 8121147479) (lf 8121147479))) (node (node (lf 972865490711117960) (lf 1008918476045942860) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8120623145) (lf 8855401020266358947884) (lf 8120623145) (lf 8120623145)) (node (lf 6510338139) (lf 9150639026026098540640) (lf 6510338139) (lf 6510338139)) (node (lf 3375389) (lf 972881983854592032) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 8191246185913173721150) (lf 13221666949)) (node (lf 1368103) (lf 8412535036313332006936) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 117659958689846) (lf 5436383241) (lf 5436383241)) (node (lf 7584145509) (lf 8191102041038283653128) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695883) (lf 1008889888743620632) (lf 1695883) (lf 1695883)) (node (lf 129205167022243) (lf 125354795368476) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510223437) (lf 126458199326806) (lf 6510223437) (lf 6510223437)) (node (lf 132507192090799) (lf 7010483400919983849484) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957885309074) (lf 954863185621057590) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421747) (lf 8043735271623384268840) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 8855419056655101018196) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130777) (lf 972874286601994262) (lf 16712130777) (lf 16712130777))) (node (node (lf 85837127663781805736280076) (lf 1117009265149542484) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104466155454634) (lf 9150620983040286703660) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708908190) (lf 118757994176544) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 855777391849848868) (lf 3227943) (lf 3227943)))) (node (node (node (lf 6198790635083801870468) (lf 3342697) (lf 8781587036667273412678) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 8412634115505134338072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173263995018) (lf 9150611981338590085174) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 925737) (lf 7674701293364533772296) (lf 925737) (lf 925737))) (node (node (lf 3288604689) (lf 1035913685531148316) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 8855392004271011168284) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670224) (lf 128658162139236) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584194641) (lf 972881982512414732) (lf 7584194641) (lf 7584194641))) (node (node (lf 118209782161559) (lf 13690830859) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187605) (lf 7822230229749414133804) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930329) (lf 8634058128869695373398) (lf 136904298930329) (lf 136904298930329)) (node (lf 16644964576) (lf 909815090625380378) (lf 16644964576) (lf 16644964576))) (node (node (lf 4228112407) (lf 1035951068926492768) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 117659824472116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321377) (lf 6272523563778688778248) (lf 15101321377) (lf 15101321377)) (node (lf 3260721) (lf 8781415882289246978086) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7305703380186586021930) (lf 155659)) (node (lf 123705863938201) (lf 6641530511643681980440) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042086981) (lf 8265105214304626065460) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 747672307484540936) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288670217) (lf 9150638986443679940632) (lf 3288670217) (lf 3288670217)) (node (lf 114362968260748) (lf 8855446063959214129210) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857655943338) (lf 5534689831825006821388) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161191059) (lf 963864887586111532) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 8855491083462813499420) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 8634058123372137234508) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 7010483405318030360596) (lf 2023635) (lf 2023635))) (node (node (lf 119307280507029) (lf 15704342539) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322647) (lf 8633995055385167888428) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321755) (lf 9150621008329054142554) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 118760543928346) (lf 3227925) (lf 3227925)))) (node (node (node (lf 729663413244969092) (lf 3490125) (lf 7674728336952530599984) (lf 729663413244969092)) (node (lf 15235080355) (lf 8412490000317058220056) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 8855464075059188760628) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 747672307484622856) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253963) (lf 810731504870522904) (lf 253963) (lf 253963)) (node (lf 90067113590792198824411146) (lf 8855247889082935050268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 136353133035596) (lf 14966989007) (lf 14966989007)) (node (lf 7584211047) (lf 76968230076428) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321931657349) (lf 981883684142137396) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030849705) (lf 117659019165736) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748167) (lf 9150666036628746534988) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 8781587009179482718228) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 1080976070084001868) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120606745) (lf 8634058105779951190060) (lf 8120606745) (lf 8120606745)) (node (lf 6376087631) (lf 9150621013826612281444) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 7453376406470775062560) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3318163) (lf 972891881472655422) (lf 319495)) (node (lf 88859811120685952419553286) (lf 112160387203096) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 126456051843126) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098343) (lf 7305676339897124077576) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433759) (lf 774704907143184412) (lf 1433759) (lf 1433759)) (node (lf 8633913990596238000266) (lf 136349911810076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223377) (lf 123159932829786) (lf 6510223377) (lf 6510223377)) (node (lf 131407411994799) (lf 891789696731217932) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 981884783653765174) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 8855401018067335692328) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 8855446078252865290324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 893021) (lf 7674728322658879438870) (lf 893021) (lf 893021))) (node (node (lf 10738704532) (lf 1035945571099918422) (lf 10738704532) (lf 10738704532)) (node (lf 104466155454634) (lf 100067638165556) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690051153) (lf 118760007442494) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162411) (lf 891809487940616228) (lf 3162411) (lf 3162411)))) (node (node (node (lf 756688309946753158) (lf 3457387) (lf 999917878088810570) (lf 756688309946753158)) (node (lf 1384489) (lf 8412670144302153367576) (lf 1384489) (lf 1384489)) (node (lf 51132727140427) (lf 9150666024534118629430) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030211084387) (lf 7674728314962298044424) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 10805715085) (lf 1116978478823964700) (lf 10805715085) (lf 10805715085)) (node (lf 11611226252) (lf 8265123215508996046876) (lf 11611226252) (lf 11611226252)) (node (lf 6107603027) (lf 131956831289446) (lf 6107603027) (lf 6107603027)) (node (lf 16175194321) (lf 8191291194421656813580) (lf 16175194321) (lf 16175194321))) (node (node (lf 118209782210711) (lf 14228217940) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025196665124454420) (lf 9150404810258172526636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454570648) (lf 8855446079352376918102) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3252619) (lf 891803990382395418) (lf 3252619) (lf 3252619))) (node (node (lf 12819112095) (lf 1117015862219309152) (lf 12819112095) (lf 12819112095)) (node (lf 105015844192430) (lf 126455917625396) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101206689) (lf 8781280757807751200776) (lf 15101206689) (lf 15101206689)) (node (lf 3473717) (lf 7305766428382346068006) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 8781505956480817807402) (lf 548883)) (node (lf 8264866511433774596240) (lf 8412417942723020161048) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377182341) (lf 8265123228703135580212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876194) (lf 909801896485797896) (lf 1876194) (lf 1876194))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121824393) (lf 8264898035527627112476) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465227) (lf 9150620990736868098106) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 6124985642184786214924) (lf 7315742821) (lf 7315742821))) (node (node (lf 1220629) (lf 1053936879865249836) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 9150359772062875484200) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 8486511192379956658252) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 8191075026037589147668) (lf 1728691) (lf 1728691))) (node (node (lf 88520954912905) (lf 16107044875) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161174) (lf 8486457131592242069548) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321749) (lf 8486529217773582450784) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 118761215098906) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 999917876343980080) (lf 1409392645)) (node (lf 29140078338083) (lf 98966247473176) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035945575865442438) (lf 9150620987438333214772) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143297191) (lf 118756382900232) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590002182) (lf 10200743943) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96218878664867) (lf 102265050841116) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 125358553464916) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833871) (lf 855760899175301132) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117108257235077) (lf 1053941277911760948) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030800529) (lf 126455112319016) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610110881943) (lf 8486466160781729382484) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 7231844335302459260950) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 981901276328181844) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 8634085127377715462188) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 8855491124144743727206) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 999917875270238240) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3440993) (lf 7674737355146901635140) (lf 1368199)) (node (lf 127004935774371) (lf 123155503644696) (lf 127004935774371) (lf 127004935774371)) (node (lf 99740291233317385788735498) (lf 7822338321638029361206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 843817) (lf 7231916385199915925512) (lf 843817) (lf 843817))) (node (node (lf 1187857) (lf 10470088732) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 8633995046589074866204) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 131956025983066) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913600174) (lf 7305676342096147333132) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 84022336846697872777953286) (lf 12483387450) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 8634103139577201721384) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 8855464092651374805076) (lf 136903762043093) (lf 136903762043093)) (node (lf 7449862207) (lf 972891878788300822) (lf 7449862207) (lf 7449862207))) (node (node (lf 1302559) (lf 1117010364661170262) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 9150404814656219037748) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348640) (lf 999913474338046032) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309867) (lf 936856480001851428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 352267) (lf 3309935) (lf 1071975472529522768) (lf 352267)) (node (lf 3288670247) (lf 8265105198911463276568) (lf 3288670247) (lf 3288670247)) (node (lf 59928820162573) (lf 123157785346106) (lf 59928820162573) (lf 59928820162573)) (node (lf 58830516477995) (lf 7453376393276635529224) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456905) (lf 11275395112) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 9150566931048665137180) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 136355548954736) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 7010438369321756573716) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7896026205551489900678) (lf 14630871130) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482900) (lf 116559775957036) (lf 1482900) (lf 1482900)) (node (lf 51133398212635) (lf 8855473100950141190230) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 936842186350477338) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 1080989262411497483) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 7822338320538517733428) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 7010429355525432049672) (lf 7181475939) (lf 7181475939)) (node (lf 3309881) (lf 7674728331454972461094) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 972891880130478122) (lf 1204357)) (node (lf 1008894837687255184) (lf 92369177608216) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125358554259588) (lf 8855419039062914973748) (lf 125358554259588) (lf 125358554259588)) (node (lf 1892455) (lf 1071931485487054856) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 11342758024) (lf 8633850931400998748188) (lf 11342758024) (lf 11342758024)) (node (lf 5302214727) (lf 116561923440716) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637))) (node (node (lf 46732801187861) (lf 819754097556504628) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 9150395800859894513704) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112082825364) (lf 8634103159368411021388) (lf 117112082825364) (lf 117112082825364)) (node (lf 958549) (lf 891794094777729044) (lf 958549) (lf 958549))) (node (node (lf 720660063086346376) (lf 16643981323) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691421737) (lf 8043744281021662281772) (lf 3691421737) (lf 3691421737)) (node (lf 6241820701) (lf 8634112177562782056544) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 1071978764487606298) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 7674728344649111994430) (lf 10000343173)) (node (lf 29140078338053) (lf 8633886957998994522136) (lf 29140078338053) (lf 29140078338053)) (node (lf 663623) (lf 8633913996089433210934) (lf 663623) (lf 663623)) (node (lf 1071983720075411622) (lf 7305658325498614562824) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433745) (lf 918817896196046872) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 116558702215196) (lf 129204227498147) (lf 129204227498147)) (node (lf 8781650092566125297862) (lf 136353669906516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 1071933684510310412) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136348821) (lf 1116991672963498036) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080961229026328720) (lf 8265060171711282511912) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976631447) (lf 8265123246295321624660) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 747680004066017302) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888187405) (lf 1035944471856726100) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584834534455804051482) (lf 8855464070661142249516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245099679) (lf 666609718516678668) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227941) (lf 855775192826560548) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79790579942186610048679940) (lf 3424613) (lf 8191291225207982391364) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 131951596797976) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314800843) (lf 9150503894947532996662) (lf 129207314800843) (lf 129207314800843)) (node (lf 991333) (lf 972874285662470152) (lf 991333) (lf 991333))) (node (node (lf 5435957261) (lf 954848892238331932) (lf 5435957261) (lf 5435957261)) (node (lf 90673421238059478307651620) (lf 8265096193911231774748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1080987069898670284) (lf 128657893703776) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584211053) (lf 7010555458514021908492) (lf 7584211053) (lf 7584211053))) (node (node (lf 87421443301523) (lf 1008908580441292858) (lf 87421443301523) (lf 87421443301523)) (node (lf 6863008549520194945170) (lf 9150620980841263448104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136903762043033) (lf 8855491114249139077204) (lf 136903762043033) (lf 136903762043033)) (node (lf 210014103650366) (lf 747685501624123418) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6375612447) (lf 1053962168901124186) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148511) (lf 8633913994989921583156) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321433) (lf 5534653800828964536328) (lf 15101321433) (lf 15101321433)) (node (lf 3522861) (lf 122060286967844) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1663115) (lf 3359091) (lf 1663115) (lf 1663115)) (node (lf 335911) (lf 8855446045267516456984) (lf 335911) (lf 335911)) (node (lf 100344827939107644646129676) (lf 131953878499386) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355929156955920744490) (lf 8781541966586139164680) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 14027202705) (lf 1053934681110429736) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 8855446047466539712540) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 8412670172889455689804) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 855765297221812244) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 15301640199) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691307031) (lf 125355869110316) (lf 3691307031) (lf 3691307031)) (node (lf 12765570287955624935450) (lf 9150666042126304673878) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195149) (lf 118759067353114) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 1080990363466727526) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570617411) (lf 8043735278220454035508) (lf 5570617411) (lf 5570617411)) (node (lf 15369789603) (lf 7010438362724686807048) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 8191246172719034187814) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 1071975469710950438) (lf 286725)) (node (lf 88521357631641) (lf 1117021359777448042) (lf 88521357631641) (lf 88521357631641)) (node (lf 5704884293) (lf 8855392017465150701620) (lf 5704884293) (lf 5704884293)) (node (lf 1876069) (lf 972859992011096072) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 9150611964845915668504) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 8412670162993851039802) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 999917873659625480) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 11543085063) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 9150611967044938924060) (lf 11879702699) (lf 11879702699)) (node (lf 12544308438262509879364) (lf 8265105227498765598796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 679987) (lf 6125039689778361270292) (lf 679987) (lf 679987))) (node (node (lf 2214797321) (lf 15435874315) (lf 2214797321) (lf 2214797321)) (node (lf 100617327796375) (lf 7822338316140471222316) (lf 100617327796375) (lf 100617327796375)) (node (lf 14899962058) (lf 8634103167064992415834) (lf 14899962058) (lf 14899962058)) (node (lf 3260687) (lf 1071961172301299738) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3375437) (lf 8781650071668893925418) (lf 1204363)) (node (lf 6644129827) (lf 6641602569237720039448) (lf 6644129827) (lf 6644129827)) (node (lf 56630687883331) (lf 8855446060660679245876) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 7674566185375712411656) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 8264952078723155656732) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 126457528238156) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8191020978444014092300) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 918833289358835764) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914660876304) (lf 8633913988392851816488) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104422856248672326) (lf 9150621000632472748108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 974951) (lf 8191264177221939052564) (lf 974951) (lf 974951))) (node (node (lf 32437673631771) (lf 1026932874555457612) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623129) (lf 9150548925446248644652) (lf 8120623129) (lf 8120623129)) (node (lf 6510338135) (lf 9150666047623862812768) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 8191210140623480274976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882786900221427845) (lf 3473755) (lf 8781541996272953114686) (lf 882786900221427845)) (node (lf 88858040197222780681601030) (lf 9150404799263056248856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565257) (lf 119858981978166) (lf 565257) (lf 565257)) (node (lf 8121016421) (lf 8781397851398063046664) (lf 8121016421) (lf 8121016421))) (node (node (lf 1302663) (lf 1026904287253135384) (lf 1302663) (lf 1302663)) (node (lf 6862972516324592599178) (lf 126454307012636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965261) (lf 128657222615126) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 7453205258689818394636) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7822230218758660702340) (lf 954863185889493046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 8265096200508301541416) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 8412724220483030745172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712122584) (lf 972881983183503382) (lf 16712122584) (lf 16712122584))) (node (node (lf 85837127663780156267462668) (lf 1008923973335646294) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12752216242) (lf 8855491092258906521644) (lf 12752216242) (lf 12752216242)) (node (lf 1008928926440472734) (lf 999887086058979360) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260711) (lf 891806189405683748) (lf 3260711) (lf 3260711)))) (node (node (node (lf 684626317392527492) (lf 3359083) (lf 999917877820375110) (lf 684626317392527492)) (node (lf 8486322021408760414342) (lf 8855355973274968883224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212746) (lf 9150620988537844842550) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 991273) (lf 972881982243979272) (lf 991273) (lf 991273))) (node (node (lf 5436088337) (lf 1053928084040663068) (lf 5436088337) (lf 5436088337)) (node (lf 96768634470540) (lf 9150539909450900865052) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080987069898653840) (lf 131956697071716) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584194609) (lf 7674728317161321299980) (lf 7584194609) (lf 7584194609))) (node (node (lf 100615985488019) (lf 13691347020) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074917) (lf 9150395803058917769260) (lf 4094074917) (lf 4094074917)) (node (lf 1117015867454570708) (lf 9150566962934502342742) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3187075) (lf 118757993480218) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 1053965467436007520) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 119858847760436) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101272273) (lf 6493884492663606050824) (lf 15101272273) (lf 15101272273)) (node (lf 3309873) (lf 7305703377987562766374) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 972874287944171562) (lf 286731)) (node (lf 123705863938193) (lf 85772107743256) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 8634040095779488186420) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 765686706262458376) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787525) (lf 3391869) (lf 112709673787525) (lf 112709673787525)) (node (lf 401449) (lf 9150666008041444212760) (lf 401449) (lf 401449)) (node (lf 112713499443340) (lf 9150593969139103825978) (lf 112713499443340) (lf 112713499443340)) (node (lf 129207784521898) (lf 666609712409772044) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12013723795) (lf 981879286095626284) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 9150638988642703196188) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509764628) (lf 8855419052257054507084) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023603) (lf 7453205263087864905748) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929289) (lf 15704612970) (lf 88520954929289) (lf 88520954929289)) (node (lf 135801968320663) (lf 8855355984270085161004) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869909) (lf 8855491117547673960538) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 999907975236206618) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3375445) (lf 972885283463266352) (lf 1089541)) (node (lf 12013887651) (lf 8633850929201975492632) (lf 12013887651) (lf 12013887651)) (node (lf 117661570228358) (lf 9150611980239078457396) (lf 117661570228358) (lf 117661570228358)) (node (lf 127008828350631) (lf 765686706262540296) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385055) (lf 810731505138958360) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 9150395794262824747036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 117661971955796) (lf 16040730831) (lf 16040730831)) (node (lf 7584211023) (lf 747674506507796492) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516339658901) (lf 1026919680147488820) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390276241) (lf 119858042454056) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441748119) (lf 8043744303011894837332) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 999917874464931860) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 1117004867103031372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120508441) (lf 9150566939844758159404) (lf 8120508441) (lf 8120508441)) (node (lf 105784551419033653416149022) (lf 8855491123045232099428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522845) (lf 7674737335355692335136) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3342687) (lf 999917877283504190) (lf 581639)) (node (lf 88859811120685952352403462) (lf 116558433779736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 128655075131446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925799) (lf 7453250292487068925960) (lf 925799) (lf 925799))) (node (node (lf 1695903) (lf 810733704162213916) (lf 1695903) (lf 1695903)) (node (lf 8633913991695749628042) (lf 7822338307344378200092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573325) (lf 125358956118106) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317913796814) (lf 118756651335692) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 30238247673875) (lf 1008906381149601846) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 8855419032465845207080) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 9150593983432754987092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 892989) (lf 972885281718435862) (lf 892989) (lf 892989))) (node (node (lf 10738704524) (lf 1053959969877868630) (lf 10738704524) (lf 10738704524)) (node (lf 4094124085) (lf 7896026217641687826484) (lf 4094124085) (lf 4094124085)) (node (lf 53332690051105) (lf 936857581996605510) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 118759067353124) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3506539) (lf 1071975472126869578) (lf 1138699)) (node (lf 26940786663461) (lf 8855392002071987912728) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 116560715481146) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 972885280778911752) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 11879456909) (lf 774711504212951080) (lf 11879456909) (lf 11879456909)) (node (lf 11812577420) (lf 8412697168098940895260) (lf 11812577420) (lf 11812577420)) (node (lf 6107619411) (lf 136354877866086) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 999917873928060940) (lf 16175194289) (lf 16175194289))) (node (node (lf 6715326495144419672198) (lf 14362001419) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482930) (lf 102266124582956) (lf 1482930) (lf 1482930)) (node (lf 1117015867454554264) (lf 9150593984532266614870) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3318163) (lf 118758396182554) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 1035953267949748324) (lf 14966595743) (lf 14966595743)) (node (lf 105015844192414) (lf 128654940913716) (lf 105015844192414) (lf 105015844192414)) (node (lf 1013431976446263456) (lf 5534689829625983565832) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522869) (lf 972881984257245222) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 7453376411968333201450) (lf 548899)) (node (lf 1008894837821505688) (lf 8855139800492854706200) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 125358554316997) (lf 8412697181293080428596) (lf 125358554316997) (lf 125358554316997)) (node (lf 15369781444) (lf 936823494652674056) (lf 15369781444) (lf 15369781444))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768366002312) (lf 6641602571436743295004) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436465223) (lf 8855491099955487916090) (lf 5436465223) (lf 5436465223)) (node (lf 7315742797) (lf 6272559594774731063308) (lf 7315742797) (lf 7315742797))) (node (node (lf 29139004497941) (lf 1053936880133685292) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 98967321215016) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708356) (lf 8634085144969901506636) (lf 118761551708356) (lf 118761551708356)) (node (lf 135255098540210) (lf 8781370836397368541204) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307817394325) (lf 16107266160) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107986125593821334) (lf 8634031084182186917932) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 8634103170363527299168) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 999913472794427418) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 1071975470382039088) (lf 2483134469)) (node (lf 29140078370853) (lf 7822230218754297856024) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436399685) (lf 8855491096656953032756) (lf 5436399685) (lf 5436399685)) (node (lf 135805189808295) (lf 999873890375467016) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187979) (lf 10201653272) (lf 1187979) (lf 1187979)) (node (lf 102816082665643) (lf 8412553052910864777244) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 126458065109076) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 909804095509053452) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117110136316053) (lf 1053941278180196404) (lf 117110136316053) (lf 117110136316053)) (node (lf 797232803100295312) (lf 128654135607336) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 8634040113371674230868) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 7674566193072293806102) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 1008922873824018516) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576115739) (lf 9150593961442522431532) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025162959) (lf 9150639029324633423974) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293473) (lf 1071975469308297248) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1630343) (lf 3490145) (lf 972886384317087812) (lf 1630343)) (node (lf 100617059377319) (lf 125354526933016) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416455883) (lf 8265060179407863906358) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121098341) (lf 7305703361494888349704) (lf 8121098341) (lf 8121098341))) (node (node (lf 1140957193) (lf 10469212171) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 8855355975473992138780) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 136354072559706) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080995317645164718) (lf 7453250294686092181516) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84023517438318590189256710) (lf 918836587893719098) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 8855464068462118993960) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764505) (lf 8634112170965712289876) (lf 119311441764505) (lf 119311441764505)) (node (lf 210014640652382) (lf 999917874599149590) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214846491) (lf 1008926172627337306) (lf 2214846491) (lf 2214846491)) (node (lf 4094074909) (lf 102266661453876) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600452128) (lf 1071971068376105040) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375405) (lf 1071964470836232228) (lf 3375405) (lf 3375405)))) (node (node (node (lf 614411) (lf 3342703) (lf 8781650092559614853200) (lf 614411)) (node (lf 26940786663433) (lf 8265123213309972791320) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 125356808634426) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355938164705535475786) (lf 7674737322161552801800) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 14026940553) (lf 11274616843) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 8412724189696705167388) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 7896161338824648720460) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 81366276587540) (lf 958563) (lf 958563))) (node (node (lf 7896026205551422750854) (lf 15033171975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 117659287601196) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 9150621006130030886998) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 118758664650778) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 1080989264223535204) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8265060178308352278580) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 675614712641273864) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 972885282792177702) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 8191291210914331230250) (lf 1335429)) (node (lf 1335331) (lf 7895963151853741735960) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839556) (lf 9150566944242804670516) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6913024071) (lf 7010483398720960593928) (lf 6913024071) (lf 6913024071))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768366002312) (lf 9150359765465805717532) (lf 96768366002312) (lf 96768366002312)) (node (lf 6375989323) (lf 117661435084876) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 7305577262904345001996) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980732527781374738436) (lf 12080021511) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 100066832859176) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551593620) (lf 8855464088253328293964) (lf 118761551593620) (lf 118761551593620)) (node (lf 958517) (lf 999880487445233684) (lf 958517) (lf 958517))) (node (node (lf 972865490711134356) (lf 16644137080) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3691421721) (lf 8412679162496524402732) (lf 3691421721) (lf 3691421721)) (node (lf 6241755165) (lf 8855473106447699329120) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 7674638256163890004000) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 972885284402790462) (lf 13221568645)) (node (lf 55528894341157) (lf 8855247886883911794712) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399625) (lf 9150422830154240180278) (lf 5436399625) (lf 5436399625)) (node (lf 1108012517094375590) (lf 7453232278088559411208) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695889) (lf 954846693215076376) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 117658213859356) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 119861129461846) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 720652908609404940) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283269) (lf 12214919222) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026295952) (lf 8633995053186144632872) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118211661586583) (lf 8412697198885266473044) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028512710705334) (lf 855766396733521942) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 33537319477269) (lf 1053958870097805396) (lf 33537319477269) (lf 33537319477269)) (node (lf 11584825526706189451290) (lf 9150611975841031946284) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008928926708973774) (lf 936831193717538838) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309861) (lf 936839987327189028) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454789) (lf 3457381) (lf 8781650085962545086532) (lf 92918464454789)) (node (lf 127005338427555) (lf 136349643374616) (lf 127005338427555) (lf 127005338427555)) (node (lf 981897982156300426) (lf 8265096208204882935862) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8120999977) (lf 8191147077034557440008) (lf 8120999977) (lf 8120999977))) (node (node (lf 2214731785) (lf 981870490002604060) (lf 2214731785) (lf 2214731785)) (node (lf 90673421238059478307651596) (lf 8412670146501176623132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008921229322190992) (lf 131956428636256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584211025) (lf 7305703363693911605260) (lf 7584211025) (lf 7584211025))) (node (node (lf 100615582834835) (lf 1026922978950807610) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 8855491090059883266088) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 9150639019429028773972) (lf 136904298930389) (lf 136904298930389)) (node (lf 2040049) (lf 765699900402040858) (lf 2040049) (lf 2040049))) (node (node (lf 2080595991) (lf 1080983766665396314) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 9150422829054728552500) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179297) (lf 630578716367486984) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 130856380121124) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 9150593950447406153752) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114897932) (lf 136351925076026) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164155175485482) (lf 7674755336560062316552) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7674638256168252833928) (lf 1080956277062172679) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 9150593952646429409308) (lf 7449468971) (lf 7449468971)) (node (lf 981902380739747986) (lf 8486457149184428113996) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 974931) (lf 909808493555564564) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 15301927012) (lf 2214797335) (lf 2214797335)) (node (lf 7986405415) (lf 126455380754476) (lf 7986405415) (lf 7986405415)) (node (lf 12765561280206010400794) (lf 8412724223781565628506) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244301) (lf 999895880608120858) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777233) (lf 1080990363735162982) (lf 53328528777233) (lf 53328528777233)) (node (lf 6644359235) (lf 8265096207105371308084) (lf 6644359235) (lf 6644359235)) (node (lf 15772475619) (lf 7231799291609604079624) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 8781541983078813581350) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 8781650069469870669862) (lf 548869)) (node (lf 123705863954589) (lf 1117024658312331376) (lf 123705863954589) (lf 123705863954589)) (node (lf 6778626117) (lf 9150539922645040398388) (lf 6778626117) (lf 6778626117)) (node (lf 6778806341) (lf 8191029983444245594120) (lf 6778806341) (lf 6778806341))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 335909) (lf 8855473066865280729112) (lf 335909) (lf 335909)) (node (lf 114362968260804) (lf 8634031091878768312378) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139978) (lf 1071975467697684488) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10134659219) (lf 11543085067) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 8634112140179386712092) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879316) (lf 9150548943038434689100) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13651122103079349665842) (lf 6272613642368306118676) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 88520954929301) (lf 15436177510) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 8412634126500250615852) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698561738) (lf 8855464095949909688410) (lf 14698561738) (lf 14698561738)) (node (lf 3293455) (lf 936856480001851418) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3391821) (lf 972881984928333872) (lf 1335435)) (node (lf 11476983971) (lf 94568200896536) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 9150593965840568942644) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 972865489569316872) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 385041) (lf 702645114081869848) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 8412526031313100505116) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 128656551526476) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 8781316788803793485836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525670547) (lf 954862086109429812) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 112161460944936) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672278) (lf 8855491109851092566092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 972891878654083092) (lf 974935) (lf 974935))) (node (node (lf 32437539397651) (lf 1035940073810214988) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557105689) (lf 8412697176895033917484) (lf 3557105689) (lf 3557105689)) (node (lf 6510338127) (lf 8634112179761805312100) (lf 6510338127) (lf 6510338127)) (node (lf 3440925) (lf 7305793446681575456800) (lf 3440925) (lf 3440925)))) (node (node (node (lf 73735) (lf 3490139) (lf 972888582937722942) (lf 73735)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 663561) (lf 123157516910646) (lf 663561) (lf 663561)) (node (lf 843877) (lf 6494019600652427411464) (lf 843877) (lf 843877))) (node (node (lf 1433735) (lf 1053925885017407512) (lf 1433735) (lf 1433735)) (node (lf 8633859947400709554314) (lf 128653330300956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192781) (lf 131955757547606) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 972865489837752332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957683957892) (lf 963870384875814966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 8043744278822639026216) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 8486511196778003169364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958557) (lf 8191210135125922136086) (lf 958557) (lf 958557))) (node (node (lf 88521223348365) (lf 1008923973604081750) (lf 88521223348365) (lf 88521223348365)) (node (lf 12752216234) (lf 9150638997438796218412) (lf 12752216234) (lf 12752216234)) (node (lf 1004422578034032798) (lf 1071944680097038368) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309863) (lf 118758664650788) (lf 3309863) (lf 3309863)))) (node (node (node (lf 756683911430455428) (lf 3391851) (lf 8781650087062056714310) (lf 756683911430455428)) (node (lf 8486322024707362447494) (lf 9150503878454858579992) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679437) (lf 8855491097756464660534) (lf 1679437) (lf 1679437)) (node (lf 13282196226605658701864) (lf 7305793433487435923464) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 5436219409) (lf 1080949681536499740) (lf 5436219409) (lf 5436219409)) (node (lf 11812577450) (lf 8855401011470265925660) (lf 11812577450) (lf 11812577450)) (node (lf 1728595) (lf 136354743648356) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 972888579582279692) (lf 7583965233) (lf 7583965233))) (node (node (lf 118208171532435) (lf 14228185172) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074901) (lf 100067101294636) (lf 4094074901) (lf 4094074901)) (node (lf 1008925627905638552) (lf 8412724221582542372950) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195139) (lf 14495809562) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 1080987064931844192) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 123157382692916) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622460577) (lf 7453115184498247565320) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375413) (lf 972874287675736102) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 7674701312056231444522) (lf 548875)) (node (lf 123705863905425) (lf 7822122132363240767512) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 8855401024664405458996) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076771388835266596) (lf 882780298318921736) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670217) (lf 92369446043676) (lf 3288670217) (lf 3288670217)) (node (lf 114362968211596) (lf 8634103149472806371386) (lf 114362968211596) (lf 114362968211596)) (node (lf 1071985919098699946) (lf 5903624713299868942348) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161207443) (lf 1008900883859898412) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 9150666010240467468316) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 9150566957436944203852) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 7674566191972782178324) (lf 1859795) (lf 1859795))) (node (node (lf 119307817394327) (lf 16107044871) (lf 119307817394327) (lf 119307817394327)) (node (lf 855784546461073558) (lf 9150503889449974857772) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241869901) (lf 9150639022727563657306) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 118760812396570) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3391829) (lf 7674737344151785357360) (lf 872488965)) (node (lf 15235113123) (lf 8855211858086892765208) (lf 15235113123) (lf 15235113123)) (node (lf 126457663250566) (lf 8634112153373526245428) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805726941383) (lf 792708304429416456) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647199) (lf 819738704393715736) (lf 647199) (lf 647199)) (node (lf 90068884532267570048622602) (lf 100066027552796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 119860995244116) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 765688905285713932) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525703317) (lf 1026919680415924276) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 123156577386536) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881991) (lf 8265105231896812109908) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 8781650059574266019860) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590831888008332066826) (lf 963886877550231636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1405152774043533336) (lf 8412724198492798189612) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123710025195735) (lf 9150639028225121796196) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 8191246169420499304480) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122439) (lf 3375457) (lf 1071975471321563198) (lf 1122439)) (node (lf 96218610196643) (lf 117657945423896) (lf 96218610196643) (lf 96218610196643)) (node (lf 99740291179273090748661770) (lf 131953610063926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584145449) (lf 8191120055436793167880) (lf 7584145449) (lf 7584145449))) (node (node (lf 1695919) (lf 819740903416971292) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 126458467762266) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080995317913796782) (lf 7305658327697637818380) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238650343447) (lf 1035927978913873974) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 9150593959243499175976) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 8486529211176512684116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 761917) (lf 7674737329858134196246) (lf 761917) (lf 761917))) (node (node (lf 10537304204) (lf 1080981567373705302) (lf 10537304204) (lf 10537304204)) (node (lf 4094124077) (lf 8633895980591412068404) (lf 4094124077) (lf 4094124077)) (node (lf 53332689952801) (lf 936859781019861066) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 936853181466918948) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106507) (lf 3539307) (lf 8781650089261079969866) (lf 106507)) (node (lf 2751782949) (lf 9150539907251877609496) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 117660227125306) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801099) (lf 8191237149027105013768) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14026940557) (lf 837761898996252712) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 8486484144393913319452) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 131957099724906) (lf 5839151123) (lf 5839151123)) (node (lf 132507191877809) (lf 1071975467966119948) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7895918115861830975622) (lf 14362435670) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148162708) (lf 9150422824656682041388) (lf 12148162708) (lf 12148162708)) (node (lf 1794139) (lf 8634103164865969160278) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 999890383049900058) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 1053967666459263076) (lf 12819095703) (lf 12819095703)) (node (lf 105015844126878) (lf 131953475846196) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 666607513386516488) (lf 1859683) (lf 1859683)) (node (lf 3227961) (lf 8781505954281794551846) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 7674737340853250474026) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 9150287705672744402968) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 116561924366468) (lf 8486484157588052852788) (lf 116561924366468) (lf 116561924366468)) (node (lf 15369781444) (lf 118756382818312) (lf 15369781444) (lf 15369781444))) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 11812544678) (lf 94568469331996) (lf 11812544678) (lf 11812544678)) (node (lf 6376005711) (lf 9150639005135377612858) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 6493920523659648335884) (lf 7315742765) (lf 7315742765))) (node (node (lf 46731190542357) (lf 1080958477897957420) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 7822230227550390878248) (lf 16040583343) (lf 16040583343)) (node (lf 118761551708308) (lf 8855446073854818779212) (lf 118761551708308) (lf 118761551708308)) (node (lf 991349) (lf 792714901499183124) (lf 991349) (lf 991349))) (node (node (lf 119307280490633) (lf 16643981319) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220062870) (lf 8855392013067104190508) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321693) (lf 8855464099248444571744) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 122060286967834) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 8781650074967428808752) (lf 2483200005)) (node (lf 55528357437477) (lf 8043591147639215128600) (lf 55528357437477) (lf 55528357437477)) (node (lf 581701) (lf 9150639001836842729524) (lf 581701) (lf 581701)) (node (lf 1108016365720846534) (lf 6494001586253917896712) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187975) (lf 10200743947) (lf 1187975) (lf 1187975)) (node (lf 129204361732267) (lf 8633913981795782049820) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 128657088397396) (lf 16040714439) (lf 16040714439)) (node (lf 7449960527) (lf 118756651253772) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516339626117) (lf 1080962875676033076) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026328744) (lf 131952670539816) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441649815) (lf 8855401042256591503444) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 972865490508840982) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1008922874092453972) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 8486529189186280128556) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 9150666050922397696102) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178789) (lf 8781650066171335786528) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3514795) (lf 7674755369545411149892) (lf 1122313)) (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509478091) (lf 8412634131997808754742) (lf 129206509478091) (lf 129206509478091)) (node (lf 925797) (lf 7453277314084833198088) (lf 925797) (lf 925797))) (node (node (lf 2214731789) (lf 10470121500) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 9150503880653881835548) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 125359358771296) (lf 132505178579089) (lf 132505178579089)) (node (lf 1076488969238724782) (lf 972870987395973132) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517546408279848181766) (lf 963872584167505978) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824099) (lf 9150611973642008690728) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 8855473099850629562452) (lf 136904298930391) (lf 136904298930391)) (node (lf 210014640652350) (lf 8781650060673777647638) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214846487) (lf 1026940571136852058) (lf 2214846487) (lf 2214846487)) (node (lf 4094009373) (lf 7822257255745224917044) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323032608) (lf 1071978764957499486) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457325) (lf 999907975236206628) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155211) (lf 3408241) (lf 1071978771601277022) (lf 1155211)) (node (lf 3288670247) (lf 8412697165899917639704) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 126456320278586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164705535475754) (lf 972886380290555912) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 11879587985) (lf 11275427880) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 8486511165991677591580) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 8043735291414593568844) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 747678904554307604) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 15033171979) (lf 1253401) (lf 1253401)) (node (lf 4228309031) (lf 119858310889516) (lf 4228309031) (lf 4228309031)) (node (lf 12765570287955625001034) (lf 8855491115348650704982) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293449) (lf 999892582073188378) (lf 3293449) (lf 3293449))) (node (node (lf 53328528793629) (lf 1117018061242564708) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033730115) (lf 8855355988668131672116) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 5903633718300100444168) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 7453376409769309945894) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 8781587021274110623786) (lf 1138823)) (node (lf 2617548835) (lf 8412471985918548705304) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8412724202890844700724) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 7231844327605877866504) (lf 7449927751) (lf 7449927751))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11812544648) (lf 98966515908636) (lf 11812544648) (lf 11812544648)) (node (lf 7449731147) (lf 119860458373196) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 7453151215494289850380) (lf 7315693645) (lf 7315693645))) (node (node (lf 86321931657363) (lf 12080701492) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126824) (lf 9150404808059149271080) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1761367) (lf 9150611993433217990732) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8191120062033862934548) (lf 2023543) (lf 2023543))) (node (node (lf 972861642219094152) (lf 954875280517398604) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120623157) (lf 8486466138791496826924) (lf 8120623157) (lf 8120623157)) (node (lf 1826911) (lf 9150621011627589025888) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 972874287273082912) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 7674737351848366751806) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 9150395792063801491480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581641) (lf 112162400469046) (lf 581641) (lf 581641)) (node (lf 1108016365720617126) (lf 7674593206973476683784) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302667) (lf 981868290979348504) (lf 1302667) (lf 1302667)) (node (lf 102816082649251) (lf 119857237147676) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223439) (lf 123159664394326) (lf 6510223439) (lf 6510223439)) (node (lf 132507192090855) (lf 6125039685380314759180) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6641530511650192507012) (lf 12214255627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080961228892078224) (lf 9150503887250951602216) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976533143) (lf 8486484175180238897236) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 118757322424342) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 1080980467862077524) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834533905444192282) (lf 8634112148975479734316) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8265145767599913156766) (lf 114357061681178) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162407) (lf 118758396182564) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92919001325701) (lf 3506533) (lf 8781560015069509140550) (lf 92919001325701)) (node (lf 127005875298467) (lf 7822338305145354944536) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053955576194228362) (lf 9150548930943806783542) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 827433) (lf 7231979435594699227144) (lf 827433) (lf 827433))) (node (node (lf 3288473609) (lf 1008892087766876188) (lf 3288473609) (lf 3288473609)) (node (lf 90673421238057828838834188) (lf 8486457122796149047324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080978823360118928) (lf 136354475212896) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7584210993) (lf 972874285930905612) (lf 7584210993) (lf 7584210993))) (node (node (lf 118207768879251) (lf 1053944576715079738) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074931) (lf 9150666016837537234984) (lf 4094074931) (lf 4094074931)) (node (lf 123709622493337) (lf 9150666041026793046100) (lf 123709622493337) (lf 123709622493337)) (node (lf 2040033) (lf 855771894291628058) (lf 2040033) (lf 2040033))) (node (node (lf 4228112411) (lf 1117012563684425818) (lf 4228112411) (lf 4228112411)) (node (lf 4228341791) (lf 112162266251316) (lf 4228341791) (lf 4228341791)) (node (lf 15101321425) (lf 5903588682303826657288) (lf 15101321425) (lf 15101321425)) (node (lf 3211569) (lf 1071978764487606308) (lf 3211569) (lf 3211569)))) (node (node (node (lf 42333143965709) (lf 3424627) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670245) (lf 8486529178191163850776) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 9150503897146556252218) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962059) (lf 8191264170624869285896) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 1080956277062172683) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 8486529180390187106332) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 8634031101774372962380) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 118757188124692) (lf 974899) (lf 974899))) (node (node (lf 1677910025) (lf 15301640203) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 128654404042796) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 8634085152666482901082) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 936853181466918938) (lf 3162383) (lf 3162383))) (node (node (lf 10625473221738958618640) (lf 1117019160754192486) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6644392003) (lf 8412670159695316156468) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 8781559997477323096102) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p38731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44e60f48051030e44e28ebc20b0ec51f5e43c87d6a3ab17e43464f0d9e1a06dc0da8e9e9e1b3b140dc8f0ca3a70bd43efc0e306391f2e3e582ac8f870ddc3e1479d80e6077c1db879d03591f363ef87cca32b077c025837f232910be010842ea33f01c48cf51d18bce138a219c0550865467e0d8879d8f3a0ac28ccc5c30b8a462e27b85868f3b462c3ce512581f2137a403c84b100d1f0e17f804b03be467c3e191248f8f46643e3513783ba200e1bd91368f871f0c4418802973716945cd48239012208a031c03b00c5473e00d841aa39b03cc033c04f00cd472e0f480d0a39305740885179a2f20ac2846c0792119426601e9098a38f0c4436b51c5896a19023c2c0f100c902ce3c280b28ecf012c3b351c381f6470625480d0a37f03ec8dec4ab01a1018e0c48062a3771e64407513fa27e02ca8dcc2f9224946de07d91b2a36b203c40dc889103546ce03c830501a1118603d8460a3630cc4068514d816645340aa51af81da46b2232c07b08c92d765ac86b116b946b6029830701a146a60ef8071235146ae1bf9136a35304141bf916ca34f19bc84751a5817a0cf23c4c7890165468e023817b02a91dfe3bf80b2a2d702cc3bf888722d5449e893824690fb223c43e8706a343011c138803100b5467e1db83e2a33b1dcc3f0514b82f6037413a82f3226f011c001884b0f8e09140088005226d000e02387770f2a000a89fd14b049520164388804a27702cc89d82028ecf04140ee8073076e0dfc0d69195229e1e6a00bc017016644fc3b347d390961f4a8cdc0cf09c5205e4048816a333212c3cf47818f0202ca8cbd16f03fd1df63b9877ca32b04140a942ab876e0aaa8c9c58b09da16842bc519186120fba8c7c0730555463644e87f7911e1fda8c5c8710fa146261838260a2ab02e40629154a30f2274420c88f10811e1e3c380b2a19b20f442b88a2905f223c41747cb8f96433418e518583de0e528c1c7270b4a1d628c0c34707ba0eea88ec0eb223945fe25680d0a2fb12e42e1517b807601a28aec0e922b945e6059913f0f9945de44387caa2eb17642a5517384461894126517191061f0a8b7c7b10ee7220c3b9516d809202cc8a68158a2d71f7419147f591361fd28b4c0f90bce08628b3c7cd0fbe0c828b2d1210641423e3838751211e21ea8b1c8990eb1458638b910f11331d448478898a2bf22243e6514ba2961f0a8abc04b22ad457603b80390139456e01c803b039d1e0e3c180b29023220c40851598b8615128abc223048d43261fc852108511e4601d90c88ed704143f247658092037c145817f01661dfc3c187650ed61dbc3c8800380b6000c0a9477b8ef61f7e44487dea2ab00ec031515380f6129c0685151a29a02ca3f2c7e50165453e4418790a29b1e448a5c8830f051f963c290c502a51db63b687e4a23b01dc0e3911c8f1b221c3c6476980921da28a4c049006203740bd911f80b602cc88f876ea26721c43ce47bfa2661efa8a3c1dd02a501960278064a28b221c3df5143809e018a3ccc8890f312036443880ca28302cc3cc913f91121e0289ec1ff016644ee88f87ae8ed30414059877f0f021e0c3b287690ed61ebc3cc8791040206bc2d08154a273041c0b647938f2621c43e2513782a6016c89ac78d2267221c3b7513181c6448a897c1b7119542e603d90b8a25b1db43e3512b86260e52894c89d10cf223c43351278f8e02cc3b68786a24b088c1225123863a448605987dd223f221c3bf511d807e0272034c04f00d1446e2d185d0a13b00f484e5119897a121a1f6c4b50b8d0fae1f680cb07d5445e114822b0e2944562cb81fb0ba5444e0b18394a2230244247510f8e421d62886c0f9042d442e39584230a4944261a4836ea20f07cc1f79105819e171287fc4f10aa643fa881c7290eb1440609690fca1ff04ec28b50fd86960dba87dc5d121f320bc4478850a1ef13c42aa90f5825e145a879c34b026a0dba831c6ab0846418a43fc87f0e0d20c64428830a1e3211c42b87fca1df20b441fc89b107d43b629290eb905a20de44d8836a1d30f141e38357058d1fa644287e8a1cf00a430150e5812208340e650e38e5e054429350e1861e0b1286fc30d058d1396206848689b7136c05e84e4a1bb1c6c2748504a1b7006c20b50d98a7e14e408850d780f612bc23250d5830e434e083813ea1a33a0421d8e76a19f0c843df90cd910e1f72400c8871001084e05e80cd0425432e02a842f0e6e10b2864c04f01e2064c03250c7902643164388792a1870d2c1b650c18186032401550bf8ea2216c44288908a8f1cdc2a390bd80aa12bc21750bb80aa12bc21650b989621192856c04f01f242b285bc0f103d2063410850b589720342859c7090e1e1522858c7310e8942be078804f215b0664032421b816e031410b4215843602e410a50ab8956138a854c0cb042d429e07b833aa14b0c2c36a454d8a9a1c2c2a350a38a92151c39b90a0a12f01ec84b50a18952170602a842e8b7b170406685bca13f12a4271509d809e03d4033509b809e12a42175099809e03d4032509788fe129c22e5095895210b2849c57721231d4441f908f9136222a846c3110591422e11382c485b70b6c844c7510fae21e444950878c6641fa842c58b0af1420e44d8898a10313d4015507f844e0c34134507d8b16168483dc4ed0aed41e626284c91a31) (ReplayFast.packedGroup 6 0xdba0a4c4f70b05050e0a4801b02854ba63548756a5cf21ac95352e5861e0fc2971c5b108bd4b862798514a5bf157496552dd81360bb296dd2cf0a194b6694d847aa5af120426d52d581de0282969c0410906105a968c7110c2d4b3e41a8892a59b168c2c585d2a59713cc28b52638d26498a964c34b07914a9e34892a6a58f13cc28d527b813649ea962c09b039d4b0e3528754a583222c4328678a57f058c95ec73b0a9d4aee39d83928a3313c428c52b99062141295bc89110d619ea95ac70f0c254ace2788516a563103428e52af88b2161a956c40d0c2d4aae39d816307254aa615e83c8a54f1aa433c52a58bf21a1a951c3d907894a8622c8580a53f00ac94ec5fb0c214a6e4328824a53320bc2d2929790a2174294ac4010a2915ee2d1857aa52715f4948c4eb251f210c946c8310a0d4a2e18783eea513131c943c69b08f14a1609c851aa50717ec015528190ca222a93fc4bd0ba149f628385050226100493dc1d1091e07d425e85d6a4f313cc2c051b1865246c22bec58d0af949de106820701a149d609d8370a4e7046c0e252718fea1e8a937c2bd0d1149b62fc8612a4d7222c1a287f5077949a64148844a4cf0d2c1e15265868a0ef292fc07500de497a931c07500e64972930c13b06e5497e2638478a4bb17cc33d43bf868e0f741df457d89d615f292dc04b102a20448968783001a091a92cc075093e1dfa92bc07701d6034292ac041013d3d1e0ee81e103be3d1a929c1ed01f246f2928c0490a4221ec8638158a49f0bd41f1524d8bfa1a1a925c2f524931e1c40383e2a48f00e404f52458b72490e27b8580a48317f4369523f86f2054a91ec16d02ea14cc0d1523b85a208848b3462f8c0200aa314c6290c5e1c5291cc37f23bd48de184833aa2f301cc17d83b722f146561bf91950f26091291ac4f10a2948860e39220a46707ac1f747bf843e46843df8244a46312dc2e0522f86920db2916c05103de0342915c1f102d948a63778e7ca44f006403352258bf21842911c58b110148860c38210a43f09ac033521d86ee46e28e5c0512395486e3b0833ca433033c26e521787de48561f8921386a20f2285ac1f3216948460a0814902120db2907c6d50da648262fe868ca29303cc03247bb806648223cec6c101a100de11082fb020600dc3ce91490f7548360838174a3b307bc02891d8a417186c2e0520985aa1eea903c01b00c9465e01781b7232d48162cc875087070e2c1c18714a4070bcc31086df0d7942d618b90b4a40317f431e51ff86f6451c8fec793049545be25585c4840345bc10051fb896a10b28fcc37b228d47de1a283b8a3eb14fc21651f38a5e10b2867c2f30c421b7c8678246a3e314840ac51ef862e1b528f6c76d064547ae1d983f2a3d31b8419151e783de4796083816ca3c70c5c8f0c4b701a1459e17891670559470e18b83eea17f42fc30751a986f646e43c99146a34720f4383517381d2019a8a5c0ef090a02828a4c2cf036645723e5c07305a21f2a89ad13500b51f2e11087caa27f016c89a91468f9f0c5c1f847bb84420da4156823f0f761f3a893c0f1032600ec8a150c9830a465a44dc893112f21542e848959056224a1cbc17b228d0e3e1c7870d072d1da60f087688f970bc43e5488f8096449a446c04b227d222601d8064910f075c8a445478a8e15223cec2fb0f390aae03982aa910b0bd4191488385fe46a243fc04d22e521ee24e90c890f301548e1487583ae468a439c1d72295016e023805a8c1f1c6430741ad80e206b2122c04b048902260378088855b01cc15641af80e206ba0d8c071036102160378084889f01d42274429809a10a2124c04b04910936025824c848f012c123424b8096092a0acc04902b10556024815482af01240ab41538092054a226c0750899114603a8450810f01bc043436b8e3a0daa284c71b0a11143638d850c8a171c6c28545078e36141a158c0730561114e03a84528a0b1c6c28242af80e60aba031c05100c5216e442887e9077221441d4857910a216a413c88f1119206644788268f4b223c3d247ef91061fba3ddc8830f751e2e441878a8eff221c3bf480b910e20623ffc80b0ffd1fb640587ec8fb7202c3ed47ad90161eb242ac85710a9211e42b8846907b215c41e483590ae20d2415c85710551eae42b87aa90d721e4435486190f22182414c8791051217643c885c90e3226c43d486591362192404c80910e9218e4048862909b2024426484b909621ca3f9c84b0fe51ef642587bc8fe321c43f847b390e21eca3dcc8890f711d4644b8750912722543a8488d911a1d42445c88b0ea122464498750910322443a8470791021c1a43dc87b0e0d465e06e8047232d477e1db81df05f60f8a8dcc04b2371451e0828049228d46260299188a1bf01e486f50e180f2438284ac0552129427e07a909e88bb01ec22e40a380ee028a050c0770141421e029908684c3014c130445f80f6117a231c07b08c509a6029826884cb014c132426380a6098a133c05304cd0b3603c82cc858b01e416242c780f20b1a164c0790591422e03c908a859701e4165416d80a205b20b9c05102e505d6028817480d7013c035409f80ee027a04ec077013905c6028817082df01440b7443180aa10c2216c0550859477601e90aea0ff014c83f51db807203a403251d9862e45fa8cbd19700b5)) (q (ReplayFast.packedGroup 6 0x4ea6259867f08bd4e9e448886b0ce929ae4358844947328e45358a1302322b72535c115023629aa51cca39154e045c5ff53a589e24e8e39d8714a743058c39d939f89ee160485e854ea73b07ac989539b8d22168c9ca87010dfa4e6633a9397a2521d529cac5a30d224bfc9c345018e02140430752f18b264bc29c7c3d7271d4e4e22c848ca72317e415b8688a71f1a8c041938d912220a423e538b8e7615129c4c34f02520dc29c3c58b0b4615da9c2c09b05d14e0e2af92ca81470104051520980f601e4904464f93fe193c480538180ee01e41754fbb86f23eea9bfc82d106e149a9b9c5a126e54df603d807709154dee03d80790e121a329bcc72d0bea423a9b3c5930e364d9a7c5c6951f154dde03d8584a6eb16a42d289d4a6e7054479c81851c0d4dc6263889aa6df4c542e9536da1061d5a9b5c3dd20254da638388350a0925e63518978a6cf0d1c1ee8e16a6cb1c441b6535d80f601e434f86951222475448a53518b3a16444d047eb90ba1faa92cc113039d42de2a892b29f933c0c0db8e909db70b541688eda9d933b241698fc89e0f01ec03b84d309153be603c8ef9216e06dc0dc8f06a16f3be403b80791d2a06d4760497980f601e434b86a112f1414622586749f33112c2bb492989d6141a45ec07b07d122b67cc8929115a046c45e4929822e04544944f99914e233408c88da9f1f0f747c74f8b8be60a944a5c44b0cf50fa6279858687b7252c1ed935d12a6009405f816d02ea03041f48f8b13393e3e2cf91029f17030c06080bf00f601e42ad875f0eba465c2e1920f0d163e047c588dd11be23a447285a30d5241427c5c1a912e53e1603b8f5b1dee06ec7564f8390d61fea77cc07700f23abc7ae81bb1df13dd643586769edb0f744a04f5f8bee1c5277dd2810ced3b0e44c87569c2f0f3c99f4979935247544d24945928a280434e8914928b1a4434b8916919f233c4bc43dba6ba254c01280bf02da030403b83db0316063c4a283e91296235c0d48978929725041ee8952928b009405f8175232e25ca1edc0bf004a05d48cb83db12e5233e9a88f0b03723b0a1edc0bf119e4d744a980c107d2250446b8025017e05b40bb8079035225147ba8f81216e0bec1ed894a92f33bec7af494b818201ec03b806d004e3bfc7c78eb71c2e0e8c1bb8033008e035402d8f6d0ede09a492c877f1f32126c3198f8a928b01dc77f8f6503763ada467c0bf01820fcc467491b89c6122a467c025017e05d48cb88cf12e64d744a9894111ae06a406180c100f601e44bc8761241e26541ee868b1f0a1aa44c648cf804a02fc0b681892272044c0ba919726ba254c48d81351f06233c4a2894b26c7165c0d484eb0a0e20b441f85a30af13e0e8cb80771f060f7446e93619f023e8c0db8ee2a32f01ec8c54f8382ee0f7403b8f8103563e8c7718e650746465a48dc5c900f6009405f935d12a605d40618019028e13c42c39361123624ac46681a923320f742d18f82a6c301ec05f802502ea4d7400c814709e2161c4a985c900f6030c05f839f119e252c8cc81a90b463e5a9afc941073e248a9aec07726b644e40e7535b80ee07329acc077039d4d5e42d889ea6ab4a344405353a59e141277dcefb03763aca9a8c1b5036e3a62763c1b91d8d4d3e2d18958a69b0c341138262a697010405053498df61c04292534782c613c49a2c5490a964d0e25a85c0a6831a5c3588827113a4c8a99fc697054a222c3fa83b8a67b08b41178714a6771c5411783c8a67341f42d08841266f21442e9533580e60bc43c353338b8a02e427051b589360fe421491b508a54cc62ee85c4a65f03ec270532d893e0fe43128428a29b04148a6532b82921192994c075093a1dfa993c2ff03ce1e0a11fc271043e08fa992c13106e54c8e3928756a64303dc0f580d0a63f03dc0f680d0a63b12dc219531b8be6183a98cc46d08d23a6a98bd1870af11df607c80eb1d410c863198268835b02ec10c408783ba04140d64035806a0c82004c49f0ce20bf406d846d010e1de48bb880b089e1144004801524b206ac15840858efa021298ac85511254c4e03c830f01a14c4608081051d194536024914ca61f1ce438a518f817a02ec369477b85e20c743e6918e864311b416b80890ef60c82986c0cf017a098c985c01d00cd4c2625a8432a2a3075c8a88156a60719dc980c3d905420f0a97fc8471146211443586a90cea0cfe37d8754866f0cfc05d8336a0270a943549012a5fb0d441e145ab8b561adc3aa52ed8136074230ed2ed25fa18741e6870d06de4c0230ec73525da1c341b792fd079a1ccc5f18bcb0b4a0f741a39183113a227c41d873317c61cc45f587490e3e1c2c3a1851717c213a443e861d0a494bf638692ed06de2f5497e873318de1cc463b871f0e164bfc3a1851718da0d9c98452ff8d561d7463d52ed8e661c7c08992ed26061d7497f83d5156631bc63d812f0d5631b497e93098e9e4bec2d2882d260f420c3aa52ffa5fe2f54981d2ff26054c1601d8066a6070f341e881130e6a1ccc3a78bcb153e2f8c1ee812f17c24bc4980c75f17cd4bfe386836ca5fb1d7c6394f4186f23d0297dc4e90a0d4bc627492f0a5e71d3c97c52ed8e621c3497683d125e64bac56252f98b4a460c97bc5d325eb215445152f3879a2faa978d1830a0e4bbe418889ea5db1cc463b52eb825a) (q (ReplayFast.packedGroup 6 0x2ac2a46cbef0cae2fa2469c8d3123d24b64968ab11265234e1ea88d2a917339ca44c39f1891521e5f4865b17e1520e113830d05992c06a4186991601418e61a8c2f181a132483154858d3249aaa41c6910d262c0a95cd2b910d1520634886931b2d51fe65b9479956232ca797c6910d26354a5ebcbff15422f5c60187190d2617cc1e892b695631a4ca3c49fb9e223c9c2e78f2c939f2ac41cf8b0c91cf239c4fd89cf02361ac42d28f2ea8fb1ac4618547b879a49aaa3cc5f3256d51de1e683d5156549c693881c4a8eb0e7c62654739b721a646d7547186221b4aa37ca9f17aa2fbc1e89280a8db19ec38185f3077a2f62a35cbed0d262fa2a34c65517dd519e5ed83d11551519661c8c3725034a0495353c3a78630a43488c2aa7871a643498c348403037410053c1893e4f0a9c7c59d271d48f60f8923ca2f3077c8bc513784f244da401c27910053b6e17a93c09d933b6c764546381ce47a2993c04b264d4cce2559332a68f15549a3525183ca49428cac2ff2329433e13b90ce911303d4444540d8d265032019c103006539ae21f8e6aa7371aa49cd53bf83c24efa97fc69125fd08fe018823ea6430c24990533183da4cc291fc1e3247d15ee2c5857aa4bf1a6c92f42ab85f60aaa442c0e3110921fe17e887e90f7013443d541b8332506a9dac1e927694c6e349931a86430c5419054618b264beaa2ac3cd28a94d76351935ca2e700e48b9508b861a422aa29d45328ba0282a2fc4190a29517600e945b858e033c22f54598b06515e38983c8a8ab01c40399264a8a702f422f545189720c44068544f896a47caa26c4c70ba1512e1e98906a89308f416f544786a20e42a22c11925f5510e9c59138a883041c00d92b3083550fe388863c8c7f05ec31f543d8e260e52a1dc34b078950e60b9920d034550de16891d2a86b12cc18886830da150ce10f826f04894ece11193b2a86331b41e88abaa85f20bc283540d88164c6a5cacb950d3a356a7b2c3d507ae2d92763d40d1d8e3d92507ca690b22283aa16c657010950ae39d8739086150a632b864d0cc236aa9f9c7390bee18da868d0d1087e4fca29cc11b25e10216331866116ad00be017808487db14e41f654278f26055aa12c21f05fe0912923c0e9248d508e2798582a8431c54a0fc5ff005550761e483f2a1bf089c86f40d585fe0ddc446408581aa021402d541b81e201aa910c1e901d64882a0cc18501ba016a90dc0f724360862367c1ef07e11b3636680cf0d9d505e15e82e6a82b010404e5413807a01929e9c62527a550462c684eb0a094f8610f93e0a62b4c542eb540f8bb215bc2df50c7a18e10a2a06c1bb036a3adaa05c1e5281314840aa5053888a111c829411d85e602ca019c033037204723c5c78b0f35501e30894058e1e146aa01c56d0ad65006278851a9c4b387c71284351c4139d67358e67088239d29ffc4351c0539ae21d8e6aa7fb0dfc439420182f6080402d53fb8bee18429fcc05500a21c3c384854ea7ef1c342a751578446223a3dfc2f922ad09c613887bea68f1cec9a353e184da4f82494c58d12514fd67d3843d1f514fce2239060a7e3204c40890c50f06002c0aa4e6b886e39aa9f7c5f70c2546ae38787090a9518fe17f91aa8c7718fc384863aa7db1c1437f8524a7d71c843aa51a388b21a1a8a6c09b091d3bc60ee914c9bbf272c6f88dd9036e37ba4e5c9cb1bbe06e470449cb837606d46ee40b7818a02dc0bb8219139523062f8872a916b22d446080c5016e05dc10c84471de205f48d153e98b26174a8d1c05500a2013c21d8dfe9de30154027843b1c41230645a91a31de20324062875d0b8a156c46049cb80a2013c4e5414f8b16458a0a6c14f029a005a920c69926dd468e02a804f0876111c73c48c982321432460c8c109922322778c8b500aa013c7788e85087a41927fdc3d907313d4631e92410c7d22d645a8ef10eba032405b84e320e13bc606480c500aa01442e285c30e6613dc2a549cb935e272c0c08df782fa37b24e5c051135e013c4e2cdf702f237c24d7c185030605fc7784947849a1e4c0ac48b5916a05dc06480c5016e1d7410c84e3128d250e4a18ffb0c3e401a4a1c6230c42419a45ac9431169260e349908e929f4c1c42749438ab615848d189c51306250c4a74983938a0314064855b0b8a15847a889830e5a108c4d749c58192031c02a80530e6218f431f875d248126be4e289cb135e164c2e8884f2106187c3aa4f5180aa014c0288f5106f63fea8d1c0c7018a014c028838f0e6a0e541a883eea1d7149c87585049e6b4b441b6494d916a23cc1d3891e928f014402789471c0605f47124947830a05fc79a4943929a251c9f489428e571cac8d1910aa7d3164c9f3c4e92216174441b884ea7cb007413053e38d061a1431b524f83b2493a9f0c2f3111d200e0bf8802a7bf1c3c3898230a7bb04240e553db859a4f661a883c4a7af14dc0c8816ea7ab087c9e9c301048d4f4686085c0a79f033405e818f04314f3636485fd0c6d4f2e05e80bb0dad4f26241845ca27b076489e53c7820606e40d753c5a22e09829e1c44f0d7a212c41053c1851a0c8a9dfc57503614ef60ee810502b14eee02481e50f0d4ee60f1810102f248fa9dbc0b7016a010c01553b5830e05ba9d9c2f904994ec60218418a75f078c0ac53ad88aa49129d5c4130c2d) (ReplayFast.packedGroup 6 0x538c5788b031b0e046c8774b0197da32dca50871d08022c046ca8af91afe4b3c6d04b0188025284a6e8cd10e3a53442758843108e20c4449850b02362c02a6ecd8d29ba43bea6884eb21de142a9cbd281272e352aa83cc210c9a3092948d29129a1520638e9480a59f1a6408d84eb259e142aa82c4c92629540e84894d0a72f1c749cb939b25020f5456c5397a9ae355c6a187250cfa168c9cb550187b253fe42d94fd86820f126c0cd811b3a2bec275867d02364a3443454fb8bea4adaa69cc1b29a630c2a6acd5b1a923504a6a8d54a0cf16a483354f9984630d46018c19185e461e2d194d1230e53de39286ab0ea953d65fd94f3980a4e6c5fe54d3a9a229ac33e4af18e3a1a4c2f98ab10cf60f5443694d315e12d4e5a983a71501537ea6f8d5aa9e303ec19e54ef87ce0e4aa76cbe717de53ae9cd8be4a9d31cc431b54e787aa2afc9cd8ac8a9cb33bc3558ce8a9c74e6c94083d5157d53861ea8ac8a0cf108c83354df8d563552a6ecb0b0236356aa6dcb370736313aa6cc6a90d623672a6bc6a90d62355a696c5a30b4a34b2a3ec6a928f9535635585a3099241d2789c0b71e265312a69c84729a313ac9c354cf8a0a149421a85d0a99b00ac1ac94c789f21c52789c4b3099e033405e80c90ec21bcc197875d056a435c10b8f130036019ca6354cb8a9e15140af856ca98f531c1f892930aca4342a64c6651629529e60c8c23293b13ac78ed38721de1412789c2e3091e1004197875d05720a8403d84490056104402194c90e3a3c74a5394c307b21c74a568f130d262ac4a4e83d5113a2afc56594c18b46443aa53c2b9056a0a8422493db294e5304565865d151d53263ae9486a98f0d641e2529389f205a495e4f1d9e3a32da789cac3199a4a4c08d85a31e2606dc75254c5816e11929fbd4c5056a03449ce81e927ee0f12a62c4d7091d530ea49947ea9831c741ea8ab1291552fe378848e9e3b2b1c66d8ce319a22cd42d1811b04723c72949c71d07aa046c558929319990e66a499490816f02dc22a809b0732073c0e6858309f60bb4a18830501ee0b348d9801d040a0512a3cc3cd24c9288e1d583a9144550c601180c705990e6604d845500f60ad49628149039a160c08593b50e161c4c1e281eb07324c841764c0d81360ad49628149039a160c08593b50e161c4c19883c5273a07ac1ccc053037902de2c1870f016e0e6460653e9a96e19f26a8d28119713036150844928622f8465b86130e3a51e24dfc7611a910e6605b85830e1e139c0a48449073226fc60686131aa119f62fa86b10cf935461508d35a8ee52e2606c61328ee1c6c15084490ec21d745588c0c985320ec2924c0da8ee1c6c6738cc11586335c63a8723023616941a29461105a20d48418871112619ae335875493cf4f0c5588c0d258126fea4b82a10892184c38d8ab117d1239e8c192f527d10e6605b85830e261c3c38584e702922fb4a4189bf07321d7c30988e68733520c1cc49bf8ec20e624dec42d0c8124ce16680c700550e6663c8cdb158e331449985a502361c9c1ec83dd0a0e31344168399106e26260a5852691a720b484194b28cf330d432a8c28816f160c27d87130e1e1c2c0a482a105720f1405b86790ec21d7c03d84491312234c015821b29720f545618acb0caa2b224c8cab1250236c2469c71d11a626424c4c9890056086c473ccef19c61954678467985720ad422a82a10cf251c447383d5158e112456083d915922af48c19129254d239e33c871d07b201ec22488e7137a279c10d802b250226fa4f3cab12502354a4decd5b137a352469a802b0b4a1c9c10d91630d323542473c6790e3a0f6403d8449297e530410d81470056014c02a86412502239c4f354c18e3a2ac497394c125e2046c9408b02a9832ac49408d70a97f336c1ec8932926f17cc43e467987b219e4a4983d515822af41b392f08cf3115403d8331245a1c741ec84490cf200ac10d8937156232cc66b8ac302364bc46604937996e336c499cac70236249e9788cc48cf3014c06281bd872a0fc205bc5830e260f141ec82b909f61c3c0a482a1089202dc0de875f17da2fbc95386a910d622843ab87210e4e30420dec3d900f611240de94932922249c10d802a837b1c6c0de807b089224cc015821b27862f9c445908310ca24dc5588679181b1aa46154937a3063032499c933250224daa5ec86b25e722843ab40b78b061c4c1e283d9057213ec387814905421d843ae8bed016e524c0decbe7153e2f8c97881bd25e502dea5a8449156202dc5f4821b8822185a05bc07b028e00ac10d80b6a9770e7c1c78c4c93234a044c854b98e3a528aa42c71d1aa25214643433181260cc2a5bc85b10d152d638b871b180d52ce3559322a9631c749405481a95e4b9a198c33105d94b9ea408ab111224b9c6cb54ada95a52be1ea8ac0a95b335c38e8ab0a2a301248a8546f97de1a44a37546d8de20bb255bc3cd07aa2ada455c75111221ffc435946c816f014402780b7033622aa797cf2f29262ac444892e71aa552ae3488db0a9530ea454754a796620ea467354a599e20ea459a54a395624a0467254a187aa2b1aa4fc7090c25527641788670a0a1c0433d52818d224a02a4dc2cd060a0bb2a4cc1fb14a9525e5ea83d1153d525618886f2a4d7325ca39926aa9272f841ea8abaa9232ffc601948f8e32)))) (q (q (ReplayFast.packedGroup 6 0x32ec657875f273632c263ccf1305421124a798c7919aa32549538cf2a9e73c4c2be871d05421124a718c95254e4976a518ce50e9a4972a71ccd329a7195c6664f139e2632daa58c3ab14b13c4e2be8f130572026c647844919a22bfc66d83ab14b2529e03d820b25da04ac08f802aa9231d8c63cc2b90136323c3af8c79190d3c4e6688cb708923c4c66d94858ebe33c29edc50d0a0a0da428052f3816e0d7c2be82b9056a435c150844919224bcca429491294e32cc04d82a10d2617cc33d886d10d6211c45093db0ec232c29edc5a3270e41f49f5910f09ce32b435883d9039e073465a93db0e6e44e42a754a78136112464a8aff292e1d8466b54918eba32ec2248c952922525e349925ca9231d742248f130ec23662789c4eb0b4653444218841106221447895485857232449f48caf21ae519e150844928ce1d3466685f30cf621a4a6984e709d20e7c1d58cbd188a4afc52854678e3a0a842248ab119994fa63ae8cd4a5e702dc1af8cd1196e1d8404d8449259f2bfc66d527b8eba33c2789c5d30a0e07d408992ec8afb0ae4150857d19222fb45f28be10892360664a92a717dd30c661c8d81184d15f62be874d054211246188bed1e2649ec93e8c9517fe301432a8c06a4fb19ec2f992a7185549ee60a8c1d24cb195460d4f1388921d7ca758be5192a19ec2f98c1f259e30aa64ac4eb013621a441881cf0226142c2008c86986b08140684c3197c2300e3b0809b08922f9457f8be6956f096431d4aa7841205122bec2b9056a435c15084490afa3244a6a8ab7154e1d7ca5a9506954f53ac38d8aa718062c043b14c038e364a049798c30956f11246018c350e362adc3af866128c9324604d8761190e31e4647c0c908c9321e8a68c19894e119255bcc19156e300a63cc07b0822119401580bd019a073c0e6811f043124b607c81cc8afb026c150844929221c6c2be892d1562279c57f8c238ec2307a57fc4eb29a2210c420883110a249f2496c44905421c6c2be84eb125a0ad404d807b15fe4f0c440888b106220fca688c23039e073408992770a16129c200914c95ff11243b08ab79846529ca68929108022104089885124f515f660c8ab118290d7e1af857d0ff751dca4b4749956e519a2bec0b706be0a8422487490ff615f457f8bd718f1321639b854498f31c7455892811aa62c0c7898c9095ff0a8422494b119a526fe55892811b0d15f605b835f0e9226fc56387fb054211245eb857c956b1ccc2a2457d956a06a493287fd108e15f4a428d5a956b1c7464a8c87191e13ac08d869929c526fe05b8cd08ff71c745ed948321ae0a842248bd7137e2ac46668ab5190a2b740d492650ff621ac33e863b1a9d2ad65eb89bf08920a8438e8ab1199a2f6ca4190d709d631e455a834521e218ec57f50f18bea1c949f44c7988920a8438e8ab11e2631d24dfc2a10892334463c8c8715c206a493287fd108e15ec4df4c7999a20a84563844918f23c4e0d4857d21e249925edc4b308c91d2605b835f17ae1d225ecc8ab05992f5e4558af1859a2aa60678464954f4a0460d48ab845e184a3a4c2a108922f5ca35871b111620fc3a48ab111562f6460a81a9154d1d265ed8c19155206a42be435f816e0a842248f1306be2bc43a49492a9d72feca798c028e9335443a483d529422afc95384eb29a621a2a70c4eb29a2534c42147498e922fb4953886910622f9427592f317d617dca7553f3aa122fc26a8d4e117dd2bc678982a10892543438e8af11aa24a0465b4d518e3a0a842248d511ab52bc6a8682b51e2602dc578835f054253fc33093f2aa27046c56353f3a9aa435c2248cef2a260e7c9f98c4eaa271c7466992f319d5544622085d0aa1f14342008618a9ff1c74150844919e64a0467852f38e4a1ac433e94ff10d60f6497954ff89d617d4392867d29fe21a2a86c44905423c4c57894b517da541e9408beea9d753ac2825465987230dc3489464a9f30e7c62754f58a1653ae20086169e5f03e4271435f95e23c4c05b82a1089253aca7c95070e3a542c797871d29ea4a0455f835f1585542e38e89912a130f545655507a96a0e6495386a910d221ac4508bf10e421d5c1ec8be917ca17cc27594fea9f32fbc56494f587aa52e2a75ccef17da32dca5094eb0caa338aa75c71d28e636bc6c78b0d09d6046ca71c88110625376204850aa9ab12cc369435fa54e1c842f984eb10d20d7c42d54d390620d9c28354c5a56e2204380928ca95f365432a8da0a72f19546c252cfa73630526c0d39b18392c1e38e8ab115852bc678980b721ae0a8422494c50192033425384b30ebe2bc45808b07259e1c746c09493272d360638e8b0129a652bc9408d80a9a71c74a718cd329a22114435867d19d54b3ea7a950729d6534a583d0d716021d7c22494f929aa435c580875f057201ec2248d69091e1004208802b06b22c1c57c8d7f1b42366c08d84eb0d56142c416908325464c8a583d4dd19a2168ca6884eb1086211c41888a30a1653dc08d8b069ad3120c30c4b018bee53a2578c75f05720ad486b82a100f61124580848f013200ac6b494ed0e3a520479794e315e233926b4cbed196e528438e835919de4b3c6ca8d7f0d3213ac445883f0aee0f142d483f1252635a2967d4a10e3a3344a688847112643be34c8ce296031d7c2248401160253b438e94811e5e) (q (ReplayFast.packedGroup 6 0x288e3988640918315745ed93968e7b1874511942321ce3604578893317b6520c86b82a108922304a4394770e7a2c14a4786410e725222499c07b045e24ca582d477291e31f466a8b051b3206a45eb473d88920a84a3b948f0ad652149458bdb290633045e790f10e7a1c2c389839129151cf6197948319164cf439e838f2483064414a50f1a91e4356332865116a12f3e5ed90d727d22f3c6d548c1a846439c5f68a2317b6520c86b863b1182196c3288da691831c746d18c971b5e35e46c78db50b4a0d1427688c099170b3418286f29447508c8738af11b02323c1508449272a08b411793a51446521ca3b90f09447508c8738af10c3a15546c0813f2802120c5118bec96a71cdc3204a2385da0cbc511461da846439ca428af117b6520c6c08c8f21ae0a8403d8449248249f430e8c8b0e161c3c38990810c820acc3af83ef072205d469a8b5329762fb2645c61d24fa4904a1190e7290a520c6c082a10892145c64590d508ca1d7c06783ef071e49ac69acd3506be51ba935c74917da4b9c586c71d19a249ac64b81a91619187693e942321ce2f6ca4190d70542112430e870b0e1e190423284a7272e4fde69a94eca72f33446778cdb267313242d194e520e9187693e942321ce2bc46c0807b0892145428b847f027e24cc3b182a1267a4ce430e94b929d94ce66688cef19b613242d19070a4fb508c5ed8465099e49f424782e30de54b9e90694baa4fb508c6c08465099e02f486b848305da0cbc932c06721a14906a1190e715e2360486b84f12566153428a813f031211fc86850f1a91e522a873d4231b02323c15c857d0136325460f8c869b3b1d742b54c9580f630c68408517024e00aa612c09b057201ec6478d812102435c99c8c1f229a129c9fb81cc983f144c0e74bcf8d62419a5a9cd8f1b7235e4a338db48afb26fc2be4a818bde18424dfc40d0c3115f615084490afa26fc3b0875f1b3926fe15c807b2846323c6c0908121e215f4150844929da1c74a4094e7294515f62be82b92846323c6c082a108922c0c4df875f190619e49ca871d06b20f141ec8a81169332546714a819b1e51cc6bc8a3b8e4e16a48b149bf960626fc3b149e7a5ea17424e7c827113a460a4dfc9bf160615f415c807b2846323c6c09081056a435c22485610e865354641939506b211941e28715019a439c1f8863b17da096466d8b530e3a334467786991126211c32c907d169126fe58182b900f6508c6478d8108ca00ac066876306b20f1415a83f113231cd43a2457d857201eca118c8f1b02420486b82a1267215542a98551272a43c41ac83c507b211244e7857d13220f544f3865b27e52646618927d10d622844c894c1184a195460f4991a4ca30522bed48f0afa279c38e8991137e4b9c94085a31506443c97a9114939f435c9498a8114760f544e74a3b986e28ec1d28bce9503112433c871d24822a04a574d81881e0264633c465094e123a540cd8121ae0d6494983c507b2319c1d58a8098cf168c8b0869918ce0e945445241961a363c6d78db91b462a2c2d181fb248119e61af867928c94ce603d85150a9a103ca20802aa1e3508c15a82b925e61d7499c90f1191e4e5c1ac8465078a03341f8856b2933048c8e4539785724e5603d802aa673323c86b807b0a2a145c23f8465005602f4091806521a14a16a4c8ac2a1e3323c86b8555250a43c2979c40f01321194267848ea1e304fc8785285a1ae0d649498465078a497606683f0a1e301ec015835902224a4c36783c49447288c6784d9d9b3a43c4a8583d50cc22b22878cbef0cc22fc26ced4b90af936069cb8d8c992b19546774c8b8a2a11fc2f64c83a9422fb2640c0bd08c92f5e5eb8ce698e316946b04bd799823334390857b0b4613b4421884110762144292843b0ba12c0e3ae8ce30cb633c24f3caed16064e6c57a491f881e4a122bec9e7291e1c5c616435f8e2e1c646164187923e26641cf893c816f02dc86b82a108920d7c04d857d17ae2bc40e781cd03ea49741058195030e15346388cb719161c746578c9519020f349404c8199064ce46404c959a6e4ce46a54c8b889253aa638c09b15e2073c0e6925d0416360464a8c030e36026c0e7811317b6435c150844925e631c42758c8b25024e541e68c72991713ac38d8c8b068a43c49488da516023672645d291191531c638d8cd318e24a02a48c71b11024adc41885ef29e94bce38d94e309d652449ca92f2a9235244a53c3cd18f5524638d94a2a4bb0514176801d060a0b32578c02915e1325604d925d192a073410594b0a90b0334232525da90a4972a3fc841252d31c61e68c70a7870f3463e4d81854211245f68d8117c949f69e1927ca8cf1aac8334c038e7e1d8a5ebc0b70afa0a842248c0317c22f5c38e8c6d079a51fa601c0b706be15f43b090d724ba300ca488bd70e36026c150844928ce2bfc979ccd725e631caa48c76124ba1c6c6018bd7054211243ae8c7d19ce4bce1e68ab0a59f1d745f8525d813632562248c79a59e33422bec35f016e323c15c857d25e631e464a925d2922529c1d58a4ca4bb32e432a8cb29e270e7c6204c9598f23c4c2be82b9191e0a84224925d2922529ca868c95254e0eac52d550d8756294292ec4492a0e325495384490e3a4972a83ccd30caa3332a7fc39f188953cea4b8ccc98f33c4c2248c791972) (ReplayFast.packedGroup 6 0x6fca48859b27160f5408d94af1ebe336c94bc69729613d7e39f839f29621a5c6268351294a3d7c85d9297198952c638d8893106a543aa57c73f16f20e7c5b38351294a3d7c85d8b75252f1694a309065105e10ec94b538b837e52442cd871b08922d845f683990d2e2244435886f160d3d7e27b938b0e763d7c85e54a58ada159427b93a10e763d7aa48c76129214d4e38d9352a8df1c6ca378892a92352440df927b28d61c6c22494590eba0a8466f8b8317e2164c1e98ab0a927309c8c18c10a92306fca4394930ec2338c0a485830e262dfc6628cdb078a0f4c3509490a9271d84a4381bf0cb6524aa51c3d3152d52862c98ac0a92705242c1871316f6335c66083c507a61a5ca48c5930b4a0f648b054878e7e521aa42c0ed0de52a9e04881cd154e073aa40c73b02c61522a3bc3a7144d51be41a9444a8d71d74673545d87b20f0aa2dc6b118654b06199832b01a1303686f944697af102c34a871b11262204558882b10ae11ec16a940c96d30e7c5b44ae190de2f0a566c89110d621ba116c22d28b12ae63ae8b82936b1a4c606486f8bea1ac433a44758eba3d921ccc3d716c108b60df844905422f5c4da83990eba08b455c92c1037a11d457041bd97ae5174a2990df00f606f223ac74b0e9e2a645668add047a525c434886f10ae1f6c98d847505bd2ae62ce8cfb0cb6340a116c1bf0732514ca2e8bd721be01ec55c81bd88be05240e680cf019a43042c181cf21d208b438593b503790e660df8bd7136a0e64960945b196d519e3ae8cbaa8b70a842248cb3291e0f4c5b952c1837e2f5c4da8bff0eba196c60350f186860daa69ac739288d346e68d86a10d3e2e2a68dcbb90d46346a606c6970d2a2e1a1ccc399037e1c6c5eb89b528a6437c1508c8b089234d46068b7f194e2b1c67183d30d46073c2058893022643c2606c71b27d230341e98b7116f6516c54b4c0d95624adc96085ef0bea1a946068ce09a6b052469a546584160512a2dc40b292e073c4348583022620c4273850a981b19043858582873306fc5eb89b50542112438d8c0d07aa0e645bf8ca719c608f4351808327ef422416f439982360f5438d844915620e646514c0d96c22fb45f483d715612f5e014945a979f020c449882b08f526d6a2e845f218208bc20b8616837f06fca2c4331936a32c20dfcbcf08aa06fc60693f7066226d62cb8aba86634fdc198875d28c90cc69fb8bcf037e0cc43a3876105720ad4150845510da01ec22489b517fa352439080d100562f5c2c183e709ce1c3c62e821b068635142f994b7292d4fde0df859b0b262f3c22a8c0d27ed510e5679443159a165456d54438b2e167467c4acf8b32164c2cd8ace979f2f3c0df8ab91936167455d4ab98b32166c55c41bf8eba06fa9cbccbb1e273c4c5f041bfa72e06fc5f09443197551963b08d4ca8870ea46b08b288fd71fac1b5540184720b9c1978b38a7ef1d8456053978ec24e5a9f4c6950d26328a9cbd397037e2f9c66f8d61274f0ea45975397837e4e5c6b094a517d94e5e0df80b7179e35849cb8acb29522a7a9cbc1bf0e3602dc645939719562fc434a811b07aa224c41a84050a194e5e6b0871b272e046c1ea8d690d2a224c1d483ab073e20d458e8a1b28c2141c59584e7257d4e5e6b08b1524260e8c5e552e78d622faa95cc6950d26347a93ec0ef013d43c641a850c9ac30cbc1734c8387462c520dfc0b7037e1d7464182a1179e4fbc65b9493089243c438e927d1a0635846ac527d8e3a112493e8d61196949f63288cfca1e352d45f98d611801320e64190f119e149ae95e938b02c615b2878c0b719062fb4878832f294943c65e783a9166a360614f924705d9320e0df80b71b02320a780cf011e2a06dc7534d8185422f3c22493ef1b021a548788acb0ca22b12878c71b07aa046c95b8701292136069f78cab0ca232926b4c3a9164d320e0df8bf10ca22c1e9f78bea90db13ec2c1474d894e117a0dfc2a1016e2f3c22481bf0e3a530c0df82a1016e2f3c2248b070e9a320c1ea8ac31572525c205886910da215c415940d08f608e403e82ed065e2a3a583c1bf054202dc5e78449160e523c653840b0d3e544c38e92da960f06fc15080b7179e11246518ce30e3a1a5495b88930e0220d4283811b160d358634a94fa87331a54a6241bf889202dc5e782a107321c6c5ef8be9153e2fb4a35840b292e2ac4434886d106220ac28681bf08f534d65ef8be917c62fb4205949709d24ae2648c5a526dd322e257845e97af160c38983c4979f160ca2c84fb0572117c3b080bd019a430404a81cf039a04ac10c4af19ad20baa05bcaf1290a02da5a4c4eb09d2358205bc0b7078e0f241a883f106520b9a586c72722c52bc605b94589447120437882e8926717cc34993a691830ae464847919d663aec3a98eb88e9351544a8473d88fe129c28a84f308c9187605b94231b02439c5788933255a02dca1194850c3a026c0e781cd025e1cf4289916922991cf604d81cf039a435c23284a70f22434233cd4430a99187605b942321ce1874460873d144615442af948515e205bca4182a108924a2c69a87490cf252ec5864a238e7a508c87382a108924fdc3a48bed16922c3239ec7612846306439e48c1816e1874a1190e719023604578893317b6520c86b82a1089215743ae8a2327ee2304582c4a709c5))) (q (ReplayFast.packedGroup 6 0x501a973cc2f22c24b9c6254d3596f2336462383d325ce4d0230ec47b016e2b0ca79861d1ac252a223dc0b708f621bc2b88c87999a162c66b486f957e162c5604571881a321a23dc47b0b1633349f78651199d11ee3a587170892335c665840d27de2aa43908cd90bea21bc617940110d215c423d4aa9955234d2a8bc3512749545612f8640aa1f307c64a550d80520d5ca1083c30e720fc2a85c2a1256d15f632d857c956f0f641e3457da81a118c0d980b7156e1d84a7a857d137e484ca444d678b52359aa7ac5910b2e332a55bc0b70ec253d486b844929e62ebc38b83d5112221ac4378827113a2adc9f58cd729f7168c6664ab78d4a33841d49489156e2cc2a7ac0b70b223334a79c40d08ca033c0668d35242953b644094c18fd2215c1b594c10c1d531627994c4a97352e466f54eb8bf6184aa73c2b905d5538e1d58a54a9c31cdc38a54cf84a617fc1184baf8d262ebaa62c51527624b2aa61c3a51795530620081130a3552e62cb8acaa96f0d441f283c2a947528c56b859515f9528e2ce85971a315036a1180b685471bb417340b7854602dc65b54018d6221bc8949322816f1d7405b4d9586a21cd438a4d35a53a0b1a56dc6970b4630ba0dfc1bf0b16164456d41bf9a76165c56c40b7854606fc2248d350ec232bc658858b0b46365405b93ef16e632d434b8c2e9b2b112464d869527de30bc65a4d358ec20a8c69a81bf0892365434985f3195e32ec65885a3185e32d4a0686a52801503633a912927d5500615181bf21ae0e7c1d48c41156e2ca29f4c07b019e033401583f106b20f0a93dc32f05d936561518cb29a6b0a8c5f04c2f90de44a44604ba78d42209a57fc23d04722c421ccc399153d2bae1ea94a28cd7166c3354a81873e312a48ec71b1b0a2ee46ca83d32a050a8e3ae876105462e9c0df8aeb123a118c63c8ac719a230bc93d8cdb0e4213ac38d844929a24a4457f884306c6120c540885a985f4fbc617491d8892338c6688bed19b624743508b7e95d706fc1518c7915d6118a63cc58d0b2635fa575c1bf08920a8c5d38ac7013631e2151c75d054519ae2c6859315d516ae44e88c085471d840df82a30cd64fbc2d58b198b1a164c66545ab889216ac66a8b1919bd16ae2248d350e3616ac5bc83d30d2e2244435886f19b116ae38d85ab0e0f2ddc1e98697112221ac38352e787b24bf269acbe517ce53442d18d35108e30cc45188c09a6b53442d1884711464b9c9f54c379126423c41a83630a0d19ae33582a2963353442d18847114633b4460c6b10e4a1d52335cba7037e2c64335858d182e2bac46092968cd706fc3354b19837e164c335470790de333a335c0b708c5197627593528b5713ac2c687210e3653442d19291123a211c1b188a30cd61c1a282c2591a6911ee1ec8c3710b50a8e23d8ba70e3606fc22482a30a0a163432e8b830b56337a32ec65b0cb924762c6871b29a25384848465d8b1a1c6c66b8b7b0b575344a7086972121141666a865b19990a8e58c8be516c22fa45f88921123a2f9c39094d10b464a444228847108221ac4518851292e16ac88785d30ba20a8c0c080e5227911ee0df85050cba11ea94bc09b05d519760df865d016e16346654c3786820f0a32ec593016d11ee2248461094e12cc23d8cdf19ce3354a688843108a215c4359497054232aca00940c88f7305c32e8ccb09d6335c23d8ca08cbb1c6c32e94e129a2211c9f488928cbb333432e86f3065e2cb2282c1bf0a0a02dc58cc58d0b26304a282c44908c2129c2598c170a0a30b45fc8b191839305e2c685990b26342258cc4eb08f514165f4850509d611ec5ef45058cba1bcc1978b1888f71a4c2058505106620a4435847b292e01f415082ea974f06fc5d38c16985f30dc3288c2e982f11243b08bed19b6046c2cd929119a12e9e2cd94b7016e305c1ea871b037e11245d392970eba4fbc3b08b830d2e222c41f886510de367ca688d8aa52f2e9c2cd94b7016e305c0df876108920f5408d859b0e361d7494b86931562220444582a10fd220fca5c823d18420daaa5ccbad29a22ed294bc71b1b322ef46c486972a052e9e0df8bdb037e166c60b811b07aa52dc05b865b174e119406780bd019a4fbc3b092970366085c08d8b7d0d6252e41639214a9770d641e454b9836600740148147013a3c025d3c449174d2ebe34b8b7a974f046c2cd876129120d445d38697175e52b615083c8975f166c38d83d51116219408d81b3295a4a44a794ba7974e4a445d754b7837e118a611c3a91661305e60b92ce98430d041e44c178cb6166c38d81bf0892118c05b8399296e222c41f886518464fbc3b0886f182e534461054b78d2e2d82611cc1529a2308a90ad215078d52462908ea496d300748c449678b4a1d52396cb69178d08b61a1872d10e106fe1169491037e01ec4368967295f18643098411250552463ae81bf197611d632d8cb2837f1d84a5781bf045a5244a5284750e3611245608ac7152e164c34b83d3112221ac43793ef158952c642a883d106a1c9c27485a5299d52bea488475037e08b454f94a590da1154a2c85830e1e1c4c1e28617061e120c20882c7039a2a9c011939c88eb1d8423a4f5f86a22ae639c839488eb06fca488f5f08ea166c2248ab90eba1c6c6788697112221ac437938ba7de33b255cc1bf1571239e2d288e69ebf) (q (ReplayFast.packedGroup 6 0x21ac8418bab0785366627885530a2935fe66f839f188d355631e86391a4f12dc2164cc5819607cc8744c798b16222c41f889110d6168c9c387010dfa19ec8b18c0d85422ada54dc86b210650048c18a9b1ae52f162d4875497570f6454d4af98ac242c2567c35118192a6e35486750df61d5a511c1cf0396514c22a9256924f1c7444088910fd21f5c1b582df00fa496248ec55b216115f608981f5039511e663c8cdb0afa32dc23c814928b221b422a85830e260f1460c83d9003a008c553939d0396044c493447988922c0c2be84791772336c65b859314462c0c23c8bb90892164c32b891c94471c745e28d5507a6052444585831aee420c38992a32305244e398814928b211542c190df28e21cb638789bc88f3288c6cc8cc5080215f438e8b0308921cb45c584791a922ecc57c8d15159e2f3a396cb0314463314200857d00f6112423f84111a4e32dc6bf8bab10da051c677869d12262a6c015811b09920d5c2fd8f290b4a2e8427b87150e661cec3964d7f996e36642c9871d110220c420095130a19349e6cc871d1a9236845d98af90d3a166c08d92da94473314200857d1606112463c94a51446349c5d5d2f3172a35fc34e8bab0992168ca3f94d09aff52746c64d278892355423284b321ae11fc3b18b0126723342511c57d198a31e438e8bb307a6288a63cc463037a5162511cb031b422ecc34e8d490802120ca528d7f18f213ac440883124b2142a23ccd271716288c6cc871d112620ac2248ac716fe329c263808308f1349e38e8d9914462e2c5e28b0b1a4e020c449882b098611e2662cb03198a3506677869d16fd331666d857d28ae36646a08cb70b261c7444088312a2651840a48cc4a8af15f46a09459294a06f26a0cb030afa35026aac71d178a0f4ca544d4199b635046aa8b94a30f36e434e8bc69aab4fec2248cef0d3a2eac8c38bbe9a831c74224926527f652a493292f30e3a222c841883f1a8253446684d419a82515c6aa54a9a5e6356ca818d8ca5e7164c2c58d40a22b00ac1ab94208afb508c2be4d9d8b4a44526c2c4c3271d2e2e5c58d270d462f12511c5970b2a2b4a2bec57d08022c0c97994a91772435c2248cdb29ce53cc51192651b0a162c38e8d9d11021c0427688571ade2e8411e860ea9e736e432b8dae8afb2c0c97994a921ae336ca73851b0afa36166c686571b0953b60fd936e8afb044c5dc84490afa288c2d1871d089249942c588931b3a215427685d1099235da2bec58b0e3a2f1c6d783d3047a220444587e9107e15f41b554e796062ee42248cd109ce1c742c592651b3952a6a798462a60f222c39286ab0b4a4c1a5c5c69b0d3a2e2aa2bc5a329ed50362928dad9076210a5dccdad0d3a1a645dc4dad9b5a1a845e252f38e7e2c0c3b152e7807e0272909c16d0a9d2c0ea068463242611ec581526587a62dfa909c9bf016d07060fd81c09b330f541e98a9a991f1b1c3794c718dae1bca612c32b052911ee3ae847a95c30f4c5be4ab587a608f4a764aa98b4631c2511c553156911ee3b0940d08f6118a39ec73d0b1e162c68c473d9b061654687457187a62a7223dc47b17e202dca068c8f21ae01ec5708aa925e615c48408465057202f42679385229a0cbc28792648ae32b84554809b016e50349798c8f0ae24534a73950e8ae302dc2b890970e7a288c28d8c2515b704bc2b54aa995c202dc23d940d191e01ec88d8aa908ca033c06684cf2952420456d95190d26119425987130e16435c2248c23181a0f646cc94ad291d303660683c295b71c4c23d8adb27de339a56dc0b7281a11ec22492e715b52aa688d871d08922aa467386930be6484c440888b107e335466f857d29824fa611e8b82a42733542c58cde95532aa41ab92e6a2370f4c5c14d999b32162ca008d9e9b3350046c54adb9b1236645de8adb1b55439e39c85ff0e292bc66c4858b1b312b8605b847b281a1124a858af10d262b8487395092a161c74445883f19aa337c2d193870dfa2adc8b14ae1aa161124575948f0542515c224950b15d6523c150871d0d262244435888110ae209c4288c8f00f6484c88d8401081e4c6c232823d019e0334570950d27d1446ea85851b19aa337c88d848f007e320404e551987e243a288dc4bd2235484e224950b15d6523c15092129a6b00fc076809c95e3503423d950b016e34d48738af119cd54562d485a31ad9542e8488d830b222bf2848c58b0b2e2bca69ac0b708f65034a798ce688f75034231940d08f6119406780cd1a6a0ae490a4d9da1224e1a611c70f0e16545223dc0b7281a1d84647807b1a6a4bcc840847b013615c464a950f091e146c511812f184a367223dc0b7281a34d423d87611846439c64792f324264fa423254a9812e521e207848e98330f241e2830f058d2aa6647840d18322aa4973848f08ca0d4404b93e8a5cf103455483c89a6b02dc23d940d29e6521a64fc5550a89308e6118aa50b22304a611c58b0b2e2a8a513c39f0756290223dd40d08f6118a383c4c30ba1187630e8ca10b1e332a30ec58b0b2a327a2bec705270d11ee32d8761016e15f4a06847b0c3a1c1c8738571270a0cbc61147078e2e11243838ccd19ae2dec5d785a307a6222c8b0883f07b24e1c380950b078d1c1e38b8449081a4fbc5548707073e0eac69a85a3144e0f4c34b92e6944f10345139341825e) (ReplayFast.packedGroup 6 0x458a7abccbd0e3217cc354875b113a227c4338a9b05420f2438983411eae2d9c5ba8b770e5213b442d4f578e320f4c11e88272982164cab94bcd979a2f461a887352502565a5e6d10118121d745e883d9078a0d045e6871917ca2fb45e58bef17c630862f9956f09da4d5a5e8d10118121d745e88bec979b1c9c3948bcc97a317cc38c8be517962fbc5f1872922061aa4276889d10ce21f46108a9a922704bc45ac5610a2d14463ae955b17a25684aad8bd1035a14441a8834b17d254ac48988b497a31d74aad959f17a1244e1ec83c721d2437c18280bb0196086448981cc97a31444386874517a2144438983512a561d742b3891f1eae032c05c833b00ca0a7ca904a718b4616945384fb7997a331c5c08cd30e4e0f4c0a74f57aa3202ec0328f57078e437c182933a9eaf0c4c184933a997b168c65e4bd18a220d2ca9581ad0b7a1d745e883d9078e43a418880bb019e138c8318bec97a306b4288834b181254ac1ac835102e216f43ae81b307662fb45e894351eaa41347cb95190092021c0ee831700e202ec06782ef226641dc10c84e30d6e3ecc83880e501652f460d6851106962fb4604835906a205c4a9587130b7a1d742b3891f286a546405d821900ca2f44354875b113a219c54d82a1078e0c4c18b8309200e3e6c7ab8e891f6e40dc1398185235150d65f685bd019602e406684e30da6418ea9b8bee9227476c99d48b597d21c7423c8ccd1552162c45a451198320f24117875d0a22365497288330e620afc05c833b21be00740d685bd1226430c032906326770a64a90528da97a2a6a489c75d0a221d0c4194511835a0f14a998c19005213f438585110792437c94683e712254a360d692e5017203342718465090d418e3668c0917da51f483b4a9b8be619da489c16f072922d65868cc088f30f4c5bd41ad835a11e40a484f70b72117c2c34479ab461c2c38984fb18320f2400e90df01d606f4aa685c525ca02f40508395276a07320d6c4790e66465c0a484f70b76167c45a883306a2549404b95192b3a06b40e64833a676306223cd55b2b361c4c2798c19003a106c23c954d2a96171223cd59b0e26306400e84f309f6555c8808aa7078a0f641e482a10046139caad8585089202dc4898455286a138c9ce81cb022611e454d88330226418c2c24a9b8d221a5c5ca92f1174520ce94685930a0e20cc54d882ca51b50046a7506388921a4ca4b95a510d2164c9464479a17611e483155a5889232dca4b886b1142460ca008d32aaaf566c3898c19003a13ec27990c32aad06f60de8584ab47160c2c3954d2a8d56865dc86910d2e2eea4e7c9cf1a61567e3498bb8ab3b04ac04b81ceab37161c2c184552a9a17126a1c5930b16350a69ec5930b1634f2accc40928213dd644885f31ee955861d08a3294d729ac33a51e180aa478268dc8432ac126d64da8d1aab2f30641e4802909fa4cf2acac1cb039a00fc0a25593862a4f129bfc4e926fd56463978526ab1f02f42e2558d819a1372ac5c3a31481562608781709b5b36b483e511988924462ac0c82f2b0151fe2c5947eab03560449455878b4613ac2c9834b2b0e227c88783d92875561e41895810a0d15e641f8578ab0b168cabf5583826e0dc294cd29921b95606089836eaaff101426190fb2821210e4218831282155f62d294f6aaf703acabcc041039d438e27685a121c555de3ae8b80aaeb1004a0852e587924b941e255738b1632ba30ad55f0c2955c63ae8cdc9a2f166468b4bf38b2a164c5f9556f8d521ca43aa556d8d5255ae413889d0ea955a62c9889aaacf161cab2c4b108bd33de2cf85d098430a846104c17982e33daa3fd47f270d3c76275844b080a3c72ab1c07d03a15586275908481d7072c0e780eb0141557e00e841699f300f414c4cf799f216542c58cf699f333e42c78d3aa61f17dc9874b97a2362fc25cacb950d221a5c5cb4c8399062f2aaaec35707852d4e2158b52aab7184c38885fb183155662c9858d1b05555e0a29532aaab5544aa9cc5107362ce2aa8c3a9073e2c72aa7c3a91435553605f8cc4aa9712ac22a8486aa930ea459455478962171248dc07700f602d4061891aaa8b1194245554388624342aa0c01f2a5d54fea9283c2aa7b008c11882bf01a14dce216863a9837009c60c4bd1981e306c51e937317a12b6e28a8adb0a3554ee31e863704ae1b4aa9cc34b24e930a66148852aa6f13243549075181316942d18c08a7f303142e193f8aa6b05f42935533aa460f14a98c1eb039541be2d186b1089641baa97c3c5078e01e4a92552d80f20f1aa95c0b5017e08649ad5529aa4a3062a93cfa32096173c826552586ae0d64015427185fe09c2a90d521073a0e9c58e552194820e6c50d4a27944e548462855238396073c0758218aa430e7452e4c6798ce1232a8fc0ef09c5546ea8d8c46aa3b0c14163551b873a294a9b8c59526e1544e1ab85fb0e29543e225939a97172e2c34a86970d222e323b5c0490ed5279e39389e70ea9225e44985a5112d543626485d0aa07112ca4e4d8d8cc23632981c5f50d624c0c9915187a30e1a5c3488bc8a9e753cc34a8697171d53ce5e386a31a51539e9cd844b16e152a638792aca94b16944f393eaa93b130c8344cbd8b4a32f2a2bc5fb0bee4f4299cc735250315843a25259895a138a5d5c44b0b1e4a04448888b0542))))) (q (q (q (ReplayFast.packedGroup 6 0x556c2be87db0b16239c0de955b113e34f23edc57d035a06f4aad87db21ee273c501d4e317d1273e93a87db8afa06b40de955b113e280c3208baf0e761c5c5bd8be9199a0f4c39085a30fb6458a44fc4f7154d15f60d681bd2ab62b3c2be858b113e239e6628ccc913f164c0de955b1a7a34c4ad187210b4a0f141e484e70e160f6486f8759113e20ec293814b072915f6aad8baf0afa33140d68717037a556c47392750afb06b40de955b0afa2ebc38b8a0311cf2fa423c8cc11f6e33322bed55b037a0f141ec89cf0d2e2e445ce92f10afa239a4e7cc1900462b3c1e283e707ca0f64ad184e70792556c0de81ad0e2e430c5f484791126273c41a85070226072c51181f515621612567d55b037a06b48618640940732ccac38ccc936b0d441a58641a9122fa20d6c1bd035a556c67341bd936a06f43208351035a35fa4dac1bd0c820d2c5f341bd8c822b3c88d81bd06a251d20ded11b037a2b3c320835106821c4c38c81ad267631a45e383d30e52280c6c7858b0b46458c55a888106f20e74380883b1516149c4da4a03959e06b45018a05037a19041ac83570e26568c2c185870b724a8c09c802a837b446c3208351037a2b3ca3a511b8c822b3c1a58bec8fd708f41e987eb26352ad638c8ab4959f196c0de911b21ee19041a881ad144e2b3a88dc1ad170606b4567911b037a17cc349864106821c4c38c823d298222042c58cd50c821c4cad152a38a36073c241845e959f19041a58ace9ff7195c6d246418cb61902493c70f1aa9190649386409fbf1cdca104fb7a54628ea7abc5ff04a618f26a1c837210613b42d485270eb2052c7fd4cc589e63d5c553c8330e762a9a63cd0cd0a4d2c36a618a32924f196c4934aa7954e0522493c1bd124e13c458681bd124e43dc0d690c317a3289c5f84ab18b3e4dba493cab10b1606b499d90c317e2446c2d183c905421c64413889d078a0f6451d8759174a1bfc4934acf835a2fc2558c1bd15622b3c5a9c4f1161b1cec4194acf837a06b47ab8cd4956306f40d692e52a9a508c66a4aa78b764b924dad0f71af11f6e1ec8ace8e3f0fc418b83130c7506f6aad81ad19ce06f4320c1ad19bd0cfe1a1872910b506f60d68b83037a06b497b90c3267619041a0835119e2164c66a8719172e13ac2f9908f18f20cfc3948671124e2f4a320c1ad19e206b497b8593218606f438f81ad25ee430c0de907718364cec1e48c1921be190238fcb9719aa2f4465546418be61c642c98b97111621941e482a10cee1a94413889d078a0f648c1822f003a4c0c55387db07ce54f44da85a322c61c7c37f892729261904a2d49b59b162d4c6b24641885619023edc3c905420f1438c8593172e1d443ed92e519aa07ac27585a3039a350c03e944917a506f60d692f70b26430c99d8719136a0f141e481bd07b20a845b28bc722362ac44138449113a161c8c184f7174926d6389835106b2568c2c18587232e16e42dd9519018e02ec7db8fdf08bd06f60d681bd19e111ee39d9112837b0f2460c822f003a437c15083c5061e0f6460d81ad26761c6497b859321862e5c440883108f606f4075859f2a9a044c4da951925e21a943588b0d0816458c37e850a961b341c692873b0c7111ee0d6933b2186306c83b83c507920a8460c801d004608bc86f83d90e322a9c23d83e72a7a11549d685870b0a167c85a84b5136a308c358945b1aea0f4c586447b983606b49728cc50b0a11ec3b1533b8d421a4c5e351298d5255bc8948676a5ef06b465d52f3a9fe2f92934c2a10d4a19da932c33b01da03dc0e651a9883e18da81bd26908ed06b60d6955b206e335a42cc5530e89140e2f9871909d221c442c87e72636140c1b551158e4e13b42d493170eb140de0d6875d206d41de0148c189a0b16a468250638ace1d1281bc65719b9401e04b81d09fbf5674a924fb7843256527abc4f32b45350e413889d0e52440c84783d929f930861a1872f10b52f5e2a992b297734bdc3ac4b7786b230624daca9b22521d6a0d6d55b136a06b4288c75d19c906b64da8511035a556c6718ca32a1e33324dad55b0a22195c5bb858b0e3226d42d18bd7104e21443838bb897af195c8618bd707a655da5ebc75d17dd2f462258bd6979b1d745d14bb98eba32a25bbc1ad0cae1d74669497d898e4c52288d55b0eba2ee46728bb92ab61d745ba8511035a2ddc4c0873319c633344be8be90b461aa42c5871d08f2209c19f889d196653dc27885532566049c09c911519c12dde5dc955b0a2206b487f8bcc867f168c38d882716ee227419f4bcd9a7a0d2c6668cb30b4613242e8958110a12ee6aad875d16ea06b432b8cd32186162c38c875d17de33bc5c083d3047a17cc5bb8751112231e433887db10ba112416f931b00fa10042464b7f8ab61d125bbc5a30b16209c445889d10ca1d6c606867696eb2ee434886970d262eea4a7c94f0ba514463ae955b16ea5684aad81ad0eba2dd4288910117d21c7423c8aa919c633046728ccd0e4e1aa42c5956a96eb1d74aad959f0a2206b45e881ad0b7a14445e6875d1eae0f641e283c70e260d041ab82a1058e0c444898b74924f08f44934b758e3232f46a18b6716ea2e045bb8b7f0e5230826a1c3d3047a249c7ef92f30d52350a7abc1ad0a222f343ae8f569737168c5cd4f578e3232f47db8f5724ca3344626858b0e52) (ReplayFast.packedGroup 6 0x168c59642a3a7de0a8aacbc73928fe1c52ac3d5510e294bbe977850cab0b561465d5431a8622c72ac2cc5119be31f49b38cf0ab0348f40cd55778596558c952557397c655be1d48b2aaa9355245f05011a04e3f441689010a86b0e540878714a30b02ec05c83ee8547010403b82a3230a03b40508335018e0c1c184955b00ee184ca578709286a3d9aab4c73b298d4616151914b0de6461424193a90c254616151914b0ec21bcc8c29365a6ca184a8c2c04124da3d9c9e580a1081a461430955638d1a1b0c162555b8c261c442fd83712aaf04940155185a29645cc38785f92462461469d90d0aaa30d341a7802aa8ff0d4ca3f4fd980a6031c7ec514b8082452aa3fc35500553fa625584dc9cbb39747f4828f1c85397613b827d1cb950c61ee8b20a7130c5413151858972466406586d685471d84151494d82764e22151d39128620a8c194804100ee4614aa8813b129a53ac61851858a2615aca3f873b0c261c448c25551a56a145a9dac5952aa132569da95228547325404d82a3011e0b9c90cc8ab24321bcaaa9cc7d07ba3142aa8c4c30bad34b62d28d6494e734b45395219a4320b32a18d43105ce0ca49c8812f0c261c4438491858bf6098c8c2947eaa9f161c2de5431992a50c40678bd8a8634e44097807722e601040478c952862553c28b934d011e51fc0e5818f273a0e3aaa7c12f2102143c15980d1040a068a9c4d38906e20d3401553918082026c20b4c97989a1ac46254c93992e1ac46495275a4ea2f9a64ac041054617e4952868927221d84969934d0576553c06480cd2182325494593892aa2516c2b593dd274a3d9aaa8d3891ece05741c7554fa5a6023c02080772792553caa892611299554606292d3279213cc87b85c50b05553e27980d1192a144c9da8582854749b4151954b86222f62a9ec11f040a0722a9bc73b09f20d5438a4a75982e29d466f5529875254663288b32a6471d6c9918d8b0b46367aa7ec5a31a3553e604d848aa8f7058c1c752d5825a0dca95fc713072134ee2b692bf0ac934be38e947a98cb1c946324a75a9264b52539cd2f0b5234ea538ca7114ea16a453954e38086105aa61cbf116720e9c52e54c198a22ce41d08a5ca97b15d48da52bd82d64af2a49ccd50b46337aa3fc3731ecd38de148828d04f638daa3ad521162951a639a9434a8cb0424085871491cf1c84473545b817a033410c543586aa0e42a15c1ed0b8930d61048c34a8431c6cab453b583da072a0cac1cd032a073a9d3c1ed039946161c8918507dd4c5e2649298a5c708640e4493d933223cc1d1893ca5ab32ac66a957f19754a8e1d5954ea50f0ea459b5275a74e337a932c5a328fd45e61119178a2372f9c5f28bdf2b0a2f8283bc58f14753f6602880c507de0e3a7dbc4c5250d047608e8be49ecf306c7b34f498bf20af43448f4928b20f1c18b81f3242d3d267a58f489ecf554c5f84f4b857a4a5a7a4c5f91e7f0af4641c6890d1a12cc22e4c1baaa2320a5d5c45f0b092d4e85c848a913f1cdc31c44cd9e9637f421e8f48837b152c9158544810f196c043411d8b522f8a043c1ad0ec21334951835116a64a8c1a8911b113e2e5c5ba84cd0e3206f460d8fb7099a4a8c1a881bd1836227c88d8b9716ea4c5c38c8bab24ea021c28e8401263621744488cd50b1e32aa043d11b113e2dd40de92a306a2133460d8719172e2eac93a9317035a04e40438351078a07341f392d5014213542f64087835a0d4483b81b3076617ac2f181c7276a0f141e48f671e7e3f6c7ec8ecd07ca437c03881dd010e012424b80db24ca3efc899811d1f99306e0d684f325c506f626681ad037a0836097820b0395081e1288296837b081c951931706a2306c0d683c518320f2487281cd07ce0f940119313037a17b425a91db21a1081e0d684cd113e4a8c1a8907718364c5c106820702de508428b851d0e16103c1e28395133201941f29529037a097caa15421835a081c1068351183604e41e28c1907920f9401190df037a0e54032942b21a12eae61c8c1d17562fe2951c4cd2236227ca1092a3039550860d6820b17a14c5e0d68761262d4fa63928d74a5c7508c9718586a4eb2e5c93a5357817602e41f84c33978608f46194fb79b1e35e47db8d28a62f13340d6855d139d49d638c9275047a2e945d68fb78b1e3eda11cc23d04722c4a97bd3e917e14a8e0978bd0a4eb2e3c11e8bf88ceb17cc33a511baa7213326a1c6471b6d34c63938d42968f112c6834aa789d22d1a266c1ad0ec213341a8834b154e51a432a94f8998b0c241f84c37a8ea2fb2266c4cd14471d840d644cd954e2dd41b684cd24ea1c645f78cb9198a33bc5c083d30b1a13ac39085f3186d13361b68b75154e0f2451182a100fa34c488d859924ea0f2460c82bf078a2fbc65484cd073e0f9c62752758caa2a9a88dc6550e322fbc5c083d321125122698c6551971331632a8cd2978f044cab14acf8b5e0522553c89f154d2ac65e4823d18712a9e0d68761139d288e83b81ad183207340e7801d28c9273e32b8cf28af315e444549b58e4e31e43aa48e78e4e1ca462f489f8ebe06b23edc64719d516ae39385a909da4c5c3aa44d5817a171a266cc1b035a3064872802301a211542d88584837b135426680d0835b556c0de8cd7035a06f4aad8ce28afb209c2d541ad835a06f4aad89b5037a)) (q (ReplayFast.packedGroup 6 0x1c3c2fb89b1023a21b49a1858725a611544e393a70b89271e0b491aa823b1c24387815f0ada271c2de8431023a41944ab843b213241c24d8c9b101760cac032829e938f31c44d889b582d24d124d8c2692b0a0ccc14b411d94e234b41d5811c92af419421f8e8492930eac5f5490b8b264a623b3d47f2ad1057e01594c300ee02d405f92e2806f031c01b840d268100deace8187018e35fca7580370c221c3c388876702bd1eee03d80bf23324dda0afc0370c221c4438793fb2b3a53ac93682cb018e35fc63380770056047c088815d02be16f42b283eb226e2f4465e90211f2e41341db959a806f031c6bf94eb0c261c3c38880370ecf1d9c9ca85868ecf047c43681110b0e057c0ad84550b8900de30985f70e121c44063959d016e53ac93682cb02ee35fc13581b3006e009405f80c10186515c1f786d70b863b5c2b28767072602fc06185c300f601dc0bb81b30f76062477795bc8f7755640bb81b3039206343dd4767817e030c2e180c105960f6c134876726ea25244858957139a26c49b389c6806f184c2fb87110e1e031c200959d016e53ac93682cb04d652bc08f8111029605740af815b07d615942de902b03ea50e489b81c91e262f4497994fd090a32f4a9389fb108626d47ed90210ce200da4dacbd1197a26d2a7ecf1317a253f4979521982ba0e52815d02b226d323e1958c8ea0573c4c5e885932056174c428882f2b6a5044a7f502b8b4640ac1cf8be4a42f1c2c38681109aff104430c432980f202fc06092172a81031e05b94eb06520cbc6b093ef0c32184c17680790bf201040478761082e031c01080c92a964862194c7611afe49b4a7595bb035a061c19455bf8e7209646aa4fd981d202820c3cfd9030d0ca6194802b024e03aaabcd0af03a126d63288cb5136a330a823c58d0b3226826bfd04716192f466bf8be6961b105c30c4a2797a2289c586465d8b1a1972823c6192047010cabc4eefaab2408c82387531ddd411e77695bf1d091eee82395bd20461eec777ce871dde56fe16a802e8f770c0c3a986711dda1eec79655bd9cca10fc82055bb88261862adcc6132b571c443848392ab3f0944118558b8ca2261aac2c06505354fa639093e8aaef18c438a48ab89d6142a44cc1f307dd0a8e39c863c8193549415140b78192226405b90c3115555667e895b91fb9531e94581eb03992f66131838e86534d64097952a816f02dc06492a3025e073a151d0812b3e00aa05bd3ef0192226417680b701922264936832917b20baa05bc2a325463d9c44c80c90ec23d2405b946da8da122a05bc351016e12c40e683c9040a4d344a685c48547226406482a3115526d627489b4854722643b08f49256a531c2c382a2aa531bc424554c7aaca02daa61c043028934b6a8a8d2d1b054b568cb9391005535760f581c8927b35643588d5c91570bac30988ab0bf224f27e1c5fb0c2925361a8847a927b0bac1768329059922669f788991f8604ec884893d12993f0e44c8fc3081a52a4ad54fc38ec22264a6394c321ee49d45cb8bf1170632ac664871d0d4616544ccc4c3112d22669f792d511321d845c18999035a48bcac2499991321d8496a89990bf23f0c30b52d5913248bc44c92d52993532458e83a5143553261d6958aa74307ac97248998ec222626b4cd6917bd22667b39275298e530c65d859324da06b467894c919aa22642cf85a527423322a64ccf11976164c2d1889997061a5c44c484390865342a63d5292991253609d9359280e104c4a653f98d7e1a22948c737298d22666788cbb19da31f4460871b079e2262835d08b2b193f0e83585f925223f0c8ea88ab2aed3f0e208844900f61164aa88371022632ec66f8fc319a94a468068416a0d70d2c835926b80f20f22835c34b2b06556a681d06b1a9a1654681506b8b26166468c5009825601127e1d55925213b469e586f280b322a402c88ec9d933b248048ed105ae3f0a806c04306e53f1e0f983c49daf1c3c38485fb24d6153c1ed93f89d9b3b348068edf05aa3f32766cecd05a20b5c76b4ecd9d9a0b4c7e35047a08e41aaadcc7531fb556dea3f9372ab6b2f84a088be496e72dcc2c98b78a0db462c8b78584a08f41b43a99046ab67164c2eb4c9b8b26165464d558d8c76227c85d53a3860a0b229b9c4f72745400e44f93729eab0c1418586889af30c141624d65817256323b3d04d1eaa400c7cb876720412d1e6b28b471af11b062fc86890d1a1b0422e51f7879a47daad8c30f059956be389836eab5b0e541c881ef02dd56ae28d812f254531963ac910318c956a6387858689ab02e426a54b58e3a52d29f4c72727d103260648618ab4f058c23d92bb2b4b0c4c13152a3a9864a8c51983ad1629568eaa38586ab430c5c36b559b8ca231da811d0230ea64082a65c1cb03d204429fcc7090e1e532c9fc5159879e460289bd585170540be0bf9136a05731142d18c469cb339648158439205d31c606580cf0b824562063d0c1005613740638c70a7f343049fc802aaaff428491886f2a72313ec88dd5670b0529d62dd8582854749d460b911b14ea55241d48b2d164e566cabf40c9a7de0a8c3b0959d05463d240479391081a1d8402080770c261c3c38885fb019213741e482e3056a31c2064c0c92182567e61881270222072c0c79532a7230a8c3b093912b3b49b40d6559b965e) (q (ReplayFast.packedGroup 6 0x30c06080bf00f601dc01284290a3e05d40b78739070e18ec7828f0726ea122c4ab8e430dde158413d829d1201203e1ba83872766382c2ba8e4285530fe424d80bf004a0064226881d102245c4214851f02ea05bc20d8375070e22f49d98e410ac2277a0d7ce4b00f601dc00c8df51bb6381c7008575094207841fc81af089a207c89993c7086e37b47028dfd054f144c20d41af80f6380403b8ddb0032119c23784191bf905364ce88ed25f9041606180bf0ebe170a040c1dd020a0fe424d85210aea494443d91b5101e204c3cc881b218a4efc0d7844d02aa0a9c154807f0102053297ec0c3018201ec03c80270eba483c31d82611ca3030405a807700f20a7c724c2eb067523b639880c3018202fc05a807b00f24bf48dd875f0eba48249079199067a23b47248e4f0ea639428ddc2590c7a1c441c84e478cbe2402716c0792591244643d91bb277d23be08292511c9d23b603b807905ca2584476865913de2444152895c91db23ec47682a511dd258648b8a01054a25826f1cde31c5a0b5c7234e4bac7e578c9048e4b140958f632b8a069c9701e4725807b1ce619c473d89f701860304b20920f1e0e26b4b2184071ccd578e70880791c9601ec73980c3018202fc3af875d2412483c8cc8e7b2bc61614b1e563f93fe58fc32389f6ac8700644d6841d089622f44ef5641818602fc03d89eb2332384403d8e792bc616944ef924313a558fe70880791c9601ec73980c3018202fc3af875d241e46642c28e7b0d16578cb1ec67113b527fe4ff89ed0cae1d744fe563b84b253d61978296a80b1034a0292ac95fb0b8c1e44ae595ca164c57e4add8b2e164c56e486fa9ea21bab1cc07900f64752b1bc2bd282e027e17580ed013d58d61eb8597104d58ce2e781db040558c618b8688ac5f12dc8e5562d8992303aab7d56f199158ae8d68638ac53024c1765627890a4952b12cb030b01588e57281191559588619582550539587e08d8ae6ac3b03b40e84aeb81ce2baab0dc72907ba0f4476156198bfa1a22b0bc32d05d95856130822906d9584e29790ba8aff15fc2325611a8ca00aab07c2b90791583600e8418a33b0d341b64ffd881a14523b3c76700553f9622c85849d9f12e4258924c800f3fe47fe8fe5000e3b3a7cec0e101ba3e72140d5e105024672a4cc4f306a25262b05c73b02c6152a63cc72718f21d62b04c4e90e4e460c2d28c78ac0f157c28e4fd980723f62b02d0b70aa2580e0218514a1db437427490ecac030f741a383b89f3313b47cc55ff82c6067aafec6a90ced57ee25c95ee946b1c6c38e8a34a7f317f49fc410b8216160aafcc6bf249957de0dd81b51d59092e17f824aa57f1c2c95f5201859e0ecc1624c7798ee0f74625505f86220b327dcc28d050e09ec7dc4fff8e36166c4134ff7a0be3fdc30f8ffea0bf188c310905e9def3bdc7494f058da6480436a4eff9d463bfc0db8f109def3bdc0db8f04abeb2d5c58d823d162557ce11a8237185957c632f8db0abc300c4af055ef862e1b4aaf6c7b30fc557ae0be81851c0957a613a9020abcf00a409f55e5a67a0b12af1ce790aea39ca8ced19d06395786140805aabbf02e406684deabbb043c0ba55db88921602aecc01b0831575e0f881729bef06040fa89af1bed448603980711d5d2bae17b912115d51dee11082d10ef51f2e74b8e910f963a52891c07305e20b4489155d585e20c8a79dc3771e75574e07a84e322e6136c253848caba30e6c5f355cf844e0c341305155820e45540b65523aa4607a40e550d38076434a505c369030206ec50555cd80760512ae5c0f10431481e0b981710172481aae4c4af0865571e0078015111d57162d295c3949e07ec55e55c18d5a169c3aa55bd820e05c2adac1ef02e5567661f839f17bd566ea3f847aab0b165c9b755598e22184aaa5d551005604841b75541a9d618641b88043024200aa7bac70f22352cf6389870d0a9121862fe863890432184450480ba0fe0a5a3e9c851113a174436e87548ef31c647ba446d83f60f4498a405180a254ba157c69b16790ab634f8d288113494c254854480130b0415a81ac800f19c417b849f08da00241698007000a113c15687d31041002623682d30ce20bdc073849f001202243bc917710160abc0d4845091db01e403b82e511d946f607a804f03e646f2a93c079061a03428f8c1e523e13fa607a85d91fd153fe3419470a9fb17e434454c38bfa49baa31c3510729515e2248686a89b1654a2654398352464a9f8c4e90a494e263fb83b8a68b166c28653418e221c241ca52e3905e4372969c63327112bae17b94629537026c24646758d2619d2335c693153506fe33581be87332bac1cc4bdb8d062f6a92fc59524bd0d7e38e835e829b01240a647e580921f92925c1d924951da60388768a26f01249f8502b86ee509276dc2f50f0e1db476d50218f8a1dd402d8005048d3bc60388ef09e27134c35f845e974f1c645d34eef8ba24bd43ac4ed7865e0a7a638c719104d27ee02190db028127361a7836e938f03e48bf49b18abe145a0c3c1871b721a6c69441878d221a5469540c78b46440a05bc0cb019a1b4a01bd365016e031c01b815f813649ea01bc761018e35fca75959d006e1034308870f0a36049c08e81870055047603b807b091900deace81870c3200dc2b680b7018e35fca75815f0c26) (ReplayFast.packedGroup 6 0x2d4108821926b204ec3dd844d2c724e044a281130c1a001c38b897312d6242427583cf26a91eee03d80770bd6122a306ce2d12a5113682389b30b1e267a19ac6450caa27f2194c329000e25041d288b88653030405f801906520fbc03d85870e261c2c012919702de0e4a154c8bd00ee009400c81cd0281001e003899c80b3112c34a8a6b0aed00d606187ba800f001c0128019004e4f44409800701861cc4216803516fe54aa01ac0c3000e10b43988b7f0186001c216873110b2006405a8065102202d40618007085a03042268059006a4e0419a40598e620d2415483930a6e42c201ac0c3000e10b43988813018202fc03d8025004e05b41308035103e18e48cc90b2806b030405f802704c2016400c80b500ca204c10b80c3000e10b403d80770a5614bc2c488f7006a39744e588df0b46237202cc019004a050405a80bf1026085c0608058889b00640128141017e02d44098217018222b402cc8ef0eba0cf400c80b500ca01dc03c82e50c1a016440a844c91df02fc05a82171df2235a306c07900ee0b946f78df10c1a44bc6ec403584fa00d240fc0c3018201ec03c875d241d205616a82d31e2d204e3af899c80af1c64499401f8eba0cea003c01f000e015c4ce88118eba394238fc2a51211193e38687110c6d0a7612c829c8ae758d444e453b8d321a444fb9639140911f6041847c883b483c345440b818202fc03c814d07e20f1a0d3c43f20a5007e00f8006834b3f2477a40db9d7a3d640dc8f02806b009400c8141017e02d410880771022235a00fc29111ed005e0d281a7002d001e29d871f006a204c00f864f0ebe06bc06180c12c721b4448d80270182098c06180b509c2261c00388151c8900d6409871f0816007cb1c80c3017e01ec4ce875d0ebe46642c2814d12361074b1c808100f6161448d881f018602d427080c1017e0fbc368826b00ee01e4477857311f2187c181901720163b4c80a86dd01b600d47e248f980f2406421d901e91df58e4326896091db256415289da903f245448b890f29ce2432003c079103e01ec7fb80770c42187c0038f6a903f207c310861f1fc1207e80c86231fc5204e409899c902b188c73d4813818202d403b80790eba3922408cf851dee06d4407c1b91d7d1c7e9f7801e881702d406093810e3e102a327c64f140d1c7e19d853b8eba2672205c53b0815183603b80791bc618346f082d11bc9183616982d51c5d102e00f840b133915ce03b80791d91102ea968953128202044849639131a030c060807b00f21d744ca920f26d5020603b807905c9007e040840b003e267229dc0c1017e0fc2291c70d287d007e3ae801e889b01dc03c8e951d220b4474b41059d22183474d401f816a0064033807b003e1c2c22685870209113600f807b0e1616249bd87310ebe246c3668522803f030c06080bf00f601e43af920f0d16466448d85850a46006406080bf07e2007ca9780c30ebe01ec8cc85850e8a246c03c920f0d1602d403b844d05260ba403290af032e065429d89a50cae26aa29dc53b11ca237c474950f11b914ee77c89610cae2602205c081133a06bc3ae87350186030405f807b00f21d7c90791990d161614205891b0a47107429189a50c8626aa291c07b0a4627a4500906f13b9148e32189e113de543c4eb441d93fa278c4fc89d92a1e269a205c25908990aa606080bf029a0fba0d7c0b5244d020604089ff0c8e26020a6c35124d5036603d80790d19020606080bf00f20534040870d0e725072040c41d055203640a5814d0c36392c06080bf00f601e4205844d035e18dc38787110bfa153ca0e837504b2148c0408e7f0a42274447c86591391020603b806d0a7619c46f58e890102386a29dc07911de3832291c8fb13de196450041af881606ba226c0c301823d42205c41d055203640a5814d07b2392c205870f0a9e1d742fe807b13be28144e985230a4239fc70c844b0ae626b478389eb08763bba205c14d017e18f420583810e3d102e03c863d029a030405f941d04b21d74205441d80f6161420e80c3017e01ec8cc441d80f6161c385870f0c6e1d840d7440b9c8e27da0d7c0c3018201ec03c920e81b3392c00c80d9035e0aa445e8437083637f2154c1af1c96030c05f80190b86171c0828737083a0aa42ec841b1cd50aa64fb840b0551107627885510a9506be0a680c3017e00640d7853b0a66465c2e1810513ee102ca2f82a888173c1cb1e42a9938627dc00c841d135a102c73641af818602fc03d802502ea171c1c395a9054503660a6807b00f203647068e4d1bf2393c2ba844c81b3053403d8077035e113406c8de71bba15d46f440d9829a392c05f807b0552384c73f84a103c21c7c30d80c3018201ec03683750e720e1c31d8f051c7a09ec17c888d01b2036c9148e56855305342268e4b0186030405f80250552112c40781750e720e1c31d82a31e0a17f43ae8a04901f203c226c0bf0e3e030c060807b0e720e1c31d82a31e0a1c3c2c4875d13bd0aa672583f90936053430d80bf004a0aa4409844d103a20448b884290a3e10dc0ba8375070e4ecc71c4813886e383c2ba8e6e901f0fe424d861b017e147c2148815225a203c38f42a99c96053430d82a90ade053430d8e4b018202fc012801900f2106420d8813102a44b4407941d02da05d4389870d193d204e1fc849b0c36)))) (q (q (ReplayFast.packedGroup 6 0x3762492c1ef124a05cc497c5331d4524964928dd912570644751492583de10f47518ea10a6612ac491c5d90b8909b61378e9081cf088c0738e9d04e64f4a073c22306023a4413682d1048e186c85e8e9f0ce2039c84d8ea081cf1b8407349178ea63a6248ac90d2129243e00386dd0dbe3a8474b830910f1243629b8ea2921314fc481c7531d49240604781d091f723ec736843d20b123ee21a84391d0123e65258bdf075632aa47bc7570e424c8a477c3cf068e4cfa476c471079e2f52474cc4907ba31d229ac5350a561c52073c0e722cd239614f826691c7389c0bf8f3691c3311c1ee8c7291bf32ec565811b17e123762a1871491b751fc95d48d991b2236c54c81191529236e08a811716c523665148a0902362892238c3d3079a2db2237c18502fe3cca234c4691e4611bc750446988e211a474f48d79d9a23bc54b48d1a60a0672080c1010fc923360b18564828f00fc0a348cb8086051a462c15b022122ee01e8066910f129444348618d7e2182456c287052238aa454c8111435216638886812839207e275928f0aed20562c985971521204659781fb151d1c7e2e1803501a119b658a8aff1661191634f882688db26bc6fb89c4889b158c2ad85bc866b184c20a4329803a106a003c32911ee199400343298cda113423696390652242434b898c865311349b2844d0cda001c39f803708da0cd41cc83290f761c7c9fd84010c890ca6194935f000d192e27894e08653113419480c1017e192c38f85f704b256fca8b83ef28f51c7eac580068c97113400c8b0c8c8b19744b5444d800e196c4c043358c964e0419483350c1a1914226460d825a4d62226c44d0c1a0cd4716866d000e236c4088717018202fc03d897312d6254c56783ef12de16142c388810e4213a42cf870b0e2620ec293916102960e4c7b646459c5a22b446883cf11951136322881508991916322871f118a275a40ac07b00f2161c387868d10291c7e32280070ca24fbc4ec433580ee009400c83350e3e192c0e68146902b01ec2c3870f0e16462c00380c3018210b436986370ca219844fe471f86521c7c1058811806a25ca38fc335004a00640a3864b917a25ca19ac3350e3e02fc05a864a8e3f1d84336c71f132919562ca897c8c974d6410b46459e0e00d2226c811000d0cd64b98335089a248cb1c8077039222f446d88d7131a25ac77c881507aa046c33686711e0222f44b580070e2e191440f93fa8c8b58e406180c10dad11b61978080889b01dc0e488d7117a1134491811b12d51136491833508da205477c8077039222f446d80070cda113432d89b8889b0f5438b8893106a465c97d896e866b22f403b81c9000e030c060864b066a191442c8655125e238422689ee90b301dc0e480c3018224e4500844d11d1192e45e80770392030c06096390c9624e450088e91382113677c844d1029192eb1c88bd00ee072400380c30182192c9f786d111c627e44dd89311df22054338811b1e01207e20092da889b19c408d844c902319844ee444d8da63c02194c44d0652204438f936512711c7e3308006889b0ca4003844d000e0ca433089f48e0313ac08b85068c8b001c4e0865513710cd69048007066a27d432589ec866b0cd4003446d80f219149fc898c86530ca49ad881112460ca423682a911ae3be471689530e0258e49c0871f13191c06716895300f24e04322890927f20a944c6446d865221642368701103e22a47169381121222ec46e88d111c2236447282a5079e231e225948e917722b471680070e2e1834448886b121226344b9896513023e2c4a948a980f24fe4322c007130e19144c0481f8e0211b44088329000e009400c8079027e24bc466864527f224c2380c46d10220ca401280192c721c0409f88cc8e0358e4236832910b2001c38b8e2d27021834476881f11a2236447288cb054a112c1e7876111be222c95b883f0e024e1a40fce2d065201ec40f8b71122a22a4481844b03523d8c0fd8761121d207e716832900f601dc45d88f90106207c458895f08963b140fd876112b5207e194807703520a9475488c703f61d8440f48f992aa0a944d448bb9c5a01e447c8955117606a47ae81fb0ec2268a47cc07b00ee01e40418ed51d5e112c0d4895e91db38b403b8079117e23744d0890d010623b476081fb0ec22752466c92b119a249449a844b102911b64088329000e1cfc03b802500323c1c23688cd027e23bc462892f0f7615b2462c65b000d11b603d807708da122a456ce2d07a2254a236c329000e1cfc23686510cb623e44eb446d800e3c1c45684bd1c5a0ca442c873f0e2e01ec03c86510cb623e447089ed12ba23149fc846d035207ec4f78f630cda3d7247ccf0700ee009400c87bb028215b447793ef11c523be7638efe915b001c328865b13c64fbc4f0485980ee23bc42c81cd11ba163c2c588ac91df01dc45e82a90392236e46d859b0b3a165c4cf8f07136d236e46d85990b2622b646c8f0711bd21662cb859126a23c1c4ea481f800e01e44f2963927f2278432289e2902b01ec03b8f0d102a3d8c0dd8eb4902b01ec03b8f0d1df9204640880068f77103408e432986521eec00348139026268c2c589a09027163c2ca89d490230eac45c47bb91720eac491460d92f24d745b84329817e02d410c87610652001c4c0844d8caa2652194c329017e) (q (ReplayFast.packedGroup 6 0x10a430d934c90eb44fc7464397872e3a32144cdd901ba0a24746480192063a62144ce991bb23a44018828906f244fa3f9c6df06451fbeab4842c818b033405c80c51bb2029c17e83031d2a3a649ce81ef03e63a3c74593111d4a05ec74880310512016c3b7878d10ea502c28f89b28f9b111474d478580aa001c068931305de0c4c1848e951d263a5c11189ed048e037c3e48809240619c449a8e9e8e8312a4333c4471d4117360f581f31d1e221c752442184a64c2a07ec0671bb1008e1138e951d22009c01180fd0c660a0c4c08e9c81fb147c0138023263a3a742908ea51d4612e485a81f313b24cc44d580fc875f001c1fd8e9505de21e474e83af07fb10fc6ec43af844e0a4cae783af07e90fee17882fd1d2e3a9c07d84ad23590fd60798293060e098c033803d27f600f474d81051d223a2c0018e8f052605f41438a1f033a110421b8ea11d3a18cc84a862d1d4e14bc29a8ea50702245a1d7c293213a03ec18383af04c63a4408293fb050e2cc21d7c01d1256450a18fc0f723950b6607082d8863b10f474e42d9830a58ca0d7c28704423a640018e8f02fa075c0d78e9305b21f14862931102a50b6610f8623049106be0018e8f02fa075c6dd8313035e0a4c74b80e3000e46f4752852102ae1e543cb914f0eda1fcc40b87b107620ebc101874106c20d942e6865108520ff41fd8661211e0b6419241af862603d40018e8f03ae06bc84e8067237a3a6c00e8ea507ea098c290861b218e055a110c221045710ec750400b8016054a110c0031d1e05f41108e93043e09bc8ca8e8c84430de40018e8f07b2052c21b8e9b213a09ac1498e9703fe0884388822b2b560dc45b38bcb05a208f474a8c49061a49b416341ff81c60bd41bc817d03ae0b3c17291d305421f843ee87e3229e1fbc40087b3228e0ebc1f1820303fe0d94a3c859724e10886135837902fa184c1108c490cae196c44283b10fe21f8a110c0e304d60de41ec81d7029609641108e9521160ecc1a8924f0726201439a87e328522212110c04d05a2448c2108b7c831b0de474540038f0a3a6c4fe896f063a000c0f4818d04423a5c1498307243508860788007063a000c4b98ea7031a199c36f82211d3612a42208ea084430c74748896b1d320bd40f480f1009e549c74a82d104423a3418f87cd055525ce18a962e8007000c75289a71d4517862f085c480070c744b58e991d16000c2f3c7531d4d000e18e8003130e4b4a001c31d12d63a641498e9706f2000a18ece9312f209ac2f38ea323ba25cc74e89ef215e3a540168e91020a088c9188d270c3614dc3df8e8b0f821ee412082d11d2e0dec18e497392e63a8a431c30b052d179e2f38785a3ba3a8a333c03d0f09179e7518ea713f23a6c749862112f209ac0cc8e91020a4f5422087c91d42218c2f386670e7e500a4fcce9b0db21b747508ea30bce427c4fe400380063a8a4b5c9ff13f23a744b58ea1215a3a8a4ffc03d1d3627e44fec4371d3927e602780f103d6001c18980d109523a8475191dd13ef110474d4469a3fa055a18ec19923ba4fec18e8e9903d617a4ae5431da3ba06640828e9b01e6052c1ec89731d3a0c74035851f052642ec84a838f091211a462b431d9d220a1c07989f900d61e54149912d284a3a4a001c1e305ea27dc6ec80df100605fc1458e930006201c3b683e3063a0c8c1d982cf0db2422c74a80730eca12443568ea7062a18cc36a49f7863203c40cc89a700ca01ac752801913ee03343a985c11d4e18cc14b49f9a77a3a324fbc05506321d4c75384b72462034412b829693df12dc078804f00f24e741888e9923960bfc7458e8d06fe27bc3ca912d13eb50cc74849efa77a147c69349ed800e188c3108e9d23c63a9a4a3c3b703610046753875313bd00360f1804906fe00343c1916d22e20044126400d801600344a349eb80e627a69f08e9093cb0bbc18383091d263a64111837f13c709343c993bc93c33a9c25184a51d3a277e752852f1d4527762718ea093b7075c0ec8e8b070e3a62141c0730c663a7402680d3017a02e405d80b513b6376407a80f113823a847478e97092a1b9c17882d1050626948b249db8c66274a4ecc9db13b23a724edc0f31bb203ec21e8ea093b302f42e0428185e20b4414049d78966187c75349d5a10e274e21f8e9c93a3126475049cb83e61a0c4e4c5870b8d271633482cc93871f14862837b02ad270602780f301a125761ba838712ba3a2a4ddc5d91d4526e60ec82f50efd26de03982fb0f05248e751849102c6248c7508495136710b474e49238922058c0b0842d1d3a12844918ea4935f0bcc17c8e97236e3a524d5c4ad124526a6af08e90934f06642ee81ed2b9526960ea8e8c93470e1c74949a192563a2a4cfc96b0ef9261e00e822b04523a8c29a842d017a019a4c0d0b52921251625089451d4925f64b58ea092f3506c7514973a3ba25824b7c2871d2125ae21e84351bb23a8c8ee8e9a92cb4f940334961886e3a6a4afc29316d2019a2bfc2bd160612c42bf495d82fa451a4acc04b0f12223c411801508a5255e039915692ab01cc03a8e951d3e129c989495388fe1d324a2c49b092a3a7c750807b237924e60388e8c87830bcc025888f0f0e459410e822310960b3c74a86bd21c219a41e08c18926b12bc02a93131d2a088c86782d11d2124ce0788931888e) (ReplayFast.packedGroup 6 0x5e0ab8dd9018a3a8405c801702ee019401e89f6802f031475081571bb2000c74785cf092e038400b8e930096074c1108e8b03de3a6474682ff00e244ea110c0171d26055c6ec8e91043e3a340628ea100063a3c2e78497020a3a740e980cd06f647e413787950f2e44b442682490c3610cc85e851f1d3e15d42d64157818a199a070c0e101ca008a082c22b018b005c749827b020a03146ec80171d263a44815821f1d3207bc745837b04760922082c0c51bb2000c74780171d26074c3e290c5020a3a2c0be822106f63a940ab851f0a420b6684a8e9c820b3a8c00b8e9303de3a6417f8e8d018a3764748821f0f8a20143e087b903a602e40658191213201941bb87c3020a007401683e31d2a4804120423b8c36188c84d8e9c84670c6414b422183e60ec474c40c5802e3a4c13e80c501ba3a3c0f481eb1d163a3474c837f134e08ec8ca8795218a001489687750466186c125421d8dde138a062c9d3134e088474f80171d2609f40628ea5043a0b648d08e9085b301d400b8e930ede1dcc3c693271d3207bc74591f91d19088611087cc85134cf41664221a17642f423f8d65191642dc2fe8334843b005c749827d019a02e4054816b1d4e031475284a1093a3a7474f8445217a3a6c23f8d651e26137a062c0171d26074c0f881f303da3a2c0628e9882d725e475140c58c7e3a3a00bc017018a3a3c00181e913023762062c017043a074c0628dd9052605f474b8e8b01c607bc0f88e991d1a3a94038816b1d42125c2e786e71db6263c3b0897482d7005c0628dd902fa3a2c0bb909912c2245474e40c5830a005e10e81d305121e341108e970526376400b89d9008e05ac74c8ea50eea1dcc3d983251d1e037410182d90b923a847468071072e1bbc75380c5094a1e0a1cbc0cd0172138a192c1e9031a08ea110c2210557038c06f80239d1e000c6ec401785121e3400b821d03a607bc1928e8b26223a742e681551d4e008c190422185121e340e982ab0fc21f8c3b987b302d637640018e8f1d22080c11083971d3908862e480031d1e074c06680b9064a3a641d88ea50b9e088475086d909c50ec60f88e8b262248fa110c04d09423b6c75188b7044206447454397843a0e5c3198ea70b9a20021cbc0cd0b810aae1558319053e087219cc5e71d490aae144878d002e25bc06580031d1e3a440ff8ea705563a5411390871d3a01341928e9923a60b3c16386831d3e01d424d89b8864b074c0f781f31d164c44a048ea48513005c10e896f03a61dbc3d787dd02d6376400182931d1e3a5c74880e304061724144907f1d2a0aae17882d10fbd0a264b7821d05263a5c0018e8f01c607fc75380cb0c36094c31986311d3a0a2444283252baa3a641678e9503de07cc16393e31d163a3475286691d3e1484a5e4289819a02e436c86e713b907fe17b87f282d708744b78e91006208cca0c8e8f087e07a474e8e8b0c6617347534017802e376410e825906ea25bc748803104661dbc3c681ff02d508ce02d80e1087e3a848508e9c82d7005c7488dd900620dd44b781d30f1a08ec74780dd05125064745877502d605843d987f104060ec42e48232847707a44b98e8a83ff07ac0f78e8f072e3a2a00bc21d06ea000c14980171d1e3a2c0ff879512e507fe10e85cd1d4e3a5c0718e9104b209441ba896f100e1db411d8e9903fe493ca1b8e950766422a11dce97019a0f9c8f795a10db219a419287cb059e4382119c73f0ad63a8a00bc21d221209641ba80031d1e0a4c74b80e31d2225bc0e980cd03de05ac0b08e991d1a07244598a33149e283421988b714ae0bd474e8427084a44c492582330476005a10ec421043a37644b28161017201aa10ec42103d23a3c0c28a01084207a474780dd008e07c47528e8d03de3a644b781d30172032c02d876f0eea1ddc3b991770f661db443a82612b9e087474a8e91286e26dc1558e97094a125c16783391d4e1bbc7504875884207a474781f11d4a25bc0e9816b02c228742d282028843108443a8e9d1412221a43ac96506ea000c74788751d4e3a2c4b781d3130e0fd474b80e305ee1b7c0be89fd02ae0c8c3b68794910f25941ba80031d1e21d47538e8b03a6128c4d583f51d2e038c17b89fd110d26ae05c930a90eb21d44d54a1f82fe3762504ce8b0006281e0be8e8e90eb02e400e8067084321d42108e8a90eb3a3c0f58e9903da3a9443a89ab0bcd21d674781eb1d323a344b78229044e3a541e583b7164110866ec896f01ba05ec2108ea713563a44018805b0ede1e3414481d300464c440aa44219bb228044d3896f01ba108443a4a05a27e28060188e9093ff067403549fd8a3e27bc74e85211d4a07cc4fcce9904423a424f7c0cd0859259605c80cb12c927b61468e9690033a2c0f781f1100126ae96989ab1d3927660f881f303da3a2c1448e8e93570ff405c88bb12c1269e0c28e8f03d226060bf8e8a92f3128c252849f1d3a25ae75296131d3d1736135896b03d61734747496b84d63a64181896b00060a4c7478e9702fa1b7c071837906461f848a78973a28e3a324b5cdd902fe3a641448e8f03da240a2e6c1f31d1a3a9403889351bb203142e68e90926b12941498e9705ee1b7c07191ed277510861ba80b901960984ae782671d2a3a4403982fd122e17342108dd8922f0de474c4887a26e4544039800f1d2a))) (q (ReplayFast.packedGroup 6 0x127c2b78e9d21ae3a7a19cc3c505990be60ef83d9009601c415083b727660f2c61d91710d6e1e0a0a9ce8d00e2043c08680ad02a60dd41c6815d070e1c5474c81df05f23a74026833904b216b42fe8ea705fe520c2518e95076e0e241d7c787100e477a1c4d4831d2a006c0108025002e034c07080d122863a842538dd91d3e0a443388b248673054c1c38e990042009400b838901a603840688ea1095a12ac19c43898052098c17c8e9d009a3a340a983871d32077c086810f071a1c541ba8071015a0e2475383af1d4212543c3880703be02b401491df07c63a541d9868120bd0ebe746815306ea0e1c74c82f91d3a00a413183891d4e05740b48021004a005c4e384ad1d1e034407a8dd9030a295c2118a4e871309ac02681df00e202b401080250052005c2518787100e1db421d8ea105f603443be80fb1d1e3a5c3ef924f059e477c1d982c51d290bee75084ab12050be60a983871d320434087838d0e2a05a4316931d08663a9c25a890282a7043c086802904d2054c74e82838c5a18d438a4153821e0434014826904c23a3405681528443114c1d989c482a716b41fe80e39d4e128c026841f04d601c400182211d1e3a5c0ea80e30f0e1db40ff40b1802e47c40a981591d4a147c2e28ea30bba281a056c02505de008400b828305f63a9c01482f9016209a436480d1015a3a7421d81ae85fb4fbc20c41af9d4203d41fe40b185f63a9c0568e9d05060be407f8025002e0dd41aa80b10c3618ac36485ad2ad2043c27d8e8b0b8e3a949288e9f0d063a5421d83fb1d4102c61aa837505f63a9c0568e9d050619a417c80b1014e0bbc00d8021004a00a4131826b05fa3a5c17882f51d2a3a643408683070e0e2438a8e9f1d1642041fc8e8d075e37640018e8f1d2249b44ae878f103606bc20d844f26323a821d7c17f14090bf600b83ae85f702b474e828305f20bbc01486a505ee3a5c17d924d04c60a4c1fe42fb86063a64177801707e20a0c17e8e950d0a0bdc74b83031d321a9405682f9014e0bbc0148375070e0e247458e8d0c6e098c13582931d223764018817f227d02b614182f9015a3a7c1f68ea706060bec74c43ed80520c84319867f06aa1ad217dc02505de008400b80ad1d3e12bc0689357015a3a7c257828305fa3a5434283550fdd02b614182f9015a029c17780ff005211241f6837506aa0bec74c83871d161b4475382f71d2e3a44926826307ea09ac6ec817f006244d40a946d18c664c7427c811085f70d5414182f906060bec7538e950c661a0435ad569263918fe010802501ea47021f6c44905060be4177802904d20c84926428385f20bbc014801705063a9c17b8e9707da09841d7c2931bb20ebc333457f9d4a4efc74f43ed85f20a0c75382fd1d2a520c1818e991d1a0094010801b2a4a0ecc07f801706ea0e1c745811109f615fc74e83ed21ae3a9474f93bf0f36453c8a3895d02fe008a2bfc0250042006c17c82831d4e0bf474a94832a4a0c0c74c8387022213e427d8e8b05ee3a5c86f837105de18fc74f84650afe42e405e84a7067a3a9475082590dba275c2908d728c7f0094010801b05f20a0c75382fd1d2a520ca9283031d320e1c08884f909f600a48408e8b06ea3a3417b8e9705de03fc00b84490c7e3a948df848b1d4210d486d8e9a8c7f15d429092510d6a358a141c283095a12dc318cea10bcf10ec74e42ff86aa0e1c1e2428385f20bbc01080250052005c06882ff059a3a541788e970bce0a0c74845e78da20ccc13142ff804a0bbc01082f90036549417f86d70b5b18acabb42ff87660be417780ff002e043c27d84f91d1611947468e9f0dae186c3198e9d1222171c75242f985de00840128029002e3a4c18082f305f23a9c74b8e950bce0bfc16391b10da50bfe74982f91d2a0bfc74c8631004a008400d95250bce0c047538029002e1a042d68ea50c7e13e4a668541022118fe4e584fb0b8d16b674982f91d2a0c0475386831d3e19a417f8e990c623a341d982f31d2e00942f3802126423a3c2e68ea1016202b407f85cf0aea4efc3d08823109a114c2d683f90a3e349c74e46319d26005c17f8e9905f24a2c74a45e79d260c0475384b71d3a008411585cd86023a9c00b84ad135d0fee1fd82f91d25109e259867f265510961a98c2321cd108618085210c4a278a1d8c0490096268c74543259d1e075c91f81531d320dd49ab4013896e005c18580071381002e749821f1d3a4f4c3e287c9225a431440b801300163a9429089a080173a4c74e821f27a61f14862917109460c040bb804b00063a3c0e98ea101c23a8c0c889a51d161e0c1bd800a8027128c180862502ee012c0018e8f0852003c00983251d4a074c75080e1134a1e1a192c17728162682125c30b22fd09269ea8e908477063c8b44221852618ea0e9c4ab01ea3a8c2ec84e3018a3a740278017000e03440e98ea70c3e088474b91ad06563a4c31d827b166508860628e9d03a63a9c30f84a3009e12ac07a8017000e03441778ea30bb23fa40018e8f134a038c21b8e9b0b8a11fc28f85331d3e3a2c1fc91370851074e02784ab01ea005c00380d11d4617640018e8f134a031474e831506223a4c74a85c504da188c3df851f0a66270c74540c5896a03120abc01705de0bdc4e08e96820b0dfca13824a802f005c75281051d3a0334062d1f31d45) (q (ReplayFast.packedGroup 6 0x9405781e103aa077c7528e8f1d3242d4001932106263a9c6ec8e971d2609d44e98153802e1e1200ace8d03f2005474e815303c247d47524153804a008400b81f901a20e24747877d04763a9c18f8e970dc2126417d80d3041e3a640a98e931d1a01c41c683c0871308ec753838907150fb629f9094871b005474e81f924150e2e74681d503f2005474e920b02a63a4c0258e8d00e202b40128021002e07e406880d30f0e212c0599133002a3a741c58e9f04763a9c17d820f1d3203fc446837507e60ecc0d8856f08ca19a448786bc802b08ec75382fb004a008400b81f901a2034c1078e9902a63a4c0258e8d00e202b407f86250946267c74781d501660fdc446925b111e44cc7528375002a10a42d491eb03610e2e11d8ea7093e0094010801703f20344069820f1d32054c749804b1d1a01c408680ad01fe0e2c74e838d02d243641f98ea5076607848a093be871b0e2c74e823b1d4e127c22482fb004a008400b81f901a2034c1078e9902a63a4c746810f015a03fc219861b07ea2724752438b84763a9c0a98e930c4a136211dc2fb004a008400b81f901a2034c1078e9902a63a4c0258e8d00e2043c08680ad0c5619a411d8e9f0cfe0e2c1c687150d02216474a837502d2088c8dc87c122e2457c40d8783056206ac1f6438b802e083c74c838b07e119fe00b810d021e083c74c862b04763a7c30d862909b23a7211dc67f0d0608ec38a462b804a008400b81f901a2083c74c810f021a5684369861b0c523a7426c8e9f08be135c11544d985f60094010801703f20344069820f1d32054c7498e8d015a03fc24d83f51d4a0fdc0ea8427933e3a3a1fbc071111a0dd449243f5809601c40f0888d01660dd489983f307664efa1f6c6690bfa114c98e83f91d390bee012801703f2054c2138e9285b319fc1fd423b871650720fcc1531d2609b40a98e9303f20b6474a822309223a3403880ad04763a7425a84b71d4a3a9c0f08621111d08ee11d8ea100360bea11dc1f905b23a5424880bd041e3a640a98e931d1a02b401284a923b212ac74e8ea71d4a18940f0895683f3054c749810f002e038417c8ea10956129c2c4826d03f2376406e8e8f04763a8a0fcce8d01c23a842538e9f09563a942ba84a91d4e000c0e4863b00063a3c74980e11d4212a474e862515de07e453c800b1d210b6674682d903c207547528e8f096a12ac4be8e9c85b3006c16c84af094e3a7475082fb817a10f46ec892b00c90b667468071015a12440a98e93009602cc89987891046088405e820f1d3203fc00d80291d3e0b6416683b3277e3a9425a84ab1d3a3a8421e8dd9124a057403242d99d3e3a9c2488071015a012c3c488230f0e212c33492a505b215d475284b509563a74750862507f21af4262844e85b3124400d845308a20fdc23384191d35088624880ff005212dc25c84b31d3a3a9474f8575277e0fe4110420f82a63a4c0258e8d00e2043405680ff00520f640ef820f05f20bec89983ed092212dc25c84b30f123a747528e9f104615d49df83f9076e0b6422943ed85f644cc10782f91d1a077c1ec81531d2601c4087810d015a0094014801707da186c3148e9d09b216b474a833907ea19a43418ea51d3e12842ba89588b5b077c05680ff04460edc4ab87bf0362126c3e0856f1d3e457c23286690561136600b842784ee09f474b89c11bb10fd619c86810d061c542c384d887db0094010801701a20bec899820f05f23a340ef83d902a63a4c087810d01fe00a41c6842707da3a7c1fa833921723a542b7894687db083c21383871d3a0be47468071015a077c0a98e930096043408780250042005c068838d0f12208c1fc86d70096005c33484530ade136438a868107d913662a085c6884f083c17c8e8d00e202b40ef81531d26012c086810f004a008400b80d1071a1e2441182fb22660f6407f80291d4a109c74f8575277e0edc74a83390d0219a438a845307f23a742a1931c884f3a341fa83fb8b0611921fac04b0cd21a0c1f6d1791d290e361c68ea50942127474e8e9f07c74c7421388dc871b005c1c38e9d092a3a841c6849b1d3d0e3636a84d709b24ea438a85410b890e1e29f931c85f7083c17c8e8d03be054c749804b00e2043c08680ad01660e1c75282fb092a124c74e8e9f0a7e18a4ae442fb821a043c1078e8d03be01c405681531d26012c17c80b3004a008400b849101a20e1c75287e30f8a0f640148ea1237e03d474b8dd904ea0c8c36c82fb1d3a126c74f86d50c361efc74a868306710e1e2508e9d05f718a491842f98042009400b80d301c203442568ea0841f008401280171d4e083c06980e105f6034216cc66906723a52107cea7041e054c749804b1d1a01c405681df05b21e1c896837713e90b6608684a50946127c7528e9d1d3e4364ae4420f9d4e054c749804b002e186c1c387370e7205cc17c820f0932128c16c8ea0841f3a9c74681df00e202b405987b30ea63a94767817703be0084012801701a217142e4820f04063a3a17cce8d07b2054c749810d015a00a419c8e9506ee0be21c3cea71d1a077c1ec81531d26012c038810f021a02b407f80290e2a17f419c8e9504460edc1c382b10ce23a7c1c480b3226606c42b790b912050e2608684a50932128c7528ea11d3a436484a438780e202b407f87d122be44cc3c081b10946) (ReplayFast.packedGroup 6 0x12542b78ea51d42171c8be84f922e902be0118e93002a3a2c0ee807101523a7425180af02a63a5a057c0af019e02a474e80231d26189400a8e8b03ba03fc00b830506123a5474c822313ca0edc1bf84210a3e21fc0598ea51d461f0407087991d42503c0d840af81523a740118e930c4a005474580e306f602ba071c0151d16008c749837b016702a474e84a3002a3a2c0ee80ad00e201243c3912d00463a4c312824d0163087c74840af81523a7400a8e8b01fe0084012801701a603840688ea10956129c75292511d3d008e0548e9d002a3a2c07f8021004a00a400b8023015e034c07082ab1d423a5c18391ad049646fc13484a71d4e3a941ba8e9f0c3e4942057c023015e005474580b1061a0c4c74a8e9906f20552058c071002a3a2c0ee80ad0092008c05780b3218a02a474e80ff0052005c134837506aa10ec8b691f102223a8428f8ea509f63a8c25585d90b7d02be0548e9d002a00840128029002e124425184a11d4e3a9418a826901a20d5408884fb09f21352011c0a91d3a005401080250052005c0588313031a02bc74b80e304c20dd41aa811109f613e401184910942034426a8ea48047005474581dd00e202b407f87e50eca05f401140e3815e3a5c0588313031a005474581dd00e202a474e8049015a039c75380e3094637643bf8e910ede05fcaf040e7835e3a84058831301523a740108025002e12b407341af8152179a057c029015e3a840d79189052624c20d7c071002a3a2c0ee80ad01620c4c0c6804901523a740578ea1092a02cc86280ff002e0dd44ae87e523e23a3c0bb8ea51d4603dc2ee8218815f02a400a8021004a005c07d824b015d0636054801505f202ba0acc0151d1601c40ee80ad009249220aac0151d1601c40ee80ad00920eba058ce9901523a7400a8021004a005c05783150162124424a80e7835e0342058c015015202bc18a82f91d1607740388e9d009202b407f80b3218a06348f88ea5097202c2057d2170c9e18dc387811081530564054818d1d3102a600a8e8b009202a40fc823b1d263a340ee80ad00e205543c3884b0f021e643198ea7015e095c31a862d0c3605641ba80ff003600840128029002e243c1f983b32a4a533414184fb03621af4073866921ae171c2bf4155815e07e411d8e9304ae0084012801701a6038406884a91d4102be0ac80151d1607840578dd9015207e40ac8375002a3a2c02480290c664624ae782611d4e3a5c74a83130dbe0aac1478e9903c64cd43b695d4815f056400a8e8b122e005474580031d1e075c05481f90092005c057826b02aa18fc750823b1d2618cc1498ea71d2e24e4575423b802a3a2c1bd815882ab186c1848257061e3a5c7498e95055627aa057c15906ea0054745801b0052019c05d826103c102a60ac80151d16245c0548dd9092200840128017015e034418b89e11d4e42544e840af81ea031475084971d4902a600a8e8b015e05fc05440af892205641ba80250052005c05780bb051e09f474b91ad1d2502be135826104fa3a4a054c0a9015e12440fc861b002a3a2c05680ff085a147c0aa90c520423a4c319816b1d4d083e74c93131d2907e62e0815906ea00547458029019e09a40f0c37b1d2505660ac84b51d4a0054745849103ca12a475080e101fe02b42578e9f00ea1f940bb80bd0036019450f4159802a3a2c056801b002e10b42e0851f0c3607e475081591bb2000c31f80f51d1e019c03281d704d6095c0bb84691d2505660f08e97085a147c2e080151d1603fc751852f1d4a07940ac90c502fe0aac30d80151d1602b4af48e930c663a9c74684a51de107e621689df01c210b428f80151d1602b407f81e5092e24e48b641e1802a3a2c07f81e1060e0c241828e931d323a5421685c10a3e186c9d7879327650786012801710f227044988ea0831b00540c640fd85061702073c4b5095e3a942ba8e9e81ab1e7c4039238802b02b407f810d021e3a34038801503c20354753830b062e0c4418a8e971d323a5474982ab076e012c07e80e71d3a0e1c75283e31d3e4efc24e914081cf005406a8ea706163a5c18a8e9304e60c5c74c83111d2a487400a80d51d4e0c54749804b1d1a0c5c74c83111d2a0edc111830b1d2e0aac0f080cf00e202b407f87c122e2457c3cc8783056206c424d866901cd03f600a80d51d4e0c5474983111d2a088c1858e9705560c5c74c80cf1d1a043c08680ad0c3618a474e82770b5a1f1c12340d5802a035474b8309060a0c1c74c8e951d2603f43e081f90c360ddc9d941f981fa1f0400a80d51d2e0c1c74983091d320c1474a81f91d3a0ddc43f41f9802a033c21740fd9d1a005406a8e9706123a641828e95076e0c1c749822303c2033c05680ff22be1e6415881b10cd219c4073c56f08ca3a7a06ac0d51d2603f46ec828b1d1a00541898e99061a3a541db80e681fb3a3400a80d51d260c4c74c830d1d2a0edc05d801b243e039e155877b1d21035600a80bb00360354135827501f903560f08015019e3a3403880ad01ce3a9425281531d3a482c15589571d2a0c3c06a8e9882a70aac31289e881cf039c24c84a31d420fb474e40e780960aac0f080151d1a01c40568787225a039c74c81e11d1a01c400a80cf23ea3a7431280d481cf033c05d830f1d2a088c07393d31bb2054c74e41e1802a033c05d8e8d0042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c74b40a588fe137a024d5cf05d5004e3de87768017000c6ec8017000e002c0098e9300a602cc0528e9d0c3e3a9c0248666814b000c3a08dd88027002c00380170c42188c7538e9d06164782005c00b0006376402a89d28017000c6ec829100163a9c0038003002e02c40708e930c76004c8d980d11d2a029418480730f7e3a648b88ea3289e25e49938ea481c3000c6ec80e113a5038e0bb816c81c3000c6ec8307000e005c43c8666818b445c13140b18006376400985c113a5004e0018dd9087e1d0474e400b800e000c6ec801700920c2c75080d1096e0c72001c0031d3a002c00980e31d41004e2f38003800603149188ea68007031475380131d2e186c3198e9305e609dc00187e122e202c41234003818a3a9c0098e970c663a4c13b82f3000603d475086e702a5000e0628ea700263a5c25b800700063a3c027801701a20bbc18a8311062e3a4c74a8e9904ee088c070861b048e45c43f094371d2103860018e8f018a3a9c18b8e9903b20c4474a807300263a5c18a8e9304ee012c17782ab21363a8437388850fc21f748b8877f2372125c1bf8ea5070e3a2a062c00b018a186c30f8e9d0c423a4c98685c0818b038475080c51d3a002c071d09d12c103862f380c58016031405e84a91d4222ec4fb40c5818a27b40628007002e03cc8d6826d1d2503160038017018a3a4c0708e9701e646b2070c00b018a3a4c4c380031d1e038c75280e11d32076407f8ea10932039a07fc00b01ea01ac0bb81d281cf1b7c18c86a500163a8437988ff11fa2baa070c6df06321a94005800700063a3c18991bd04c23a8437989db0762126407040e38dbe0c6400386a50016000c747804f002e12940ed87531d320c4c068826101ea0ec475086f301c323fc57540c5800e055c0628e970dbe054c3f0917104910316003804f002e03cc073400b800e013c00b80c51d2e03cc07180e11d420124753800b095221e4184832b09c63a643a989bb1d49002e13580c51d2e0a4c7498017000e013c079800b01cf46cc4e08e95061203fa005ce9d04d6031474b8e9105263a4c00b8007009e038c0708ea100923a9c31093d50f92205c00a84a709563a7c752932d10f6147c745800b02dd038e0628e9705263a4c02780e30b9a0c047508ea70026179a071c007002e031474b804f01c63a9c02480130c61038e0038017018a3a5c07189c109220a4c749804b1d2209ac0018e8f0c424f548b880e7134a1e0a073ce930c421a9403a89851d3e12bc31d40e3818a3a5c1498e9304d6000c74782ef06160c241828ea71d323a5431081d902d6255a062c1051d4e1b7c003804f018a3a8407a801701c612a406882ef05560c641358e9102b23a4ca9382571d2a0b94073807305a248ec48291650d662df20acc6df05de0aac0018e8f0c42087c12390cf22e20b443f08e95110a0c3c74c4105800e013c0628ea101ea005c07184a901a20c6418a829681c7031475080f504d6001c027801701c63a9c25680d1062a0c4418b8e931d2a03fe74c87c31d19038e0718e9d018a3a8413580031d1e1b7c17b8961213205dc0e98ea503b6054caf680fe81c703147508e9d020a1724071817721322582082c0f5000e013c00b86230c3e3a4c753831522fd038e74e80e31d16031475080f504d6001c027801702b204140398075130a3a5474f84a701a2549c188863a82b312840e98ea4820b000c74781051d320bd402680f5055626e43ee815303fe1b6492c8ea6820b013407a82ab000e000c747804f002e25548ec8ea70dbe0bdc25181530fba26943bf40e393f203147508319052e005c02780f512aa09ac00380031d1e0c4c8de80d11d4a12b449a8ea6818b09ac0018e8f020a3a4c0718e8b03ae05f42f386e70556000c74780c504061ec43da914f0eda575444281ff1d2a3a64753908712ba3a32062c0031d1e173c0628ea481c724ac07185e682ab2bac7534105802a005c0828e8b08763a749eb8ea282a70aac19141058bce000c74781d705e6012c37382ab04d624e4751916b0926125c4b540ff8556080a073c003134a3a3a071c015002e0376486816e81ab076c74740b3802e46b407d8666815f0a0474a40ad84520e1413440a9815a05ba052cdd913a637641558e9706163a9c1848e9901ba3a3c05280a9015b063c75140a9802a005c484816e814b3a2c1558e97060e3a4c13e830b1d4e18841848e9901c23a84052817f020a147c84a404981f6092a011c315062e3a4c9fe8e98802b00547464021a4b6571c2144015804202bc75380231d26005474581dd015a009400b830b05f201244e088031bb101260578ea701523a74256822a8043005474580231d260dec74b80b300463a4c0548e9d002a3a2c0108025002e012474c80d5092212544a280d10efa37644398e8e81ab3a5c15580af1d4e005474581dd00e202a474e80ad01fe005c8b6851f0a423a9475184b90bb61712024c0b3055602bc75380231d26005474581dd00e202a474e8049015a00840128029002e03543c0888302aa05643cc881b0a3e148474a83b31d4a088416680d10cd21a0c74f83f908a615bc26a40d581523a7400a8e8b0042009400b8491092a034475080f50efa37649fe8e8e81670aac0578ea700463a4c00a92171d1607740548e9d01fe005c067831706223a6474a837f076e03540aa81b10942) (ReplayFast.packedGroup 6 0xd54a1a46c38d264a3235ec69122511ade39889bc867f1c7419f46b58e3a3082359c6a1289119fe1ea92728cef165494446678b1a3c7231fc35321cd18c632d90d48c5742ec84a848a8c534bcc66a4033a78e1e2c01945e78082120c20c40a5894e02922f0c70b2879055e47d815720a9177609c8127283d176618982668b9b29640fd8ac68b7f04d407345ad8b2a19122bbc5d1223215da2bfc4f315b5152e26d8dd28a7f169477744d98b4a0f748b144d589ce26240b544a589e6034a0bdc1ed02f5128e2c994b089431ccc3a2449f84be08c224ec71b26a9126eaee920d0a2d125e09781a2892b157c87a44938b2206a42bc44698e7246ea0abc15720c111461c2842fa0fe0f0a214c11b2689109e5f78421989e0e7c67943fd87fa36dc3588db887fb1aa43558db4843b12b410e42e187ae020c2ce908905c10fde2fe85ff05990fd69f7926d238e35821f6c4590b0e13ec0a08043007e4e4a1f1c68d0d0e0c4436a42a780860a9a1e0c5f729c10ede07b82188763152c08381bc875f1ccc5bf438d858608c20a2c0430a26436c0a2438b868a0f341b543898b2e53b21c3c393072a0c4c0624385862609a21bfc4f725410c965e68ba4863b164c20493da861b02bc180c70f255d0bee20484071a010be62ca870685ef14ccaeb42f58b16168444d42f1952e0f3c55942ef80aa5542158c71b25b5080600e80290281075e0eb8200855700a4aaf94af08350a46021841a851f010420d428181e24e7213ec1cd007e072a13bc5b50bda12a42a642758cee3e0c1dc426d807e49f2126c73704b2444ca3d8163129a1c4c38885490a96461425a81f301a2565c184824b80be0a52124c5a3129d091e68786a3175908ee26484c31a1908aeb168c0a84471a3417584b32791084e3268212844309ec45642138cae2d42107d429041e196c3288da8841f50a46d886052852350a0ffc197111107e615e82ea83cf1a4c3bc41e5826e43f20f1c4f12b7d07860b0835129dd076e361879c83a7103c28d41b18362045c08c8aaa83632b8c08a8c04835f06ac56c811517f506ae08b8119154506360c68f3902fe38a20c6c18502fa381a0bdc2130b8905ae3858713072505667428e870ea639920abc8fb088639da0aac58f0d2a112c81b8f9882a703ec8554105abd6238a07fc4f11ff903f69d690a481cf155495940e387ae1a8c5e740e187ae1a8c041859d27ed034e1a880d281bb49b488d40d5854a0d1c1ee83cf0771034e2c185871f8e551a059c1f30b8902c615e868c815f116434640a995ca166c2cb8d4c808f121c246802381de0272010cd2d0ea9005e38887090721005652083dd148d0046240874c801f01049ca400d8d9a1b54259868c8017115c926400589064d2a001c96f00163a2c0018dd9001a3a3c0bd800501a63a44018805b0ede1e349888324801b0014499877c8017001400580fb1d4200340018dd91d4614dc18e400b801a002c74b800f1d26003428f8011125e3a92008c2f30006376413a8005094200440ed8426802300140698020801f039c00b8015001e05b41c2800d000a02f429e80fc801f003400581771d2e001406980031bb2003c3b789a8801f00340b181771d2e147c0018dd900223a9400782f705e23a9c4ea8e94801f000c6ec8e97000a034c007861b20fe02bc748400f8942203400280d3000637640238429087a003c3be80d50efd00460028003002a267c91e400d800637644e98005017a10b2002c015002e02cc74e8005002212d475281db03ca3a3c745800d0151004600680b31365003600280b31d3a003474581e513bd0036059800b921a3a72002c00d1d2a01e40598e9d00aa005c002931301a210b474c8311002100160018dd9008e002c15580b11d260bcc0598e9d095e3a7c13a84b51d4a4ca43ee80051d4212dc8f48ea6801b0014750802301663a7400580b11d260bcc0018dd904ea0aac023807312ae186c9188154800b008c0598e9d00aa002c0588e9305e6000c6ec82750556005c2548005000e03441888e95001a03844ab400d800a02cc74e80550952005c00380d1062e0372002c0b31d3a12a4905800d1d3e3a9c0598e9d0952005c02a800501ba4c4c74a867101623a4c111802300160bcc0018dd904ea1efc3e087c922be206c40482b10d7a1b6426f846708a206ac7464005801a3a7c03a80b31d3a12a40118055001602c474982f30006376413a82ab002e038c4ab8005041d038e0598e9d01c312a490540058046002c0588e9305e6000c6ec82750556011c00a8017111e2234002837506fe447c0718e8a81bb3a64254801703c6079c0ec8e8b1d4a3a3c29f85e0801b02cc74e90bd0c363a9c06e8e9901663a7485d802300160aac0588e9305e6147c00689091d1503760598e9d0952008c02a800b01623a4c155801726263a5484a90bd0c3627ac75185372c263a2c0f28ea480473a8c06e8e8b092202cc74e80550016000c6ec801712f23a9c0708ea5092e12747508e9f22a642f401186c723a23a3a070c0b3289e3a7206ec0b31d3a005400b80dd01663a7400a8017124624340ba40218c460082058c0e101623a82070c0e1061a3a5418a8ea700160aac0018dd9051e1b7c748923b0cd219c474f89530f99038607080e781663a72070c0b11d42014c00b84a9000e0342059c00307f902c600189308017)) (q (ReplayFast.packedGroup 6 0x1940b1911704d100ce01e804f0ece1e1c17e803308624d0c2e0957f0186033c13482ab09e215542a4873301ce064c13b876280670bf401e804f12ca18b406180bd00ce094c840828321021e7401985168c5b259431a842d09e215544b38123222e001c01542fd8ece1e1c01e804f00d2426403291db016a02f486585c1085a18b412988dd12ce513c17e4967a566259217ec5c1085a00ac27c862d0c66432c2c182fd0d125334176908a92cb4fbc20d42fd8b82551417e4767807a1d9c032803d0ece019c128825927a20d5421884f9268652040cb81108ecf00f402780b5017a1704216825f0c5a1d9a4b0ccd319ba1684663495fa0ca10ec838495d80de01d475a476b80e21daa4acc1a92229255e05f8e2d07dd25568d58766929f0f7463d4521a09a14848204947988633241d18b2a928b1c5449cc4fb005524de6248ce707462cc249aca8f155e0e8c56547cb8e1e1f2a499cb0b0d2a2b52498c1eb042d24be1429418925753c4067888c922f1d7c5608923157a4ce455d892b158a1d7456484c9122e242a495c92b0eba2b22495c75f1582248c55e93391576249625188a32af9248e39a8b7e922f100420493fb1585245667983ab94b60eac5f749119b2e16946b8490f82fe05e46f9490d9de6060c6fd4909a9b23682482c4fb0221240e03c945091ff16a460548fd8c021e7247dcb0324f123b61bd8fba8fc71f8c85948e380ce02ec13048dd809e00ecb0848cb89ee1522459c1b1142a046c51e46dfa0e61b7c818488f87d65494972488d81f6138a444c2bd29f9221e38687110c7122162459415090d220e4418d1f0d462ef2441c6a10d3e2e3a43fd33b177a1a5c6d7487b909e174243cc2bb0c02567a43ac2bb046121ce22c924c90b352a47fe472b89da1684395484d86aa4722425c7250b461d621ddc7f710820eec3829084903f1e740734817a13a574a406d47f005618049d248098b824af2403cd5b0d2a3402402d0970d0d200e131934d060e0b92400c6910d2a2fda3f9c2a12c311fc6388870f02d204423f7c65b16611f8e9a191aa8fbf0304a3f87de8fbb1f7455947e1a1b6232a3efc73b2256236a3eec3dd155d06be0d78a69023628da3e8c4f121451f363e69623022e045460347cd94de285c08d8a3e8f970444a0f47c99ffe214438d840509860ac42eb81bb27191f1e2c98aa48f8b1c6c38e8be08f871c6c38e8b1686630cc42cd94a08f8333fc3488d008f7f2a7c50683ab15951ef659b8bef074e296a3dac0bb230a2f623d8cd9f1182368a3d7c69119c51e86672869319dd1c8eace8caa8ce7173466d4671a0fe09a418a94fc8cdf2fa452a83a7166114ce299814889cb280c67343ff8e221c34389933d2906417c31c40338e221c342aa8431006608a46aa43f389da16a429241df87ba460a02ac3dd220500ce2aa90bb1a4e1c44343803300aa155421680c30f3a15842af81de870324dc41c41dfa17610b425a80cf0186349c84a83410e26107c02a81df09ca074ca92947f2aa20b341af83f319e23324473838119bd0fce61b83f30cb633021f9c35f0e462f441c0c4ed0b42149441c884110fa41f433786732049077e85d842d096a49e484a8341083e0e040ef871707e60ffc39184ed0b42149441c883d108221f4451907d0cde4faa1ffcc9d0b46540a1f9c4310c360d0420f83f30cb64fbc6b743f38e2e162c39184ed0b42149441c883d1076210443e88a310a641f42e883ff0eb21e5c18186dd09864f020efc3f309da16840ef8d2905f21c9c61443f3968e341c696949c83bf168439381df19550e0685d842d096a49e420f83811b4635b46968d190e4e077a1c0ccdb086232fc38b8341083e1c8c27683810b52149441c887d0be64fbc68843818e46107c1c041df89da077a1c0c4ed0b52077ea06878c82ab168426181548067155421690bb096a49e421885610abe00cc6c192790cb61eba019c5550ac242546938431085a12d43d880bd0e221c343d0803320ea1104223905d1d1218e43798293117500ce2aa90bb085a12d493c80550ac24254061879d0f6210c43d087b5019a033c389803309ca074ca3f95510cb6522460a40338aaa49e4afc879d0e221c3438984ff02ee1ef416686710f7e0fcca3f87c30f8200cc0ef83811aa90fce93c95f90ce21ef43df871309fe05dc1f981df00661f0497995510f87010428d41df83be07547a3818f1f4919c67948f1f0ce23c923e0cee91dd619c476c47bf9eee3e447ca86718ce2130c68547bd86960d4497947b5a4f233523d0d0bb085a12d493c8d27212a1e843da8d8f1b22132435490748f6b42ec21684b524f2033c0618d27212a01543da84e52a0d1ed693c8711047641a483a8d8d0ce21aa480e82cd2a4a4eac32d8d868f63155421690bb096a49e421885610abe34b432d87af27de2aa23d7d3ef1af91e8638886868f3f13242628d088f3b048c099802a8f3754b487447018b1a1c023ccc39b2ac11e5e39389668f2b163440f47938d2257f23c6c58f1f311e2e2ad95fe810f181404346b387a61aca33fc59b0cfd087607d821c8503013c140478781e6257a3c2c2cf11d91e0e03b91ae8f030624869477d81be3e723bdc18922a91de625994fe8ee7014ca93476580de44823a6c4f12c091d0607796268e0f1a8455a45038e9e140a377c71b26d11b5e8878c648da3) (q (ReplayFast.packedGroup 6 0x272217ec10b0e7e14944df856c834b32f466c410b8a4a2f642088007180e53ac015815d0e7e0bf45fd856514c600dc30987092b562b1c60980610526042c498819c82170f6439f926d086210045fd8565006e001c08981a50de61a944d5810b037e1cfc4af88f725de29ca0d2c3d90e7e159424281a505ca3b343288bb117264bc45cf4c13853e06841998930980f001c2928bd90822274c53180070c2627243878709180d302e1ca839329d65692604c4cf091d301e0ae838697f7001c20694050c2217ec3ce42fd8a4a0bf42aa80fe85fb149453181630e7e00dc00382fd0fc618442088bfb29d62556604895497f7001c4e98bfb0a490bf62928a630e761cfc01b800717b210444e98c0729d611ec0158255255613e46048d3b113207cc2678c0b097256842fc82fc9817001c3798333140e0cbc2588884981342f4850957f06660cbc4424c07800e14945ec841113a6298c5fdd4eb2b4d2f6630c8524899f135c26780d094c74fbc2924217817a033410b49499292295a509ca1314c6020c5154acd8d2a112c5664bd58ca233825e7c58b0b2634fa5e6c5930b2a33f224ec3d5023612723f2c32f282d13be27787e496db2d8c44245258ca2196c2928ce08b134cf417342f1927216220b5c2f107a20f5c5b640c582d603125d7cd671af92df62cc8d4494eb13dc53a4b69833a0684095806696c702e4ac74b5f808207425adc4f30e292d563f7802a96a326a44fa4b47a5c62272592c18f07292c8615c82e695b70f941f380d0827b04f456d4b1795d62c564d4879d081e1472577c5ff0e1e2bae3ce85168e43122c2c0808d12710a3e243828f0915149629287208fdf580c28b47218cca1fba292c52515de1c845754b0b8cb62952577c259000e27f64fe805f05351c8612c873915dd1496390876104b21ce42928aef15d7196c50145258cb61c8457583d904b21ce4563852510c21c5c0038cd7198232cc2d2918303c6228c42a863f05f2328c50f94f50ae7335c6608ce315862dec8c18baf0ae52bbe1a490c307220e540f79191052d149632d852495d7096439c8007072246ec1c78887096e058436380d1140e018414e452584b214923e3c59b0f8d149666b852519812b960f980d0892f082c24b47218cb62aca292c4e90b4a1ce42928711002e0e541ec814b2c1114963908739054618e420f86a50a4a43349f542e18d460b8256dc129005525662c8895895b316a42768391072a0f640a58c7895ab1c3c31c4ac786aa4862560c41f0a452af6093802a8fa7169438b87d2957716542c98cfa8cab1a6c32a4aab87aa2fa23e9c7d31556209a55ac15d00552ace3308ce48da31b44ad64aab8dc61b6ca524aa593a61c521ddcadd0b362bd2063c3d107ba031c2d181a907762272551c55124692a6604d81cc829f168c0a74a97826a4e0a54ad5cf2b1928969628a2494f31b2436580d094d71b249e684af249928062788a0094d304d48844a47822228fe0e9802a947b0c9c19680d0946f02ec8544a29817a03341084a258a3a408c20c4a1f923e00aa50ec29b22920a5a50bd4130529285617382eb141303b419e49c185360a5c01e914883c71c3c0f14903852e270414d404f809e240a4aac04f12a9251602789449273013c49c47cb809e1f2a47ec04f11f90bf602782fc903f013c40f480d809e20323cec04f0f391f7e02787de911f013c44745dd809e1772503c04f25810aae02782aa940b013ca0f4a01809e3f7a126c04f049927f6027959a93f3013cac341db809e076a4fbc04f22a5003e027800e91b7013c46d49f5809e565a4f6c04f25051c7e027871e93d7013ca6649e9809e54fa4f2c04f2a810226027808893c7013caa549e1809e4b524efc04f18692776027955a8193013c06449db809e4e524ecc04f2b6d275e0278c3093ab013caa849d3809e51fa4e8c04f2a49272e027952e9393013ca5749c7809e4e724e2c04f2365270e027931e937b013c98949bb809e4c824dcc04f236126de02792569367013c93b49af809e494a4d5c04f2169034602780d09353013c84049838be6260a4d3c04f0bf2116434682c3255e24e42089224934b3d54076833a934712e48cc4787809e43f42c181370f0d268608990fc8057013c015462f809e18ba4cfc555259526260f2897c930f208c2294981809e4a7a4bec04f28b2160c15c893892f3013c09b955692eb03dc182833c92e7041c0b7496f88723fca476c8ed1e763cf24b5c4e90939259e34a905092cb0a1413c8fc091ff10e47d648f389d21bba311c56f08b90a2e7f78623208908861458fe680a705f470f404f80a6013c14d822111e523768d1870f254114862908f448f0f1c4c49c876785860f2231ac2bd25520f1c388835103e61f3c93744d98e5e1362316c62d0ca6197c6d5462d96ae191c5ad423b8b4608ea2a1c7110e1a1c4c31e95930c9d0c46343868d0622579229ed0bb25490bf6a8994cc834b0bb486f40db81b606920ddc6dd0dce40d20dac6571931036e06d81bb036a3aaa13bcc0911fe304a042c2770cb602143328b5484ef50b4af88b5e83271d4c8254033807a013c019819304ee096412f806700d202d40ae802a84ef00f4019819312ca09dc903842d0312064406695dd0a2d09de0198193007a013c21585370c5a259c03280b923c9064e01e84310b82150c29e80cf017a) (ReplayFast.packedGroup 6 0x37862618d2a9bb73cd469dcd3b06e537664f689d3274936ee2098139258d28863dd840d144136e64d9827c9b0f04bc6c34db7940a27d2144d2dd252e0c141444db38802038a6a1cd43179535be2c98c469a2b21546b74a6d94da16642c98d149b5724a408992c49b43155491a4d7d806e1d8a67fccff1395204e45e881295eb35f42c88af492634fbc4984d8da4d636343ce4b158f7610347fe929d162936361ab960e96430cbc5904d878416074404a92ed0abe106428e4d8389e6559ca114d6f8b4a0be26b3c56d037925d696e8975252d2fde2618bf69ac7526c1754d5ba1722c0a6a6c1e902d93526a0292ad1a8b04e409389ec99ff54c44474aff95fe19b411b8b6094db33fc2ca8d4891671a5c3488b80836322cc0d88a6c9a2313246884573a70215ca1e5c30704d10ce619c83ca99fb26a415c93de97b34ab43dd8bd9280926269428cd68113033c04446df8e261b7a4beccfd073123161ac88c48fc717dc3f144978abe125a497d37712f91e1e9bb87868c634ddc4c4462d8c6218b23e8c5510fa10fce39383f28557009c15542d98e1e0b62018c031125d2576038895c8aef162c2bb422384461a22071c59d01c509262c582488113030c04442ab803a0aaa02cc58f00b108b638e822c9a870f4c5b34d3f83f6311a69dc04324211cb6385872c99eb095c193829498a7024cb0b4a5f8812101c6298a5f02a233d2694c37306da0d3469492110132349e1768d2705d534a694b92dd1a4f0c9c1664d2384ae348619382969a3f417c31d4d178812101c52f4d138812314a686c0970089342e66e8d098b2632e24abc0c112ad2bb62c5859715d91b7e1a6813d03a627520ddc1bb0dbd13862708bf295c32b845f54cfd835a11c2674c6a5235131d6a538bee98bb31d41e68be895f71aa43cb441f883e4fc2249c4ed0b52124a57bc9d506d92b7e56f85930b362bda56fcd470b2e2b7a157c691055d2b8e57d8ae30b2e352a57dc5930b362bea62acbeb07aa2b125fec1a3020e06825fac0070e163d5c4d44aab95562b0a5f9c4ad0da52ebe5548bae97ab025493d4b7d8b0e16143898fc6968b3f1c9724b0b826243f2407cef72bee203c7ad4add99ae164c6594a218e1e28844f64abb95762df46884ad597e62ff42cc8bf495272a4c62a859918b92a4e2ca859318a525e631d8c8b12f104de1b68373026e27524eec1f303de15324bcc5810e162b523c2c97906dd11c6238878516c10eee56e83bb1a8920565498815168915ce4ee86130e22560a06ac0d526ca15ca06ac65b01aa2f524e3c9cb039e0f240e58111011e17a49e789c692630cbc30c893105d92ace96e82ed012a2c32405c32f10163582540c405056115ce32880d517d60354328810b150111d65c083d317dd03569f780d487ff0dcc1b6834d0279035632d8ab327de0ffc06a41a7834e39d206ad3ef0ec215cc32d810b161606b423a865b021623a487b8cfd16f6338c66b8cc118ea460c8c680d48e2f4e2444e45738ec2327c2b9865b19d115ce23a813501ce042c23a865b0e2e43cc47485729a0310049fd449d8b36127223ad3ef08e92a4e2cd859315250e961d28a5499fb042c624447988f22fa223ac65b0cc2339423a83ff993e196c085873f126e430c6b083ff06d933ee2028d1c99d3042c585cc49074a2c2a23acc9f2186198432d8ce50cb633a45bd84750cb6338c32d876118ea4d9c66b4ce98216196c6244c9f8cb619060858640993b281431c4c7b8d8a10ac31d4c799fb20742632c0bd067530ee1968061053d2f069a68bc0900f51940a0480190022fb23e0c7c10d36201a614c5f71aa92a8607782e88f8f1f1c550859717f92ec66148bb0986f1c441c34c21984236cc34a8d22986b13e44aa47d38b2e1f4a5c4c69d0d362e22618cca90d462e02614c6910d3a2efa611ca890d2e28ba610c6910d3634825e6cbcd1a2616646a345258a4a352c2ca8d008a4b164c68b410b8a4a042c9f786610ca233aa609c9a914c5302e2cf886c980f167caed4bd98bf604f24d5c611280a1c24388870f070e041c0b780cb03de26aa5e0c263060e0b9a5d8cdb30d2e2f02270c0bb019e13825cfc5f708262d42539d18f24b1042e3b0810a94c71e744d84a21824e146a4f2c5f92a6d24c63a08930936b3bb47cb81b71f650b1e1638305292926ae2fd8263002d24c692a80ed1da123de0b083e7071d0dc6919838e8217149408588f729d6001c1a4861906e204f4a7148f791ee298c49849558e7626d2498c651129123de53185251262042c39f8037268e255438b865119862b145f58cd9194a16942cb83d5098623dc44d49318a4a298c085873f006e14944988955800e0d244f249318a4a1944a218ac5196a2fac66c8ca507aa1f2447bc69524da33a246bd565160519966b2910c875b1c444aa42fd800e18643098165882627b2085ca63126214941d6873f006e042c17e82150cca1494a758d7f11ee041c0b28431000e186493689c105fe0954a4184cf21a2476c14982e511ad23de003802a8ccb14949b285250c26042c388870f11ee1cfc01b82fd10b2050c08843ad8216298c33283ad2a3119963328651144125563848c0a92630bf4531873f0a4a00dc003893129d635fc4aa8169005525566bf94eb000e2552498c525126205a447b49318e76001c3f186110822274c60548f7800e)))) (q (q (ReplayFast.packedGroup 6 0x14c08288b880a705640618019004a0fac05f80b50422055c0a081530aa210b428983db00f601dc0c68053091a137a0acc3eb02a60ffc0b581a706da0dcc76b8ddb0e260d3c9088d3b0ebe00fc0ac82a902fe37ec81e8e6508720e948208d17040242520acd211007e34ec1f581e92b7a47949158acf017203342f684df05d61234633868302b206f46b3415987d600543ee89b502b21d4c0c28fb4834f0dcc1ff8ddb034d075eaa983fd209d069e1ff829102a6069c2f581530ec20fac0b583ff18ca041400a81530b924844016803f04d63e8c7a28e6526c2075a100c5df0a8e12320d3ca7b02d70ffc0a9816b0bd2054c3af8d3b1bb63b5c0a983eb0bca069c1548d3f04020b3454242018cb637aa0d3c5690a6e069a0b5c1530bd205aa0f4c1e91c0d05ae1b9816b0ebe054a0b5c3ff1bb60a9c0b581530bca0fb4247416b87fe08042b481530ec2044c0b58b87159e0fac1548d3f141e0b345378a8114cd0b36330865b15050aa6474865b2aa508062b4820107d6054c1b6853723ca2b3c38880cd08ba0aa406a9553086a27ecaef42a98172297c71d417f9e8a05fc732423fa096399421e9040831b1d840a9c21502a602d4716895719f6055c15483db018602fc10a85c3047e34fc0c68f6d269e256a11fc8af118622c445380c7117d055e1ed807708da005446788a682a708fc06a815306da1c341a58e391dae0ffc6948d3b09b6055c3a283eb064200546fd415782a60dcc1ff9211007e0db41a58e391dae08fc69484db1bb634ec1a682150ace055c36682cd00a614bc23742cd8ace136c1f5853723ca032c1348e2f09b60854689415786da0d2c1a68cf5059a0baa0a9d0c307fe08fc0a98373099a0fac06a81570eba0c8400a854e86430fac10a9553037b39940c28fa282af0fac06a821518ca041400a854f21620db469d87130e1a0d3c71e81bd02ae0c841cb8b8c8a9f02a45188a49148a2a2c6e588ee82a70dcc1ff8153099b00ec908415387fe08fc70c856d26ca319410082cb0ace1ccc1b68d3b24221c4c01f84cd091e054c2a78df1053d054e0a9829e899b38642b383eb042a136c029852f0c6600545308fcf1dc2403c81d8a1305aa1332319c3eb1a7e136c029829b08de18cc7154c65a3ca0c4414f49fb8de20a7a1f6cd35053d0b160678c64847f0b141b683730e261c341a7834b1c723b5c1ff92111a76376c01f82eb05da0adc19689fb1c0a0854082801507d61c34389823f1c7a06f4029832107da136a71ec43126862cf211fc23f1bf538168f2839714f537ee7028e6493f708542b389fb1bf638f471f90ab2142153a71fc489217a014a71ec23f091d37ee2b384db00a614bc26d80530536421c237c4db07d611bc00a8a6120761114731446f87d606342378d3f9a7e06140be8dfa9a7f3cc40bf8e1c88df23a432b82fb08de1d4c73849fba3ca0e5c24789fa9a270fac21a896f11d21f741bb8d3f1c4a4fd42038d1293f747941cb85670a6e27ea71cccfb23b603cc1764e198eba15b26bcc6570fb5014e1f5843500a600526b3d3611419290e9fc85fd2bf21afc83543a5950a0e945214a7194a2168c5294a5faac61a1a188c0cb01720cea162c21506e60db486181090e261c34388834d07d60ffc9088d3b00760b14188875d0ada297cade90bb020a005481e8e650872410252fc75d242200ec6b38e19053e35e49fc42c587fe34ec9128373242200ec86183eb042a0b14ade8567020a005481e8fa31e8a262419083ed14bd0c862de8a7120990b161ff8d3b06e6484401d90c306da0d34388870d0e26042471c80bb017202f4162816d1c7a0fb426d90c307d6085471f801505361a2419084349c7f0a6c344832100a538f62e186890a9e0c8414d4e399c7638f40678e389c7b03447aa829e9c77032c71cc33b053d38be00a84349c5731dc32388e89c4f00d40154a0f941e166c2c68a10977737d486086d4971b568c2c14b87971a1a7434d8699170d2e365c68bbb0d4634725c6c69f0d422e32517ca2f1c371a743508a8299f7019401d8372970b33ec6a944cd880e10245c24053899a014a700d2091c01382e705828504f23ef270cc56d1c274d0c2e08ded9bda15224fdc1a713f64342706cddf04f2203a705ce3104de38fa177d00d05dd381e89c89cd02d927ee28989fa9c0b412c221903c886b381421a8439088640fa702d03b1cbe10f481c4e018bfa4a440154dff88ba0f8a6fec443087a40a26fcc5fd0c9537b606691e49677131459d4a95859208c253dcded088211147404a658d7e57e454a93f885c308dc17044359cc210d4731479f898a1e7a4c3c9870f1129865328a7b098a29826f5ca8d0cae2a12029ce2500a605f49ff8dfe9a0b25bc1398deb1caa396421a8e5294cb130c2648a648f3f25843cf84c91a0908fe1cb821d13ee4932009c013047d37de1378e42801b00343444d139a26315a6fac6890d1601ec3174deda0b2111c73648078086201a110c22104e609e472d422184423902544ca8906f60ddc7a24a899e823fb24b7c96f1bd928b6544869d1459124e1e884929be312a44464defa23a3b326f6ce3f1c7210d471d4deb84f225be4b78443087a3fc24b7c96f1ff137a672984351ca913360bf8de90999014e02984cc9bd3110c21c8f4e9bcf45ec1b94de5881a136a53fc64d14fd378e05b84b90b89) (q (ReplayFast.packedGroup 6 0x4f7c95f8c6f0bc1398673087149cab15844898b170e1e1c4c12893df1caa4afc945838d010d180e09792c7081e274c735802b04a243dc50f84f32596180c38492af2846441c118838f27464902735c15d1209180e09784f3259638ac38a860304a20e441ca88ff03223092730c6011c9d32be2ca8caa977f096455c4bb3977e2eccabe8ba096331ce412c8c9c88f72c64657435386a611ea66dccb70b26336a72ec9a3010d396e31f879c943f1ce412c81e32b7e2b1c2ff8a1e95ff181457f4c79a8fa2fb224bc20b025e31e424b4e59825e096414d81e90c3d095614d829f04aa391e19d90a72c392ad615d8e4681130224797425f8e72274c1c8839304be2ad2690c2591439233e3ef880881e303c40cf489984aa3482404c3ef113203344044815812a233a3e3c81507521f1a477c16911de4a4a0afc15f0ec5395e09792c49cab04bc0b09531071d394e38987ee936f26dc1764a3f89e618fc3ce8a3e9ca3181434c87a09c9f26a40158123109939362cc8cb094cb00a41a982512b5918b6532862c9c97106c14890069c93122c343868d0122013a657ccaf0b1632c24d1d2af0e1e268a723c86d0ed529e62fe8a789c8b047c0e54e43894e3cba71ece3d00c938fe09c90069c7b03d48884e2f8d120b0c0154a7994f238ba71dc12b200d38e68ed848c9c5f1a24343800915e9268e22c91a31fca2df44d14e2b88b20fa2712c7190d4208f416d4e1ba82e07e403b809913a22bf2703c2bd078d327e04c841a8163116418080b088f7094423d465b98ce196c39f8c9f00a648bc49b4c9f98ce327a569c5a915a527d62fe89f49c0b2f8c1cf8c429bfb1c3c2c14a658bfa29926fdc1f722610b8618d82e09be70d1438349a7ac72269a156c6050559379e0298de685b312cc16c49ab881a26aa3e9c7270fa537c634d93708f9316643e44721816a1c823b5d377005507760ee876a9ad335a4655453f8e4e14fa5a8c2a10d652b4e2768058924f320449392c71e7e1c44954493395a624ca24fc5f70c2e4eac5a8849e875719841d54deb8e122b1c4f64de9812a402212dc25b17812d7e0958b5e9bb702546934b718d3a1a6c5b84dd98d4a515a6b3cb3307522faa69cd639244a279469c4d59a5c24b1c3ce856a871b09441c64d45a50e2fba402cdff145216d42f684ad100928463588672835f464417341ab8a1a50440d581af142130de3878c369a77185c5e0801692ab13c44aa8d398826376225dc43108c612ea5cfc4f31719233e09c81ce893f127c5cf427181b6233c6ef8271101d23360d188cd03352d4615c8b50893f0d4c24f4d2989e24acc3f78955027d07a60cb81e89a3f058c0cf960b007a4f421d6c3ad0c25344ea4195b1072134460b1819c9a1f07c4a114cfb93a2275c4d4802b0a26271a67acd45280d2b4e348869b15a50f8e22c91a307c612e42c24223857a088a640d637008207e2078c8bb01e2067250acd57084634da12dd34d04b62852639d1d703a131be0b0928a98db48bc39f8c6700a6196c49b4c67a4da035262fcb2907463102611cae91912031c62f4a2d98461a44516492d811e24b2632c2bb04452eee4f6894496db0c6c7e645198aaa14625adccf10d2e2e0a5a2c92721f92c16a6494c095eb115c0684af3995633c42258cd495db1a6c34c8ca295af2bb4579858f15ad2bb62ce85911a1d1f2e38887ca954f13ac5534a9d80a646741324a8d8e1e1a1a545c0fb09b9255e4ab8b8f0d362f22543caed15e92a1656583d118f92a0626482f494f739646fe8de894cf51cc34994aa94932c3c2cb8da4948b0c5c47f4a2f8e3632ca515c4c51a21284e2c181f11719283e69c84231ab127ee38c90be93c70a4c76649d58c8e367a4dac60f263617c46da495b8576027a22ec45d0d1506a65b78a9d03522eb24abc6a30d3a34aa493d637007e07e2011cc67007e008c04e8c81090d047605d94128033006408e4189872a062414d490f83b61a22486c25511fd047620d811c91ff22642c148ef91324aea457c8bd115d014e91780528e03333c65a8a570e022b12461cc730b2631b2297c52f145d22fe45f869d0d42339245fcb810d322dea45cc2a106190ab695c82ac82a7054c5c148b1a17a4d0c93c48af8c5e2d6a0a0ca5d02822b2a221ce2527ea110c47f4787968a1e1a453d2e503de0f1243ad4831a3d1af62f986bc8fbb17f4344908b0c711a0607d85468c6717f412988748c432a2c3548a8c8c3f145c959870b124d0fb61f68b828c1b53ac0ac45eb899e22122f4c5e91be6061478545e98306060470e45698ad206040be8ef28ad33c2c0bc8f3084031804100454f96c616122a3cf55067514be70d8699145514068b78b6c89bf085c79744cd960a1232100c62f040201e46fa446f82ea066a21ec445088e40ea21cc657086b191c54343ff921e24321f6c3cf18f9014e0298007026d0f2e067925c874b3f64abc434da9ae537a190c6210c3e3faa166c1370c1a54aa154c89105624d4c42e8500842302ec05e86d484031b34317868101822eea0f4cfd9033207420decc4307ba31ba0d3c0fb0675063644e8758813f027c173416b975e226a0acc29f07960a6a0abc9390b0d014e1b6834d00a60dcc098800713c5054e1eb8aca828307ec66f405d9b3e16946ba405386da014c67d80b500ba2752029d0c302b202fc05a821107b6) (ReplayFast.packedGroup 6 0x165c47c87bf0c07247c50e45038bd6140c2be810b00a60174678869305b61c64440885710622fc43018a7d063a29ba281c05d0ad61ce453282590c3e140c1aa802a8c0732eca378cc885b70b6c65d45eb8216273a1aac355020e2efa281c01b0fde1c4cad6405d800e01743b0810b00ba1d7c4e7445788ae2d941e78bdc88af0f4c1e68b6e86a713a424e42339a660186264853e80bb042c1a9875d00ba0a740c4405d8216014c02e823306a61d7422b8b97065e18142b2806103110cce5a387968467191c085835304661d7414e8cec85b7164c66f429d84b227f2119c2330812140a119c10b00ba0d4c3ae82330c0a1594197806113aa042c02e83530eba08cca3386050aca0cbc0308ced053a0d8c664429d9a06057c054406182ee09ac30d873904b20a74563805f00c22c6436286c701a2106c0b08ff5205a3d3417991ff1f1108ce02e83530a061d7436c805302160ccc2be89d500a6164c16d859300a608cc3508363064908ce2c9823285b72f0c35082da8afb1ce412c88608667181443f82330152164c0d68c271ada2ed46d18c8d047a0cca119c7190466224c61384a31821140e02e83530eba042c65d4457881232ea1c6cc5309c50da639a860286a7195c3b183530fb50d8e39284230b4a43b21b0c1e9198d0d4e39a8259123a0d8a199c3450e4e140a18fccb90c8632d217ac65719710b6e38c8c3305510ace31d91c308d108ce38c82b106d20aa2118c4c3121507a627485a52215074e2928643179906a632b852481db195c63a40a19322083a02ec05d0ec20d8202ec05d05b61d7407681e904664d1c09181330142014c08581d31a5a542c9f987190351074e19789d303a613cc0298e2704a2220c14a87090f0208c41c782b311fd0b6e99c8762849b41e46f08da4846704cc3ce89d310f107a617a80ec83a72c8401541a999da33c4349857c81db0174076963b0eba042c0c4c64719d903b602e80ed0ec6158428e8517162e103c1288cfd18dd03b602e80a10c0a136c0f4835303121b340768561259616f428e84190976017c020819f03460bb451b831e831318143b18561259622d4387851d1bfe106410b805f0345017602e80a100a6042c126934706c21d7439585bd03a6044c0d4823316061e74128835105b61c240c442db86a21e741288231053623dc15f80610bd508cea8583990e32181443f88810fd234b497b8bf106d60e2c37f8c932ad506a60e988fd03521e741a8838c8353074c39583610eba042c050805325ee048c099802b13a623f412682510eba4d1c0d441d382160d843ae80a1049a4d1c3958d2d2a16014c1cc87190c0a074c43f888b21061ec41cc87192a16181443f889310aa224442e8d2d19e24bdca88931a83a70d8402e823306a2074c16d870f071a26a216dc05d06c208cc0e982db109a18ba16dc351071a00ac46282db00c20ccc14f41d3881e074c385870f03c20b6c26b808d091d0b6e48781db05822bd434342338e560d843ae805d02160284029845725ee39b422b89d3049a4d1c73087090c1e274c3ae884d005606a6696950b0b7a014c1cc8f6904620a8411986a1035108ce38c8b8304660b6a22bc05f081e074c00e870f14be115c022808d10be422c34486ed053d217e95f85e1184a48b2395c05d049a4d1c42f813313a638ac395812302664d1c713825111061c245cf80cb1529220e1c891072845217e27983610eba017408580a1049a014c1cc87190c0a4b1c20092af10fe52e4448885d25ee26d2395d4990056094447b8b9e8c1f0944727451983220a6a1b0d33901da0936126860e83d32be43b140ed8c0a083a02ed3390142042c30281e900a603b417a934729460e6438c805c85eb048c099824d06c103b63b18605021607a4050805307320bd439580ed06a70d4c27885550a3230d468f40ed87321c6432380ed1b3d1caea518719133e0176449885500ba2752307c7390c0709641b1cac70536017c1b0ca052b7d0bd639c8259158e0a6c14b805f0dda3272126c5550499081e09782f4814302840978605040e0bd62b08a24840f02840978763065e2f54103829f135243d40cc81ca814304bc302810b014207a487b86990d420c9402987191caa180c7388b65176a10c45e18bad0be21cac211836106c63c6a0f4cb870eba220a076cd8b1a4a35d426182f48143028499c810b00a62e5c87b8e7501da16f469681e90c06275487b84310e32162c44d8bf1047a10ec7eb4603a1ee287a0f4d33921ee191c50f8d8a81db04bc68689d3267218142798e5d1cd636dc301820e81434ce40858b832672042c3078cdf01421c4c38784e7025e43dc0298719172e1cf469680ed035a0e344d4805f053e095418c86ed0d0e1a2422482a12126389460e40ed80a62e5c0508c6f1352017c14d82590e7a2e9c42890f700bb191c02e40a1825e43dc02990f50a36244c5cb873d1a5a217c38c936f03ea07a40e88b5f014203b414f460f8216183c09792cb0ac2217e3238e591b3d183e09792cb0ac243dc27980d3258e1004029810b195e2fc43818361068a183c6448c7f1a2a217a657c12f2596158487b84f300a62e5c5f88caf174e1c1c42885f11cb20176692805d05f139d60858e55170539c672a812f1a1a274c30284f31cba39ac3018db71792190c5e14e6d98de26a2686c12f00be103c6864c6f84a2))) (q (ReplayFast.packedGroup 6 0x339411dc64d19c1031639593ef0a6a0e6411d831f0f7a165c13b869d018a1ec41b39505079a07ec23b43678e36186c3e1427786ce2c42062c23b063e165c3de8399018a09dcae187c503f64c1c52b427784761ef4062833702860c7c2cb8399042a159c7888dc31f3e236418d8536818b1cd413b850309e6031461b8d9484ef0c7c1cc821504ee22a4329851a818b140c27980c484ef18142de85a31b8a561211dc72b04761cd41a886130e1e17e4419423b8e56264410a82770aa6050c11d880d0a6649b445986728a6749b43668bb11e2a1ac4a72423b8e56264413b855306620e6439a823b0f8a209c44e87010a664e7c2cf926d0ce6230456281fb14ad1c064c8855324da19cc301c893104e20d444e87011182168c53881fb157d08ee395899104ee154c1988399042a1cd411d8533273e167c2e98855112649b4301423b8e56264413b85530732085493686030476184a301c6cd0e360d346e3423b86624c549b781430fe2272411d42778e5626441cc82770c06159a406c8d90d3a06c2301c6110bf220345c58023881a008ca0242779322159c30885f9101a21bc2de86cd04ee19ccae286030e3a31e46eb4603ab861c9cae2956b0d52180c52d42778b7a085442b871d04ee371242bd36f2a0a2582406c70f0a0656ac48693408c23264436586108e570e6402e88bf19ae1cac02e90b119ae1e044c488570aa6203242bc05d0cde335c3c08989042a14ac2de8baf1b8a4dba395c05d117e26241cc872b0f620eec406c6c70fb7541467247b18aa634a23cfc6cd1e291cae45f805d13120e645f4871d0e561e062cb8ac28e574dbca8289108313382c0c4879f12c106260c489651bed1bb63898b8c8da310444e946cb8e6a104c2878aa48d8f1c6c38e8bfe899b276c245405d899a0174085865f167116b638c85ac8d8b22948c146878d3231c22b8cf650ae119ae8a694f908021124421461d8d524e621c4c3d50711186e5f083a71499182e5a18a911682124c5914605965a2f941d38a508bc30e9c525431f863e2a3a266c75d00ba197c2664537904e2274595957d166503165cf80cb11fe031228dca57074e2faa154c71905511416278863f103d13fe2b084f31cb64b2a266c657166d11de3318a5a879b22a45978b37151e165ca824367a8ee2d821aacb2f17ce0e9c529431f941a0e9c54f431d899a136a062c735018a0e3a0c4c9651c690176003805d0ec2042c029818900ba1d749f98b9701da31f418e8cf106a22f5466f836719da0c7c1aa436780a61d74b1d8b9686ab1ac4460889d10ce52b4335431f8b3e168c4978cd4863b0d44954405d821601744e740ed879a2fc202ec75f00a6195c5f780530312017432b8d5101da0d941b3864719d609648588f5f0a0a07bc18e855305f632e44e084091e310c764b9952281db014c076416f8e6a0964858838f28d2005c23486390a6e02dc0b742fb84b2014c1aa95cd05350ace09c90230a350a8e6d2858b1b21078e6d285951a5506260c482a303c60acc17d875d1af10bee3af875d2162154c32b8e510e32220442b8893106a014c65c8cdd063a2fba159c1890546078c159875f0eba0bec32b8d0a84a31fbc30789d304a24cf41c88395252e07bc0d691852322285a17dc75d0c0a154c05042b38ebe1d7430282592162154c17d847b09fe29d429b82b285f709642828f5f07ca14dc31d8a732bde5354922828f182d078e0c4875f0546062418f84770c361d7439a805d0e3209640f182fb0bc23944413888b1072182c6658cbf1a622b041f9460b8e3239443018cbd0992226a301c8271072331c4b08cd30e4e13b4a9a8c908bc31874301886e863f062418f84768a57096427f8a130e6a1c3c38986d088ef1d7402e8567216211da18fc1890a0613fc3ae82a3063e14ac29accdd0c9a3362295c6570e32331c67587270b4a394467786b12ad50c7e02e875d0e6a29943028657063d140e6878b9e863f13cc66e85950b2e32a4564860f123e0c7c153802b13a621b448281f1173d13fe12c84399ebe2ae41c785e1148a221a17dc75d0cae0bea18fd2c709e6247c55e42fb80ba296a151c1890eba35e421c81890eba0c7c3af873500ba014c12c90b10bfa154c1518639085614d429b852b13ea1b2c1a8838f238648cc281839704fa11ec0a1846d1382476c24782f50cae050c0d882fb1e32182c158443983121d7418f805d09fe10e230fc55309e230d43f7880c89ff1d7c39a875d00ba014c12c90b10bfa154c15186390a6a14dc29589f50d960d441c791c324660e5c13e814313820a6c8ed848f14c2345c7d48f211dca282c7e9431f83121d7c18f81890eba17ac27f847780ba18142b380a0863f06243af81890bd61d7418f84770c371d743238cd9199e1c646618ceb0d322a0223bc5eb1c56186c323871919b2329434f8891104e20a4428869f0986101c23b844919ee49e230dc64719b2165465245eb8bfa56fa281d185245a178447f418983121d842f540c9923e03220c4c10b0a060622252ccdf0b16129466a460f93ae103c09c851c8a07042c66f87190a060b6c2f5857d19e21a4c44088571062042c029857d19e21a4c5f8831d1975140e28182590ec631ec307850507ca0f9c481460f8a061d8c02e810b00a6337c307857d09e258ec6788bf10be631f46f98b828c1f096427880530b2a) (q (ReplayFast.packedGroup 6 0x1b346c08567065a495469393d91b062b6c25dc5bd09750eae28d85290ad621641d5856c8a531cd430c8745081a159a28dc05d19ae26243c0805d19821c9c66b85a519ca280c5dc85d307b2213c841957d19c2339c0b7c5eb02dd14165b88c3089df132c24b44d58abe2162062c10b0189132e097840d2c0d0e9e5958be3074e293a24ecb270bc22f7a21cc16307590ea628d8b32871f03cc45d4387813a006c4e4432596962d645ae906716990a8e2a880fe818b03143b082a327de03143af82f999da193467942a380ba031414ec75f19cd095638b8756818b042c062424796620ea45f440c5818a13520abc5f51df503160628bf104aa055c13580c50d76181401b857125462e0c56582470e7613dc0b184f919760a746b493ef186e0e1c3688616848f03140ab86bb0c0a00dca5c826b159615c41d3825506ea4e2c38e8b832ade091c6b487271336265c2118361054632ec7158b5a8547169441395852ad6458c41c81fd03ee0c0c35c910b09de14a212ac0c517e21aec0628605006e055c13582a304aa4a8c66a8acb2926237c65d84eb03c61e5424e93ef18fa11245ad8351129a475411395a684ab031469685bd0aca09545c142a382ae0314302826b05460be495142a38d76031430280370ae2055c38e805d09960a8c1358d2d0b7a0c945c1956f048e2fec6b443258a0a15ac12a41e382364d8a0abc15700ba031426582a30b26165c0f18325018a0174673803729d602a440f87be864b031430280372946184405441e39b6229240f18d5f1b76184451089d885470a8c848803715e1055e0628bf1018a055c59c429d8d461f22123c6a31331055e12380c50c0a0c940ab86bb006e15b414e926d29d60e3c1a88c18871f11dc1c784388adb15b42bb443989ee2c340b1805f2c422024adc438fa9d635fc71341578c0a055c39c82591851055e0628605099610e401b8b830aca15dc2b8871d02ae49b41a894eb1831055e21894eb006e49b41658cc9071e057466485650afa12f4868805f13b6055a1c7c5650b4a15f425e895f21a2441c8ae89e3071d15f62d2889719761a5c9f38db488731c745e48d7b0afa357c1e984a31146224c3cb8439230d0c96123860509e60c9469c95bb29d6274c015930f116205a43ef8c1911dd1aee26580c519e50c9606282470c0a184438e84cb0afa00dca7585711ab2100435d85a5064a341c6c28ae88d7749b4a798cab0c37130c44d457d8e3a2f246bd83d30af91846206929d1ab115f61268957112d091e062824717e115de10a87cd028605047884389880215da123c0c5048e2ce217cd3ef268d091e0628b97071218143b194eb05f21aec5d682470d2e35fc3088d8f005615f40ae89e51a5a186a35dc6bb0b461c04a758d7f13a600ac0ae8bbf0c3627945ad461ba7d2186c25e8eef07b256e2380d4eb0c221aee93694f285f3335438e8827113a2144a7580370b46226c17c84bd195635fc4e9802b02ba2efc308861b13ca236c1ec91630eb6212c37e893d093a2c2230dc5bd0aca10c44af46118f3a5012302c0c50a6f01746734389818a132c679805d018a339ca7580370f7e33542d18b8307121a8c34b88f919e214cc6bf857d0ada1f340a1802b186a16f479643898e3a0e2452e45338bf24ab2288c69d170514165b283a7146113e6282934689ab031466f44cb818a12fe36c876285ab0b5480544398d4a06962fc91a2818b0694ab881a509f21d7468480c5034a13e421c875d27de05dc39a8ceb19722fbc4c9898f06c22dfc663443980ba14421e6cbe912f625fc6708cb306c3169425181e927ce228c41c883b099612fc3cb9183105e214c35d94610ba6046c89e4255846a3f6a0d2c361034a4fbc12a43638b4a14621b0c05d034a198c59841a58eba0f349f78535018a0f3499c93ef0eba069468485930c9a32d20d2c0c5079a0ebc9f793390eba06941b08ceb087213542d283630946100445192250f2e2304a7244d597461a5c9368d76887349b45ca436199d610e423a836088731c6c38e8c0486c3224c41e8361197106961e680c526724fbc1d7875d034a1a4434e84c9087214cc39385a50a7e174428c83d910a62ec45c4883b09aa4aba299d26d174114662e892f529ed10e6348869d09922e6c2e88851109e20bc84194f717662ea45c995752449069606293390f8a03141e683af26724fbc0d285190992193421c451988e24ad406944399136169466141a5834a1c6c38e864d18010696264864d15c2069444d43cd818a0f342ad891d0eba02821e6c05d018a13e466b875d00ba0f3469e85931aa610e4281c64d1a9d0f363ae805d079a10e4672805d0a061a745c88bb7124a2e72281c05d08f2140a21cd0b104b2146421c45038d8e132444d85a519810f3602e875d19ca0174363875d099222fc1e644f9a67203121e6c47902d5031602e80c50cde4fbc1b3c75d063f1ef412ac6630c9a2cca0b2c16519e903163ae80c5063e4fbc1b383cd24da06b423b861313da18644e494e3007a095223bc01b02d213e446788da879b1d74062831f06ce1cd483143a5916635021b3c7350e8a184467a8413081a05141d28254863f1d74062805d08f222fc66b831f21620d9c2a986c715ba0bec3ed81f503a2476c12a436780ba1d742f5852b198205bc5d78c870e4e0f648b1871d17d10c7e02e875d04ef) (ReplayFast.packedGroup 6 0xb202dc0030042057c0b480fd0fc206c402d819b0f6a22ea02dc00302be06c4010816901fa436c0c8810b00b64954020800f16c60bc202dc16121b61cd406280210006200c01686ed177500b63f08177059e01741ba802d122e38346ef880f01b6087c12087b70f7245143b88245014e016a085c15f0322000c0d8844d0ff60314001802102be05a407e90db0fc210c4200944309b61cd408584fd0082200c0c487c3037e1b3419282af0c162a9c9a941bf82ee0dd42fc8dff0706033c05e833d122e377c3be8270836328dc0c7826306e103f60628003004203f40af414594f63414221896f05e623d44788dfa81fb1cd40b580fd01320514176848f061253c207ec9d301f905ae368841101f905a605087630f3a22d20afc15f27de00820afc003063d02a63e380a8828b4a7469d410b93a6105c94e80fd8056057456395a50725028638793ab13510086001805d0042091ca35402180060174010873b1556091c66b866f19ca339c0b1855b09f21b1c65984c907760284465859f0b7216ec44d919901fa116457640a180ba33341238ce70cde339466b84c901422bb42ad816309d64994076844902261e2c078881722e61222076c5a321f624a2050c4c929f6226a010c00300ba091c29b805d0006335c6728cc10e6a00843378aab014213fc1dd86c7196603b425188a30db61e5a050c05d19ae33942648cc115562a1c05086c7196605ac55487270a7e2d24251890b0d361a442e888a30806214442995c1105e210441d94610a4e4ee43c7881b089e534466640ed9966128c44940a180ba000c99c866e804319bc0bb8cc119ae1d142b083bb0799000e08580030eba008401b80a080430314001832f004202849f786130c320bb42fd8d8101321d04abf802b0de64a4c25c83f4814303b4001403382be4b32001c10b000600843af8033014215640b180d38fc6184a050c91500664fbc001875f0c9a09da019c29d0007300c0108003075e1d8a001c0c500420284019876327de1cec30c926d29d6184caac874508021c3c2f78553028a105c02082eb1a4e0a84a998535042a1b3426d816901a61f0440089331842046c00181b11e1e284479541b188e606ae2648ca882d335443268c5481a71f14a2180d3262a05a444d8673180e180a0b4d2b70b9a4c52069d443099206c41588cb880671d8c06280210142314c9f7861924da00cc4e48401082205a423b88db00ca0f9c56d8219275a2a640a1846d0a6a06fc52d81ab01a61a4452c41ab98aa06ac5388518835713246a840d3946a220441881ab1499028606985370042248c01084db00ba03146728ca314560784050823b1a420bec04a81ce8143154c85880a083c3017466b821513122aac6e0865481a71d8c06280210066248c39d805d01a6026c54c945b1e5e123c14892c482cb314c18e40d399ae2b743638143131228e455587db01a603f20afd0f9125103f63d78ce481a7262410a8cd719ca2aac3ed86e51e12034c535888d0dc63c3a069cce519c21aac3928f15049203f466640338e7613c42a98d9917ae42c461a87ef268e187c128813e8043042c0698761018a034c197875d02be358493682972906332401084a505b500860af80d3018a184c2fd8619065e0bb4020802b24da0a5c6b0948305fe56ac3ae83e7053e00cc01080371261008630c84010c261c3c19782ed27de10342428b8d0de61a94010415f81a603b63ae853681a7042c0af80d30ebe4fbc17c40dd81da4f0c5ee40218b7a4fa42b28d2d0042419444e92e3141d034e3b180c502be4fbc0b287350c3249b4a758613267255643a28c3b0d9a1c3c0698b0d09b6017c020829b1a4e0bac0f0877301ba12ea069c5ef0e1e10044e4841102ba56ac1ec8ac70486031406982331ad635cc6bb8c0f1a6e164c39286b10eae2274417850d0852044c9628ae684671c9c1a68233105a420c8c189090ead0d363938d4b069a355c50a91831042189a119c4e921ba14245718113138e0a22069c0d30c9a330a103c691104d034e1ec8207113a20bc11980d309d21424089884c81a719346a38adf179e034c1444233840e227441790dd0c9a08cc6a342078e4e460ca5992e91b35057e0af875f021614da0afc15f00ba081c1b4805d1982017466b820702be0d8410383ee86d3365c6b88d1d170a08c46a943618e4e017455d85a5145614fc2e883d910a611a441d841f1965081e02e820702be05942b0805d298a136c67285bd175e28ac838429d80ba0a720afc15f0ebe0174103c3ab19c9057e02e8ce5018a0d840af805d1982017466b80c506c20594103836907df01740b28177079a164c28143ab8cc214da1b0c76300ba05940bb83ab07760da41b0805d19820eec1e6864d1b250eae0b28af90ac202821b0cd971ae2354c4f989f118560d846d4416f8e3a2fc20b2c16502de1d7c9f782770c9a245213bc94919d905be0b2805d0ebe139202cc5a100b105963b180c502de0eac39a86190a52299430995590e8a226438781450ace548c0b284132b56532c67d83ee82df0174272805d04ee335c6728ca30b2a131c02e8cd7198233942d2853f0a320f640b78ce084ef03141d5809b0c5609dc02e8cc10e6a0964295852315b2333213bc05d04ed0eae1d5851b018a319c10a84db0ada15ac12681411f6115b626d93ef0e6a18649368a650e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc4e294f11c9644420d4cd6f188102a664d8e4d1941008605480210a4905961ee88c2815302a4198402186620084054c09b015206a41cb916f02ca11fc2c241a981f202be8a69023083502a6198803514ea4eb451e92dc804300843268bcc80434fbc39880af00060cc401080a9290606a438785ff07ee02ec067832703a6032c2e2891d04322a64176809513c1074e2c0828903d106a631c863d096e51c2054c331035224bc2c1827d0e2602a20d4c2a10662167c0d48a6d1576149435e8a9283532a640f68354804300d439880af00060cc40109459078e074c1e580b303e654ec51e918b270a322a010c0af0006014c198802110da06a4389835b0b0208a494b81e88353533c1988003015e008401a93ef0e62014c3a58747252e29b455d852515262b542f9872906861aa40d48715128a139c04a887d10b60b9443b889d10d20c6437487550cea172c2358ca0835321b46ed8a0480430084a6780350e6206a40e9c70f1eea2a642c3938503da115451e41a9928a0254811915b04fa0b946f481ed076d008601a873100a61c44010835b28ca4b149c840218e221cc400e82290c72008405b918f147a171414c891d00c902be001833124da00d40e987310bfa29ac1b082b7015e06a455d42b780a60adc15e82bb06d20d9c4a2436986b64f74a3289df19290d9e04a82ed138607321b0c1d300a60cc443683670b063f942738713157614945498ad5265e4aa42c286330ed6025481182eb05421a0c1b086090c0e3f5436e8fd286c31d3c19f87f92c02230a0e9c36103a50d9e17682e7012a2ad20e9cfe503a50d8619881d3013611649c994f909563cbc72541d383a62aea1aad2dd18a6271422a906d29f10d36394874f07ba1d5c44e87f71172580219ec73527f617dc20886d129d625120b5c16b14b50cce326842681f32a6493692c501f20ccc9be811f13910cce07c820b067a0ccc4e4433d81021bc448d433381f2026c08f81ce81f3057c07c805312e903e607c875f02b903e60af945b067a53e407c8332867b057c48d89c928b6119443681ed076e4b72199c4e329f10c961e28e5313950c7e31a9458810f0ae4161808685ff000c1e542fd856a0ba217dc72907ba053a170c71905c10be62d194d11bb255aa178c003126d0b2639386a91789029623f9097014a136cb0684152bb24edc96f400d8d9a0c5483f800c855f014c0d7429d80064e5a13bc5a513cd09c60018e051991098e2558ae482231c3c388811084b708a41e442518e321b1a02cc4ed00b109260fd85970bad091e00e95e6848b15bc2de4239abea0914af9823916c909165ab95f31779090e2b88f65155909060f989bc846b04d4ad788b48467156c68842238bf23d2415e9225044602bc640423189e2154c39985171c260ec210fc53d160107a622f84b312f107863ae81b0837f000c60d41b180063d9a0d7c00316090626001817703ea01a48bd856880d72bfc3368be9046a2dea034c06b00d202e400d816c82d72b240fd8cdc82d301046b14163835a0b220b0d0831095057e3ae803682bb000c51340db81b610dc2228e2082a3268c22c92af1fca2df438785df1c91051638e83d51121042e2c78acc81fb08f411b8bd300a62c7a07bc0cb01720cf2078c43d1cc6110472f40db9f4e10fc70f40c5819e469202ec3b701960172054d3a10789017607b833c808b516c797402d963a0544595402189724712001c007245e000a00bc8d30a15000e00180170ebe00b402e93ef004100b60168761002d00b600180170ebe0114326802c80b753ac6094021848e339a00bc021002e35f401093ef0006016c39d87450ab60d9a053c4b10b85016e01093ef0042005c30c8d7d00b60084001875d256a005c05380a9018a0c2419e8209230a2d7c6f58d94818b0314010805b0e6a1d142b08ab3002d02a605380210e6a55641c840a7818a000c3ae825a80b7008400192a30e6a016c2fb93fb0e8a1b2c2b3405b80060d54951875d0f7a1cd41d3802107521d142d2957d11462154a26849d1356159a010c021000601741238ce7124619ba010c0170006031402e824719ae19bc6608ce70eba4ce4659802119461014118402189d2335c2c98ce5099219bc04d85a5121617442008851229a20bc18e85070412044c480401780424fbc0018021002e1d74951805b02c61cec61b86170006008400b875d00b64a8c27c80c529d6058c39d95a702d60d4405387e1036223348b9838f05d9016e0018021002e1d74078927501b602a402d80fd0e724fec2fb84010b4a1c9c1998ce921d903f600b80030eba03c406d804500b613a4054927503d220e4417865111be141a06dc02127de036a078d5731991036e0108003002e1d7495183ad02ba0bf200bc01729d60082053c7e101e1016eaa48cba802f00849f78016808b359c676401782be00840018439002e1d8a016cd4519e5005e39a87450e6a000c00b8351014e0e5400b873500060d4406280a7288e0f94010843102be016c01680fd09b60b3c0ae819103162604022808b15b60cf42488e37122e051459740a7a69a56941e1401780061cd40168021002e30dc30b4017818a000c010815f005a2f040b087350c2e489438880171a2606ba02dca37031e06c41319462805b1cd43a280c5000600840af816901fa1cd402d8351082e096c020803d164a) (ReplayFast.packedGroup 6 0x20cc39d92e4838f02cc4e883c4836f1d8401a8459061a23745be82c30dd61c840ed41afa18607820ced2a12c4906065f88647291503f607e8c6282fb0084445908319da2304678404fa186013c19781e0809f0b9c0ce8761006a06040be8b7d01260ad4171804f099e1bca0cec45502fa01ec3ae819d065e26e40f9943b036106760ce807b05da0b9c04c82b9005506760be845500f6006c1ac89cb1f8e0f244de89b92c5105f69bb80b10b0a2c0c318817c83032df4245952905fa133a0bec0b116060d2c43683c90b06508c15c870b0e1e00ac585809906e60bb440394be82f34fbc001880a825b000c628411982ee0172035c09d0006311c035819c81bf04b4626406b836e037c04e8003038e01ac07c81af059a350c4a08c4117962d9c08c89c902f2310c2d28727288a074c417817d266d05e60018c4100ba06dc04e84a11c32313c264869d01da50846058c4480d701ac0018c3e80d7071c02e81b701be0274001817903ea06140c09365179601ac62184a10202386462084db189e130c202869b0562012c1b28e3080d7000c02e84c300d609da0e9d37f288905e60e381d300ba06dc06f809d0006310c0808c410eba10149da84c309b6214441788c90a1a2f2c089818302f2379ca918e0283a706dc2d285d3109e420c3cb805d000601ae3ae93ef00d5071e0e380df000630fc0e98003155e07ec02e871d07aa19540d041c78006071c0e9d3651795071e02e800301be2abc0fd89bf1882045c04e821506ba050c30980030bee17e43ae8c970f3d06de04e80030b2a165c010819d155e000c61f81afa55a10343dd8cf4833b01740ce80030eba195c62741a18eba313a0cec003189104b635285fd29d242ec92641018aa61282072c7270b4a13a438d8c9112d6225c449956b22c60764072883d09320c0c080852681bf000c52040d7854a074c70b409d8ebe0176157815c8097476c0e640398e7e00c60018426805f1c6435090928027430c01c8049013a50c47f6802f1cca00c489c81af02fe409c02e80128063430c04e9431007200bc7328fa3030a004c0968a1a805f430c04e943100720124893877b1f462a240c48a19025a004e01c90c3013a50c400981a11cc9004e01c804921860274a188fed0096004c81382f301be06bc7d18b1d11ea2a3c50d837d026a2ca47c0859b03aa00bc3b787750eee1dfc3d9876d04060c8c2d384c11ddd00be0188fd08027027401c8049002644e40ce401380720124861809d28623fb41ae8fa3002600bc06b873f26c224d2017cee3066e0b3c9b0802e81af0274861943100720d740248fed1f46004c3ae80d6802734d47e882cf002600c20d7c0df05e644e47a2902f1f01068601c80490ef606765448b1c80bb04b40d7875d0ebe017204ec049013a067472082851f7d067613782791c65027601d91cd0092027206bc039126a554c9b0403987d6430c01c409d851a09ec7f3406b989e1aac625403980725484a3a8799179500e69ab809d00724d5c0d882210eba2da4110809d03624d5c1e5806b216247bc06b947511a2018c3678289061e53f206bc3cb036201ac85891ef044202741f5935700920c6416d86ab0d5a1abc35483a905ca05dc44494fd246e06848ae82c1137a0c6c76f86cf03e63dec8198f9f1e86035c0db876880d702749ab9305044202749ab828905020274110819d009201ac16d419da6ae0c5c36789fe80d70c64110809d07d61a94355806b2a420e6c0ce8c4b0d9e530c187830922e6071a035c3190d561a941f5935717d6530c91b81a100d62db2144c3cb009257bc14482db05ca1aa418cd4db17dd0b965f6839b18990b6e802826f1fb90a26110809d26ae0a06a3a819d00731b3c1878038844302749ab83cb050207ac1f880398612019c01c82e5038f3b340d0cb1116c20e6c5b3409d83620fac0d0830f062e0c24144809d0ebe28dc0e381ad0d121c441e441c7812a0ba204ec1a106120c3c17383eb03420c3c184804904420a240e380c126ae2c447668cff0139071e0d881c71bde2c420e3c2e9038e1d7c51b428983420c2418782e7036206840248309044251d4187831717fa068c1448df50ebe0fac9ab81ad16224b9c7664289807e0d520d0c3f10d9e07ac0d0828880930c9c02490b10bb10126193804905b6573c18c82db28620d34198435585ce3b34588434dab9e5572198c32721620992193cf6705b6573c15b926728620c7c18cd01105ce2c4216dc2db1ece0c6418fd19d23110c66ae782db1ece0adc933831f04fe3d9c18c8fd0863f573c7b382b724ce409c18ccc6d2aa50b6e16d8049860e1d745048049066d0b6e143828d1f990ade86183ea85130414a908a3284eb02ec185962a84531a0c84641e98ade11920d4c01b06b24aa404e41658ade425a054c6790bd9008601080a901aa1d7416d40218662008416780a9035a230c68581a9068e0cc401082cf015206b466d816503d102a60548021059e0cc411480c508f508a623d81a90152230c10cc4590e9e0f741a686a511ba1a2c2cf82a122064634b0041a9800606a20f4c2a503a71aa43a5874f077209d43ff86fb114a4ba207bc2bd063d008607b802105b503de07b85930042000c9cb805318bd03de010833100060b345e8402180422dca062c9a3035900863ae847b066202a401080f912ea4a5c96e80c5060a)) (q (ReplayFast.packedGroup 6 0x155427893b10a290b961e5935713ba26f466282e885b71534865854881cf039c02e428f8c820b6c616425fa1ee04f402e424d800613c439b864b0b120d6a118c09b063a453209ecd9921ee2f5c27887330aa6049c87f82b30ebe54ac09e933d252e4ec49f7823080cb477403280e903a109263008c64840743dc02e41fd8d52326402a8c6a83f70cbc0d841dd8c0207720fbc0791905077615d8c82838300ac4e8960e827b00aca95813e825304a409e81c1115e430405f87610b850766533818701f2461a0d2c0bb233505ee2648248809b05ec026404188360104176417b828617049a184f11bd9013602681428167014c172407f94b60e846274061879e080a026c4f1076100d61e885a5006a37c41e8803508ce1a6c26381a50d5e1ab42e4851f0e4e16942cb80610db207642de93330ade01fc0fd81fd03ee013405985c51b9207c41ee8dbf03ba36f2026c4b1096a373c6e68075009a0fe44c3407f8a3e17240ec85bd0ade00d423386d926661bdc1e8869b098e069435786ad0e4e16942cb8061036617546e0885110a6213ca15817b0f4a206441d9083096212d40bb925f0eb201546e78dcd07be01341fc8453103a208c8a7878900fe451c29341d9806a119c26385c90b4a1b642a541a58b2e09da030c6d90cd21aa4ab580612666378c6ea40619bae13846e9403587a2165c2d2872700c200d4147825f0d221aa418187192ad500d601a824d00c20f443e986d914ce069444e8afb1b5e07646c7428f806a01841e885970b4a1c9c12f86910d522becab5889d11461c6438e884110aa50e46ce8a77046a305212fc035049a01848778ce319a2076638c8492806b0a3c12681d907a21f4c36c85970b4a1c9c2e4803506021c6434c868722c655ac26c885107b21aa46ce830904be29641798c4c84bf18846348a3f0036097a184c59707a2093418086990e3213642d287272ad61aa434388511b3a262c0728cb68607165c2d287270d221aa4517956a8603093403085970992075429f83dd00063182147c64d07a2093403086d90b2e1694393828f0e321a64ab586a929c90a3e6d384c903a90936126828f0602076400585fd0a3e165c26482770d4a10b4a7443018c9a018467087190d32124c667428f83b2018436c851f0b920a3c18083e2851f116400592af09e60a3c2a784e2849b0764326806107a21f4c2cb8ced049a116443992af0d4a13cc14784bd04ed09362cb85a5034a2144a8641a587a21f4c2cb88410d0e50e46c4406183b20f443e986d90b2e169428f806107ba132432681d504ee1744428884128721a941268cd5034a33c2126c6a5049a2634a728cd1067a3132126c1a5043e333a030c59700c107660ec83d10b2e1694264853f0ba20f7442886870006315a0ecc24d0b2e06cc28f83030992075413b81d9194d09361e887d30b2e1b642e4824d0a7e0f740018c5a86070c0c2cb84c90c9a14fc1ee800318b10c0e3268ad0809f0f4c027407f80fe07f40e14023808e008a118cd9912aa08c20c0c18111ad0bf6001947480d3064403442f3917a13fa100c59d04010b96001894685c7000ca8d42db8006522a166c58d11550b1e0019554858300e461c400b8d92002a157c81300410a36001862884031a8c23e41c18bfa080208ac11507aa165c0e042898c5a0212142c5f512cd0a0697f878c84f320bc6d5426f8d2a252a131c00317a1092e59780032ba2311a110c71d07a6080e34e889283b74cf417541d98d4a087a0eac6a904ed03f607e8b6a838f36b487141b78be627ea0c0c0471ab505f684c86188217035457940c580061c8a046c71d0215013e3518880808f011c0278761018a11640db92af16fa13dc2804047838e1d7486194b5009e1d840628399030200d406a8047011a07544428b7d091a1bc4267915d070e21fc0ed90df062607640be83c283b70a640d841d984ae06c20eac761006a0604023808d0eba013c0ec81c72186031422a89c903621d8458181db0eba52d4010839901aa21fc413889d003a3064388859f03aa33b4392832b0eb20f641e390df04960172046c0bb0172023460441d58ec2075464781db8e3e07cc3cd41d58dd6563412b82630f35011e8618181009e1d8402341c783021d7496381af03024b1c3ae81c7007e00ec24786f1053e06c20e3c761030213cc957804f008f03140e38046835f04d402e4181a18606020cec5bf00b906060f0804f0ec200d40ce84f3255e076420789d1018a014c47d81c71f8e06045008500830306742798761006a1034957840f00a6071c4e888fb1f8e013c0ec802b0eba075426782bf296e035467680d5030106763b08035033a0c3416181db008224e4957419d8eba06bc02994b5009e1d840628399006a07644e4820316fa0884137801d0082122ca9484cf19f252dc12b80d508a221fc0bec71302fa167c0ce426f8ec200d402781d91392106a110c761006a06bc02781d91392106c86f801d007a547414c4203835e014c0278761018a076401a89c90eba52d41cc802112a6071c581801d18320d4406a887f04060b1c1e342039116420c2cf83d903e60fc464786d683b71d8401a8459061a2df424582c1099d07560278761018a22149e581d483b300a45bb41c78ec2013c0e38b0283a7430c0d841c7806a11540e981c683ab135ca42848a83a713dc2dd845913a2) (q (ReplayFast.packedGroup 6 0x440c4b6859f0b9e1ccc27b855b0a8a412c3ae909f0345000607f80a7120e0f5c4cd807100de1d7c4bb859700c2070c0e281f5022608cc4b68001022a43f44a88035024500064cd80ff014e241c1eb807100de1d7c4bb859700c2071408981c303ea08cc00085612596068c2de8cbd22ba3ae2030c7a3107e1ea443587a710621eb407f899b0ebe25dc2cb80a7120e0f5c03880750af6007c4b8898b01de2484036899b14d225a438d87ab01fe1d7c4bb8597014e241c87e895100c2048a077c7ab014e241c077899a80db044c4cd875f12ee01b45348349026204844b4862f28c24dcc4b6412980a601aa08ac00100e201bc46a89210cfe25a2053c0a7015502c63a48920814f000446a80a700e201d405883d107aa25444b88921069615ec422886b022a4aa44c5411580ea01cc931867d12fe4fbc4c240b18162165c053899b00da01c403a806f124225c438e857b108a212442388290f5a1ffc449867f022a0714a2a8969116e044c4a885610252262c15e812b12c6497c34f89930d8225fa095cb1704921472094c99b00ea4e6c09140b18b2e029c038807500de25c42bd88490f5a0714089910921fa24fc0638950814f000405380ab11aa04644c98129016211644a88035231625b2094c119132602ac00088d50b2e029c4b1925f0d36209441487f5028a24840948b4512a104a62cb807100e60f441de86f9112104663ae899a81ff000446a40ab8156266a07bc07500de16747db40ab8ebe25da053c99b000201d4039875d0ebe25dc46a898b1326165c34892a710d6051449080530cc623d2000c99b0ebe029c00081ad120e25dc00180ab12e205444b186a30b2a03dc490871d28961d744c9889524bd03de1a587868157000c49f8977014e241c00080750156440445b85a3038e25b487f896913421e52055c0ab124103be3ae8221132502ae2c5807100ea1d744c98221108e15ea000c0030002029c0388075120e25444bb893f079e0f748c087fd0ffe211c452857b2206077c4b8859f248625b2000c0a700e200042cf8003120e254449f83cf2302463402a401f80ea01cc34b867b0dea1d42008c3dd12a1000605380110452029c008908b00e200040b182cb019e08bc99586b7130a572400f89770b4a25b200fcf9b1ede18947c640018022029c038806f0d0a000475c8f9b01de3e543ae89a51efa1b844c940018022029c84580f700020c1407d801e800306cc038806f01fe03bc7568eb11d52072475b8001015601c403781ff1bba09cc86440ef894e03ba07fc75d1c8503de07b807100060fac49f895107ba3dfa07bc0110d0a1d744bb8993098e258c2d191a312e1004603880730eca03dc7bc801101fe1204253845d1bfa1a22008c07300e23de403880730eca004407fcf730eba1b744c940f780e201cc3b280a709660b643ae92d71ee603fc369830b01ed03fe3ae876500e201cc4d280f79ee21b9c4c940ef890203bc26e40a781fe257407f8765014e046407b8bdb01fe01c403794c70f21048e3ae8992814f03fc9d380f701fe029c4ae411981ee03fc4ae8123014e0462091c95d00e201bc03980cd1d5e0af4232411981fe1d744ae807100de01cc7578eb9056a1de475d800307e21d4c759410b8006331207bc0ff00da01c403780730232073c07b895d039a3abc15c82b502164e44094945b00da2574038807300de3abc15a810b17560734091942a8253277c09590c0824755940a4410b839a073c07c84550216048c0f689af0e3e0a448884123839a160c38982ed13760f12085c13d021504663ae811901fe01c4037807312ba3abc22c87791d76262c354899282331d744c9811912ed042e0e6942303da2e7a07fc75d0136042c4bb8993013603fc08cc07100e6258c4a8859524be1a6c697882512421fd491783bf127d03fe07b80ff12c5042e03a806f12ee042c41289930cee258a085c971107e01c403a857a82131ffc36240ff931601d403780730cee4a6c95340d589ea13cc0ee8815005501ae08c875d00d60e745f7865717d21934583406b82ee01aa05fd2af2761024e03c807b0182030c20e404d84be154455190b70e9a013407f8761012617e4054810902464a445678804815358e44ad802a81271d842a890b704be000c27880d5012602fc2f680a92272152416d8b3d0e6e28a41e584b71b1a075a05fc0930006154402680ff159e118c06a87610e9a42dc12f84f104da02fc64282e50d9a0ff44e595530216412205fd3ef2141024e02680030aa203fc56787610e9a097c2cf85b70bbe024c9f793428127035456b818701260b944e58a852aa6372c4139163113a1ca43ad81fd18d1024e06a8077248e223c4e59553047d01363b080e7159e42dc551855109e2024c2f3847f009a2d4c86b80a8809b024c03d80e7159e1d3485b8aa30006013439b85fd1bf20924a3289eb0dbe0d6a026caa301ce024c23f807b0aa2097c567874d216e000c27890bd0152013402e8c65103d013638887090c0223f4094804c8127000c07380bf03b616dc2a8874d00ee223c19285b501260344107824d15de0172126c7370e9a42dc278946513f209d412641db81ce2a8c2428551216e13c42f692210a921cdc10740bf81ce122c2ef80e709162a8c2a880030fa251040ed8079017e030490a83da83b713c45aa820f0e6e076a073c0e700ba) (ReplayFast.packedGroup 6 0xe0c24384bd1136098a1c1c7410cbe0e0c197823e870717cc34986f324d20b9a0aac1551cae01720e3c57f02c5055612f80e503ba0ba417981c705b2101c0aa81219b06058a038c55f162a01c43f7812086ff4fbc1b841e18cb607820e1c65b0385071632d81c48293196c0a440bf8cb602fa1bec65b184501d632d807486eb196c52e41d98cb6076207ec65b01f9050632d8140825b196c09643718cb633b20b7c65b02dd037632d80dc86d3196c9e143678cb6115a1b2c65b1975090e32d824286c3196c54241538cb6054a156c65b05590d6e32d8d2c86ab196ca5c434d8cb621fa1a4c65b07d90cf632d8ffa836b196c0da43378cb60ff2198c65b2aa50cae32d88de864f196c29d43258cb62e5a191c65b29e50c8632d9514863f196ca84431d8cb61cf218dc65b2a150c6632d94a2862f196c9f9430d8cb6299a185c65b13590c2632d893a860b196c47543038cb62672180c65b1af50bf632d8d6c85eb196c63e42f38cb6337a178c65b19e50bbe32d8b8e85db196c5fc42e98cb632aa172c65b1a550b7e32d8d1885bb196c58742db8cb62fc216cc65b19e10b5e32d8c508597196c5a742b98cb62e62147c65b17690a3632d8b828517196c48c42878cb62dba13fc65b187909ee32d8b6a84eb196c63542738cb62b2a136c65b167d09ae32d8ba484bb196c5b2424f8cb62c4a126c65b1559092632d8b1a847f196c59c42398cb62c7a119c65b0a2200c2117c86d02c507de279816283b70dfc0b140d589e61c3c0fb80d481f74b7494b82b90c1e076c8a685e501f61bc411842298916327c243421f8b02058a10cd42302c5083e0f589bb136d07f62c6859902c6086406241ed8ec200c20f0c35d0ec200c432b8ce683bf424c8d3956a83bb0bc4029828e83b7103c67d414d829a127a088c11113d9075e70785751cd107260e38cc70392330c32b93ef198107260e3864d198d071e3ae80b3816609c20dec063165d03de1f580f7037a238463b85a11285071607e823d0c121ad45d241c397ce2ab45ee9439182106fe31584a92a3d06ce26a805c8343207c02e418780c650c20b1c1630eba334c0c3864d199d061e9f794d319a61d740b141518696054205fc6a50d5602fa0bdc55f00e1008e063802282c70a34029806316590546975805c8293014c59c413d8c9a1984676403980722ac2098c3792b2104ae0df82388023168c008412990d213ac19f412389d6168c1c4941082430ae404f4119a6ca039208bc3570ecd04561278294821312b489240ff80c60bf207bc521198603c6190828a81df07ac66240e582f206c2063c00303c24fbc40540bb8d9e0142050c0631652014c0358a4d053a028465c80bb19660ebc3af8cad004232c432684c9196a09dc0ea86a5043e32da05dc2f5014302840298063165102863ae829c80ff11c407c87fa80030004072407588da066c52e407390b21d845fd856a80e30284575406380e60e8c05d807f00ea018c18a800300e22a7413595cf056e499c063961905ce03ba05dc07100c609ac001961480ff000c0318071153a09ac03a80730742030405d807f06da150c17793fb0cb2295205dc07106da01d4001806300e22a743af80cf0176138c12e80c104d60adc99288e301ee150c17780f081ef01d4001806300e209acae782b724ce01cc331894e81df33ccaa98c7d1706404c67840c780e2018c1358003063d02feb0c8cec814f13245fb407180ea01c405340b1a64a2bda055d04b06ee4002031c27b115a01d403880a7050e01cc135800321863ee41f580f311da018c1b940a78cc62fba03ac07500e60e8c3ae865f19cd01d603983a300e24d94967407380e609ac0d88c6d025901c603a807080e7000c039407580060e6c039c663034101c613582c680df04248fb406d86861faa030c52d2b1100d616982d71f89007e38d9204802309e4335885124fd00060008003002224fc49083a300a623d2008c00100060e7c49f4001800204644c9400180c2044c00f8969000222dc07f899b006a1f644158855002225fc0bd80f712ee258c2ae92b08023004432c88f480c3007c4b480ff014e241c1eb899b00e201d4037807300c225dc2ae8119132600d43ea87d910ca1eac0e285910b3a25c44b192e109e64b2c9538ffd017e262a030c01111ea03fc053890707ae01c403780730b2e07143d487d700c201b413f82de80db007c4b480a7120e1a5c35086a3131625fc299896280c303fc053890707ae01bc03982dd0d2e1a844c5926d12fd00d600888f501fe029c48383d700de01cc34e831b05b9007e07f80a7120e0f5c038806f000222dc08b859b038a1e8c3fa80730f4e20c42838705077a2544861806a8023000409488b680030004008811501fe029c48383d7133601c4037875d15f2264c4c286ab003e25c42c885ab038a25b40898bd6803f0004008811513361d744c9856112421c7407f80a7120e01d4970840101c6258c58a865712fd004600089210e3a03fc053890707ae266c038806f00e61ea43d187ad0f561f5c435883f0fea1acc058897f075e1d7c4b689772326165c4b88893003e1a8c4c589a712c50006000893f014e241c03880110f461fd48ac90c312a10046055899b000224fc07f80a7120e0f5c038806f00e617242cb81c3038a07d408990fd07d625440089601018e1ffc4b888a52306)))) (q (q (ReplayFast.packedGroup 6 0xb5c09480a0811f12fc17840858b16004203dc25b014a058a02cc0850ec501367a490c3041e0b6403d805927de01ec10790c305b63d2416c80f9013a0dc419b82e90bea1c74569828503920134050407b841e102c03d876305fe0c642f1827d039a023c06882b529760f24389835713b60cca052c2e505ce1c7a02cc0f904c600c406293ef06e217d4353866700b20a7412f81c880f70d54117816300f61c3c0e090230c2d02760ec820f144502163ae804728761d740238e07010a060404d80f915360a440e740858eba011c70395390281016e20481dc80870a8405f961a803b010c255801d0ebe1d741cb80a52331010e00e804302024252021c01d0ebe010c3ae84de80870214021801d15f20392021c01d0ebe010c02d4085803a0394398809d04320594042409da5024262042c085013a10fc7d585751ec1027670485751c450216714843f1f5d016e4c4865702d5010e3ae801d81ca049c09c805b003a103c01e80430e9a425404e800714c6157c577870b0346042431b405b8272001c042805b02dd02160ee8657024e0214029803082df027409cc139024e223427180f51bca0a7c0424139824e379407284a9095a18ec09c8259010904e602e80e5095212b431d81271bca06840cf816f032204e20d0c0e5095212b431d81271bca144c0b7419f81ca12a4255835b095a18ec25380cd019e049c6f281dd0e32067c0a581750052086413080530cae0cf413a8301058249341a1872f0b4213b416c83810a4d067e09c819e82df001c04284db04a62c5a09cc0e5095212b4327863b024e3794003850f010a136c1298a46824f049c00181390036103c01e804302de068406684d102ea199403a41a18ec206a409c803d081e06820b7c1a9027200f4207801b000603943a68d6502de0686545829e82df1cdc27884ab09520d6c9094139827210649f780e48273000c093810b0352014c0728401081a11fc26981dd06be57e416c86930be604e484a8bf52a9e087c18b89fb1102224c445884702de05040e484ed038a0b6a0b7c8e70386052443884ed02cf0df417e413981ca06a4003813904a6068209cc0e50e6e06a400381390dd6327209cc0070052207c4e041278352049c207813917aa55ea093c0e5035205bc129825904ae001c0af821d04be43dc8a5837521321064015847f09a6133c0b381272bf206b46ae833107fd087607281a902de094c12b800702be106401589d709a61214267953d0ad505be072816f0e161c3c2788d5482df001c0af81a901ca05bc25490952196106487b84d321320a6410e8a072006221c64e85ff0bba059c523416f81ca1bac31d40e584760e6416583a7081a379407282cb080205bc17483a9051905be1d3816e875300dc25e938f04e50e9e02983710ca608fa11dc75d0732379411d83a399d6191c67243a1a6ae0f2c271423b8db20e6426d840d0cae08ea1ccc75f07310e7e3268653166d0e66165809d0826001c02d42cb85960dc216fc58b0b1e0b7a1cac0630eba08fa1c9c4492bf20dc21c8c1f7043d0e3e18e8354871315bc2e343878ade13f21c1c56f08c5058e2c1816286ab16140b143338b0e058a18ec45902c50c6e22d8162863316c40b142ff8b66058a173c5b902c50b962dd816285bb16bc0b142d589f6058a12dc4f702c505a600e8168809f1c74027401380a6004a113c22704b504663ae811880e71d74039404980060122000c59300010b4e001833281db163407642d180d6296a06cc0d91c5d0a0622585a905010a162fa8725050a112c27588692a02500213fc49500b909be0af81dc82ab1d840aa41fb892e01720f3c35d0539074e3c9930125d1042e08582730b3a031408582730b3a0b4a085c05d04de0b640f3810b03a60d543a5855f162a07742f981fb02c622f42798a9707d207ac31f844911ce508c2cf87610c3a00c2137c1e71c5609ba0f5c55f162d042e13f8354806b042c01a8ed305a23b7201ac03505a9074e0e983550ec204f40f542d380a6085a136c05304d9074e1b881d30597191c0ee41d383a6079a13fcacf04df058c0fdc59104e507ce11182d883d70b742ce82e483cf02842cd827283a706cc1aa41a980c608fa0a4c345068609fa085cfc51d960b4c7e54095822e01ec04c81a9005502063f281d2808f011c03ec0630291011e0238d610361011e86181fb057a0b641508761008e07ac06381dd00fa058c0408319062e079ca4786a508921bcc5be906c810301f40b18047010202540e6407d8ec20a8415e82d9008e07ac06381dd0216020403e410b8ade0c740628317118d01f62b7831d018e077416c81cd00fa042c06241eb808e1d8415e830f00a6000c1f883cb03e635945d5816303d60b642b785a308c2540c10bc06304d9011e3b082bd01022a640238053047e046432f81dc83d7018c1654047808e058c18d82d9018e050418b81dd06be1a4c440883103ba566414e4095857a01e49c880950381042e2f98693089609bc20392d8810307ac0858080841f15cc06340818ec202041738a37042e083a173c2ff061e0b9a17fc05d01020bfc4ef435b89e21554642414181ca055416c81dd0d260d7c023831706362244449886b10aa0d6c0a0818128d905060238163070636840a092cd04c50d6e072835f05b207743498155062e011c18d889110d60d6c2de8b0328da) (q (ReplayFast.packedGroup 6 0x42c413888b113a2194981837e813f096c0b1408d8d221082036c8a7021a05b2027c00500da1d8402740598e0627ea027c00305ae009c1ae80070656009c1a1800306ba090c085800700ba06c41468059018a013c3f4836b047a07747e193ef0c32056402f841680b3009c1ae872904c60a34003829d0686090c38e810b011a13ac2d1809f05b20164350926d03b901662758059211d027e34b81de811b009c036835d04b6020c0c0833281070c74199406d85e2000c146802705ae00fe34e871d06ba090c08588810fd2001c1a1832b06d608f40ee93ef027900e638183410dfe074a013c07d05b5001e0808027000d008e0db82d8800f13c494a81010072000c01181dd0cae09d401f827b0d4201b402980fd0252001c16c85f3020a27ea003c4f10fde00fc01181010596001c6fc89d1148500e60368053007e008c08082cb0e6e077432b8007000613c404182d91bf24acc3f7811313a21f7452186a5007206d439487e707ba4db2041c083020200fc14640838202080c080810b004607742f98693007e01b4029812913f608f416d406d8202000c011828905b2077432f8239007e093c27892b30a2a044c200806d033a092201fc101000e00fc02e80b1036100fe011810105961cdc00384f100a6057404192b30a2a2c5c57782531eae00fc691889f052e10ac19786d28107040401180e6807f4e0415d88fd05d6120c34640238202008c013c55500b9008e9598023027215540694023820204ac002926d02020b64001812b007e368409981350aaa042c011810709e2027c01383572a2607041e085410486028c191837104320e0c09180eb0106023412640eb85da1c7407540838896020c77341238202097404682ee813f368408084f1103e276c03c830b060a0ccc2258123013e0a2a091c1230e3a36ca01fc10723ce4794a1d80cb048e04fc209922525a20ce2011c12b020e000c3dd8bd9081a2fec15192ad1a9248948f289ed004600fc1cb94868273040402e412b8256104c00183db020e27b4309412b8202368402e40398252077401c82c121e209d2094c3670012090a082c10b21ee0572072ce7d0aea3a0a018c35d0061032606e80470649027634d80c4810f018c043808f84da0312043c0630d3e1a8c0ee808700a615cc12740878d3e077434d86a3036200c40bc828c806f168c44d40058192002404e85f9006e000c002808f06ca163438d840b010e0bc416b869d0e52222c440883f10620be417980e5047e014c16d839d06ea082c72289c905d2101426282cd178e4e32072c00305ae0e6c06cd0c305b502760048005011e0d942c6800305b20274064871b1116420c275886505ae0dfc981834126f102ce17882c9016503260238151064900de01b8008811f0024023815f0ec607ec004815f0ec6132c02e4009810e011c0ee808f00120394064800502a20c9413186a10e32168c449885504fa07d42e940599126211c02c40c98816274404381dd0d42011c0a883250e32023c00480e5000a224c42381ad081603241658e0106421d8cafc844920f60722064c029020900260948009011e0014095832101920d9427580210ec6011c20581ad010e077435087190bfa4fe4afc86bf01b20b0c22483590f0a0c94849412b8272002604780c906ca00240108047010e077435081e508120c9409582a88273011c04781ad0272102c09489d10bfa4a4406c4139811e1d8c02381ad0d7e04a61b8808f019200240ee8649047d03260478763008e102c0d682cb00164fe4afc82c301921c2c278842d27c5049e031823881cb039401041239c5a0c22072c047035a0b7c15780e4820b1804082408f82a2023a08bc20d00b904263558370820b00ac1618df50d1a12cc311409d808e02741a640eb8d621c940ab8c0d1d8503a6001827a81cb07dc1598117157a03aa043c047051901662f786fb05f100260298263008e014ca5a8021053a0a340238763064a00dc0ee80050d42224c4238835174e21440914005881600240728005022e016438982d5078a0f24015830f1b71016608b804702c60ccc2ed85e3063a07340e5827d1fb200ac0838e45020a0dd2002c047000a1c3c38887091065001600480e50ec2011c002835506661c4c1e283c91832090487295fb008e437c15083d905ba1d84043872d00b1021e0fb8614800b00240728047000a058caa685e3039a09f404389d10791021ea2990e5137a272a002c00901ca011c38983c91832117c15f808721ca26cc0ee81cd000a185a072c761008e033418c816306aa1c4c224831b095e12cc1e292e505b2076460c83d9084a50041b84009808e06b400480e506360d5419984b91519002600483c9078e1c44b1840e5808e06b408b80e5039a072c13e89cb13a200ac1e4822f05aa041c722824116c60ccc1ba80e90d0a5194298810481cb277c02e40bf8ec20bc2052c33f05ad0136473885b09da0722023c047009a02941a5808e814b0134023836d011f078416d405985b207741b883370e4a1b0a023c059009a077405282d9011e0ab43b18047078e4f641e282a10e261c34388833302c61124645859f185e525c1b8886b05ae18dc45087292585029615e83c7008e1d8a047c4bf011e0af41e3804705e1023e02c804d03ba0b64047804728760554052844b05d10296a1d82db078e0a849ec85f3292e) (ReplayFast.packedGroup 6 0xc13888e705b60154300805b05ea0b0c3468449063a13b42d4802e80ab08f4350800102a6042c38c805905b20004003827102a6042c0fb85a900a900c6018800124c20b6a043c117000101be911883b07e500c60f0800905ea000400381c906d20bcc043828d008207741a2872700de00c4165408785e6002417a8001000e072404d8003066201bc02e82c7054204bc639832f2709020626c82d68057009c000802b00ba04bc00480030662001c47381dd06ba0da40a481e104e20bd4131918300de22742d680c508460dc401892c5051900c638c86a1054a053c01882d88057000403e81dd00b60bd402b828d0d420b6c04081f7047a001c138831700ba042c38c805904c6169404387070be60b64015861b0189021e0ee871900fa0c5c085800100b60bd402b828d0d42000c16d88810e061c1405240598e3222043f4855f13621454089840100b20daa040c001000e01f413885a909da016c17a8057051a0c5c00188e70216077413982d7068608f4350871911222204017956b0af2077c84787d70fd2112435282d90bde0dac34781b916a1016e000800700fa09c400183b30662016c4ac827280b7000c1d983310002001c03e831711ce042c0ee804f00b6167c10c405b8002000c198800711ce063400081f7066601f418b80070006239c08581dd0e32016c32280c480b71c6418e82d90d260156ab681ec809f0004003827104c6460c44e85ad018a00040fb871904320ccc2cf831d22c61a4c16c40438b16071a01fc001000e059a015c00703ee0c74aa7831d0721007e08a86710529005e0659104800300041788003003e042c00b8027063e02841ae832b00560a3416b896b007e0722015c02700060b5c00f8273063e1c74015810b002e1d443ff804705ea010cb004039863a1a32015c2d9003e042c00b83650e3609cc354804f05b60c5c103889d0056010400f810b00020c5c195801700720202027c0530cc608fa015c11b0e36224c41a8ec329661bf41b8850b08024fec04681dc803f000c002802706ba0a7400b8001004e0d74064814905ea0cc400f871d06ba0bc416b828d01ae0b640fe872900560424761401f8662000417a802706ba032438e801705e20b5c394804f05d2166400f8ec30ffe1a9435486ab23ee0b643f98370809f03e40f080010ec500ae394888b1d861fd435286a900565802018c31d0bfa493434686a505420952015c7f305b100063b0812d002e01f4a5a80a10062037417a802105e601ac00081c9104e227417d802b00a900c603e80a10062005c0238325009e0724274876100424d4a018c07d014200c414680c700b501060018330806301f416d83d3059e028420094b5002e0104085832b0ea21fb401882f50103013c4b581c8806300c41c5404180820282000c4d900010106204826e806308f430c81dc8057167c04f4023846e192407183930045005e00b802b00c600c4178811903ba1a7c047403180c60a34351808e805701f416d80310126021c1d98003066200ac04081dd0d260b64131829d00821024139842903c614e441682d704e2420c7c781da812700ac04380310102077434982d90d421d2c15c828f0812022cafc83710be21c9404980950dde139c1994095868e03a2049c7250e9613ac2d194110dde346c41683b502c1022e22488430639021e018876101020774350874b010e0ae4143828f0812013c13584e921ba16944168003210620dc13d80858262460a020c08501360c74a9480410919021e02382f48103021c018808106ba031a043d26d05b21a5c146408180620b6c02983948063005c178402b817e005e36c8017005608cc193813680571a640ee80f9010d005e34e828d0d32077434882d9064e1a6c00b82db00a6085c2fc821b15ed005e00b835d0139005e34c81dd00621a4416c83270e96079c01584eb000609cc19893ef244a046c1b88401002d00ae2fc821b063a1a3415d833305aa00aa03ad0bb009a121a00cd61900ea105400c91cf0e6218dc0b48a0480eb105485d9095045101360df84da808f430c018804d00ae011c139804703ba0b6434982db0e32042c18b888110620284204842880e30d4c050405780721d8401881dd009a0b643498719008e042c0038057062e050417980c51332072202bc1af21f901360408039800600e4a0b807100ae011c01c804d057a4b2457e80ef198a0d6470d81ef028e491c03a407183f200e202bce070071013615e809325521c4434681f9009a022c4e8404d812a249a01cc00305b20bc43548071000e00c40ee85f3061a1c64023810b11ce028c02982db062e09cc0a2888b1102015cab5886b210611242cf81d300721c4c026821e814700c4a16407180e2011c861831680e3000c178803103ba0b642f9830d0e32011c085889111162204435908310621aa43c982a100e20b6c13980a102362adc046c7191d861bf4a6e407180a60d2c0e98729024d00c606c803100060d74063808d014100c61ae80c7008e0c7c38e835d0216088c16c803100e2209c4458351029a2274432930306e100c616c8691006101c60468047062e0b6c111804702161c74413889d05b2028400388e7016607dc3b1803125d20f64a96807100b90236023831705b6042c04682730146046c388861708020ac2046c1f3011a0b6a051c22305b2011c18b82db0e3a))) (q (ReplayFast.packedGroup 6 0x1ac52b409d80260b4204acceb09923362049c39722de138c253821e80cf527c033408980c60222047c06b05a228cc26482e2811b1c6c0504089966e1324125401980ee3d5a000c0190001021e57c8000810b53a400040838ac60002040c55b000101f62ab800080f31d0c00040778e620002033c745000101762b08000801b000403b805d001a1584050855b039213a42b18021006201e403e800300ce313a03ec00300ce0d8c62540798002017403b800d0ac600c429a40778002017400685610142156c2b18021006201bc9f7807399ba195c66b406f8392000c02d84e900cd016e00081c9189e311c13b81d501bd0126b048cd6801b000485880010062000c024806f000e016c0e49061084633ac62580732002550c3a282930e1200340dd4073800e000c1bb837b20963d4c0f7849a80df000402e80a1075e00c40018013039201cc830842317d6312c1a1807700de41cc36a91ef062a02aa037c0010006312c03b8ceb039213a435786a900f2412c03e900106f65824037407d87d6089c1c2407980a63744001875307c20de41bb83dd026241c47a99001107207c4906907f10fa3e4c1c48f2720360894081919e80ef000c06783cb209631dc1bc83771ea64004056842e80e74c74984843320e641c41e58192809300c4031800316662c7459b80490d564004839837b06ee3d4c82581ef0f9d01be3af8cd880cf01642d2887a80bb00043ae80130046017452a865705a1017600982d100464fbc3268a5680b7001c2184059906e420c2d2808480a71c943938cc28083014c21d804080a7014c73c405782b20156155929c80a739cc2ba8e10809f004c07f404789920d8a021c043086a2a0a021c65714fd00fe0008267278a1c3ca744033888e110421d8e66805b00b4019803f088a01060728e14807f415c2ba8f868067111c22081d6805b00b422384411cdd00b6741844520b5009e2648b3a804701ac009c003000a014c0318b2f0002009c0fa802d00a6018c0198a1b0ab6008c00981a2804f00040318053005a00cc50d855b0eba2cdc86183eb000a009c0098fa32b5e000439984c90112412a019d0c307d600b40038063004e00140298177014206f401f8811042a3e8c0118e1d1a7e060c29682f70066058a01fc053000a06f401680070142430c1f58021004e008c01f8113024a010469f81f50066096c0b1859f0ba62ee442886fd285d01060008177227205b43ae8063166e0e5c2648fa1030a398a01fc02302ee430c1f5802706de17a41ff834f1a9900b615b802c80631d74000402d805a00c41b9818b002500ee0008731185100d61338265019600a40ba4031806200b601a81c90002014c013802d00c6286c11a800500424be40298063000a2cba01ac00103ea00140298063005a286c11a80270046066c0898b2f01424bc40e4402d80c6014c016802700a600d40c48f31224e0dca01ac027000a05dc0bf83ff1a7e085409d8566806305c4ade89cc805f0ccc0b184b128565602015c39709be11ba011c0231bcd009e861800300a6061a011c37300020ebc3af90c30006014c3bd803b032e019c3ae8745216202f45b1870b04222a7421980f702c500268588000800b1d7c000c023000a0004013802b0012035413f4009805600040048005004e17e49d58023060601740bd8029015100ae00080090366008a013c009004600040d982d900461d84000800703920bc417482810241008e002800902321d8a002c07d000a0ba401182f1051a1a740048001081a0b6c38e83250366000400381c905e6132444b80430215008e002802705d1001616d871d051a000400381c9064a002435180050ec2057c179810b13310016146802b04e600142ca8022800b0c94146802b04e61a8c16d871d0002001c0e4800505ea000c040802280570bc435182db001216740a28829098a0b4c1008d0106e1009e0048001000e01ca011c00900020174277826280130774004865705e1002600481dd0e32000400381c9004e0ba434f80230216011c1b089990ec20bca011c0010012008c6c3805c80470024023802705d2000400381c905e6165426180410a7d00260ee802705d21a7c000800703921c64011800905ea0d2401582f30b2a1364096402b810e008e14681dd004e0ba434f8719021609cc0a9802b00a608fc17082f1080e008a015c1dd004e0ba4015828d02a60b6c0ee823d000209cc085802705d21a7c38c80e1054200bc02c805c805f077401382e90d3e1c64000800703921c4c0fb907728ba00d2015c15302161a7c000800703921c644cc82f2804f00ac0ee87190002001c018802f004e01f418b803f03920bcc14686a100dd00fe0018047006201f418b82db0002001c017802706420914085802b03ba1c64473803f06620fac0a484ed2086015421890bb2bf2260c16c4027804e015c861804e80af0004013805703ee020c1a6404f80620004013805702a6042c0ee8719104e20e401782db04c60004013805703ee00c4085802b03ba001c14681c90b4a4d249f68706804f009c1ae803106c200bc08581dd0002001c00188e70662013a02ac763005f00c4017804700b60bd201ac1dd0e32000400381c904e6124c17a402f80fa00040158007051a00bc03c8077016a03040618f07067610b401a402f83ba0a34000805d0062054c085800703d6) (q (ReplayFast.packedGroup 6 0x32c05d95b5019a09a436a8433002601ac04f801501e100460008009007200040048191002601f4052802702fa0042013c0010012064400980868047000400480130046009c0c88037014a1a6403d40378012000401c8027800a000400480270316063c0e58036805b42ec08791cf23f600b410f403d8012020484a403780020024013808103160174011814b006e003401583a1021a0f1401e8699014223a402481c8807b008c3a580a119ca102466e9299039100de004802700ba008c3a58037014233942048cdd0012017405080810002052c009803d007e587c115403f8e4e13a42d290ea807b0024040850d039220b4274803e806f1a642648cd6804f00040098027000e010a013c0010026009c08391392b2a050a013c0090ace000401180132a46029434c80b3006e01b2011c023000200240138069032200e430c8007007a504c6298416804f004c013804701fe012e9f7860c808f4fbc004805d00ae00240418066804f49b40008009004e011c0b8816d00fa002a023c02727de0004004808102ea011c06588e4804f00a40138047852a38dc59b86911669011614f80fe80470014011404382e600de1cb8010804700240118037010228b4936852e807306449034037917e1d2c00981c9074a141491285f9255a100405090dd09d220b441a8037007200fe02c8c4e80731d2c98b40378e962f9c66e822116f1009e9f7829f04c9002e1cb801c8003009c00093ef000a00c4004800b00ba01540ac819700be184c586891b0221002e005851f000a00242b38005000200c44df80230159002e00081c927de009c000800700aa002404086191382056408e82688003002401b808103920014018803f0002002401b808100a600e4010800b0086025467084092531010e2d280470846010c672400b99b2335c0058c4680871024876403f8072028201bc023006200da01cc01300120174011800114aa191c04f40378002010a005c4e9002617c4204864321ba2fbc116882c800300e400280310002136c00684c3035500060138005001200040058037013600fc60f914c807f009c0058001000a00dc004805d016900de004805d006200dc0d28045034e38fc14f81ff00ca38f201bc00900ba00c400ec0130023023c006400b8002009c004800b097a02bc008801d012200fc888401d80120204018801d28262704153829f04ae391a00ec009010212f4018848f23b6025c14f833b060e2872008c005004e000400584bd015e00c448d80090ace004471d801d003200dc025804d053e065c0e5404d86220b147238783023e1332025c031052e0a6c079833a806f095c431863a803b106c03a4011806200240cc8209040a0a7c16291ad0535002e0008031000a009c01c8009001a0e5c0d2800b013602c4040916f25ba0cb411889f706aa0a440e880a103ea56cc13c885080170014018800d034a00040138009034e002c040804500960a7a005c031001a00140d281a7072e004c1288021004e246c0088039009a01cc06884ad00160214387809316ea00da000c011007200c40028001003a01c40108099014200c4052806e813300140188039002201c432b8013011a0084004807b010222fc44b81c880e30024009805d00e2021e32b807b80d62952038c00900ba027200ec00900261324672801d00ba023a00ec4c9014200840528b810812004c3509353055213a411e822a800300e401880710146009c002800d0186009c0188005014e0304006804d0032137c0d28071123600e40048bf310ea0214045870f017a129c049801d0142000424680990f96044c076401d80ba00744c480a901b501c603d808700e1022e4468aa109c5021e002800900ba00c4009808e80f700e403884bd0142102403d808b045101ee043807a80e30014013800d018601ec32b8070818700c403b8a6b071903060028031014a004c0038009010202fe32b80b3828608541f588e91472262478540a7806200140048e1b00f6021c00680710cae029c040802314a9029e0d28e1b17e60e84026864f078901c60188070810f00e401884c900e302943d081c91592313c1ce8a5b010e01c2052c00900260204168407b802600c4a4640118026029c0088657155500460138031000a00e405384c9001a0e5c008807b1236004c05280050072029c2648011001200c403d80b3001902d601880b08167026c0ca80b0814f00c4008801317dd01ee00984db014e0032008c0390062001400480130166354463a8475189e0d0c00884db1952130c0064011989e1ca467289951e96026c67785f30022123c01fc2a7039d00460d2803f0e9e102400888f3039224b403d40b38e9e00e401880050012004c264800d09b6195c555847918ba3d2c67181d503920204058c04515310296238897d0bfa1a0453c807381ea0a7a01fc0fb014100e6002803100e5009e00280130496018c052803100ee00140048b37004e132400681a5009e0174040804d007218ec78286c917e500e603b95cf04c24f1401f80290bfe0e1c01c8bf2814b0014004801300c603fc12580a500ba020401081c90062011c59b40ad8012017426d8a61001902ae1cf80a580c62cca033c013125602240064027804e136c0064009814a019c00480ab0cae3382055c64d014902a684c8e38814b00c400480670745028e2648ce4813f) (ReplayFast.packedGroup 4 0x1803100120014040807d001600040048005010201f40068007002647940369523017e0292006c011009600240028081009d0016008800d00960014055400d800a00340318213166d00360078011053500160078009000a020c02e8011000201dc01d80150c7618f42fe80b714e605d400691cf006500560008009000a003c01d805d002200f401689ef02e9003e000800f06261b3a007c01500ee00240008005031e062c041805d0022004c0e58017247a05d401580b9019a003421680330112003c017870f066a0e3ca9d400f8032003401980770036003c0f493e3053e0bac2fe85468037111c020401780020024002818b002a01dc0c781cb01060174008801300360434087815b00a20a0c38a87fb0bee473c019800d22de058c00480050106017404680230042209c41c8009000a017404680830042008c0e4805b0b5213b40988a3a802b00240008005010601740088023002610c401a907f002a57740ba8029004a006c13489e9019e005c0d28307001a00cc20091cf003e436c03f83fb043e197405040158012020c02e801101960e5c134800d00aa0ca40194005800205c400d81730196002405d810d019a018403c8715002a0fdc013800501160072013c01100260c440224015800205c400d802902e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38731 : (runProg 6 (evenMask 217) (s38731,get4 s38731 0) p38731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h52 h63 h64 h77 h82 h94 h96 h97 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3606,(R Z7623 u44 44),(R u1 Z4 1)⟩,⟨Z780,Z4712,Z780,Z780⟩,⟨Z1712,Z5377,Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z6758,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z265,Z3840,Z265,Z265⟩,⟨Z982,Z4890,Z982,Z982⟩,⟨Z1954,Z5542,Z1954,Z1954⟩,⟨Z2758,(R Z6874 u44 44),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),Z4184,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5043,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z5714,Z2145,Z2145⟩,⟨(R u57 Z2945 57),(R Z7067 u77 77),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4448 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1378,(R (R Z5244 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),Z5820,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3384,(R (R Z7366 u44 44) u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7682 u44 44),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4763,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1771 36),Z5398,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u52 Z2620 52),Z6786,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨Z1023,Z4942,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z6896,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z469,(R (R Z4263 u32 32) u96 96),Z469,Z469⟩,⟨Z1205,(R (R Z5102 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2207,Z5743,Z2207,Z2207⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7147,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z597 u92 92),Z4524,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1402 28),Z5281,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2402,Z5847,Z2402,Z2402⟩,⟨Z3449,Z7456,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R Z7778 u44 44),(R u65 Z68 65)⟩,⟨Z887,(R (R Z4800 u32 32) u96 96),Z887,Z887⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z5433 u32 32) u96 96),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2665,(R Z6814 u44 44),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),Z4022,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1064,(R (R Z4984 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2038,(R (R Z5619 u32 32) u96 96),Z2038,Z2038⟩,⟨Z2854,Z6934,Z2854,Z2854⟩⟩,⟨⟨Z488,(R (R Z4320 u32 32) u96 96),Z488,Z488⟩,⟨Z1235,Z5148,Z1235,Z1235⟩,⟨Z2234,Z5764,Z2234,Z2234⟩,⟨(R u52 (R u28 Z3080 28) 52),(R Z7223 u44 44),(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩,⟨⟨Z675,Z4580,Z675,Z675⟩,⟨Z1484,Z5304,Z1484,Z1484⟩,⟨(R Z2450 u127 127),Z6329,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3500,(R Z7498 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z184,Z3789,(R Z7823 u44 44),Z184⟩,⟨Z964,Z4852,Z964,Z964⟩,⟨Z1921,Z5495,Z1921,Z1921⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6849,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4100,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1102,Z5017,Z1102,Z1102⟩,⟨Z2080,(R (R Z5638 u32 32) u96 96),Z2080,Z2080⟩,⟨Z2888,Z7004,Z2888,Z2888⟩⟩,⟨⟨Z525,Z4412,Z525,Z525⟩,⟨(R u28 Z1290 28),(R (R Z5195 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2284,Z5790,Z2284,Z2284⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7300 u77 77),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4652,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1572 63),(R (R Z5342 u32 32) u96 96),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2489,(R Z6717 u82 82),Z2489,Z2489⟩,⟨Z3547,Z7571,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7634,(R u1 Z11 1)⟩,⟨Z795,Z4734,Z795,Z795⟩,⟨(R u36 Z1726 36),Z5382,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 Z2564 52),(R Z6764 u77 77),(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨(R u52 Z986 52),Z4898,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1973 u118 118),Z5557,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6882,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4204 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5049,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2160 u44 44),Z5725,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2955 121),Z7071,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z574,(R (R Z4454 u32 32) u96 96),Z574,Z574⟩,⟨Z1385,Z5263,Z1385,Z1385⟩,⟨(R (R Z2347 u77 77) u125 125),Z5826,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,⟨Z3390,(R (R Z7373 u44 44) u77 77),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z7705,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4774,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5404,Z1791,Z1791⟩,⟨Z2651,Z6790,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z3984,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1041,Z4948,Z1041,Z1041⟩,⟨(R u71 Z2010 71),(R (R Z5605 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2827 63),(R Z6917 u77 77),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z476,Z4276,Z476,Z476⟩,⟨Z1212,(R (R Z5117 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2214 u44 44),Z5748,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7164,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z609,Z4540,Z609,Z609⟩,⟨(R u28 Z1409 28),Z5287,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2413 63),Z5854,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3455,Z7463,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,Z7786,(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,Z4824,Z941,Z941⟩,⟨Z1871,(R (R Z5437 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u52 Z2670 52),Z6820,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4038,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1073,(R (R Z4988 u32 32) u96 96),Z1073,Z1073⟩,⟨(R u36 Z2047 36),(R (R Z5623 u32 32) u96 96),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2863,(R Z6950 u82 82),Z2863,Z2863⟩⟩,⟨⟨Z492,Z4336,Z492,Z492⟩,⟨(R u121 Z1265 121),Z5161,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z5770,Z2238,Z2238⟩,⟨(R u62 Z3190 62),Z7265,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z699 u77 77) u94 94),Z4600,(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),Z5310,(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨Z2454,Z6581,Z2454,Z2454⟩,⟨Z3506,(R Z7513 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3805,Z7834,(R Z191 u100 100)⟩,⟨Z969,Z4860,Z969,Z969⟩,⟨Z1925,Z5504,Z1925,Z1925⟩,⟨Z2719,Z6857,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),Z4112,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5027,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z5643 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2902 u64 64),Z7024,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z535,(R (R Z4431 u32 32) u96 96),Z535,Z535⟩,⟨(R u28 Z1302 28),Z5218,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2292 u100 100),Z5798,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3320,(R (R Z7317 u77 77) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z736 71),Z4664,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1600 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u128 Z2499 128),Z6728,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3566,Z7585,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R Z7656 u44 44),(R u1 Z15 1)⟩,⟨(R Z805 u96 96),Z4743,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1757,Z5388,Z1757,Z1757⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6772 u77 77),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,⟨(R u52 (R u28 Z990 28) 52),Z4911,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1977,Z5574,Z1977,Z1977⟩,⟨(R u62 Z2774 62),(R Z6887 u82 82),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z436 u77 77),Z4232,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u71 Z1171 71),(R (R Z5060 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z5732,Z2171,Z2171⟩,⟨(R u121 Z2962 121),(R Z7078 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z581,(R (R Z4458 u32 32) u96 96),Z581,Z581⟩,⟨(R Z1389 u92 92),Z5271,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2358 62),Z5835,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,(R Z7385 u77 77),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7723 u44 44),(R u1 Z38 1)⟩,⟨(R Z859 u82 82),Z4782,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5409,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2657,(R Z6801 u82 82),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z316 7),Z3996,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1049,Z4962,Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R (R Z5610 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2836 63),(R Z6921 u77 77),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z480,Z4296,Z480,Z480⟩,⟨Z1224,(R (R Z5121 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2221,Z5755,Z2221,Z2221⟩,⟨(R u121 Z3046 121),Z7193,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,Z4556,Z625,Z625⟩,⟨(R (R u28 Z1419 28) u32 32),Z5293,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2429,Z5860,Z2429,Z2429⟩,⟨Z3471,(R Z7479 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,Z7795,(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,(R (R Z4830 u32 32) u96 96),Z945,Z945⟩,⟨Z1895,(R (R Z5441 u32 32) u96 96),Z1895,Z1895⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6828,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4068,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,Z5007,Z1077,Z1077⟩,⟨Z2064,(R (R Z5628 u32 32) u96 96),Z2064,Z2064⟩,⟨Z2874,Z6973,Z2874,Z2874⟩⟩,⟨⟨Z503,(R (R Z4371 u32 32) u96 96),Z503,Z503⟩,⟨(R u121 Z1274 121),Z5178,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2269,Z5775,Z2269,Z2269⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7275,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4612,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1510 62),Z5324,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6673 u44 44),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3522,(R (R Z7535 u44 44) u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R Z7843 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,Z4868,Z973,Z973⟩,⟨Z1937,(R (R Z5513 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2735,Z6862,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4137 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5033,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R (R Z5648 u32 32) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z2924 128),Z7038,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z543,(R (R Z4439 u32 32) u96 96),Z543,Z543⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5236 u32 32) u96 96),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2296,Z5804,Z2296,Z2296⟩,⟨Z3352,(R Z7332 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),Z4681,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5350 u32 32) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6733,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3585,Z7605,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7672,(R u65 Z20 65)⟩,⟨(R Z809 u96 96),Z4753,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1761 u97 97) u100 100),Z5393,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R Z6776 u77 77),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z292,Z3880,Z292,Z292⟩,⟨(R (R Z1019 u82 82) u116 116),Z4927,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨(R u7 Z1987 7),Z5584,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2783 62),Z6892,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z456,Z4248,Z456,Z456⟩,⟨Z1182,Z5080,Z1182,Z1182⟩,⟨(R Z2186 u122 122),Z5736,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7087 u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z590,(R (R Z4462 u32 32) u96 96),Z590,Z590⟩,⟨Z1393,Z5275,Z1393,Z1393⟩,⟨(R u62 Z2365 62),Z5841,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,(R (R Z7394 u44 44) u77 77),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,Z7769,(R u65 Z62 65)⟩,⟨Z879,Z4793,Z879,Z879⟩,⟨(R u36 Z1822 36),Z5415,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2661 u116 116),Z6810,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4000 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,(R (R Z4980 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R (R Z5614 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2842 63),(R Z6929 u77 77),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z484,Z4304,Z484,Z484⟩,⟨Z1231,(R (R Z5125 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2226,Z5759,Z2226,Z2226⟩,⟨(R u121 Z3059 121),Z7199,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,Z4568,Z657,Z657⟩,⟨(R Z1469 u61 61),Z5299,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2438,Z5869,Z2438,Z2438⟩,⟨Z3489,(R Z7490 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3775,(R Z7808 u44 44),(R u36 Z161 36)⟩,⟨Z952,(R (R Z4834 u32 32) u96 96),Z952,Z952⟩,⟨Z1905,Z5459,Z1905,Z1905⟩,⟨(R u52 Z2679 52),Z6834,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4080,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1089,Z5013,Z1089,Z1089⟩,⟨Z2076,(R (R Z5633 u32 32) u96 96),Z2076,Z2076⟩,⟨Z2878,Z6979,Z2878,Z2878⟩⟩,⟨⟨Z519,Z4392,Z519,Z519⟩,⟨(R u121 Z1280 121),Z5184,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2275,Z5781,Z2275,Z2275⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7293 u77 77) u82 82),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4632,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z5334,Z1553,Z1553⟩,⟨Z2485,Z6713,Z2485,Z2485⟩,⟨Z3533,(R (R Z7557 u44 44) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z978 28),Z4878,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1948,(R (R Z5517 u32 32) u96 96),Z1948,Z1948⟩,⟨(R Z2743 u61 61),Z6866,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4156,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5038,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5710,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2937 57),(R Z7056 u77 77),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4444 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1347 28),(R (R Z5240 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2318 u61 61),Z5812,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3372,(R Z7342 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z769,Z4696,Z769,Z769⟩,⟨(R u1 Z1672 1),Z5371,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z6752,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,Z7613,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,(R Z7627 u44 44),(R u1 Z5 1)⟩,⟨(R Z783 u32 32),Z4714,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u36 Z1714 36),Z5378,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2556 u97 97),Z6759,(R Z2556 u97 97),(R Z2556 u97 97)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R u52 Z983 52),Z4891,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1957,Z5544,Z1957,Z1957⟩,⟨Z2761,Z6875,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),Z4200,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5044,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2154,Z5715,Z2154,Z2154⟩,⟨(R u57 Z2946 57),(R Z7068 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4450 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1379,(R (R Z5245 u32 32) u96 96),Z1379,Z1379⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z5821,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨Z3385,(R Z7367 u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7684 u44 44),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4764,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1773 36),Z5399,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2623 52),Z6787,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z298,Z3885,Z298,Z298⟩,⟨Z1027,Z4944,Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),(R Z6897 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z470,(R (R Z4264 u32 32) u96 96),Z470,Z470⟩,⟨(R Z1207 u32 32),Z5105,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2209,Z5744,Z2209,Z2209⟩,⟨(R u57 Z3021 57),Z7158,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z598 u92 92),Z4528,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1403 28),Z5282,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u63 Z2404 63),Z5848,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3451,(R Z7457 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,Z7779,(R u65 Z70 65)⟩,⟨Z917,Z4807,Z917,Z917⟩,⟨(R u36 Z1831 36),(R (R Z5434 u32 32) u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 Z2667 52),Z6815,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4024,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1067,(R (R Z4985 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u36 Z2041 36),(R (R Z5620 u32 32) u96 96),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2855,Z6937,Z2855,Z2855⟩⟩,⟨⟨Z489,Z4330,Z489,Z489⟩,⟨(R u57 Z1239 57),Z5149,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,Z5765,Z2235,Z2235⟩,⟨(R u128 Z3103 128),(R Z7244 u44 44),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z676,Z4584,Z676,Z676⟩,⟨(R (R Z1495 u94 94) u125 125),Z5305,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2451 u127 127),(R Z6333 u44 44),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3501,(R Z7503 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z188,Z3800,Z7826,Z188⟩,⟨Z966,Z4853,Z966,Z966⟩,⟨(R Z1922 u97 97),Z5497,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6851,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,Z5018,Z1105,Z1105⟩,⟨(R Z2081 u100 100),(R (R Z5639 u32 32) u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u52 Z2890 52),(R Z7005 u44 44),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨Z529,(R (R Z4427 u32 32) u96 96),Z529,Z529⟩,⟨(R u28 Z1291 28),Z5198,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2287,Z5792,Z2287,Z2287⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R Z7301 u77 77),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4656,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u32 32),(R (R Z5343 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u128 Z2490 128),Z6719,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3548,Z7577,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7636,(R u1 Z12 1)⟩,⟨Z797,Z4735,Z797,Z797⟩,⟨Z1729,Z5383,Z1729,Z1729⟩,⟨(R u52 Z2573 52),(R Z6766 u77 77),(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨(R u28 Z987 28),Z4899,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5569,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6884,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5051,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,Z5728,Z2161,Z2161⟩,⟨(R u121 Z2956 121),Z7073,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z576,(R (R Z4455 u32 32) u96 96),Z576,Z576⟩,⟨Z1386,Z5264,Z1386,Z1386⟩,⟨(R u62 Z2351 62),Z5830,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,(R (R Z7379 u44 44) u77 77),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3677,Z7707,(R (R u65 Z34 65) u97 97)⟩,⟨(R u65 Z853 65),Z4778,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,Z5405,Z1808,Z1808⟩,⟨Z2652,(R Z6793 u82 82),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z308 7),Z3986,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1044,Z4949,Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R (R Z5606 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2830 63),(R (R Z6918 u77 77) u82 82),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z477,Z4284,Z477,Z477⟩,⟨Z1215,(R (R Z5118 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2217,Z5750,Z2217,Z2217⟩,⟨(R u57 Z3032 57),Z7166,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,Z4544,Z615,Z615⟩,⟨(R u28 Z1410 28),Z5288,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2415 63),Z5855,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3456,Z7468,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R Z7787 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R (R Z4827 u32 32) u96 96),Z942,Z942⟩,⟨Z1879,(R (R Z5438 u32 32) u96 96),Z1879,Z1879⟩,⟨(R u52 Z2671 52),Z6822,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4056,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1074,(R (R Z4989 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u36 Z2048 36),(R (R Z5625 u32 32) u96 96),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2864,(R Z6952 u82 82),Z2864,Z2864⟩⟩,⟨⟨Z493,Z4340,Z493,Z493⟩,⟨(R u121 Z1268 121),Z5162,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z5771,Z2239,Z2239⟩,⟨(R u62 Z3191 62),Z7267,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z4602,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R Z5314 u32 32) u96 96),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2456,(R Z6585 u44 44),Z2456,Z2456⟩,⟨Z3517,(R Z7515 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3806,(R Z7837 u44 44),(R Z192 u100 100)⟩,⟨Z970,Z4862,Z970,Z970⟩,⟨Z1926,Z5506,Z1926,Z1926⟩,⟨Z2720,Z6858,Z2720,Z2720⟩⟩,⟨⟨(R u71 Z362 71),Z4116,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5029,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z5644 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2912 128),Z7028,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z538,(R (R Z4432 u32 32) u96 96),Z538,Z538⟩,⟨Z1313,Z5220,Z1313,Z1313⟩,⟨(R Z2293 u100 100),Z5799,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3322,(R Z7325 u77 77),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z739 71),Z4668,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5347 u32 32) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u128 Z2500 128),Z6730,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3568,Z7598,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z7659,(R u1 Z16 1)⟩,⟨Z806,Z4745,Z806,Z806⟩,⟨Z1758,Z5390,Z1758,Z1758⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R Z6773 u77 77),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨Z1002,Z4914,Z1002,Z1002⟩,⟨(R u7 Z1981 7),Z5579,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),Z6888,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z440,Z4238,Z440,Z440⟩,⟨(R u71 Z1172 71),Z5071,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z5733,Z2177,Z2177⟩,⟨(R u121 Z2963 121),Z7079,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z583,(R (R Z4459 u32 32) u96 96),Z583,Z583⟩,⟨(R Z1390 u92 92),Z5272,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2360 62),Z5838,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,(R (R Z7388 u44 44) u77 77),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R Z7727 u44 44),(R u1 Z40 1)⟩,⟨Z869,(R (R Z4786 u32 32) u96 96),Z869,Z869⟩,⟨(R Z1817 u97 97),Z5410,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2658,(R (R Z6802 u44 44) u82 82),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3997 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1050,(R (R Z4966 u32 32) u96 96),Z1050,Z1050⟩,⟨(R u71 Z2019 71),(R (R Z5611 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2837,(R Z6923 u77 77),Z2837,Z2837⟩⟩,⟨⟨Z481,Z4298,Z481,Z481⟩,⟨Z1227,(R (R Z5122 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2222,Z5756,Z2222,Z2222⟩,⟨(R u121 Z3047 121),Z7194,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,Z4560,Z652,Z652⟩,⟨Z1447,Z5294,Z1447,Z1447⟩,⟨Z2431,Z5863,Z2431,Z2431⟩,⟨Z3472,(R Z7483 u44 44),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3760,Z7798,(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,(R (R Z4831 u32 32) u96 96),Z947,Z947⟩,⟨Z1897,Z5454,Z1897,Z1897⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6831,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨Z334,(R (R Z4070 u32 32) u96 96),Z334,Z334⟩,⟨Z1079,Z5008,Z1079,Z1079⟩,⟨Z2070,(R (R Z5629 u32 32) u96 96),Z2070,Z2070⟩,⟨(R Z2875 u127 127),Z6975,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z514,(R (R Z4372 u32 32) u96 96),Z514,Z514⟩,⟨(R u121 Z1276 121),Z5179,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,Z5776,Z2271,Z2271⟩,⟨(R u63 Z3231 63),(R Z7283 u44 44),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z705,Z4616,Z705,Z705⟩,⟨(R u62 Z1518 62),Z5325,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6677,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3524,(R Z7541 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,(R Z7845 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z975 28),Z4869,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1940,(R (R Z5514 u32 32) u96 96),Z1940,Z1940⟩,⟨Z2738,Z6863,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4138 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R (R Z5650 u32 32) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7044,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z544,(R (R Z4440 u32 32) u96 96),Z544,Z544⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z5237 u32 32) u96 96),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2304,Z5808,Z2304,Z2304⟩,⟨Z3353,(R Z7338 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),Z4683,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),Z5363,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2512 57),Z6739,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3586,Z7607,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7678 u44 44),(R u65 Z21 65)⟩,⟨(R Z810 u96 96),(R (R Z4755 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1762 u97 97) u100 100),Z5394,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2613,(R Z6778 u77 77),Z2613,Z2613⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z4933,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1990 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),Z6893,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z459,Z4256,Z459,Z459⟩,⟨Z1195,Z5086,Z1195,Z1195⟩,⟨(R (R Z2187 u110 110) u122 122),Z5739,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7088 u82 82),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4463 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1396 28),Z5277,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2367 62),Z5843,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3445,(R Z7396 u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,Z7771,(R u65 Z63 65)⟩,⟨Z881,Z4795,Z881,Z881⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5427,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R Z2662 u116 116),Z6811,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4008,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,(R (R Z4981 u32 32) u96 96),Z1056,Z1056⟩,⟨Z2024,(R (R Z5615 u32 32) u96 96),Z2024,Z2024⟩,⟨(R u63 Z2843 63),(R Z6931 u77 77),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z485,Z4308,Z485,Z485⟩,⟨(R Z1232 u96 96),Z5141,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2228,Z5761,Z2228,Z2228⟩,⟨(R u121 Z3060 121),(R Z7202 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z663,Z4572,Z663,Z663⟩,⟨(R Z1470 u61 61),Z5300,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2440,Z6029,Z2440,Z2440⟩,⟨Z3491,(R Z7492 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z162,Z3778,Z7809,Z162⟩,⟨Z954,(R (R Z4835 u32 32) u96 96),Z954,Z954⟩,⟨Z1911,Z5462,Z1911,Z1911⟩,⟨(R u52 (R u36 Z2680 36) 52),(R Z6835 u44 44),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4084,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1098,Z5014,Z1098,Z1098⟩,⟨(R Z2077 u100 100),(R (R Z5634 u32 32) u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u52 Z2879 52),Z6983,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨Z520,Z4396,Z520,Z520⟩,⟨Z1282,Z5185,Z1282,Z1282⟩,⟨Z2278,Z5783,Z2278,Z2278⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7294 u77 77),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4636,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1565,Z5336,Z1565,Z1565⟩,⟨(R u128 Z2486 128),Z6714,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3534,(R (R Z7561 u44 44) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 (R u28 Z979 28) 52),Z4886,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1949,(R (R Z5518 u32 32) u96 96),Z1949,Z1949⟩,⟨(R Z2744 u61 61),Z6868,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4176,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5039,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5711,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),(R Z7059 u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R (R Z4445 u32 32) u96 96),Z551,Z551⟩,⟨(R u28 Z1349 28),(R (R Z5241 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2319 u61 61),Z5814,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3373,(R (R Z7349 u44 44) u77 77),Z3373,Z3373⟩⟩,⟨⟨Z771,Z4698,Z771,Z771⟩,⟨(R u1 Z1674 1),Z5374,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2542 121),Z6755,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z7615,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R Z7629 u44 44),(R u1 Z6 1)⟩,⟨Z785,Z4716,Z785,Z785⟩,⟨(R u36 Z1723 36),Z5379,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2560,(R Z6760 u44 44),Z2560,Z2560⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨(R u28 Z984 28),Z4892,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1963,Z5545,Z1963,Z1963⟩,⟨Z2764,(R Z6878 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4201 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5045,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u44 44),Z5718,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2947 57),Z7069,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4451 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),Z5824,(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,⟨Z3386,(R Z7369 u77 77),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7686,(R u65 Z28 65)⟩,⟨(R u1 Z830 1),Z4768,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1779,Z5400,Z1779,Z1779⟩,⟨Z2632,Z6788,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z3886,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,Z4945,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z6898,Z2825,Z2825⟩⟩,⟨⟨Z472,Z4272,Z472,Z472⟩,⟨(R Z1208 u32 32),Z5111,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2210 u44 44),Z5745,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7160,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z602,Z4532,Z602,Z602⟩,⟨(R u28 Z1404 28),Z5283,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u63 Z2407 63),Z5850,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3452,Z7458,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3738,Z7781,(R Z87 u82 82)⟩,⟨Z938,Z4811,Z938,Z938⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R Z5435 u32 32) u96 96),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 Z2668 52),Z6817,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4028,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1070,(R (R Z4986 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u36 Z2042 36),(R (R Z5621 u32 32) u96 96),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2857,Z6940,Z2857,Z2857⟩⟩,⟨⟨Z490,Z4332,Z490,Z490⟩,⟨(R u57 Z1242 57),Z5150,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z5768,Z2236,Z2236⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7261 u44 44),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z677,Z4594,Z677,Z677⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),Z5307,(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R Z2452 u127 127),Z6337,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3503,(R Z7505 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3801,(R Z7827 u44 44),(R Z189 u100 100)⟩,⟨Z967,Z4856,Z967,Z967⟩,⟨(R Z1923 u97 97),Z5501,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u52 (R u36 Z2686 36) 52),(R Z6852 u44 44),(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4108,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5019,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z2082 u100 100),(R (R Z5640 u32 32) u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u52 Z2891 52),Z7011,(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨Z531,(R (R Z4428 u32 32) u96 96),Z531,Z531⟩,⟨(R u28 Z1299 28),Z5206,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2289 u100 100),Z5794,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3318,(R (R Z7303 u44 44) u77 77),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4660,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,(R (R Z5344 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u128 Z2497 128),Z6720,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3550,Z7581,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7639 u44 44),(R u1 Z13 1)⟩,⟨Z799,(R (R Z4738 u32 32) u96 96),Z799,Z799⟩,⟨Z1755,Z5386,Z1755,Z1755⟩,⟨(R u52 Z2576 52),(R Z6767 u77 77),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z286,Z3874,Z286,Z286⟩,⟨(R u52 (R u28 Z988 28) 52),Z4901,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5570,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6885 u77 77),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4224,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5052,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u44 44),Z5729,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2957 121),Z7076,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z577,(R (R Z4456 u32 32) u96 96),Z577,Z577⟩,⟨Z1387,Z5265,Z1387,Z1387⟩,⟨(R u62 Z2354 62),Z5832,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,(R Z7380 u77 77),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7708 u44 44),Z35⟩,⟨(R u65 Z854 65),Z4780,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5406,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2655,(R Z6794 u82 82),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z314 7),Z3988,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,Z4950,Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R (R Z5608 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2833 63),(R Z6919 u77 77),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z478,Z4290,Z478,Z478⟩,⟨Z1220,(R (R Z5119 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2219,Z5753,Z2219,Z2219⟩,⟨(R u57 Z3033 57),(R Z7167 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z620,Z4548,Z620,Z620⟩,⟨(R u28 Z1414 28),Z5290,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2423,Z5857,Z2423,Z2423⟩,⟨Z3458,Z7469,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,(R Z7791 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R (R Z4828 u32 32) u96 96),Z943,Z943⟩,⟨Z1893,(R (R Z5439 u32 32) u96 96),Z1893,Z1893⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6823,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4060,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1075,Z5002,Z1075,Z1075⟩,⟨Z2058,(R (R Z5626 u32 32) u96 96),Z2058,Z2058⟩,⟨(R Z2872 u127 127),(R (R Z6955 u44 44) u82 82),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z496,Z4342,Z496,Z496⟩,⟨(R u121 Z1270 121),Z5169,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z5772,Z2240,Z2240⟩,⟨(R u62 Z3192 62),(R Z7268 u44 44),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z4608,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u62 Z1507 62),Z5318,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2458,Z6633,Z2458,Z2458⟩,⟨Z3519,(R (R Z7518 u44 44) u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3808,(R Z7839 u44 44),Z194⟩,⟨Z971,Z4865,Z971,Z971⟩,⟨Z1928,(R (R Z5511 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2729,(R Z6859 u44 44),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z363 71),Z4124,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5030,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z5645 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2913 128),(R Z7031 u44 44),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z540,(R (R Z4435 u32 32) u96 96),Z540,Z540⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z5222 u32 32) u96 96),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R Z2294 u100 100),Z5800,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3326,(R (R Z7328 u44 44) u77 77),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z740 71),Z4676,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5348 u32 32) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2502 u110 110),Z6731,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3570,(R Z7601 u44 44),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7667,(R u1 Z17 1)⟩,⟨(R Z807 u96 96),Z4748,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1759 u97 97) u100 100),Z5391,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R Z6774 u77 77),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨(R (R Z1017 u82 82) u92 92),Z4921,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u7 Z1984 7),Z5581,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2780 62),Z6889,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z452,Z4240,Z452,Z452⟩,⟨(R u71 Z1174 71),(R (R Z5075 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5734,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7081,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z585,(R (R Z4460 u32 32) u96 96),Z585,Z585⟩,⟨(R Z1391 u92 92),Z5273,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2362 62),Z5839,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,(R Z7389 u77 77),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7729 u44 44),(R u1 Z41 1)⟩,⟨Z875,Z4789,Z875,Z875⟩,⟨(R u36 Z1819 36),Z5412,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2659,(R Z6803 u82 82),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3998 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1051,Z4973,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R (R Z5612 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,(R Z6926 u77 77),Z2838,Z2838⟩⟩,⟨⟨Z482,Z4300,Z482,Z482⟩,⟨(R Z1229 u96 96),(R (R Z5123 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2223,Z5757,Z2223,Z2223⟩,⟨(R u121 Z3048 121),Z7197,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4562,Z653,Z653⟩,⟨Z1459,Z5296,Z1459,Z1459⟩,⟨Z2432,Z5864,Z2432,Z2432⟩,⟨Z3473,(R Z7485 u44 44),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R Z7799 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,(R (R Z4832 u32 32) u96 96),Z948,Z948⟩,⟨Z1899,Z5457,Z1899,Z1899⟩,⟨(R u52 Z2677 52),Z6832,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4071 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z5009,Z1082,Z1082⟩,⟨Z2071,(R (R Z5630 u32 32) u96 96),Z2071,Z2071⟩,⟨(R Z2876 u127 127),Z6976,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z515,Z4380,Z515,Z515⟩,⟨(R u121 Z1277 121),Z5180,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2272,Z5779,Z2272,Z2272⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7287 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4624,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1519 62),(R (R Z5327 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2478 u64 64),Z6685,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3527,(R Z7545 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,Z7847,(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,Z4876,Z976,Z976⟩,⟨Z1942,(R (R Z5515 u32 32) u96 96),Z1942,Z1942⟩,⟨(R Z2740 u61 61),Z6864,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4139 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),Z5036,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5708,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2935 57),(R (R Z7054 u77 77) u82 82),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z545,(R (R Z4441 u32 32) u96 96),Z545,Z545⟩,⟨Z1341,(R (R Z5238 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2310,Z5809,Z2310,Z2310⟩,⟨Z3355,(R (R Z7339 u44 44) u77 77),Z3355,Z3355⟩⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨(R u1 Z1663 1),Z5366,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z6748 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7608 u44 44),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7679,(R u65 Z22 65)⟩,⟨Z811,Z4759,Z811,Z811⟩,⟨(R Z1763 u97 97),Z5395,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u52 Z2616 52),Z6784,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨(R (R Z1021 u92 92) u116 116),Z4935,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),Z6894,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z462,(R (R Z4261 u32 32) u96 96),Z462,Z462⟩,⟨(R Z1203 u32 32),(R (R Z5089 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5740,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7092 u82 82),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4464 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1397 28),Z5279,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2368 62),Z5844,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,Z7439,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z7772 u44 44),(R u65 Z65 65)⟩,⟨Z882,Z4796,Z882,Z882⟩,⟨(R u36 Z1825 36),Z5429,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2663 u116 116),Z6812,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4012,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,(R (R Z4982 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2030,(R (R Z5617 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2848,(R Z6932 u82 82),Z2848,Z2848⟩⟩,⟨⟨Z486,(R (R Z4318 u32 32) u96 96),Z486,Z486⟩,⟨(R Z1233 u96 96),Z5144,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2230,Z5762,Z2230,Z2230⟩,⟨(R Z3069 u127 127),(R Z7206 u82 82),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z664,Z4574,Z664,Z664⟩,⟨(R Z1472 u61 61),Z5301,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2448 u127 127),Z6213,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3495,(R Z7496 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z179,Z3780,Z7816,Z179⟩,⟨Z956,(R (R Z4836 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1919 u97 97),Z5466,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u52 Z2681 52),Z6836,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4092,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1100,Z5015,Z1100,Z1100⟩,⟨(R Z2078 u100 100),(R (R Z5635 u32 32) u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u52 Z2884 52),Z6985,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z522,Z4400,Z522,Z522⟩,⟨Z1288,Z5187,Z1288,Z1288⟩,⟨Z2280,Z5784,Z2280,Z2280⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7295 u77 77),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4640,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1566 63),Z5338,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2487,(R Z6715 u77 77),Z2487,Z2487⟩,⟨Z3545,(R (R Z7563 u44 44) u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,⟨(R u52 Z980 52),Z4887,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1950,(R (R Z5519 u32 32) u96 96),Z1950,Z1950⟩,⟨(R Z2745 u61 61),Z6869,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z386,Z4177,Z386,Z386⟩,⟨(R u7 Z1145 7),Z5040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u97 97),Z5712,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u57 Z2940 57),(R Z7062 u77 77),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4446 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1350 28),(R (R Z5242 u32 32) u96 96),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2320 u61 61),Z5817,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3375,(R Z7350 u77 77),Z3375,Z3375⟩⟩,⟨⟨Z773,Z4700,Z773,Z773⟩,⟨(R u1 Z1675 1),Z5375,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2544 121),Z6756,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,Z7617,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,Z7631,(R u1 Z7 1)⟩,⟨Z788,Z4724,Z788,Z788⟩,⟨(R u36 Z1724 36),Z5380,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2563 52),Z6761,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z269,Z3866,Z269,Z269⟩,⟨(R u52 (R u28 Z985 28) 52),Z4895,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5547,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6880 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4203 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5047,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u44 44),Z5723,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7070,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z573,(R (R Z4452 u32 32) u96 96),Z573,Z573⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),Z5825,(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,⟨Z3388,(R Z7372 u77 77),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R Z7701 u44 44),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R Z4771 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z5401,Z1782,Z1782⟩,⟨Z2639,(R Z6789 u44 44),Z2639,Z2639⟩⟩,⟨⟨(R u7 Z305 7),Z3976,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1038,Z4946,Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R (R Z5604 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,Z6900,Z2826,Z2826⟩⟩,⟨⟨Z473,Z4274,Z473,Z473⟩,⟨Z1209,(R (R Z5116 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2212 u44 44),Z5747,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7163 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨(R u28 Z1408 28),Z5286,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u63 Z2409 63),Z5853,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3454,Z7461,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R Z7783 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R (R Z4813 u32 32) u96 96),Z940,Z940⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R Z5436 u32 32) u96 96),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6818,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4036,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1072,(R (R Z4987 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2044,(R (R Z5622 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2858,(R Z6942 u44 44),Z2858,Z2858⟩⟩,⟨⟨Z491,Z4334,Z491,Z491⟩,⟨(R u57 Z1248 57),Z5157,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z5769,Z2237,Z2237⟩,⟨(R u62 Z3189 62),Z7262,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z689,Z4596,Z689,Z689⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),Z5308,(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z6345,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3505,(R (R Z7508 u44 44) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3803,Z7831,(R Z190 u100 100)⟩,⟨Z968,Z4857,Z968,Z968⟩,⟨Z1924,Z5503,Z1924,Z1924⟩,⟨(R u52 Z2688 52),Z6856,(R u52 Z2688 52),(R u52 Z2688 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4110,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5026,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2083,(R (R Z5641 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u52 Z2897 52),(R Z7023 u44 44),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z532,(R (R Z4430 u32 32) u96 96),Z532,Z532⟩,⟨(R u28 Z1300 28),(R (R Z5209 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2290 u100 100),Z5796,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3319,(R (R (R Z7316 u44 44) u77 77) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4662,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,(R (R Z5345 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2498,Z6725,Z2498,Z2498⟩,⟨Z3563,(R Z7584 u44 44),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,Z7655,(R u1 Z14 1)⟩,⟨Z802,Z4741,Z802,Z802⟩,⟨Z1756,Z5387,Z1756,Z1756⟩,⟨Z2585,(R Z6771 u77 77),Z2585,Z2585⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨(R u52 Z989 52),(R (R Z4908 u32 32) u96 96),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5573,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z6886,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z5054,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,Z5730,Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z7077,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z579,(R (R Z4457 u32 32) u96 96),Z579,Z579⟩,⟨(R Z1388 u92 92),Z5266,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2356 62),Z5833,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,(R (R Z7384 u44 44) u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7713,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4781,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5408,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2656,(R Z6795 u82 82),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z315 7),Z3992,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1047,(R (R Z4953 u32 32) u96 96),Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R (R Z5609 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2834 63),(R Z6920 u77 77),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z479,Z4292,Z479,Z479⟩,⟨Z1221,(R (R Z5120 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2220,Z5754,Z2220,Z2220⟩,⟨(R u57 Z3034 57),Z7171,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z621,Z4554,Z621,Z621⟩,⟨(R (R u28 Z1415 28) u32 32),Z5292,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2428,Z5858,Z2428,Z2428⟩,⟨Z3469,Z7471,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3758,(R Z7793 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨Z944,(R (R Z4829 u32 32) u96 96),Z944,Z944⟩,⟨Z1894,(R (R Z5440 u32 32) u96 96),Z1894,Z1894⟩,⟨(R u52 Z2673 52),Z6826,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4064,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z5005,Z1076,Z1076⟩,⟨Z2059,(R (R Z5627 u32 32) u96 96),Z2059,Z2059⟩,⟨(R Z2873 u127 127),Z6964,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z499,Z4350,Z499,Z499⟩,⟨(R u121 Z1271 121),Z5176,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z5774,Z2241,Z2241⟩,⟨(R u62 Z3193 62),Z7273,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z4610,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u62 Z1509 62),Z5323,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2463,Z6653,Z2463,Z2463⟩,⟨Z3521,(R Z7534 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3809,Z7841,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z972 28),Z4866,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,(R (R Z5512 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2731,Z6860,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z364 71),Z4136,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,Z5031,Z1129,Z1129⟩,⟨(R u57 Z2099 57),(R (R Z5647 u32 32) u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2914,(R Z7033 u44 44),Z2914,Z2914⟩⟩,⟨⟨Z541,(R (R Z4436 u32 32) u96 96),Z541,Z541⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5233,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2295,Z5803,Z2295,Z2295⟩,⟨Z3351,(R Z7329 u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),Z4680,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5349 u32 32) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2507,(R Z6732 u77 77),Z2507,Z2507⟩,⟨Z3583,Z7604,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7668,(R u1 Z18 1)⟩,⟨(R Z808 u96 96),Z4749,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1760 u97 97) u100 100),Z5392,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z6775 u44 44) u77 77),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R Z4924 u32 32) u96 96),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z5582,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),Z6890,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z453,Z4244,Z453,Z453⟩,⟨(R u71 Z1175 71),Z5078,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5735,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7084 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z587,(R (R Z4461 u32 32) u96 96),Z587,Z587⟩,⟨(R Z1392 u92 92),Z5274,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2364 62),Z5840,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3430,(R (R Z7392 u44 44) u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7731,(R u1 Z43 1)⟩,⟨Z877,Z4791,Z877,Z877⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5413,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R Z2660 u116 116),Z6807,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3999 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1053,Z4975,Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R (R Z5613 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2839 63),(R (R Z6928 u44 44) u77 77),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z483,Z4302,Z483,Z483⟩,⟨(R Z1230 u96 96),(R (R Z5124 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2224,Z5758,Z2224,Z2224⟩,⟨(R u121 Z3058 121),(R Z7198 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,Z4564,Z654,Z654⟩,⟨Z1461,Z5298,Z1461,Z1461⟩,⟨Z2434,Z5866,Z2434,Z2434⟩,⟨Z3488,Z7487,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7803,Z141⟩,⟨Z950,(R (R Z4833 u32 32) u96 96),Z950,Z950⟩,⟨Z1900,Z5458,Z1900,Z1900⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6833,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4072 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,Z5010,Z1088,Z1088⟩,⟨Z2072,(R (R Z5632 u32 32) u96 96),Z2072,Z2072⟩,⟨(R Z2877 u127 127),(R Z6978 u44 44),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z518,Z4388,Z518,Z518⟩,⟨(R u121 Z1279 121),Z5181,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,Z5780,Z2274,Z2274⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7291,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4628,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1520 62),Z5330,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6705,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3531,(R Z7549 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3827,(R Z7850 u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z977 52),Z4877,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1945,(R (R Z5516 u32 32) u96 96),Z1945,Z1945⟩,⟨(R Z2741 u61 61),(R Z6865 u44 44),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4140 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5037,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z5709,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2936 57),(R Z7055 u77 77),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z546,(R (R Z4443 u32 32) u96 96),Z546,Z546⟩,⟨(R u28 Z1346 28),(R (R Z5239 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2316 u61 61),Z5811,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3357,(R Z7340 u77 77),Z3357,Z3357⟩⟩,⟨⟨Z762,Z4688,Z762,Z762⟩,⟨(R u1 Z1666 1),Z5370,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6749,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z7612,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,Z7681,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4762,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5397,Z1765,Z1765⟩,⟨(R u52 Z2619 52),Z6785,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R Z4939 u32 32) u96 96),(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1993 7),(R (R Z5600 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),Z6895,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z467,(R (R Z4262 u32 32) u96 96),Z467,Z467⟩,⟨(R Z1204 u32 32),Z5100,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨Z3018,Z7115,Z3018,Z3018⟩⟩,⟨⟨(R Z596 u92 92),Z4516,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1398 28),Z5280,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2401,Z5845,Z2401,Z2401⟩,⟨Z3447,(R Z7440 u44 44),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7777,(R u65 Z66 65)⟩,⟨Z885,Z4797,Z885,Z885⟩,⟨(R u52 (R u36 Z1828 36) 52),(R (R Z5432 u32 32) u96 96),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R Z2664 u116 116),Z6813,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4020,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1060,(R (R Z4983 u32 32) u96 96),Z1060,Z1060⟩,⟨(R u36 Z2035 36),(R (R Z5618 u32 32) u96 96),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2852,Z6933,Z2852,Z2852⟩⟩,⟨⟨Z487,(R (R Z4319 u32 32) u96 96),Z487,Z487⟩,⟨(R Z1234 u96 96),Z5146,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2233,Z5763,Z2233,Z2233⟩,⟨Z3071,(R (R Z7211 u44 44) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z669,Z4578,Z669,Z669⟩,⟨(R Z1473 u61 61),Z5303,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2449,(R Z6273 u77 77),Z2449,Z2449⟩,⟨Z3498,(R (R Z7497 u44 44) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z181,Z3782,Z7822,Z181⟩,⟨Z958,Z4849,Z958,Z958⟩,⟨(R Z1920 u97 97),Z5479,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6848,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4096,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1101,Z5016,Z1101,Z1101⟩,⟨(R Z2079 u100 100),(R (R Z5636 u32 32) u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u52 Z2885 52),(R Z6988 u44 44),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z523,Z4408,Z523,Z523⟩,⟨(R u28 Z1289 28),Z5190,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2281,Z5786,Z2281,Z2281⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7298 u77 77),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4644,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1569 63),(R (R Z5341 u32 32) u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u128 Z2488 128),Z6716,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3546,(R Z7565 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z262,Z3837,Z262,Z262⟩,⟨(R u28 Z981 28),Z4889,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,Z5540,Z1951,Z1951⟩,⟨Z2757,Z6871,Z2757,Z2757⟩⟩,⟨⟨Z387,Z4179,Z387,Z387⟩,⟨(R u7 Z1146 7),Z5042,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5713,Z2136,Z2136⟩,⟨(R u57 Z2941 57),(R (R Z7064 u44 44) u77 77),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4447 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1358,(R (R Z5243 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2332,Z5819,Z2332,Z2332⟩,⟨Z3382,(R Z7365 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R Z779 u32 32),Z4704,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1678 1),Z5376,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7622,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38731 ok38731)
